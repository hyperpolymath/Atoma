#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# The Atoma CI entrypoint: all checks required; no missing-tool success path.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
export ZIG=${ZIG:-zig} Z3=${Z3:-z3} AGDA=${AGDA:-agda} IDRIS2=${IDRIS2:-idris2}
for tool in "$ZIG" "$Z3" "$AGDA" "$IDRIS2"; do
    command -v "$tool" >/dev/null || { echo "FAIL missing required tool: $tool" >&2; exit 1; }
done
[[ $("$ZIG" version) == 0.15.2 ]] || { echo 'FAIL expected Zig 0.15.2'; exit 1; }
[[ $("$Z3" --version) == 'Z3 version 4.13.3 '* ]] || { echo 'FAIL expected Z3 4.13.3'; exit 1; }
case $("$AGDA" --version) in
    'Agda version 2.6.3'|'Agda version 2.6.4.3') ;;
    *) echo 'FAIL unsupported Agda version'; exit 1 ;;
esac
[[ $("$IDRIS2" --version) == 'Idris 2, version 0.8.0-b6cbc25d5' ]] || { echo 'FAIL expected Idris2 0.8.0-b6cbc25d5'; exit 1; }
evidence="$root/build/atoma-evidence"
mkdir -p "$evidence"
{
    "$ZIG" version; "$Z3" --version; "$AGDA" --version; "$IDRIS2" --version
    for tool in "$ZIG" "$Z3" "$AGDA" "$IDRIS2"; do
        sha256sum "$(command -v "$tool")"
    done
    git rev-parse HEAD
    git status --porcelain
} > "$evidence/environment.txt"

# Coverage is checked against the owned proof directories, not the inherited
# template directory alone. Unregistered and stale entries both fail.
for prover in agda idris2; do
    case "$prover" in
        agda) dir=verification/atoma/agda; ext=agda ;;
        idris2) dir=examples/atoma/frame-v1/abi; ext=idr ;;
        *) echo "FAIL unregistered prover: $prover" >&2; exit 1 ;;
    esac
    awk -F '|' -v dir="$dir" '$1 == dir { if ($3 != "gated") exit 1; print $1 "/" $2 }' \
        "verification/proofs/$prover/MANIFEST" | sort > "$evidence/$prover-listed.txt"
    find "$dir" -name "*.$ext" -not -path '*/build/*' | sort > "$evidence/$prover-found.txt"
    diff -u "$evidence/$prover-listed.txt" "$evidence/$prover-found.txt"
done
bash examples/atoma/frame-v1/verify.sh | tee "$evidence/phase0.log"
(cd tools/atoma && "$ZIG" build test)

atoma="$root/tools/atoma/zig-out/bin/atoma"
pilot=examples/atoma/source-u8
"$atoma" source-check "$pilot/increment.zig" | tee "$evidence/source-check.txt"
"$atoma" source-vc "$pilot/increment.zig" > "$evidence/source-good.smt2"
good_verdict=$("$Z3" -T:15 -smt2 "$evidence/source-good.smt2")
[[ "$good_verdict" == unsat ]]
"$atoma" source-vc "$pilot/wrong-body.zig" > "$evidence/source-bad.smt2"
bad_verdict=$("$Z3" -T:15 -smt2 "$evidence/source-bad.smt2")
[[ "$bad_verdict" == sat ]]
printf 'good-body %s\nwrong-body %s\n' "$good_verdict" "$bad_verdict" > "$evidence/source-verdicts.txt"
if "$atoma" source-check "$pilot/wrong-body.zig" > "$evidence/source-counterexample.txt"; then
    echo 'FAIL accepted wrong body with unchanged contract'; exit 1
fi
grep -q '^SOURCE-COUNTEREXAMPLE ' "$evidence/source-counterexample.txt"
if "$atoma" source-check "$pilot/recursive.zig" > "$evidence/source-recursion.txt"; then
    echo 'FAIL accepted recursion in the source pilot'; exit 1
fi
grep -q '^SOURCE-REFUSED .*UnsupportedSource' "$evidence/source-recursion.txt"

# Compile and execute the real fixture over the entire input domain. The
# mutated executable must fail the same witness; SMT alone is not this check.
"$ZIG" build-obj "$pilot/increment.zig" -femit-bin="$evidence/increment.o"
"$ZIG" test "$pilot/compiled-witness.zig" "$evidence/increment.o" 2>&1 | tee "$evidence/compiled-good.txt"
"$ZIG" build-obj "$pilot/wrong-body.zig" -femit-bin="$evidence/wrong-body.o"
if "$ZIG" test "$pilot/compiled-witness.zig" "$evidence/wrong-body.o" > "$evidence/compiled-bad.txt" 2>&1; then
    echo 'FAIL wrong executable survived exhaustive witness'; exit 1
fi
grep -q 'TestExpectedEqual' "$evidence/compiled-bad.txt"

# Compositional scalar body with independent contract and native oracle.
beta="$evidence/beta-scalar"
mkdir -p "$beta"
positive="$pilot/advance-five.zig"
mutant="$pilot/advance-five-wrong-body.zig"
unsupported="$pilot/advance-five-unsupported.zig"
witness="$pilot/advance-five-witness.zig"
sed 's/+% 8;/+% 7;/' "$positive" | cmp - "$mutant"
sed 's/value +% 253/value + 253/' "$positive" | cmp - "$unsupported"
"$atoma" source-check "$positive" > "$beta/source-good.txt"
grep -q '^SOURCE-PILOT-CHECKED inputs=256 ' "$beta/source-good.txt"
status=0
"$atoma" source-check "$mutant" > "$beta/source-counterexample.txt" || status=$?
[[ $status == 1 ]]
grep -qx 'SOURCE-COUNTEREXAMPLE input=0 actual=4 expected=5' "$beta/source-counterexample.txt"
status=0
"$atoma" source-vc "$unsupported" > "$beta/source-unsupported.txt" || status=$?
[[ $status == 1 ]]
grep -Eq '^SOURCE-REFUSED .*UnsupportedSource at 5:19 \(byte [0-9]+\): unsupported return expression' "$beta/source-unsupported.txt"
"$atoma" source-vc "$positive" > "$beta/source-good.smt2"
"$atoma" source-vc "$mutant" > "$beta/source-bad.smt2"
beta_good=$("$Z3" -T:15 -smt2 "$beta/source-good.smt2")
beta_bad=$("$Z3" -T:15 -smt2 "$beta/source-bad.smt2")
printf 'advance-five %s\nsource-only mutant %s\n' "$beta_good" "$beta_bad" > "$beta/source-verdicts.txt"
[[ $beta_good == unsat && $beta_bad == sat ]]

# The branch and postcondition have independent lower and upper endpoints.
range="$pilot/ascii-lower.zig"
sed 's/byte < 91)/byte < 90)/' "$range" > "$beta/changed-body.zig"
sed 's/65 <= byte/66 <= byte/' "$range" > "$beta/changed-contract.zig"
for variant in ascii-lower changed-body changed-contract; do
    src="$beta/$variant.zig"
    if [[ $variant == ascii-lower ]]; then src=$range; fi
    "$atoma" source-vc "$src" > "$beta/$variant.smt2"
    verdict=$("$Z3" -T:15 -smt2 "$beta/$variant.smt2")
    echo "$variant $verdict" >> "$beta/source-verdicts.txt"
    if [[ $variant == ascii-lower ]]; then
        [[ $verdict == unsat ]]
    else
        [[ $verdict == sat ]]
    fi
done

# One caller and one imported sibling file. The helper's own body decides the
# verdict: the mutant changes nothing else.
import="$pilot/import"
cmp "$import/ascii-lower.zig" "$import/mutant/ascii-lower.zig"
sed 's/byte < 91/byte < 90/' "$import/ascii_helper.zig" | cmp - "$import/mutant/ascii_helper.zig"
"$atoma" source-check "$import/ascii-lower.zig" > "$beta/import-good.txt"
grep -Eq '^SOURCE-PILOT-CHECKED inputs=256 source-blake3:[0-9a-f]{64} helper:ascii_helper[.]zig$' "$beta/import-good.txt"
status=0
"$atoma" source-check "$import/mutant/ascii-lower.zig" > "$beta/import-counterexample.txt" || status=$?
[[ $status == 1 ]]
grep -qx 'SOURCE-COUNTEREXAMPLE input=90 actual=90 expected=122' "$beta/import-counterexample.txt"
"$atoma" source-vc "$import/ascii-lower.zig" > "$beta/import-good.smt2"
"$atoma" source-vc "$import/mutant/ascii-lower.zig" > "$beta/import-bad.smt2"
import_good=$("$Z3" -T:15 -smt2 "$beta/import-good.smt2")
import_bad=$("$Z3" -T:15 -smt2 "$beta/import-bad.smt2")
printf 'imported helper %s\nhelper-only mutant %s\n' "$import_good" "$import_bad" >> "$beta/source-verdicts.txt"
[[ $import_good == unsat && $import_bad == sat ]]

# Each variant changes the caller or the helper, and must be refused at the
# changed token for its own reason. An unreadable helper is exit status 3.
imports="$beta/import"
rm -rf -- "$imports"
mkdir "$imports"
import_variant() {
    mkdir "$imports/$1"
    sed "$2" "$import/ascii-lower.zig" > "$imports/$1/ascii-lower.zig"
    sed "${3:-}" "$import/ascii_helper.zig" > "$imports/$1/ascii_helper.zig"
}
refuse_import() {
    local src=$1 want=$2 expected=$3 log status=0
    log="$imports/$(basename "$(dirname "$src")").txt"
    "$atoma" source-check "$src" > "$log" || status=$?
    if [[ $status != "$want" ]] || ! grep -Eq "^SOURCE-REFUSED .*$expected" "$log"; then
        echo "FAIL $src: status $status, expected $want and: $expected" >&2; cat "$log" >&2; exit 1
    fi
}
refuse_variant() {
    import_variant "$1" "$3" "${4:-}"
    refuse_import "$imports/$1/ascii-lower.zig" 1 "$2"
}
sed 's/"ascii_helper/"..\/ascii_helper/' "$import/ascii-lower.zig" | cmp - "$import/unsupported/ascii-lower.zig"
refuse_import "$import/unsupported/ascii-lower.zig" 1 'at 3:24 .*: an import must name a sibling file, without a path'
refuse_variant absolute 'at 3:24 .*: an import must name a sibling file, without a path' "s|\"ascii|\"$PWD/$import/ascii|"
refuse_variant subdirectory 'at 3:24 .*: an import must name a sibling file, without a path' 's|"ascii|"mutant/ascii|'
refuse_variant package 'at 3:24 .*: package imports are outside the profile' 's/"ascii_helper.zig"/"std"/'
refuse_variant second-import 'at 4:1 .*: expected exactly one import' '3a const other = @import("ascii_helper.zig");'
refuse_variant unused 'at 3:7 .*: the imported function is never called' 's/helper.one_below_lower(byte)/byte/'
refuse_variant no-argument 'at 6:34 .*: the imported function takes exactly one argument' 's/lower(byte)/lower()/'
refuse_variant two-arguments 'at 6:34 .*: the imported function takes exactly one argument' 's/lower(byte)/lower(byte, byte)/'
refuse_variant other-argument 'at 6:35 .*: the argument must be the declared u8 parameter' 's/lower(byte)/lower(7)/'
refuse_variant second-call 'at 6:44 .*: expected exactly one call' 's/+% 1;/+% helper.one_below_lower(byte);/'
refuse_variant undeclared 'at 6:19 .*: the imported file does not declare this function' 's/one_below_lower/another/'
refuse_variant recursion 'at 6:12 .*: only the imported function may be called; recursion' 's/helper.one_below_lower/ascii_lower/'
refuse_variant extra-declaration 'at 8:1 .*: expected exactly one top-level declaration' '7a const other = 1;'
refuse_variant helper-import 'ascii_helper.zig: .* at 3:1 .*: a helper may not import a file' '' '2a const next = @import("ascii-lower.zig");'
refuse_variant helper-private 'ascii_helper.zig: .* at 4:1 .*: the imported function must be declared pub' '' 's/^pub //'
refuse_variant helper-declaration 'ascii_helper.zig: .* at 7:1 .*: expected exactly one top-level declaration' '' '6a pub fn other(byte: u8) u8 { return byte; }'
refuse_variant helper-recursion 'ascii_helper.zig: .* at 5:73 .*: unsupported return expression' '' 's/else byte/else one_below_lower(byte)/'
refuse_variant helper-contract 'ascii_helper.zig: .* at 4:1 .*: expected a helper of the form' '' '3a /// @ensures result == byte +% 31'
refuse_variant helper-tokens 'ascii_helper.zig: .*: source exceeds 256 tokens' '' "6a $(printf ';%.0s' {1..256})"
import_variant missing ''
rm "$imports/missing/ascii_helper.zig"
refuse_import "$imports/missing/ascii-lower.zig" 3 'FileNotFound at 3:25 .*: the imported helper could not be read'
import_variant linked-helper ''
mv "$imports/linked-helper/ascii_helper.zig" "$imports/linked-helper/real.zig"
ln -s real.zig "$imports/linked-helper/ascii_helper.zig"
refuse_import "$imports/linked-helper/ascii-lower.zig" 1 'at 3:25 .*: a module and its helper may not be symbolic links'
import_variant linked-source ''
mv "$imports/linked-source/ascii-lower.zig" "$imports/linked-source/real.zig"
ln -s real.zig "$imports/linked-source/ascii-lower.zig"
refuse_import "$imports/linked-source/ascii-lower.zig" 1 'at 3:25 .*: a module and its helper may not be symbolic links'
echo 'IMPORT PASS: one admitted pair, one helper-only counterexample and 22 refusals'

native_flags=(-target native -O Debug)
{
    printf 'target=native\nmode=Debug\n'
    "$ZIG" env | grep -E '^[[:space:]]*\.target = '
    "$ZIG" version
    sha256sum "$(realpath "$(command -v "$ZIG")")"
} > "$beta/native-profile.txt"
"$ZIG" build-obj "$positive" "${native_flags[@]}" -femit-bin="$beta/advance-five.o"
"$ZIG" test "$witness" "$beta/advance-five.o" "${native_flags[@]}" > "$beta/compiled-good.txt" 2>&1
"$ZIG" build-obj "$mutant" "${native_flags[@]}" -femit-bin="$beta/advance-five-mutant.o"
if "$ZIG" test "$witness" "$beta/advance-five-mutant.o" "${native_flags[@]}" > "$beta/compiled-bad.txt" 2>&1; then
    echo 'FAIL advance-five mutant survived exhaustive native witness'; exit 1
fi
grep -Fq 'expected 5, found 4' "$beta/compiled-bad.txt"
grep -q 'TestExpectedEqual' "$beta/compiled-bad.txt"
sha256sum "$positive" "$mutant" "$unsupported" "$witness" "$beta"/{native-profile.txt,advance-five.o,advance-five-mutant.o,compiled-good.txt,compiled-bad.txt} > "$beta/native-inputs.sha256"

bash scripts/atoma-gate-falsifiers.sh | tee "$evidence/falsifiers.txt"
bash scripts/atoma-replay-gate.sh | tee "$evidence/replay.txt"
bash scripts/atoma-consumer-scalar-gate.sh | tee "$evidence/scalar-consumers.txt"
bash scripts/atoma-consumer-source-gate.sh | tee "$evidence/source-consumers.txt"
bash scripts/atoma-consumer-wrapper-gate.sh | tee "$evidence/wrapper-consumers.txt"
# Bind the source, contracts, proof sources and gate definitions to this run.
# Exclude generated caches/witnesses to avoid self-referential digests.
find tools/atoma/src examples/atoma/frame-v1/src examples/atoma/frame-v1/abi \
    examples/atoma/frame-v1/spec examples/atoma/source-u8 verification/atoma \
    -type f \( -name '*.zig' -o -name '*.idr' -o -name '*.ipkg' -o -name '*.cspec' -o -name '*.agda' -o -name '*.sh' \) \
    -not -path '*/build/*' -print | LC_ALL=C sort | xargs sha256sum > "$evidence/inputs.sha256"
sha256sum tools/atoma/build.zig scripts/atoma-*.sh examples/atoma/frame-v1/verify.sh \
    verification/proofs/{agda,idris2}/MANIFEST .github/workflows/atoma.yml >> "$evidence/inputs.sha256"
cp examples/atoma/frame-v1/witness/phase0.receipt.json "$evidence/"
echo 'ATOMA GATE PASS — INCOMPLETE (Warrant); closed source profiles replayed; compiler and foreign-boundary refinement unproved'
