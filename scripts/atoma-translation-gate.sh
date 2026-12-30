#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/.." && pwd)
export ATOMA=${ATOMA:-$root/tools/atoma/zig-out/bin/atoma}
export COQC=${COQC:-coqc} COQCHK=${COQCHK:-coqchk}
replay="$root/scripts/atoma-replay.sh"
validate="$root/scripts/atoma-translation-validate.sh"
pilot="$root/examples/atoma/source-u8"
mkdir -p "$root/build/atoma-evidence"
work=$(mktemp -d "$root/build/atoma-evidence/translation.XXXXXX")
echo "Translation evidence directory: $work"

check_translation() {
    local source=$1 case_dir="$work/$2"
    mkdir "$case_dir"
    "$ATOMA" source-coq "$source" > "$case_dir/generated.v"
    bash "$replay" "$source" "$case_dir/generated.v" "$case_dir/replay"
    bash "$validate" "$case_dir/replay/source.zig" "$case_dir/replay/AtomaProof.vo" "$case_dir/translation"
    (cd "$case_dir/replay" && sha256sum -c inputs.sha256)
    (cd "$case_dir/translation" && sha256sum -c inputs.sha256)
}

check_translation "$pilot/advance-five.zig" advance-five
cat > "$work/nudge.zig" <<'ZIG'
/// @ensures result == sample +% 7
export fn nudge_byte(sample: u8) callconv(.c) u8 {
    return (7) +% (sample +% 247) +% 9;
}
ZIG
check_translation "$work/nudge.zig" nudge
# Exercise the same end-to-end entry point available to a user with a new file.
verify="$root/scripts/atoma-verify-byte.sh"
bash "$verify" "$pilot/ascii-lower.zig" "$work/ascii-lower"
(
    cd "$work/ascii-lower"
    sha256sum --quiet -c inputs.sha256
    jq -e '.schema == "atoma.verify.u8/1" and .status == "INCOMPLETE" and
        .export_symbol == "ascii_lower" and .inputs_checked == 256 and
        .executable_replay == "matched"' receipt.json >/dev/null
    # A second oracle uses the ASCII definition directly, including both ends.
    od -An -v -tu1 native/trace.bin | awk '
        { for (i=1; i<=NF; i++) {
            if ($i != (n >= 65 && n <= 90 ? n + 32 : n + 0)) exit 1
            n++
        } }
        END { if (n != 256) exit 1 }'
)
if bash "$verify" "$pilot/ascii-lower.zig" "$work/ascii-lower" > "$work/reused-output.log" 2>&1; then
    echo 'FAIL overwrote existing evidence' >&2
    exit 1
fi
grep -Fxq 'VERIFY-BYTE-REFUSED: evidence directory must be new' "$work/reused-output.log"
cp "$work/nudge.zig" "$work/comment-change.zig"
printf '%s\n' '// Equivalent source with different bytes.' >> "$work/comment-change.zig"
check_translation "$work/comment-change.zig" comment-change
grep '  source\.zig$' "$work/nudge/translation/inputs.sha256" > "$work/comment-change/old-source.sha256"
(
    cd "$work/comment-change/translation"
    if sha256sum -c ../old-source.sha256 > ../old-source-check.txt 2>&1; then
        echo 'FAIL old source digest accepted changed bytes' >&2
        exit 1
    fi
    grep -qFx 'source.zig: FAILED' ../old-source-check.txt
)

# Model a common-mode emitter defect in both legacy generation and legacy
# audit. ECHIDNA, coqc and coqchk remain the genuine tools.
cat > "$work/paired-emitter" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 && -f $2 ]] || exit 2
case $1 in
    source-coq) cat "$CONTROL_MODEL" ;;
    source-coq-audit) cat "$CONTROL_AUDIT" ;;
    *) exit 2 ;;
esac
SH
chmod +x "$work/paired-emitter"

expect_refusal() {
    local case_dir=$1 source=$2 model=$3 verdict=$4 helper=("${@:5}")
    local translation="$case_dir/translation" checkers=(U8Source) data=(SourceBytes)
    local capsule=U8Translation inputs='SourceBytes.bytes'
    if [[ ${#helper[@]} != 0 ]]; then
        checkers+=(U8Import) data+=(HelperBytes) capsule=U8ImportTranslation
        inputs='SourceBytes.bytes HelperBytes.file HelperBytes.bytes'
    fi
    if bash "$validate" "$source" "$model" "$translation" "${helper[@]}" > "$case_dir/refusal.log" 2>&1; then
        echo "FAIL translation accepted $case_dir" >&2
        exit 1
    fi
    grep -qFx 'TRANSLATION-REFUSED: source and compiled model did not validate' "$case_dir/refusal.log" \
        || { cat "$case_dir/refusal.log" >&2; return 1; }
    [[ ! -e $translation/receipt.json && ! -e $translation/$capsule.vo ]]
    (
        cd "$translation"
        cmp -- "$source" source.zig
        [[ ${#helper[@]} == 0 ]] || cmp -- "${helper[0]}" "$(basename "${helper[0]}")"
        cmp -- "$model" AtomaProof.vo
        sha256sum -c submitted.sha256
        sha256sum -c dependencies.sha256
        cat > Refusal.v <<COQ
Require AtomaProof ${data[*]} ${checkers[*]}.
Theorem refusal_reason :
  ${checkers[-1]}.check $inputs AtomaProof.body AtomaProof.specification = $verdict.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions refusal_reason.
Print Assumptions AtomaProof.atoma_u8.
COQ
        timeout -k 5 120 "$COQC" -q -Q . '' Refusal.v > refusal-assumptions.txt 2> refusal-assumptions.stderr \
            || { cat refusal-assumptions.stderr >&2; exit 1; }
        [[ $(grep -c '^Closed under the global context$' refusal-assumptions.txt) == 2 ]]
        ! grep -q '^Axioms:' refusal-assumptions.txt
        timeout -k 5 120 "$COQCHK" -silent -Q . '' ScalarSource "${checkers[@]}" "${data[@]}" AtomaProof Refusal \
            > refusal-coqchk.txt 2>&1 || { cat refusal-coqchk.txt >&2; exit 1; }
        sha256sum -c submitted.sha256
        sha256sum -c dependencies.sha256
        sha256sum source.zig AtomaProof.vo ./*.v ./*.vo assumptions.stderr ../refusal.log \
            refusal-assumptions.txt refusal-coqchk.txt > refusal.sha256
    )
    printf 'TRANSLATION-FALSIFIER-KILLED %s (%s)\n' "$(basename "$case_dir")" "$verdict"
}

wrong_model_control() {
    local source=$1 case_dir="$work/$2" verdict=$3 helper=("${@:5}") replayed=()
    local correct="$work/${4:-advance-five}/replay"
    [[ ${#helper[@]} == 0 ]] || replayed=("$case_dir/replay/$(basename "${helper[0]}")")
    mkdir "$case_dir"
    "$ATOMA" source-coq "$source" > "$case_dir/actual-model.v"
    "$ATOMA" source-coq-audit "$source" > "$case_dir/actual-audit.v"
    # Preserve the true source marker while substituting the self-consistent
    # original model and its audit. A digest difference cannot kill it.
    {
        head -n 1 "$case_dir/actual-model.v"
        tail -n +2 "$correct/AtomaProof.v"
    } > "$case_dir/wrong-model.v"
    {
        head -n 1 "$case_dir/actual-audit.v"
        tail -n +2 "$correct/Audit.v"
    } > "$case_dir/wrong-audit.v"
    CONTROL_MODEL="$case_dir/wrong-model.v" CONTROL_AUDIT="$case_dir/wrong-audit.v" \
        ATOMA="$work/paired-emitter" bash "$replay" "$source" "$case_dir/wrong-model.v" "$case_dir/replay" "${helper[@]}"
    expect_refusal "$case_dir" "$case_dir/replay/source.zig" "$case_dir/replay/AtomaProof.vo" "$verdict" "${replayed[@]}"
    (cd "$case_dir/replay" && sha256sum -c inputs.sha256)
}

wrong_model_control "$pilot/advance-five-wrong-body.zig" wrong-body 'Some (false, true)'
cat > "$work/wrong-contract.zig" <<'ZIG'
/// @ensures result == value +% 4
export fn advance_five(value: u8) callconv(.c) u8 {
    return (value +% 253) +% 8;
}
ZIG
wrong_model_control "$work/wrong-contract.zig" wrong-contract 'Some (true, false)'
# Keep the same self-consistent compiled model for both substitutions.
# The independent interpreter must identify exactly which side changed.
sed 's/byte < 91)/byte < 90)/' "$pilot/ascii-lower.zig" > "$work/changed-bound.zig"
sed 's/65 <= byte/66 <= byte/' "$pilot/ascii-lower.zig" > "$work/changed-post.zig"
wrong_model_control "$work/changed-bound.zig" range-body 'Some (false, true)' ascii-lower
wrong_model_control "$work/changed-post.zig" range-contract 'Some (true, false)' ascii-lower
if bash "$verify" "$work/changed-bound.zig" "$work/invalid-range" > "$work/range-refusal.log" 2>&1; then
    echo 'FAIL accepted faulty upper bound' >&2
    exit 1
fi
grep -Fxq 'SOURCE-COUNTEREXAMPLE input=90 actual=90 expected=122' "$work/range-refusal.log"
[[ ! -e $work/invalid-range/receipt.json && ! -e $work/invalid-range/native ]]
mkdir "$work/unsupported"
expect_refusal "$work/unsupported" "$pilot/advance-five-unsupported.zig" \
    "$work/advance-five/replay/AtomaProof.vo" 'None'

echo 'TRANSLATION GATE PASS: validated raw bytes, equivalent edit, and five independent refusals; INCOMPLETE'

native="$root/scripts/atoma-native-byte.sh"
source "$native"
for case_name in advance-five nudge; do
    case_dir="$work/$case_name"
    bash "$native" check "$case_dir/translation" "$case_dir/native"
    # Match the executable mode of downloaded GitHub Actions artifacts.
    chmod a-x "$case_dir/native/native-observer"
    bash "$native" replay "$case_dir/native" > "$case_dir/native-replay.log" 2>&1 \
        || { cat "$case_dir/native-replay.log" >&2; exit 1; }
done

expect_native_refusal() {
    local out=$1 reason=$2
    if native_prove "$out" > "$out/refusal.log" 2>&1; then
        echo "FAIL native proof accepted $(basename "$out")" >&2
        exit 1
    fi
    grep -Fxq "NATIVE-BYTE-REFUSED: $reason" "$out/refusal.log" \
        || { cat "$out/refusal.log" >&2; return 1; }
    [[ ! -e $out/receipt.json && ! -e $out/U8Native.vo ]]
}

check_native_counterexample() (
    local out=$1 input=$2 actual=$3 expected=$4 libraries=(ScalarSource U8Source SourceBytes AtomaProof U8Translation)
    local named='U8Source.parse_named SourceBytes.bytes'
    cd "$out"
    if [[ -e HelperBytes.v ]]; then
        libraries=(ScalarSource U8Source U8Import SourceBytes HelperBytes AtomaProof U8ImportTranslation)
        named='U8Import.parse_named SourceBytes.bytes HelperBytes.file HelperBytes.bytes'
    fi
    cat > NativeRefusal.v <<COQ
From Coq Require Import List.
Require NativeTrace ${libraries[*]}.
Theorem native_counterexample :
  option_map fst ($named) = Some NativeTrace.symbol /\\
  nth_error NativeTrace.bytes $input = Some $actual /\\
  AtomaProof.body $input = $expected /\\ $actual <> $expected.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity | discriminate].
Qed.
Print Assumptions native_counterexample.
COQ
    timeout -k 5 120 "$COQC" -q -Q . '' NativeRefusal.v > refusal-assumptions.txt 2> refusal-assumptions.stderr \
        || { cat refusal-assumptions.stderr >&2; exit 1; }
    [[ $(grep -c '^Closed under the global context$' refusal-assumptions.txt) == 1 ]]
    if grep -q '^Axioms:' refusal-assumptions.txt; then
        native_fail 'axioms in native refusal theorem closure'
    fi
    timeout -k 5 120 "$COQCHK" -silent -Q . '' "${libraries[@]}" \
        NativeTrace NativeRefusal > refusal-coqchk.txt 2>&1
    sha256sum -c accepted.sha256 native-build.sha256 build-source.sha256 raw-trace.sha256 compiled-trace.sha256 \
        > refusal-recheck.txt
    sha256sum trace.bin NativeTrace.{v,vo} NativeRefusal.{v,vo} refusal.log refusal-assumptions.{txt,stderr} \
        refusal-coqchk.txt refusal-recheck.txt > refusal.sha256
    printf 'NATIVE-BYTE-FALSIFIER-KILLED %s input=%s actual=%s expected=%s\n' \
        "$(basename "$out")" "$input" "$actual" "$expected"
)

base_translation="$work/advance-five/translation"
bad_object="$work/native-wrong-object"
native_prepare "$base_translation" "$bad_object"
cp -- "$pilot/advance-five-wrong-body.zig" "$bad_object/mutant.zig"
native_build "$bad_object" mutant.zig
native_observe "$bad_object"
semantic_refusal='trace or export does not agree with the validated model and source'
expect_native_refusal "$bad_object" "$semantic_refusal"
check_native_counterexample "$bad_object" 0 4 5

range_object="$work/range-wrong-object"
native_prepare "$work/ascii-lower/translation" "$range_object"
cp -- "$work/changed-bound.zig" "$range_object/mutant.zig"
native_build "$range_object" mutant.zig
native_observe "$range_object"
expect_native_refusal "$range_object" "$semantic_refusal"
check_native_counterexample "$range_object" 90 90 122

# Test the imported capture independently of the executable. Leave every
# earlier row unchanged so the last row is necessary for the proof.
bad_trace="$work/native-changed-trace"
short_trace="$work/native-short-trace"
native_prepare "$base_translation" "$bad_trace"
native_build "$bad_trace" source.zig
native_observe "$bad_trace"
cp -a -- "$bad_trace" "$short_trace"
printf '\005' | dd of="$bad_trace/trace.bin" bs=1 seek=255 conv=notrunc status=none
expect_native_refusal "$bad_trace" "$semantic_refusal"
check_native_counterexample "$bad_trace" 255 5 4
truncate -s 255 "$short_trace/trace.bin"
expect_native_refusal "$short_trace" 'trace must contain exactly 256 bytes'
[[ ! -e $short_trace/NativeTrace.vo ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED short trace (255 bytes)'

control_scratch=$(mktemp -d)
trap 'rm -rf -- "$control_scratch"' EXIT
cp -a -- "$base_translation" "$control_scratch/model-swap"
cp -- "$work/nudge/translation/AtomaProof.vo" "$control_scratch/model-swap/AtomaProof.vo"
if native_prepare "$control_scratch/model-swap" "$work/native-cross-model" \
    > "$work/native-cross-model.log" 2>&1; then
    echo 'FAIL native preparation accepted a different compiled model' >&2
    exit 1
fi
grep -Fxq 'AtomaProof.vo: FAILED' "$work/native-cross-model.log"
grep -Fxq 'NATIVE-BYTE-REFUSED: translation inputs changed' "$work/native-cross-model.log"
[[ ! -e $work/native-cross-model/receipt.json ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED substituted compiled model'

expect_archive_refusal() {
    local name=$1 baseline=$2 file=$3 replacement=$4
    local archive="$control_scratch/$name"
    cp -a -- "$baseline" "$archive"
    cp -- "$replacement" "$archive/$file"
    if bash "$native" replay "$archive" > "$work/$name.log" 2>&1; then
        echo "FAIL native replay accepted $name" >&2
        exit 1
    fi
    grep -Fxq "$file: FAILED" "$work/$name.log"
    grep -Fxq 'NATIVE-BYTE-REFUSED: archived inputs changed' "$work/$name.log"
    ! grep -q '^NATIVE-BYTE-REPLAYED:' "$work/$name.log"
    printf 'NATIVE-BYTE-FALSIFIER-KILLED %s\n' "$name"
}
expect_archive_refusal native-stale-source "$work/nudge/native" source.zig "$work/comment-change/translation/source.zig"
expect_archive_refusal native-stale-binary "$work/advance-five/native" native-observer "$bad_object/native-observer"

sed 's/export fn advance_five(/export fn _start(/' "$pilot/advance-five.zig" > "$work/reserved.zig"
check_translation "$work/reserved.zig" reserved-export
reserved="$work/reserved-export/native"
if bash "$native" check "$work/reserved-export/translation" "$reserved" > "$work/reserved-export.log" 2>&1; then
    echo 'FAIL native observer accepted its own entry point as the subject' >&2
    exit 1
fi
grep -Fxq 'NATIVE-BYTE-REFUSED: export _start is reserved for the native observer entry point' "$work/reserved-export.log" \
    || { cat "$work/reserved-export.log" >&2; exit 1; }
[[ ! -e $reserved/receipt.json && ! -e $reserved/observer.o ]]
echo 'NATIVE-BYTE-FALSIFIER-KILLED observer entry collision after successful source translation'

echo 'NATIVE BYTE GATE PASS: three exports replayed and eight native controls refused; INCOMPLETE'

# A caller and the sibling file it imports are checked as one module.
import="$pilot/import"
caller="$import/ascii-lower.zig"
imported="$import/ascii_helper.zig"
lower="$work/import-lower"
bash "$verify" "$caller" "$lower"
(
    cd "$lower"
    sha256sum --quiet -c inputs.sha256
    jq -e --arg digest "$(native_digest "$imported")" '.schema == "atoma.verify.u8.import/1" and
        .status == "INCOMPLETE" and .inputs_checked == 256 and .executable_replay == "matched" and
        .helper_file == "ascii_helper.zig" and .helper_sha256 == $digest' receipt.json > /dev/null
    # The single-file version passed the direct ASCII oracle above.
    cmp native/trace.bin "$work/ascii-lower/native/trace.bin"
)

# Only the helper differs from here on, first by its body and then by a comment.
if bash "$verify" "$import/mutant/ascii-lower.zig" "$work/import-mutant" > "$work/import-mutant.log" 2>&1; then
    echo 'FAIL accepted a changed helper body' >&2
    exit 1
fi
grep -Fxq 'SOURCE-COUNTEREXAMPLE input=90 actual=90 expected=122' "$work/import-mutant.log"
[[ ! -e $work/import-mutant/receipt.json && ! -e $work/import-mutant/replay ]]
wrong_model_control "$import/mutant/ascii-lower.zig" import-body 'Some (false, true)' import-lower "$import/mutant/ascii_helper.zig"

import_object="$work/import-wrong-object"
native_prepare "$lower/translation" "$import_object"
cp -r -- "$import/mutant" "$import_object/mutant"
native_build "$import_object" mutant/ascii-lower.zig
native_observe "$import_object"
expect_native_refusal "$import_object" "$semantic_refusal"
check_native_counterexample "$import_object" 90 90 122

expect_import_refusal() {
    local name=$1 reason=$2; shift 2
    if "$@" > "$work/$name.log" 2>&1; then
        echo "FAIL accepted $name" >&2
        exit 1
    fi
    grep -Fq -- "$reason" "$work/$name.log" || { cat "$work/$name.log" >&2; exit 1; }
    [[ ! -e $work/$name/receipt.json ]]
    printf 'IMPORT-FALSIFIER-KILLED %s\n' "$name"
}
edited="$work/edited"
mkdir "$edited"
cp -- "$caller" "$edited/"
{ cat "$imported"; echo '// Equivalent helper with different bytes.'; } > "$edited/ascii_helper.zig"
stale="$edited/ascii_helper.zig"
"$ATOMA" source-check "$edited/ascii-lower.zig" > /dev/null

# Old evidence at every stage, with only that comment added to the helper.
expect_import_refusal import-stale-replay 'REPLAY-REFUSED: proof does not match current source and emitter' \
    bash "$replay" "$edited/ascii-lower.zig" "$lower/generated.v" "$work/import-stale-replay" "$stale"
cp -a -- "$lower/translation" "$control_scratch/stale-translation"
cp -- "$stale" "$control_scratch/stale-translation/"
expect_import_refusal import-stale-translation 'ascii_helper.zig: FAILED' \
    native_prepare "$control_scratch/stale-translation" "$work/import-stale-translation"
grep -Fxq 'NATIVE-BYTE-REFUSED: translation inputs changed' "$work/import-stale-translation.log"
# A refreshed manifest does not help: the receipt names the helper it checked.
(
    cd "$control_scratch/stale-translation"
    sha256sum ascii_helper.zig > helper.sha256
    grep -v '  ascii_helper[.]zig$' inputs.sha256 > others.sha256
    cat others.sha256 helper.sha256 > inputs.sha256
)
expect_import_refusal import-stale-receipt 'NATIVE-BYTE-REFUSED: translation receipt does not identify this source and model' \
    native_prepare "$control_scratch/stale-translation" "$work/import-stale-receipt"
native_prepare "$lower/translation" "$work/import-stale-build"
cp -- "$stale" "$work/import-stale-build/"
expect_import_refusal import-stale-build 'NATIVE-BYTE-REFUSED: accepted inputs changed before build' \
    native_build "$work/import-stale-build" source.zig
expect_archive_refusal import-stale-native "$lower/native" ascii_helper.zig "$stale"
cp -a -- "$lower" "$control_scratch/stale-verify"
cp -- "$stale" "$control_scratch/stale-verify/"
expect_import_refusal import-stale-verify 'ascii_helper.zig: FAILED' \
    env -C "$control_scratch/stale-verify" sha256sum -c inputs.sha256
# Edit the original helper while a complete run is in progress.
cat > "$work/editing-emitter" <<'SH'
#!/usr/bin/env bash
"$REAL_ATOMA" "$@" || exit
[[ $1 != source-coq ]] || cp -- "$EDITED_HELPER" "$ORIGINAL_HELPER"
SH
chmod +x "$work/editing-emitter"
mkdir "$work/in-progress"
cp -- "$caller" "$imported" "$work/in-progress/"
expect_import_refusal import-edited-during-run 'VERIFY-BYTE-REFUSED: original helper changed' \
    env REAL_ATOMA="$ATOMA" ATOMA="$work/editing-emitter" EDITED_HELPER="$stale" \
    ORIGINAL_HELPER="$work/in-progress/ascii_helper.zig" \
    bash "$verify" "$work/in-progress/ascii-lower.zig" "$work/import-edited-during-run"

# An omitted helper, a helper under another name and an unrelated helper.
expect_import_refusal import-omitted-replay 'the imported helper could not be read' \
    bash "$replay" "$caller" "$lower/generated.v" "$work/import-omitted-replay"
mkdir "$work/import-omitted" "$work/import-renamed"
expect_refusal "$work/import-omitted" "$caller" "$lower/replay/AtomaProof.vo" 'None'
cp -- "$imported" "$work/other_helper.zig"
expect_import_refusal import-renamed-replay 'the imported helper could not be read' \
    bash "$replay" "$caller" "$lower/generated.v" "$work/import-renamed-replay" "$work/other_helper.zig"
expect_refusal "$work/import-renamed" "$caller" "$lower/replay/AtomaProof.vo" 'None' "$work/other_helper.zig"
expect_import_refusal import-unrelated 'REPLAY-REFUSED: the source does not import the supplied helper' \
    bash "$replay" "$pilot/ascii-lower.zig" "$work/ascii-lower/generated.v" "$work/import-unrelated" "$imported"

# A closed theorem about another helper meets the same contract. The audit
# restates the helper from source, so the substituted library must fail.
cat > "$work/other-helper-echidna" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
[[ $1 != --version ]] || exec "$REAL_ECHIDNA" "$@"
cp "$2" "$2.original"
sed -e '/^Definition helper /{s/x + 31/x + 30/;s/x + 255/x + 254/;}' \
    -e '/^Definition body /s/ + 1) mod/ + 2) mod/' "$2.original" > "$2"
if cmp -s "$2" "$2.original"; then exit 2; fi
"$REAL_ECHIDNA" "$@"
mv "$2.original" "$2"
SH
chmod +x "$work/other-helper-echidna"
expect_import_refusal import-other-library 'REPLAY-REFUSED: theorem type or assumption audit failed' \
    env REAL_ECHIDNA="${ECHIDNA:-echidna}" ECHIDNA="$work/other-helper-echidna" \
    bash "$replay" "$caller" "$lower/generated.v" "$work/import-other-library" "$imported"

mkdir "$work/oversize"
cp -- "$caller" "$work/oversize/"
{ cat "$imported"; printf '// %02100d\n' 0; } > "$work/oversize/ascii_helper.zig"
expect_import_refusal import-oversize 'VERIFY-BYTE-REFUSED: expected 1..2048 helper bytes' \
    bash "$verify" "$work/oversize/ascii-lower.zig" "$work/import-oversize"

echo 'IMPORT GATE PASS: one caller and helper verified; a changed body, 7 stale and 7 wrong or missing helpers refused; INCOMPLETE'
