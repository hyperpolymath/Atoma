#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
set -euo pipefail
export LC_ALL=C
[[ $# == 3 || $# == 4 ]] || { echo 'usage: atoma-translation-validate.sh SOURCE ATOMA_PROOF_VO NEW_EVIDENCE_DIRECTORY [HELPER]' >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
coqc=$(command -v "${COQC:-coqc}") || { echo 'TRANSLATION-REFUSED: missing compiler' >&2; exit 1; }
coqchk=$(command -v "${COQCHK:-coqchk}") || { echo 'TRANSLATION-REFUSED: missing kernel checker' >&2; exit 1; }
coqc=$(realpath "$coqc")
coqchk=$(realpath "$coqchk")
fail() { echo "TRANSLATION-REFUSED: $*" >&2; exit 1; }
[[ -f $1 && -r $1 && -s $1 && $(wc -c < "$1") -le 2048 ]] || fail 'source must be a readable regular file of 1..2048 bytes'
[[ -f $2 && -r $2 && -s $2 ]] || fail 'compiled model must be a readable regular file'
source=$(realpath -- "$1")
model=$(realpath -- "$2")
out=$(realpath -m -- "$3")
mkdir -- "$out" || fail 'evidence directory must be new'
cp -- "$source" "$out/source.zig"
cp -- "$model" "$out/AtomaProof.vo"
checkers=(ScalarSource U8Source) data=(SourceBytes) capsule=U8Translation theorems=2 helper_file='' helper=()
if [[ $# == 4 ]]; then
    [[ -f $4 && ! -L $4 && -s $4 && $(wc -c < "$4") -le 2048 ]] || fail 'the helper must be a regular file of 1..2048 bytes'
    helper_path=$(realpath -- "$4")
    helper_file=$(basename -- "$4")
    [[ $helper_file =~ ^[A-Za-z_]+\.zig$ ]] || fail 'the helper name is outside the profile'
    [[ ! -e $out/$helper_file ]] || fail 'the helper name is reserved for the evidence snapshot'
    cp -- "$helper_path" "$out/$helper_file"
    helper=("$helper_file")
    checkers+=(U8Import) data+=(HelperBytes) capsule=U8ImportTranslation theorems=3
fi
for library in "${checkers[@]}" "$capsule"; do
    cp "$root/verification/atoma/consumer/coq/$library.v" "$out/"
done
cd "$out"
[[ -s source.zig && $(wc -c < source.zig) -le 2048 ]] || fail 'source snapshot is outside the byte limit'
byte_list() {
    printf '%s\n' 'From Coq Require Import List.' 'Import ListNotations.' 'Definition bytes : list nat := ['
    od -An -v -tu1 -- "$1" | awk '{for (i=1; i<=NF; i++) {if (n++) printf "; "; printf "%s", $i} print ""}'
    printf '%s\n' '].'
}
byte_list source.zig > SourceBytes.v
if [[ -n $helper_file ]]; then
    {
        byte_list "$helper_file"
        printf 'From Coq Require Import String.\nDefinition file : string := "%s"%%string.\n' "$helper_file"
    } > HelperBytes.v
fi
sha256sum source.zig "${helper[@]}" AtomaProof.vo "${data[@]/%/.v}" "${checkers[@]/%/.v}" "$capsule.v" > submitted.sha256
for library in "${checkers[@]}" "${data[@]}"; do
    timeout -k 5 120 "$coqc" -q -Q . '' "$library.v" > "$library.log" 2>&1 \
        || { cat "$library.log" >&2; fail "could not compile $library"; }
done
sha256sum "${checkers[@]/%/.vo}" "${data[@]/%/.vo}" > dependencies.sha256
timeout -k 5 120 "$coqc" -q -Q . '' "$capsule.v" > assumptions.txt 2> assumptions.stderr \
    || { cat assumptions.stderr >&2; fail 'source and compiled model did not validate'; }
[[ -s $capsule.vo ]] || fail 'missing compiled translation capsule'
[[ $(grep -c '^Closed under the global context$' assumptions.txt) == "$theorems" ]] || fail 'translation theorems are not closed'
! grep -q '^Axioms:' assumptions.txt || fail 'axioms in translation theorem closure'
timeout -k 5 120 "$coqchk" -silent -Q . '' "${checkers[@]}" "${data[@]}" AtomaProof "$capsule" \
    > coqchk.txt 2>&1 || { cat coqchk.txt >&2; fail 'compiled translation kernel check failed'; }
sha256sum -c submitted.sha256 > submitted-recheck.txt || fail 'source, model or checker changed'
sha256sum -c dependencies.sha256 > dependencies-recheck.txt || fail 'compiled checker dependencies changed'
cmp -s -- "$source" source.zig || fail 'source changed during validation'
[[ -z $helper_file ]] || cmp -s -- "$helper_path" "$helper_file" || fail 'helper changed during validation'
cmp -s -- "$model" AtomaProof.vo || fail 'model changed during validation'
sha256sum source.zig "${helper[@]}" AtomaProof.vo ./*.v "${checkers[@]/%/.vo}" "${data[@]/%/.vo}" "$capsule.vo" \
    assumptions.txt assumptions.stderr coqchk.txt > inputs.sha256
sha256sum "$coqc" "$coqchk" > tools.sha256
source_digest=$(sha256sum source.zig | cut -d ' ' -f 1)
model_digest=$(sha256sum AtomaProof.vo | cut -d ' ' -f 1)
helper_record='{}'
[[ -z $helper_file ]] || helper_record=$(jq -cn --arg file "$helper_file" --arg digest "$(sha256sum "$helper_file" | cut -d ' ' -f 1)" \
    '{schema:"atoma.translation.u8.import/1",helper_file:$file,helper_sha256:$digest}')
jq -cnS --arg source "$source_digest" --arg model "$model_digest" --argjson helper "$helper_record" \
    '{schema:"atoma.translation.u8/1",status:"INCOMPLETE",inputs_checked:256,
      scope:"independent byte-profile body and postcondition agree with the compiled Coq model",
      source_sha256:$source,model_sha256:$model,coqchk:"checked",assumptions:[],
      zig_compiler_refinement:"unproved"} + $helper' > receipt.json.tmp
mv receipt.json.tmp receipt.json
echo 'TRANSLATION-CHECKED: 256 inputs; INCOMPLETE, Zig compiler refinement unproved'
