#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Run the entire closed-byte check on a caller-supplied source snapshot.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 ]] || { echo 'usage: atoma-verify-byte.sh SOURCE NEW_EVIDENCE_DIRECTORY' >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
export ATOMA=${ATOMA:-$root/tools/atoma/zig-out/bin/atoma}
fail() { echo "VERIFY-BYTE-REFUSED: $*" >&2; exit 1; }
[[ -f $1 && -r $1 && -s $1 && $(wc -c < "$1") -le 2048 ]] || fail 'expected 1..2048 source bytes'
source_path=$(realpath -- "$1")
mkdir -- "$2" || fail 'evidence directory must be new'
out=$(realpath -- "$2")
cp -- "$source_path" "$out/source.zig"
"$ATOMA" source-check "$out/source.zig" | tee "$out/source-check.txt"
"$ATOMA" source-coq "$out/source.zig" > "$out/generated.v"
bash "$root/scripts/atoma-replay.sh" "$out/source.zig" "$out/generated.v" "$out/replay"
bash "$root/scripts/atoma-translation-validate.sh" "$out/replay/source.zig" \
    "$out/replay/AtomaProof.vo" "$out/translation"
bash "$root/scripts/atoma-native-byte.sh" check "$out/translation" "$out/native"
bash "$root/scripts/atoma-native-byte.sh" replay "$out/native" | tee "$out/native-replay.log"
(
    cd "$out"
    for stage in replay translation native; do
        (cd "$stage" && sha256sum --quiet -c inputs.sha256)
        cmp -s -- source.zig "$stage/source.zig" || fail "source changed at $stage"
        cmp -s -- replay/AtomaProof.vo "$stage/AtomaProof.vo" || fail "model changed at $stage"
    done
    cmp -s -- "$source_path" source.zig || fail 'original source changed'
    sha256sum source.zig generated.v source-check.txt native-replay.log \
        {replay,translation}/tools.sha256 {replay,translation,native}/{receipt.json,inputs.sha256} > inputs.sha256
    jq -cnS --slurpfile result native/receipt.json \
        --arg digest "$(sha256sum inputs.sha256 | cut -d ' ' -f 1)" \
        '$result[0] + {schema:"atoma.verify.u8/1", manifest_sha256:$digest,
          scope:"source interpretation, model replay and all 256 observed native outputs",
          echidna:"verified", translation:"checked", executable_replay:"matched"}' > receipt.json.tmp
    mv -- receipt.json.tmp receipt.json
)
echo "VERIFY-BYTE-CHECKED: 256 inputs; INCOMPLETE; $out/receipt.json"
