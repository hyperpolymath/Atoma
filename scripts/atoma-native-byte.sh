#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# The public check builds only the source snapshot that passed translation.

native_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
native_flags=(-target x86_64-linux-musl -mcpu=baseline -O Debug -fllvm -fno-lto)
native_libraries=(ScalarSource U8Source SourceBytes AtomaProof U8Translation NativeTrace U8Native)
native_import_libraries=(ScalarSource U8Source U8Import SourceBytes HelperBytes AtomaProof U8ImportTranslation NativeTrace U8ImportNative)
native_translation_files=(
    source.zig AtomaProof.vo ScalarSource.{v,vo} U8Source.{v,vo}
    SourceBytes.{v,vo} U8Translation.{v,vo} assumptions.txt assumptions.stderr coqchk.txt
)
native_import_files=(
    source.zig AtomaProof.vo ScalarSource.{v,vo} U8Source.{v,vo} U8Import.{v,vo}
    SourceBytes.{v,vo} HelperBytes.{v,vo} U8ImportTranslation.{v,vo} assumptions.txt assumptions.stderr coqchk.txt
)

native_fail() { echo "NATIVE-BYTE-REFUSED: $*" >&2; exit 1; }
native_tool() {
    local found
    found=$(command -v "$1") || native_fail "missing tool: $1"
    realpath -- "$found"
}

native_digest() { sha256sum -- "$1" | cut -d ' ' -f 1; }

# The imported file that a receipt names, or nothing for a single-file module.
native_helper() {
    local name
    name=$(jq -r '.helper_file // ""' "$1") || native_fail 'unreadable receipt'
    [[ -z $name || $name =~ ^[A-Za-z_]+\.zig$ ]] || native_fail 'the receipt names an unsupported helper'
    printf '%s' "$name"
}

# The receipt fields that a helper adds, or an empty object.
native_helper_record() {
    [[ -n $2 ]] || { printf '{}'; return; }
    jq -cn --arg schema "$1" --arg file "$2" --arg digest "$(native_digest "$2")" \
        '{schema:$schema,helper_file:$file,helper_sha256:$digest}'
}

native_check_translation() {
    local helper
    helper=$(native_helper translation-receipt.json)
    sha256sum -c translation-inputs.sha256 > translation-recheck.txt \
        || { cat translation-recheck.txt >&2; native_fail 'translation inputs changed'; }
    jq -e -s --arg source "$(native_digest source.zig)" --arg model "$(native_digest AtomaProof.vo)" \
        --argjson helper "$(native_helper_record atoma.translation.u8.import/1 "$helper")" '
      length == 1 and (.[0] |
        . == . + ({schema:"atoma.translation.u8/1"} + $helper) and .status == "INCOMPLETE" and
        .inputs_checked == 256 and .source_sha256 == $source and .model_sha256 == $model and
        .coqchk == "checked" and .assumptions == [] and .zig_compiler_refinement == "unproved")
    ' translation-receipt.json > /dev/null || native_fail 'translation receipt does not identify this source and model'
}

native_prepare() (
    local translation=$1 out=$2
    mkdir -- "$out" || native_fail 'evidence directory must be new'
    local file helper capsule=U8Native.v files=("${native_translation_files[@]}")
    helper=$(native_helper "$translation/receipt.json")
    if [[ -n $helper ]]; then
        capsule=U8ImportNative.v
        files=("${native_import_files[@]}" "$helper")
        # Generated beside the snapshot later on.
        [[ $helper != observer.zig ]] || native_fail 'the helper name is reserved for the native observer'
    fi
    for file in "${files[@]}"; do
        cp -- "$translation/$file" "$out/$file"
    done
    cp -- "$translation/inputs.sha256" "$out/translation-inputs.sha256"
    cp -- "$translation/receipt.json" "$out/translation-receipt.json"
    cp -- "$native_root/verification/atoma/consumer/coq/$capsule" "$out/$capsule"
    cp -- "$native_root/examples/atoma/source-u8/native-observer.zig" "$out/observer-template.zig"
    cd "$out"
    native_check_translation
    sha256sum "${files[@]}" translation-{inputs.sha256,receipt.json,recheck.txt} \
        observer-template.zig "$capsule" > accepted.sha256
)

native_build() (
    local out=$1 build_source=$2 zig elf coqc coqchk symbol helper compiled
    zig=$(native_tool "${ZIG:-zig}")
    elf=$(native_tool readelf)
    coqc=$(native_tool "${COQC:-coqc}")
    coqchk=$(native_tool "${COQCHK:-coqchk}")
    cd "$out"
    sha256sum -c accepted.sha256 > /dev/null || native_fail 'accepted inputs changed before build'
    uname -sm > host.txt
    [[ $(cat host.txt) == 'Linux x86_64' ]] || native_fail 'x86-64 Linux execution is required'
    "$zig" version > zig-version.txt
    [[ $(cat zig-version.txt) == 0.15.2 ]] || native_fail 'Zig 0.15.2 is required'
    printf '%s  %s\n' "$(native_digest "$zig")" zig "$(native_digest "$elf")" readelf \
        "$(native_digest "$coqc")" coqc "$(native_digest "$coqchk")" coqchk > tool-digests.txt
    {
        printf 'zig build-obj %s %s -femit-bin=export.o\n' "$build_source" "${native_flags[*]}"
        printf 'zig build-obj observer.zig %s -femit-bin=observer.o\n' "${native_flags[*]}"
        printf 'zig build-exe observer.o export.o %s -static -femit-bin=native-observer\n' "${native_flags[*]}"
    } > build-commands.txt
    # The compiler reads the helper beside the source that imports it.
    compiled=("$build_source")
    helper=$(native_helper translation-receipt.json)
    [[ -z $helper ]] || compiled+=("$(dirname -- "$build_source")/$helper")
    sha256sum -- "${compiled[@]}" > build-source.sha256
    timeout -k 5 120 "$zig" build-obj "$build_source" "${native_flags[@]}" -femit-bin=export.o \
        > export-build.log 2>&1 || { cat export-build.log >&2; native_fail 'export build failed'; }
    "$elf" --wide --file-header --syms export.o > export-elf.txt
    # The capsule ties the symbol found in the ELF table to the accepted source.
    symbol=$(awk '$4 == "FUNC" && $5 == "GLOBAL" && $6 == "DEFAULT" && $7 != "UND" {print $8}' export-elf.txt)
    [[ $symbol =~ ^[A-Za-z_]+$ ]] || native_fail 'expected exactly one defined global ELF function'
    [[ $symbol != _start ]] || native_fail 'export _start is reserved for the native observer entry point'
    printf '%s\n' "$symbol" > export-symbol.txt
    sed "s/@\"ATOMA_EXPORT\"/@\"$symbol\"/g" observer-template.zig > observer.zig
    timeout -k 5 120 "$zig" build-obj observer.zig "${native_flags[@]}" -femit-bin=observer.o \
        > observer-build.log 2>&1 || { cat observer-build.log >&2; native_fail 'observer build failed'; }
    "$elf" --wide --file-header --syms observer.o > observer-elf.txt
    awk -v symbol="$symbol" '$5 == "GLOBAL" && $8 == symbol { seen++; if ($7 == "UND") undefined++ }
        END { exit !(seen == 1 && undefined == 1) }' observer-elf.txt \
        || native_fail 'observer lacks the required external reference'
    awk '$4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" && $8 == "_start" { found++ }
        END { exit !(found == 1) }' observer-elf.txt || native_fail 'observer lacks the Zig Linux entry point'
    sha256sum export.o observer.o > link-inputs.sha256
    timeout -k 5 120 "$zig" build-exe observer.o export.o "${native_flags[@]}" -static -femit-bin=native-observer \
        > link.log 2>&1 || { cat link.log >&2; native_fail 'observer link failed'; }
    "$elf" --wide --file-header --program-headers --dynamic --syms native-observer > executable-elf.txt
    awk -v symbol="$symbol" '$4 == "FUNC" && $5 == "GLOBAL" && $7 != "UND" && $8 == symbol { found++ }
        END { exit !(found == 1) }' executable-elf.txt || native_fail 'linked export was not found'
    awk '$1 == "INTERP" || $2 == "(NEEDED)" { dependency = 1 }
        END { exit dependency }' executable-elf.txt || native_fail 'observer has an ELF interpreter or shared library dependency'
    sha256sum -c accepted.sha256 > /dev/null || native_fail 'accepted inputs changed during build'
    sha256sum -c build-source.sha256 > /dev/null || native_fail 'compiled source changed during build'
    sha256sum -c link-inputs.sha256 > /dev/null || native_fail 'link inputs changed during build'
    [[ $(native_digest "$zig") == "$(awk '$2 == "zig" {print $1}' tool-digests.txt)" ]] \
        || native_fail 'Zig executable changed during build'
    sha256sum build-commands.txt build-source.sha256 link-inputs.sha256 host.txt zig-version.txt tool-digests.txt \
        export.o export-{build.log,elf.txt,symbol.txt} observer.{zig,o} observer-{build.log,elf.txt} \
        native-observer executable-elf.txt link.log > native-build.sha256
)

native_observe() (
    cd "$1"
    sha256sum -c native-build.sha256 > /dev/null || native_fail 'native build evidence changed before execution'
    timeout -k 5 30 ./native-observer > trace.bin 2> trace.stderr \
        || { cat trace.stderr >&2; native_fail 'native observer execution failed'; }
    sha256sum -c native-build.sha256 > /dev/null || native_fail 'native build evidence changed during execution'
)

native_trace_source() {
    local symbol
    symbol=$(cat export-symbol.txt)
    [[ $symbol =~ ^[A-Za-z_]+$ ]] || native_fail 'invalid export symbol'
    [[ -f trace.bin && $(wc -c < trace.bin) -eq 256 ]] || native_fail 'trace must contain exactly 256 bytes'
    printf '%s\n' 'From Coq Require Import List String.' 'Import ListNotations.' 'Open Scope string_scope.'
    printf 'Definition symbol : string := "%s".\nDefinition bytes : list nat := [\n' "$symbol"
    od -An -v -tu1 -- trace.bin | awk '
      {for (i=1; i<=NF; i++) {if (n++) printf "; "; printf "%s", $i} print ""}'
    printf '%s\n' '].'
}

native_decode_trace() (
    export LC_ALL=C
    local input='' bytes index byte escaped=''
    local prefix=$'From Coq Require Import List String.\nImport ListNotations.\nOpen Scope string_scope.\n'
    local symbol='^Definition symbol : string := "[A-Za-z_]+"[.]'
    local opening=$'\nDefinition bytes : list nat := [\n' closing=$'\n].\n'
    local decimal='^[[:space:]]*(0|[1-9][0-9]{0,2})[[:space:]]*'
    if IFS= read -r -d '' input < "$1"; then
        native_fail 'Coq trace source contains a NUL'
    fi
    [[ $input == "$prefix"* ]] || native_fail 'malformed Coq trace header'
    input=${input#"$prefix"}
    [[ $input =~ $symbol ]] || native_fail 'malformed Coq trace symbol'
    input=${input:${#BASH_REMATCH[0]}}
    [[ $input == "$opening"*"$closing" ]] || native_fail 'malformed Coq trace list'
    bytes=${input#"$opening"}
    bytes=${bytes%"$closing"}
    for ((index = 0; index < 256; index++)); do
        [[ $bytes =~ $decimal ]] || native_fail 'missing or invalid Coq trace byte'
        byte=${BASH_REMATCH[1]}
        [[ $byte -le 255 ]] || native_fail 'Coq trace byte is outside 0..255'
        printf -v escaped '%s\\x%02x' "$escaped" "$byte"
        bytes=${bytes:${#BASH_REMATCH[0]}}
        if ((index < 255)); then
            [[ $bytes == ';'* ]] || native_fail 'missing Coq trace byte separator'
            bytes=${bytes:1}
        fi
    done
    [[ -z $bytes ]] || native_fail 'unexpected data after 256 Coq trace bytes'
    printf '%b' "$escaped"
)

native_check_trace_encoding() {
    native_decode_trace NativeTrace.v | cmp -s -- trace.bin - \
        || native_fail 'Coq trace data does not round-trip to raw bytes'
}

native_prove() (
    local coqc coqchk capsule=U8Native libraries=("${native_libraries[@]}")
    coqc=$(native_tool "${COQC:-coqc}")
    coqchk=$(native_tool "${COQCHK:-coqchk}")
    cd "$1"
    if [[ -n $(native_helper translation-receipt.json) ]]; then
        capsule=U8ImportNative
        libraries=("${native_import_libraries[@]}")
    fi
    native_trace_source > NativeTrace.v
    native_check_trace_encoding
    sha256sum -c accepted.sha256 > /dev/null || native_fail 'accepted inputs changed before proof'
    sha256sum -c native-build.sha256 > /dev/null || native_fail 'native build evidence changed before proof'
    sha256sum trace.bin trace.stderr NativeTrace.v > raw-trace.sha256
    timeout -k 5 120 "$coqc" -q -Q . '' NativeTrace.v > trace-coqc.log 2>&1 \
        || { cat trace-coqc.log >&2; native_fail 'could not compile trace data'; }
    sha256sum NativeTrace.vo > compiled-trace.sha256
    timeout -k 5 120 "$coqc" -q -Q . '' "$capsule.v" > native-assumptions.txt 2> native-assumptions.stderr \
        || { cat native-assumptions.stderr >&2; native_fail 'trace or export does not agree with the validated model and source'; }
    [[ -s $capsule.vo ]] || native_fail 'missing compiled native capsule'
    [[ $(grep -c '^Closed under the global context$' native-assumptions.txt) == 3 ]] \
        || native_fail 'native theorems are not closed'
    ! grep -q '^Axioms:' native-assumptions.txt || native_fail 'axioms in native theorem closure'
    timeout -k 5 120 "$coqchk" -silent -Q . '' "${libraries[@]}" > native-coqchk.txt 2>&1 \
        || { cat native-coqchk.txt >&2; native_fail 'compiled native kernel check failed'; }
    sha256sum -c accepted.sha256 native-build.sha256 build-source.sha256 raw-trace.sha256 compiled-trace.sha256 \
        > native-recheck.txt || native_fail 'inputs changed during native proof'
)

native_receipt() (
    local helper capsule=U8Native
    cd "$1"
    helper=$(native_helper translation-receipt.json)
    [[ -z $helper ]] || capsule=U8ImportNative
    cat accepted.sha256 native-build.sha256 raw-trace.sha256 compiled-trace.sha256 > inputs.sha256
    sha256sum accepted.sha256 native-build.sha256 raw-trace.sha256 compiled-trace.sha256 build-source.sha256 \
        link-inputs.sha256 trace-coqc.log "$capsule.vo" native-assumptions.{txt,stderr} \
        native-coqchk.txt native-recheck.txt >> inputs.sha256
    sha256sum -c --quiet inputs.sha256 || native_fail 'inputs changed before receipt'
    jq -cnS --arg manifest "$(native_digest inputs.sha256)" \
        --arg source "$(native_digest source.zig)" --arg model "$(native_digest AtomaProof.vo)" \
        --arg binary "$(native_digest native-observer)" --arg trace "$(native_digest trace.bin)" \
        --arg symbol "$(cat export-symbol.txt)" \
        --argjson helper "$(native_helper_record atoma.native.u8.import/1 "$helper")" '
        {schema:"atoma.native.u8/1",status:"INCOMPLETE",inputs_checked:256,
         scope:"observed outputs of the compiled C ABI export agree with the validated byte model",
         zig_version:"0.15.2",target:"x86_64-linux-musl",cpu:"baseline",mode:"Debug",
         linkage:"static",libc_linked:false,elf_interpreter:null,elf_needed:[],
         export_symbol:$symbol,source_sha256:$source,model_sha256:$model,
         executable_sha256:$binary,trace_sha256:$trace,manifest_sha256:$manifest,
         coqchk:"checked",assumptions:[],zig_compiler_refinement:"unproved"} + $helper
    ' > receipt.json.tmp
    mv -- receipt.json.tmp receipt.json
    echo 'NATIVE-BYTE-CHECKED: captured and kernel-checked 256 inputs; INCOMPLETE'
)

native_replay() (
    local coqchk scratch helper libraries=("${native_libraries[@]}")
    coqchk=$(native_tool "${COQCHK:-coqchk}")
    cd "$1"
    [[ $(uname -sm) == 'Linux x86_64' ]] || native_fail 'x86-64 Linux execution is required'
    jq -e -s --arg manifest "$(native_digest inputs.sha256)" '
      length == 1 and (.[0] |
        (.schema == "atoma.native.u8/1" or .schema == "atoma.native.u8.import/1") and .status == "INCOMPLETE" and
        .inputs_checked == 256 and .manifest_sha256 == $manifest and
        .coqchk == "checked" and .assumptions == [] and .zig_compiler_refinement == "unproved")
    ' receipt.json > /dev/null || native_fail 'receipt does not identify the evidence manifest'
    sha256sum -c inputs.sha256 >&2 || native_fail 'archived inputs changed'
    # The digests above bind the translation receipt, which decides the profile.
    helper=$(native_helper translation-receipt.json)
    [[ -z $helper ]] || libraries=("${native_import_libraries[@]}")
    jq -e --arg source "$(native_digest source.zig)" --arg model "$(native_digest AtomaProof.vo)" \
        --arg binary "$(native_digest native-observer)" --arg trace "$(native_digest trace.bin)" \
        --arg symbol "$(cat export-symbol.txt)" \
        --argjson helper "$(native_helper_record atoma.native.u8.import/1 "$helper")" '
        . == . + ({schema:"atoma.native.u8/1"} + $helper) and
        .source_sha256 == $source and .model_sha256 == $model and .executable_sha256 == $binary and
        .trace_sha256 == $trace and .export_symbol == $symbol and .zig_version == "0.15.2" and
        .target == "x86_64-linux-musl" and .cpu == "baseline" and .mode == "Debug" and
        .linkage == "static" and .libc_linked == false and .elf_interpreter == null and .elf_needed == []
    ' receipt.json > /dev/null || native_fail 'receipt does not identify the archived native observation'
    scratch=$(mktemp -d)
    trap 'rm -f -- "$scratch/NativeTrace.v" "$scratch/native-observer" "$scratch/trace.bin"; rmdir -- "$scratch"' EXIT
    native_trace_source > "$scratch/NativeTrace.v"
    cmp -s -- NativeTrace.v "$scratch/NativeTrace.v" || native_fail 'compiled trace input differs from raw bytes'
    native_check_trace_encoding
    [[ $(grep -c '^Closed under the global context$' native-assumptions.txt) == 3 ]] \
        || native_fail 'archived assumption audit is incomplete'
    ! grep -q '^Axioms:' native-assumptions.txt || native_fail 'axioms in archived native theorem closure'
    timeout -k 5 120 "$coqchk" -silent -Q . '' "${libraries[@]}" \
        || native_fail 'archived native kernel check failed'
    # Artifact downloads do not retain execute permissions. Never alter the archive.
    cp -- native-observer "$scratch/native-observer"
    cmp -s -- native-observer "$scratch/native-observer" || native_fail 'replay executable copy changed'
    chmod u+x "$scratch/native-observer"
    timeout -k 5 30 "$scratch/native-observer" > "$scratch/trace.bin" \
        || native_fail 'archived native observer execution failed'
    cmp -s -- trace.bin "$scratch/trace.bin" || native_fail 'archived executable produced different trace bytes'
    sha256sum -c --quiet inputs.sha256 || native_fail 'archived inputs changed during replay'
    echo 'NATIVE-BYTE-REPLAYED: archived executable and kernel closure agree; INCOMPLETE'
)

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    set -euo pipefail
    export LC_ALL=C
    if [[ $# == 3 && $1 == check ]]; then
        native_prepare "$2" "$3"
        native_build "$3" source.zig
        native_observe "$3"
        native_prove "$3"
        native_receipt "$3"
    elif [[ $# == 2 && $1 == replay ]]; then
        native_replay "$2"
    else
        echo 'usage: atoma-native-byte.sh check TRANSLATION_DIRECTORY NEW_EVIDENCE_DIRECTORY' >&2
        echo '       atoma-native-byte.sh replay TRUSTED_NATIVE_EVIDENCE_DIRECTORY' >&2
        exit 2
    fi
fi
