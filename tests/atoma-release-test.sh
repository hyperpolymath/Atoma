#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# The release checks must refuse every disagreement between version records.
set -euo pipefail
script=$(CDPATH='' cd -- "$(dirname -- "$0")/../scripts" && pwd)/atoma-release.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ATOMA_RELEASE_ROOT=$work/tree
passed=0

fixture() {
    rm -rf "$ATOMA_RELEASE_ROOT"
    mkdir -p "$ATOMA_RELEASE_ROOT/tools/atoma/src"
    cd "$ATOMA_RELEASE_ROOT"
    echo 'pub const version = "0.2.0-beta.1";' > tools/atoma/src/main.zig
    echo 'version := "0.2.0-beta.1"' > Justfile
    printf 'cff-version: 1.2.0\nversion: "0.2.0-beta.1"\n' > CITATION.cff
    printf '  (canon\n    :version "2.1.5")\n  (meta\n    :version "0.2.0-beta.1"\n' > atoma_chora.deed
    printf '== Changelog\n\n=== 0.2.0-beta.1 (2026-12-30)\n\n* First.\n\n=== Older (x)\n\n* Second.\n' > CHANGELOG.adoc
}
accept() { # NAME ARGS...
    local name=$1; shift
    bash "$script" "$@" > "$work/out" 2>&1 || { echo "FAIL $name"; cat "$work/out"; exit 1; }
    passed=$((passed + 1))
}
refuse() { # NAME MESSAGE ARGS...
    local name=$1 message=$2; shift 2
    if bash "$script" "$@" > "$work/out" 2>&1; then echo "FAIL $name accepted"; exit 1; fi
    grep -qF "ATOMA-RELEASE-REFUSED: $message" "$work/out" || { echo "FAIL $name: wrong reason"; cat "$work/out"; exit 1; }
    passed=$((passed + 1))
}

fixture; accept 'matching records' check
accept 'matching tag' check v0.2.0-beta.1
accept 'notes' notes
[[ $(cat "$work/out") == '* First.' ]] || { echo 'FAIL notes leaked another section'; exit 1; }
refuse 'other tag' 'tag v0.2.0 does not name' check v0.2.0
sed -i 's/beta.1/beta.2/' Justfile; refuse 'Justfile' 'Justfile has 0.2.0-beta.2' check
fixture; sed -i 's/beta.1/beta.2/' CITATION.cff; refuse 'citation' 'CITATION.cff has 0.2.0-beta.2' check
fixture; sed -i 's/beta.1/beta.2/' atoma_chora.deed; refuse 'deed' 'the deed has 0.2.0-beta.2' check
fixture; sed -i '/(meta/,$d' atoma_chora.deed; refuse 'deed without meta' 'the deed has no version' check
fixture; sed -i 's/beta.1/beta.x/' tools/atoma/src/main.zig; refuse 'malformed' 'unsupported version' check
fixture; sed -i 's/(2026-12-30)/(unreleased)/' CHANGELOG.adoc
accept 'undated before the tag' check
refuse 'undated at the tag' 'the changelog section for 0.2.0-beta.1 is not dated' check v0.2.0-beta.1
fixture; sed -i 's/=== 0.2.0-beta.1/=== 0.2.0-beta.10/' CHANGELOG.adoc
refuse 'missing section' 'expected one changelog section' check
fixture; sed -i '/First/d' CHANGELOG.adoc; refuse 'empty section' 'empty changelog section' notes
echo "atoma release: $passed passed"
