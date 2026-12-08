#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Manifest and version checks for the cached ECHIDNA binary prefix.
#
#   atoma-echidna-prefix.sh write-manifest <prefix>   (at build time)
#   atoma-echidna-prefix.sh verify <prefix>           (on every cache hit)
#   atoma-echidna-prefix.sh assert-version <echidna>
#   atoma-echidna-prefix.sh --self-test
#
# The prefix holds exactly bin-name `echidna` plus the manifest. Trust-on-first-
# build: the manifest is written by the job that built the binary and cached
# beside it. `verify` catches corruption, partial restores and an altered, added
# or removed file; it does NOT catch a tampered cache entry that carries a
# matching manifest (see docs/decisions/ATOMA-TOOLCHAIN.adoc). The binary is
# never executed before the manifest check has passed.
set -euo pipefail

me=atoma-echidna-prefix
manifest=echidna.manifest.sha256
# `echidna --version` at the pinned commit (clap `version` from Cargo.toml).
expected_version='echidna 2.3.0'

die() { echo "$me: FAIL: $*" >&2; exit 1; }

prefix_files() { ( cd "$1" && find . -type f ! -name "$manifest" | LC_ALL=C sort ); }

write_manifest() {
    local p=$1 tmp
    [[ -d $p ]] || die "prefix $p not found"
    [[ -z $(find "$p" -type l -print -quit) ]] || die "prefix $p contains a symlink; the manifest does not cover links"
    [[ -x $p/echidna ]] || die "$p/echidna missing or not executable"
    tmp=$(mktemp); ( cd "$p" && prefix_files . | tr "\n" "\0" | xargs -0 sha256sum ) > "$tmp"
    mv "$tmp" "$p/$manifest"; chmod 0644 "$p/$manifest"
    echo "$me: $manifest ($(wc -l < "$p/$manifest") files):"
    cat "$p/$manifest"
}

assert_version() {
    local got
    got=$("$1" --version) || die "$1 --version failed"
    [[ $got == "$expected_version" ]] || die "echidna version is '$got', expected '$expected_version'"
    echo "$me: version OK: $got"
}

verify_prefix() {
    local p=$1 listed actual
    [[ -f $p/$manifest ]] || die "$p/$manifest missing (partial restore?)"
    [[ -z $(find "$p" -type l -print -quit) ]] || die "unexpected symlink in $p"
    listed=$(awk '{ print $2 }' "$p/$manifest" | sed 's#^\./##' | LC_ALL=C sort)
    actual=$(prefix_files "$p" | sed 's#^\./##' | LC_ALL=C sort)
    if [[ $listed != "$actual" ]]; then
        diff <(echo "$listed") <(echo "$actual") | sed 's/^/  /' >&2 || true
        die "file list of $p differs from $manifest (missing '<' or extra '>' file)"
    fi
    [[ $actual == echidna ]] || die "prefix $p must hold exactly 'echidna', has: $actual"
    ( cd "$p" && sha256sum --check --strict "$manifest" ) || die "manifest check failed for $p"
    assert_version "$p/echidna"
}

self_test() {
    local work rc=0 p
    work=$(mktemp -d); trap 'rm -rf "$work"' RETURN
    mkfix() { # <dir> <version string>
        mkdir -p "$1"
        printf '#!/bin/sh\necho "%s"\n' "$2" > "$1/echidna"; chmod +x "$1/echidna"
    }
    expect_fail() { # <label> <needle> <dir>
        local out rc2
        set +e; out=$(verify_prefix "$3" 2>&1); rc2=$?; set -e
        echo "$out" | sed 's/^/    /'
        if [[ $rc2 -ne 0 && $out == *"$2"* ]]; then echo "SELF-TEST PASS: $1 rejected (exit $rc2)"
        else echo "SELF-TEST FAIL: $1 NOT rejected for '$2' (exit $rc2)" >&2; rc=1; fi
    }
    p=$work/good; mkfix "$p" "$expected_version"; write_manifest "$p" >/dev/null
    if verify_prefix "$p" >/dev/null 2>&1; then echo "SELF-TEST PASS: untouched ECHIDNA prefix verifies (control)"
    else echo "SELF-TEST FAIL: untouched ECHIDNA prefix does not verify" >&2; rc=1; fi
    p=$work/altered; cp -a "$work/good" "$p"; echo '# tampered' >> "$p/echidna"
    expect_fail "altered ECHIDNA binary byte" "echidna: FAILED" "$p"
    p=$work/nomanifest; cp -a "$work/good" "$p"; rm "$p/$manifest"
    expect_fail "ECHIDNA prefix without manifest" "missing (partial restore" "$p"
    p=$work/extra; cp -a "$work/good" "$p"; echo x > "$p/extra-file"
    expect_fail "extra file in ECHIDNA prefix" "file list of" "$p"
    p=$work/wrongver; mkfix "$p" 'echidna 0.0.0'; write_manifest "$p" >/dev/null
    expect_fail "wrong echidna --version string" "echidna version is 'echidna 0.0.0'" "$p"
    return $rc
}

case ${1:-} in
    write-manifest) write_manifest "${2:?usage: $0 write-manifest <prefix>}" ;;
    verify) verify_prefix "${2:?usage: $0 verify <prefix>}" ;;
    assert-version) assert_version "${2:?usage: $0 assert-version <echidna>}" ;;
    --self-test) self_test ;;
    *) die "usage: $0 write-manifest|verify <prefix> | assert-version <echidna> | --self-test" ;;
esac
