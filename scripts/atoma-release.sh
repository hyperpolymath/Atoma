#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# The release path. release.yml only calls this, so every step can be run and
# tested before a tag exists.
#
#   atoma-release.sh check [TAG]      every version record agrees; with TAG, also
#                                     that it names that version and the changelog
#                                     section is dated
#   atoma-release.sh notes            print the changelog section of this version
#   atoma-release.sh package NEW_DIR  test, build and archive the static binary
#
# ATOMA_RELEASE_ROOT selects another tree (used by the fixtures).
set -euo pipefail
export LC_ALL=C
root=${ATOMA_RELEASE_ROOT:-$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)}
fail() { echo "ATOMA-RELEASE-REFUSED: $*" >&2; exit 1; }

# Print the single capture of a sed expression, or refuse.
field() {
    local file=$1 expression=$2 value
    [[ -f $root/$file ]] || fail "missing $file"
    value=$(sed -nE "$expression" "$root/$file")
    [[ -n $value && $value != *$'\n'* ]] || fail "expected one version in $file"
    printf '%s\n' "$value"
}

version=$(field tools/atoma/src/main.zig 's/^pub const version = "([^"]+)";$/\1/p')
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-(alpha|beta|rc)\.[0-9]+)?$ ]] || fail "unsupported version: $version"

changelog_heading() {
    awk -v prefix="=== $version (" 'index($0, prefix) == 1' "$root/CHANGELOG.adoc"
}

check() {
    local heading other
    other=$(field Justfile 's/^version := "([^"]+)"$/\1/p')
    [[ $other == "$version" ]] || fail "Justfile has $other, the tool has $version"
    other=$(field CITATION.cff 's/^version: "([^"]+)"$/\1/p')
    [[ $other == "$version" ]] || fail "CITATION.cff has $other, the tool has $version"
    # The first :version inside the deed's (meta clause.
    other=$(awk '/^  \(meta$/ {meta=1} meta && /^    :version "/ {gsub(/^    :version "|"$/, ""); print; exit}' "$root"/*_chora.deed)
    [[ $other == "$version" ]] || fail "the deed has ${other:-no version}, the tool has $version"
    heading=$(changelog_heading)
    [[ -n $heading && $heading != *$'\n'* ]] || fail "expected one changelog section for $version"
    if [[ $# == 1 ]]; then
        [[ $1 == "v$version" ]] || fail "tag $1 does not name $version"
        [[ $heading =~ \([0-9]{4}-[0-9]{2}-[0-9]{2}\)$ ]] || fail "the changelog section for $version is not dated"
    fi
    echo "ATOMA-RELEASE-CHECKED: $version"
}

notes() {
    local body
    body=$(awk -v prefix="=== $version (" '
        index($0, prefix) == 1 {inside=1; next}
        inside && /^=== / {exit}
        inside {print}' "$root/CHANGELOG.adoc")
    [[ $body == *[![:space:]]* ]] || fail "empty changelog section for $version"
    printf '%s\n' "$body" | sed '/./,$!d'
}

package() {
    local out name stage epoch atoma status=0
    [[ $1 == /* ]] || fail 'output directory must be absolute'
    mkdir -- "$1" || fail 'output directory must be new'
    out=$1
    name=atoma-$version-x86_64-linux
    stage=$out/stage/$name
    mkdir -p "$stage"
    # A static baseline build: the archive must not depend on the build host.
    (cd "$root/tools/atoma" &&
        zig build test install -Dtarget=x86_64-linux-musl -Doptimize=ReleaseSafe --prefix "$out/prefix")
    atoma=$out/prefix/bin/atoma

    [[ $("$atoma" version) == "atoma $version" ]] || fail 'the binary reports another version'
    "$atoma" selftest > /dev/null
    "$atoma" source-check "$root/examples/atoma/source-u8/ascii-lower.zig" > /dev/null
    sed 's/byte < 91)/byte < 90)/' "$root/examples/atoma/source-u8/ascii-lower.zig" > "$out/mutant.zig"
    "$atoma" source-check "$out/mutant.zig" > "$out/mutant.txt" || status=$?
    [[ $status == 1 ]] || fail "the changed body gave exit status $status"
    grep -qx 'SOURCE-COUNTEREXAMPLE input=90 actual=90 expected=122' "$out/mutant.txt" ||
        fail 'the changed body was not reported'

    cp -- "$atoma" "$root/LICENSE" "$stage/"
    notes > "$stage/RELEASE-NOTES.txt"
    epoch=$(git -C "$root" log -1 --format=%ct)
    tar --sort=name --owner=0 --group=0 --numeric-owner --mode=u=rwX,go=rX \
        --mtime="@$epoch" -C "$out/stage" -cf - "$name" | gzip -n > "$out/$name.tar.gz"
    rm -rf -- "$out/stage" "$out/prefix" "$out/mutant.zig" "$out/mutant.txt"
    (cd "$out" && sha256sum "$name.tar.gz" > SHA256SUMS && cat SHA256SUMS)
}

case "${1:-}:$#" in
    check:1) check ;;
    check:2) check "$2" ;;
    notes:1) notes ;;
    package:2) check && package "$2" ;;
    *) echo 'usage: atoma-release.sh check [TAG] | notes | package NEW_DIRECTORY' >&2; exit 2 ;;
esac
