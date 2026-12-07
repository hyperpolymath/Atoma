#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
# Bounded CI bootstrap profile, alongside ATOMA-TOOLCHAIN.adoc.
#
# The ECHIDNA binary is built once from the pinned commit and then restored
# from actions/cache; every restore is re-verified against
# echidna.manifest.sha256 and the exact `echidna --version` before it reaches
# PATH. Only the binary is cached, not target/.
#
# Environment: RUNNER_TEMP, GITHUB_PATH (required);
#   ATOMA_ECHIDNA_CACHE_HIT=true  the workflow's ECHIDNA cache step hit
set -euo pipefail
: "${RUNNER_TEMP:?runner scratch directory required}"
: "${GITHUB_PATH:?GitHub PATH file required}"
here=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
echidna_commit=2ab7574ae1e574b0e881422fde6252bf79dea178
task="$RUNNER_TEMP/atoma-replay-toolchain"
bin="$task/echidna-bin"
mkdir -p "$task"

hit=false
if [[ ${ATOMA_ECHIDNA_CACHE_HIT:-} == true ]]; then hit=true; fi

# jq is used by the replay gates and is preinstalled on the runner image;
# libssl-dev and pkg-config are needed only to build ECHIDNA.
need=()
dpkg -s jq >/dev/null 2>&1 || need+=(jq)
if [[ $hit != true ]]; then
    dpkg -s libssl-dev pkg-config >/dev/null 2>&1 || need+=(libssl-dev pkg-config)
fi
if (( ${#need[@]} )); then
    sudo apt-get update
    sudo apt-get install -y --no-install-recommends "${need[@]}"
fi

# Coq comes from pinned, sha-checked packages, not a live apt resolve.
bash "$here/atoma-provision-coq.sh" "$RUNNER_TEMP/atoma-coq-debs"

if [[ $hit == true ]]; then
    echo "ECHIDNA binary restored from cache; re-verifying (manifest and version)"
    bash "$here/atoma-echidna-prefix.sh" verify "$bin"
else
    echo "ECHIDNA cache miss; building commit $echidna_commit"
    rm -rf "$bin" "$task/echidna"
    rustup toolchain install 1.99.0 --profile minimal
    git init "$task/echidna"
    git -C "$task/echidna" remote add origin https://github.com/hyperpolymath/echidna.git
    git -C "$task/echidna" fetch --depth 1 origin "$echidna_commit"
    git -C "$task/echidna" checkout --detach FETCH_HEAD
    [[ $(git -C "$task/echidna" rev-parse HEAD) == "$echidna_commit" ]]
    (
        cd "$task/echidna"
        cargo +1.99.0 build --locked --release --bin echidna -j 2
    )
    mkdir -p "$bin"
    cp "$task/echidna/target/release/echidna" "$bin/echidna"
    bash "$here/atoma-echidna-prefix.sh" assert-version "$bin/echidna"
    bash "$here/atoma-echidna-prefix.sh" write-manifest "$bin"
fi
echo "$bin" >> "$GITHUB_PATH"
dpkg-query -W coq
"$bin/echidna" --version
