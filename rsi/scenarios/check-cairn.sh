#!/bin/sh
# Check: Offline Cairn compiler, SMT proof, self-bootstrap & feature-registry gate.
set -eu

export CARGO_BUILD_RUSTC_WRAPPER=""
export RUSTC_WRAPPER=""

for d in \
    /data00/spawn-gate-toolchain/current/rustup/toolchains/1.95.0-x86_64-unknown-linux-gnu/bin \
    /data00/spawn-gate-toolchain/current/bin \
    /data00/spawn-toolchain/bin \
    /data/spawn-node/gate-toolchain/current/bin \
    "$HOME/.rustup/toolchains/1.95.0-x86_64-unknown-linux-gnu/bin" \
    "$HOME/.cargo/bin"; do
    if [ -d "$d" ]; then
        export PATH="$d:$PATH"
    fi
done

if [ -d /data00/spawn-gate-toolchain/current/rustup ]; then
    export RUSTUP_HOME=/data00/spawn-gate-toolchain/current/rustup
    export RUSTUP_TOOLCHAIN=1.95.0-x86_64-unknown-linux-gnu
fi
if [ -z "${CARGO_HOME:-}" ] && [ -d /data00/spawn-toolchain/cargo/registry ]; then
    export CARGO_HOME=/data00/spawn-toolchain/cargo
fi
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${TMPDIR:-/tmp}/cairn-gate-target}"

python3 -I scripts/check-cairn.py
