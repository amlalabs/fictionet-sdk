#!/bin/bash
# Regenerates FictionetDns.lean from the real sources and builds the proofs.
# Translated whole: engines/src/dns.rs, engines/src/dns/state.rs,
# engines/src/shape.rs, and everything they reach in fictionet-core,
# fictionet-codec and fictionet-protocols. Only Rust's `core` and `alloc`
# stay opaque. Run from anywhere; pass --no-build to skip `lake build`.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/spike-engine-shape-target}
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
lock=/home/souvik/Projects/amlalabs/.fictionet-comp-work/aeneas.lock
scope=(systemd-run --user --scope --quiet --slice=fictionet-build.slice -p)
proof=${PROOF:-verification/aeneas/engines/dns}
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0 -Zmir-preserve-ub -Zmir-enable-passes=-CheckAlignment,-CheckNull" \
  "${scope[@]}" MemoryMax=16G \
  cargo build -p fictionet-engines --lib --target x86_64-unknown-linux-gnu --ignore-rust-version
deps="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug"
libraries=()
for dir in "$deps"/build/*/*/out "$deps"/deps "$CARGO_TARGET_DIR"/debug/build/*/*/out "$CARGO_TARGET_DIR"/debug/deps; do
  [ -d "$dir" ] && libraries+=(-L "dependency=$dir")
done
externs=()
for name in fictionet_core fictionet_codec fictionet_protocols fictionet_crypto fictionet_quic smoltcp; do
  meta=$(ls -t "$deps"/build/*/*/out/lib"$name"-*.rmeta | head -1)
  externs+=(--extern "$name=$meta")
done
mkdir -p "$proof/.lake"
flock "$lock" "${scope[@]}" MemoryMax=40G \
  "$charon" rustc --preset=aeneas --error-on-warnings \
  ${STARTS:---start-from crate::dns --start-from crate::shape} \
  --include 'fictionet_core::*' --include 'fictionet_codec::*' \
  --include 'fictionet_protocols::*' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --dest-file "$proof/.lake/fictionet_dns.llbc" -- \
  --crate-name fictionet_dns --crate-type lib --edition=2024 \
  --target x86_64-unknown-linux-gnu engines/src/lib.rs "${libraries[@]}" "${externs[@]}"
flock "$lock" "${scope[@]}" MemoryMax=40G \
  "$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_dns.llbc"
if [ "${1:-}" != "--no-build" ]; then
  (cd "$proof" && PATH=$HOME/.elan/bin:$PATH "${scope[@]}" MemoryMax=16G lake build)
fi
