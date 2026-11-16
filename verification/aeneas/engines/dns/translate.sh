#!/bin/bash
# Regenerates the shared translation of the whole engines crate.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-shape-target}
export TMPDIR="$CARGO_TARGET_DIR/tmp"
mkdir -p "$TMPDIR"
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
lock=/home/souvik/Projects/amlalabs/.fictionet-comp-work/aeneas.lock
scope=(systemd-run --user --scope --quiet --slice=fictionet-build.slice -p)
proof=verification/aeneas/engines/shared
sysroot=$(flock "$lock" "${scope[@]}" MemoryMax=40G "$charon" print-sysroot)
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
  --start-from crate \
  --opaque core::cmp --opaque core::fmt \
  --include 'fictionet_core::*' --include 'fictionet_codec::*' \
  --include 'fictionet_protocols::*' \
  --include 'fictionet_crypto::*' --include 'fictionet_quic::*' \
  --dest-file "$proof/.lake/fictionet_engines.llbc" -- \
  --crate-name fictionet_engines --crate-type lib --edition=2024 \
  --target x86_64-unknown-linux-gnu engines/src/lib.rs "${libraries[@]}" "${externs[@]}" 2>&1 | tail -c 16384
flock "$lock" "${scope[@]}" MemoryMax=40G \
  "$aeneas" -backend lean -sequential -loops-to-rec -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_engines.llbc" 2>&1 |
  awk '/^\[|^Source:|^Compiler source:|^Fatal error:/ { print substr($0, 1, 2000) }' | tail -c 16384
