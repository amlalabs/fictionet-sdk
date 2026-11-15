#!/bin/bash
# Translate the QUIC, HTTP and QPACK source modules and build their proofs.
set -eu
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/merge-quic-proofs-target
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/protocols
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $sysroot" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-protocols --target x86_64-unknown-linux-gnu
deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
for crate in fictionet_core fictionet_codec; do
  for meta in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out/lib"$crate"-*.rmeta; do
    deps+=(--extern "$crate=$meta")
  done
done
mkdir -p "$proof/.lake"
# Keep the existing prefix integer entry for the shared integer proofs.
# Layout emitters have generic associated types that do not translate.
# The byte helpers generate an invalid function item namespace in Lean.
# Huffman string loops have unsupported early returns.
# Priority parsing generates an invalid equation theorem.
# Preferred address parsing generates an invalid mutable array continuation.
# The packet number emitter fails when translating its mutable slice loop.
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::quic::varint --start-from crate::quic::range_low \
  --start-from crate::prefix_int \
  --start-from crate::quic::ReadPacketNumber::byte \
  --start-from '{impl fictionet_core::SM for crate::quic::ReadPacketNumber}' \
  --start-from crate::http3::is_reserved --start-from crate::http3::allowed_kind \
  --start-from crate::qpack::Table::insert \
  --start-from crate::qpack::Table::get --start-from crate::qpack::Table::set_capacity \
  --start-from crate::qpack::Table::back \
  --start-from 'crate::qpack::_::base' --start-from 'crate::qpack::_::of' \
  --start-from 'crate::qpack::_::kind' --start-from 'crate::qpack::_::line' \
  --include fictionet_codec --include fictionet_core \
  --include 'core::option::_::and_then' --include 'core::option::_::transpose' \
  --include 'core::option::_::branch' --include 'core::option::_::from_residual' \
  --include core::convert::num::ptr_try_from_impls \
  --exclude 'crate::prefix_int::_::write' \
  --exclude '{impl fictionet_codec::parse::Parse for _}' \
  --exclude '{impl fictionet_codec::emit::Emit for _}' \
  --exclude '{impl fictionet_codec::layout::Layout for _}' \
  --exclude '{impl core::fmt::Debug for _}' \
  --dest-file "$proof/.lake/fictionet_protocols.llbc" -- \
  --crate-name fictionet_protocols --crate-type lib --edition=2024 protocols/src/lib.rs \
  -L "dependency=$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/deps" "${deps[@]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error -filter-trait-methods \
  -dest "$proof" "$proof/.lake/fictionet_protocols.llbc"
(cd "$proof" && export PATH=$HOME/.elan/bin:$PATH &&
  lake build PrefixInt && lake build QuicVarint && lake build PacketNumber &&
  lake build QpackTable && lake build)
