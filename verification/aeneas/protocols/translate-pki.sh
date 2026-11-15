#!/bin/bash
set -eu
# Run from the repository root with only the three selected modules enabled.
# GetHeader::byte reaches Piece::new, whose pointer metadata projection fails.
# Value methods and OID comparisons reach unsupported iterator signatures.
# Check::byte emits a time_byte definition that Lean cannot typecheck.
# Check::finish reaches a standard-library shift with no Lean model.
# The certificate Frame::child also emits a definition Lean cannot typecheck.
# The key Frame::finish fails to join its EC length-validation branches.
# The certificate Frame::finish and PEM boundary use unsupported nested borrows.
# Header and key/certificate encoders use unsupported early returns in loops.
# Get::check_with also has an early return inside its comparison loop.
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-pki-target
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
codec=$(find "$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug" -name 'libfictionet_codec-*.rmeta' | head -1)
core=$(find "$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug" -name 'libfictionet_core-*.rmeta' | head -1)
mkdir -p "$proof/.lake"
"$charon" rustc --preset=aeneas --mir optimized \
  --start-from crate::asn1::Tag::check \
  --start-from '{impl fictionet_codec::parse::Parse for crate::asn1::GetHeader}::end' \
  --start-from crate::keys::Frame::new \
  --start-from crate::keys::Frame::byte \
  --start-from crate::keys::Frame::child \
  --start-from crate::x509::Frame::item \
  --start-from crate::x509::PemBlocks::new \
  --start-from '{impl fictionet_codec::parse::Parse for crate::x509::PemBlocks}::end' \
  --include fictionet_codec::ber --include fictionet_codec::parse \
  --include 'core::option::_::and_then' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --exclude '{impl fictionet_codec::parse::Parse for _}::show' \
  --dest-file "$proof/.lake/fictionet_pki.llbc" -- \
  --crate-name fictionet_pki --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${deps[@]}" \
  --extern "fictionet_codec=$codec" --extern "fictionet_core=$core"
"$aeneas" -backend lean -sequential -no-progress-bar -abort-on-error -dest "$proof" "$proof/.lake/fictionet_pki.llbc"
(cd "$proof" && PATH=$HOME/.elan/bin:$PATH lake build)
