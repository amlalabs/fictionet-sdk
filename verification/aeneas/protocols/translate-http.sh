#!/bin/bash
set -eu
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/merge-http-proofs-target
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $sysroot" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-protocols --lib --target x86_64-unknown-linux-gnu
deps="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug"
core_meta=("$deps"/build/fictionet-core/*/out/libfictionet_core-*.rmeta)
codec_meta=("$deps"/build/fictionet-codec/*/out/libfictionet_codec-*.rmeta)
libraries=()
for dir in "$deps"/build/*/*/out; do
  libraries+=(-L "dependency=$dir")
done
mkdir -p "$here/.lake"
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from 'crate::http1::_::request' --start-from 'crate::http1::_::response' \
  --start-from 'crate::http1::_::version_byte' \
  --start-from crate::http1::syntax::field_byte \
  --start-from '{impl fictionet_core::SM for crate::http2::HeaderParser}' \
  --start-from '{impl fictionet_core::Source for crate::http2::HeaderParser}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::http2::HeaderParser}::end' \
  --start-from crate::http2::valid_setting \
  --start-from crate::http2::FrameHeader::emitter \
  --start-from crate::http2::FrameHeader::parser \
  --start-from 'crate::hpack::_::new' \
  --start-from '{impl fictionet_core::Source for crate::hpack::LiteralParser}' \
  --start-from '{impl fictionet_core::Source for crate::hpack::Representations}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::hpack::LiteralParser}::end' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::hpack::Representations}::end' \
  --start-from 'crate::huffman::_::new' --start-from 'crate::huffman::_::end' \
  --start-from '{impl fictionet_core::SM for crate::huffman::Decode}' \
  --start-from '{impl fictionet_core::Source for crate::huffman::Decode}' \
  --start-from 'crate::prefix_int::_::new' --start-from 'crate::prefix_int::_::take' \
  --start-from 'crate::prefix_int::_::next' --start-from 'crate::prefix_int::_::size' \
  --start-from '{impl fictionet_core::SM for crate::prefix_int::Integer}' \
  --start-from '{impl fictionet_core::Source for crate::prefix_int::Integer}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::prefix_int::Integer}::end' \
  --exclude 'crate::hpack::_::byte' \
  --exclude 'crate::hpack::{impl fictionet_core::SM<_> for _}' \
  --include 'fictionet_codec::parse::_::found' --include fictionet_codec::parse::Span \
  --include 'fictionet_codec::parse::_::EMPTY' \
  --include fictionet_codec::emit::PutArray --include 'fictionet_codec::emit::_::new' \
  --include core::option --include 'core::num::_::checked_shl' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --exclude '{impl core::error::Error for _}' \
  --dest-file "$here/.lake/http_protocols.llbc" -- \
  --crate-name http_protocols --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${libraries[@]}" --extern "fictionet_core=${core_meta[0]}" \
  --extern "fictionet_codec=${codec_meta[0]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors \
  -dest "$here" "$here/.lake/http_protocols.llbc"
