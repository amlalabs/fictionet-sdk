#!/bin/bash
set -euo pipefail
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/spec-http-target
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../.."
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
sysroot=$("$charon" print-sysroot)
artifacts=$(RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-protocols --lib --target x86_64-unknown-linux-gnu --message-format=json-render-diagnostics)
deps="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug"
metadata=$(printf '%s\n' "$artifacts" | python3 -c '
import json, sys
paths = {}
for line in sys.stdin:
    artifact = json.loads(line)
    if artifact["reason"] == "compiler-message":
        print(artifact["message"]["rendered"], file=sys.stderr, end="")
    if artifact["reason"] == "compiler-artifact":
        name = artifact["target"]["name"]
        if name in ("fictionet_core", "fictionet_codec"):
            paths[name] = next(path for path in artifact["filenames"] if path.endswith(".rmeta"))
print(paths["fictionet_core"])
print(paths["fictionet_codec"])
')
mapfile -t metadata <<< "$metadata"
libraries=()
for dir in "$deps"/build/*/*/out; do
  libraries+=(-L "dependency=$dir")
done
mkdir -p "$here/.lake"
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from 'crate::http1::_::request' --start-from 'crate::http1::_::response' \
  --start-from 'crate::http1::_::version_byte' \
  --start-from '{impl fictionet_core::SM for crate::http1::Message<_>}' \
  --start-from '{impl fictionet_core::Source for crate::http1::Message<_>}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::http1::Message<_>}::end' \
  --start-from crate::http1::syntax::field_byte \
  --start-from '{impl fictionet_core::SM for crate::http2::HeaderParser}' \
  --start-from '{impl fictionet_core::Source for crate::http2::HeaderParser}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::http2::HeaderParser}::end' \
  --start-from crate::http2::valid_setting \
  --start-from crate::http2::FrameHeader::fields \
  --start-from crate::http2::FrameHeader::emitter \
  --start-from crate::http2::FrameHeader::parser \
  --start-from 'crate::hpack::_::new' \
  --start-from '{impl fictionet_core::SM for crate::hpack::LiteralParser}' \
  --start-from '{impl fictionet_core::SM for crate::hpack::Representations}' \
  --start-from '{impl fictionet_core::Source for crate::hpack::LiteralParser}' \
  --start-from '{impl fictionet_core::Source for crate::hpack::Representations}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::hpack::LiteralParser}::end' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::hpack::Representations}::end' \
  --start-from 'crate::huffman::_::new' --start-from 'crate::huffman::_::end' \
  --start-from '{impl fictionet_core::SM for crate::huffman::Decode}' \
  --start-from '{impl fictionet_core::Source for crate::huffman::Decode}' \
  --start-from '{impl fictionet_codec::emit::Emit for crate::huffman::Encode}' \
  --start-from 'crate::prefix_int::_::new' --start-from 'crate::prefix_int::_::take' \
  --start-from 'crate::prefix_int::_::next' --start-from 'crate::prefix_int::_::size' \
  --start-from '{impl fictionet_core::SM for crate::prefix_int::Integer}' \
  --start-from '{impl fictionet_core::Source for crate::prefix_int::Integer}' \
  --start-from '{impl fictionet_codec::parse::Parse for crate::prefix_int::Integer}::end' \
  --start-from '{impl fictionet_codec::emit::Emit for crate::prefix_int::PutInteger}' \
  --include 'fictionet_codec::parse::_::found' --include fictionet_codec::parse::Span \
  --include 'fictionet_codec::parse::_::EMPTY' \
  --include fictionet_codec::emit::PutArray --include 'fictionet_codec::emit::_::new' \
  --include 'core::option::_::copied' --include 'core::option::_::map' \
  --include 'core::option::_::ok_or' --include 'core::option::_::is_some' \
  --include 'core::option::_::is_none' --include 'core::option::_::into_iter' \
  --include 'core::option::_::next' --include core::option::IntoIter --include core::option::Item \
  --include 'fictionet_core::_::next' \
  --include fictionet_codec::parse \
  --include 'core::option::_::branch' --include 'core::option::_::from_residual' \
  --include 'core::option::_::eq' \
  --include 'core::convert::num::ptr_try_from_impls::_::try_from' \
  --include 'core::num::_::checked_shl' \
  --include fictionet_codec::ascii \
  --include 'core::num::_::eq_ignore_ascii_case' \
  --include 'core::num::_::is_ascii_digit' --include 'core::num::_::is_ascii_hexdigit' \
  --include 'core::num::_::is_ascii_graphic' --include 'core::num::_::to_ascii_lowercase' \
  --include core::num::ASCII_CASE_MASK --include 'core::num::_::is_ascii_uppercase' \
  --include 'core::num::_::is_ascii_lowercase' --include 'core::num::_::is_ascii_alphabetic' \
  --include 'core::num::_::is_ascii_alphanumeric' \
  --include 'core::num::_::saturating_mul' --include 'core::option::_::map_or' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --exclude '{impl core::error::Error for _}' \
  --dest-file "$here/.lake/http_protocols.llbc" -- \
  --crate-name http_protocols --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${libraries[@]}" --extern "fictionet_core=${metadata[0]}" \
  --extern "fictionet_codec=${metadata[1]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -filter-trait-methods \
  -dest "$here" "$here/.lake/http_protocols.llbc"
