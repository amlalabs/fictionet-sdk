#!/bin/bash
# Translate the two integers of the protocols crate to Lean, into the
# directory given: Charon reads the Rust, Aeneas writes FictionetProtocols.lean.
# The file checked in beside this script is that output, unedited.
set -eu
out=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
mkdir -p "$out"
cd "$here/../../../protocols"
"$charon" cargo --preset=aeneas \
  --start-from crate::prefix_int \
  --start-from crate::quic::varint \
  --start-from crate::quic::MAX_VARINT \
  --exclude '{impl fictionet_codec::parse::Parse for _}' \
  --exclude '{impl fictionet_codec::emit::Emit for _}' \
  --exclude '{impl fictionet_codec::view::Show for _}' \
  --exclude '{impl fictionet_codec::layout::Layout for _}' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::convert::TryFrom<_> for _}' \
  --dest-file "$out/fictionet_protocols.llbc"
"$aeneas" -backend lean -dest "$out" "$out/fictionet_protocols.llbc"
