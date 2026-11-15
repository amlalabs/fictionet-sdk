#!/bin/bash
# Translate the protocol integer state machines and their emitters.
set -eu
out=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/sm-quic-target
cd "$here/../../../protocols"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G "$charon" cargo --preset=aeneas \
  --start-from crate::prefix_int \
  --start-from crate::quic::varint \
  --start-from crate::quic::MAX_VARINT \
  --exclude '{impl fictionet_codec::parse::Parse for _}' \
  --exclude '{impl fictionet_codec::emit::Emit for _}' \
  --exclude '{impl fictionet_codec::layout::Layout for _}' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::convert::TryFrom<_> for _}' \
  --exclude 'crate::prefix_int::_::write' \
  --dest-file "$CARGO_TARGET_DIR/fictionet_protocols.llbc"
"$aeneas" -backend lean -dest "$out" "$CARGO_TARGET_DIR/fictionet_protocols.llbc"
