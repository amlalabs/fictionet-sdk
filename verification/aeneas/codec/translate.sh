#!/bin/bash
set -euo pipefail
# Translate the codec and the bit layout, then check their Lean models.
cd "$(dirname "$0")/../../.."
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-pieces-target
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/codec
sysroot=$("$charon" print-sysroot)
artifacts=$(RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0 -Zmir-preserve-ub -Zmir-enable-passes=-CheckAlignment,-CheckNull" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-core -p fictionet-codec --target x86_64-unknown-linux-gnu --message-format=json)
mapfile -t metadata < <(python3 -c '
import json, sys
artifacts = [json.loads(line) for line in sys.stdin]
for name in ("fictionet_core", "fictionet_codec"):
    for item in artifacts:
        if item.get("reason") == "compiler-artifact" and item["target"]["name"] == name:
            for path in item["filenames"]:
                if path.endswith(".rmeta"):
                    print(path)
' <<< "$artifacts")
deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
mkdir -p "$proof/.lake"
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::parse::Parse \
  --start-from '{impl crate::parse::Parse for crate::parse::Uint}' \
  --start-from '{impl crate::parse::Parse for crate::parse::Seq}' \
  --start-from crate::leb128 --start-from crate::ber \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl crate::parse::Parse for crate::parse::Until}' \
  --exclude '{impl crate::parse::Parse for crate::parse::Array}' \
  --exclude '{impl fictionet_core::SM for crate::parse::Array}' \
  --exclude '{impl fictionet_core::Source for crate::parse::Array}' \
  --exclude '{impl crate::parse::Parse for crate::parse::Repeat}' \
  --exclude '{impl crate::emit::Emit for _}' \
  --dest-file "$proof/.lake/fictionet_codec.llbc" -- \
  --crate-name fictionet_codec --crate-type lib --edition=2024 codec/src/lib.rs \
  "${deps[@]}" --extern "fictionet_core=${metadata[0]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_codec.llbc"

items=(--start-from-pub
  --include fictionet_codec::parse --include fictionet_codec::error
  --include fictionet_codec::view
  --include fictionet_codec::layout::bits_of
  --include fictionet_codec::layout::most_in
  --include 'fictionet_codec::layout::_::from'
  --include fictionet_core::piece --include fictionet_core::Source
  --include fictionet_core::SM --include fictionet_core::Time
  --exclude 'crate::_::Emitter'
  --exclude 'crate::_::_::parser'
  --exclude '{impl fictionet_codec::layout::Layout for _}'
  --exclude '{impl fictionet_codec::emit::Emit for _}'
  --exclude '{impl core::fmt::Debug for _}'
  --exclude 'crate::_::{impl fictionet_codec::parse::Parse for _}'
  --exclude 'fictionet_codec::layout::Layout')
"$charon" rustc --preset=aeneas --error-on-warnings "${items[@]}" \
  --dest-file "$proof/.lake/codec_layouts.llbc" -- \
  --crate-name codec_layouts --crate-type lib --edition=2024 "$proof/layout.rs" \
  "${deps[@]}" --extern "fictionet_core=${metadata[0]}" --extern "fictionet_codec=${metadata[1]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/codec_layouts.llbc"
(cd "$proof" && PATH="$HOME/.elan/bin:$PATH" lake build)
