#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/codec-aeneas-2-target
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/codec
sysroot=$("$charon" print-sysroot)
artifacts=$(RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0 -Zmir-preserve-ub -Zmir-enable-passes=-CheckAlignment,-CheckNull" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-codec --lib --target x86_64-unknown-linux-gnu --message-format=json)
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
# Translate the real crate, including every parser, emitter, and view.
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=40G \
  "$charon" rustc --preset=aeneas --error-on-warnings --opaque core::cmp \
  --include fictionet_core \
  --dest-file "$proof/.lake/fictionet_codec.llbc" -- \
  --crate-name fictionet_codec --crate-type lib --edition=2024 codec/src/lib.rs \
  "${deps[@]}" --extern "fictionet_core=${metadata[0]}"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=40G \
  "$aeneas" -backend lean -sequential -loops-to-rec -filter-trait-methods -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_codec.llbc"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=40G \
  "$charon" rustc --preset=aeneas --error-on-warnings --opaque core::cmp \
  --include fictionet_codec --include fictionet_core \
  --dest-file "$proof/.lake/codec_layouts.llbc" -- \
  --crate-name codec_layouts --crate-type lib --edition=2024 "$proof/layout.rs" \
  "${deps[@]}" --extern "fictionet_core=${metadata[0]}" --extern "fictionet_codec=${metadata[1]}"
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=40G \
  "$aeneas" -backend lean -sequential -loops-to-rec -filter-trait-methods -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/codec_layouts.llbc"
(cd "$proof" && PATH="$HOME/.elan/bin:$PATH" lake build)

