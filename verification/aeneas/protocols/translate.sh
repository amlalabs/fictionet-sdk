#!/bin/bash
set -euo pipefail
if [[ "${1:-}" != tls ]]; then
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
    --exclude '{impl fictionet_codec::layout::Layout for _}' \
    --exclude '{impl core::fmt::Debug for _}' \
    --exclude '{impl core::convert::TryFrom<_> for _}' \
    --dest-file "$out/fictionet_protocols.llbc"
  "$aeneas" -backend lean -dest "$out" "$out/fictionet_protocols.llbc"

  exit
fi
cd "$(dirname "$0")/../../.."
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-tls-target
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/protocols
sysroot=$("$charon" print-sysroot)
artifacts=$(RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0 -Zmir-preserve-ub -Zmir-enable-passes=-CheckAlignment,-CheckNull" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-protocols --target x86_64-unknown-linux-gnu --message-format=json)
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
mkdir -p "$proof/.lake"
deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::tls::change_cipher_spec --start-from crate::tls::max_fragment_length \
  --start-from crate::tls::heartbeat_mode --start-from crate::tls::padding_byte \
  --start-from crate::tls::key_update --start-from crate::tls::mark_extension \
  --include fictionet_codec::parse --include fictionet_codec::error \
  --include fictionet_core::Source --include fictionet_core::SM --include fictionet_core::Time \
  --exclude fictionet_codec::layout \
  --exclude 'crate::tls::_::{impl fictionet_codec::layout::Layout for _}' \
  --include fictionet_codec::layout::span_at \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --dest-file "$proof/.lake/tls.llbc" -- \
  --crate-name fictionet_protocols --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${deps[@]}" \
  --extern "fictionet_core=${metadata[0]}" --extern "fictionet_codec=${metadata[1]}"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error \
  -namespace TlsGenerated -dest "$proof" "$proof/.lake/tls.llbc"
