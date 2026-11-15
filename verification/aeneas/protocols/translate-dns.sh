#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/spec-dns-target
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/protocols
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
  --lift-associated-types fictionet_codec::layout::Layout \
  --start-from crate::dhcp \
  --start-from crate::dns_framing \
  --start-from crate::dns_message \
  --start-from crate::dns_options \
  --include fictionet_codec::error \
  --include 'fictionet_codec::parse::_::of' \
  --include fictionet_codec::view \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --exclude '{impl fictionet_codec::parse::Parse for _}::show' \
  --dest-file "$proof/.lake/fictionet_dns_dhcp.llbc" -- \
  --crate-name fictionet_dns_dhcp --crate-type lib --edition=2024 protocols/src/lib.rs \
  -L "dependency=$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/deps" \
  "${deps[@]}" \
  --extern "fictionet_core=${metadata[0]}" --extern "fictionet_codec=${metadata[1]}"
"$aeneas" -backend lean -sequential -loops-to-rec -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_dns_dhcp.llbc"
