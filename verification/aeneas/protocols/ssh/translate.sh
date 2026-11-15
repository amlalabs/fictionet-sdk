#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../.."
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh-target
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
# Layout encoders fail on early loop returns; list parsers fail on the
# function type in the upstream list marker. Translate the remaining roots.
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from 'crate::ssh::_::push' --start-from 'crate::ssh::_::finish' \
  --start-from 'crate::ssh::_::finish_name' --start-from 'crate::ssh::_::new' \
  --start-from '{impl fictionet_core::SM for crate::ssh::ReadOctets}' \
  --start-from '{impl fictionet_core::SM for crate::ssh::Lines}' \
  --start-from '{impl fictionet_core::Source for crate::ssh::ReadOctets}' \
  --start-from '{impl fictionet_core::Source for crate::ssh::Lines}' \
  --start-from '{impl fictionet_core::SM for crate::ssh_host::ReadPositive}' \
  --start-from '{impl fictionet_core::SM for crate::ssh_transport::ReadShare}' \
  --start-from '{impl fictionet_core::SM for crate::ssh_connection::ReadModes}' \
  --start-from 'crate::ssh_connection::_::check' --start-from crate::ssh_transport::share \
  --start-from crate::modbus::in_range --start-from 'crate::modbus::_::from_code' \
  --start-from 'crate::modbus::_::code' --start-from 'crate::modbus::_::exception' \
  --include fictionet_codec::parse --include fictionet_codec::error \
  --include fictionet_core::Source --include fictionet_core::SM --include fictionet_core::Time \
  --include fictionet_core::piece \
  --include core::convert::num::ptr_try_from_impls \
  --include 'core::num::_::is_ascii_alphabetic' --include 'core::num::_::is_ascii_digit' \
  --include 'core::option::_::map_or' --include 'core::option::_::copied' \
  --include 'core::option::_::eq' \
  --include 'core::option::_::branch' --include 'core::option::_::from_residual' \
  --include 'core::result::_::and_then' \
  --dest-file "$proof/.lake/ssh_protocols.llbc" -- \
  --crate-name ssh_protocols --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${deps[@]}" --extern "fictionet_core=${metadata[0]}" --extern "fictionet_codec=${metadata[1]}"
"$aeneas" -backend lean -loops-to-rec -impl-namespace -no-progress-bar \
  -warnings-as-errors -abort-on-error -dest "$proof" "$proof/.lake/ssh_protocols.llbc"
(cd "$proof" && PATH="$HOME/.elan/bin:$PATH" lake build)
