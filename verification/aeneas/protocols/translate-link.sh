#!/bin/bash
set -eu
# Translate only the link and transport wire formats from their real crate.
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/spec-link-target
charon=${CHARON:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon}
aeneas=${AENEAS:-/home/souvik/tools/aeneas/bin/aeneas}
proof=verification/aeneas/protocols
sysroot=$("$charon" print-sysroot)
artifacts=$(RUSTUP_TOOLCHAIN=nightly-2026-09-17 \
  RUSTFLAGS="--sysroot $sysroot -Zalways-encode-mir -Zmir-opt-level=0 -Zmir-preserve-ub -Zmir-enable-passes=-CheckAlignment,-CheckNull" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-protocols --lib --target x86_64-unknown-linux-gnu --message-format=json)

target="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug"
deps=()
for dir in "$target"/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
mapfile -t metadata < <(python3 -c '
import json, sys
artifacts = [json.loads(line) for line in sys.stdin]
for name in ("fictionet_codec", "fictionet_core"):
    for item in artifacts:
        if item.get("reason") == "compiler-artifact" and item["target"]["name"] == name:
            for path in item["filenames"]:
                if path.endswith(".rmeta"):
                    print(path)
' <<< "$artifacts")
items=()
for module in icmp udp; do
  for method in byte parser emitter; do
    items+=(--start-from "crate::$module::_::$method")
  done
done
items+=(--start-from crate::mptcp::_::start --start-from crate::mptcp::_::parser
  --start-from crate::mptcp::_::emitter)
items+=(--start-from crate::tcp::_::fixed --start-from crate::tcp::_::parser
  --start-from crate::tcp::_::emitter)
items+=(--start-from crate::ip::_::new --start-from crate::ndp::_::new)
for parser in icmp::ReadHeader udp::ReadHeader ip::ReadExtension ip::ReadIpv4 \
    tcp::HeaderParser tcp::OptionParser tcp::Options mptcp::Parser ndp::Message; do
  items+=(--start-from "{impl fictionet_core::SM for crate::$parser}"
    --start-from "{impl fictionet_core::Source for crate::$parser}"
    --start-from "{impl fictionet_codec::parse::Parse for crate::$parser}::end")
done
mkdir -p "$proof/.lake"
"$charon" rustc --preset=aeneas "${items[@]}" \
  --include fictionet_codec::parse --include fictionet_codec::emit \
  --include fictionet_core::piece \
  --include 'core::bool::_::then_some' \
  --include 'core::option::_::map_or' --include 'core::option::_::and_then' \
  --include 'core::option::_::filter' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::fmt::Display for _}' \
  --exclude '{impl core::error::Error for _}' \
  --exclude '{impl fictionet_codec::parse::Parse for _}::show' \
  --exclude '{impl fictionet_codec::layout::Layout for _}::show' \
  --dest-file "$proof/.lake/fictionet_link.llbc" -- \
  --crate-name fictionet_link --crate-type lib --edition=2024 protocols/src/lib.rs \
  "${deps[@]}" --extern "fictionet_codec=${metadata[0]}" --extern "fictionet_core=${metadata[1]}"
"$aeneas" -backend lean -sequential -loops-to-rec -filter-trait-methods -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_link.llbc"
(cd "$proof" && PATH=$HOME/.elan/bin:$PATH lake build)

