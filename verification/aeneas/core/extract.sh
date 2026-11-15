#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
proof_dir=$PWD
cd ../../..
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/proofs-core-target
charon=/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon
aeneas=/home/souvik/tools/aeneas/bin/aeneas

case "${1-}" in
    over) opaque=(--opaque crate::mem --opaque crate::each --opaque crate::driver) ;;
    mem) opaque=() ;;
    *) printf '%s\n' 'Usage: bash verification/aeneas/core/extract.sh over|mem' >&2; exit 2 ;;
esac

mkdir -p -- "$proof_dir/$1"
cd core
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
    "$charon" cargo --preset=aeneas --start-from "crate::$1" \
    "${opaque[@]}" --dest-file "$proof_dir/$1/fictionet_core.llbc"
"$aeneas" -backend lean -dest "$proof_dir/$1" "$proof_dir/$1/fictionet_core.llbc"
