set -e
# Regenerates FictionetCore.lean from core/src and rebuilds the proofs. Run from the repository root.
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target
charon=/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon
proof=verification/aeneas/core
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $sysroot" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-core --target x86_64-unknown-linux-gnu

deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
rand_meta=$(find "$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug" -name "librand_chacha-*.rmeta" | head -1)
items=(--start-from crate::Time --start-from crate::Source --start-from crate::SM
  --start-from crate::FromIter --start-from '{impl crate::Source for crate::FromIter}'
  )
for timer in TimerList TimerHeap; do
  items+=(--start-from "{impl crate::timers::Timers for crate::timers::$timer}"
    --start-from "{impl core::default::Default for crate::timers::$timer}")
done
for method in new fill fork random_u64 random_below; do
  items+=(--start-from "crate::entropy::_::$method")
done
for trait in rand_chacha::rand_core::TryRng rand_chacha::rand_core::SeedableRng \
    core::cmp::PartialEq core::fmt::Debug core::hash::Hash; do
  items+=(--start-from "{impl $trait for crate::entropy::Stream}")
done
mkdir -p "$proof/.lake"
"$charon" rustc --preset=aeneas --error-on-warnings "${items[@]}" \
  --include 'core::num::_::wrapping_neg' \
  --exclude 'crate::entropy::_::random_f64' \
  --dest-file "$proof/.lake/fictionet_core.llbc" -- \
  --crate-name fictionet_core --crate-type lib --edition=2024 core/src/lib.rs \
  "${deps[@]}" --extern "rand_chacha=$rand_meta"
/home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar \
  -warnings-as-errors -abort-on-error -dest "$proof" "$proof/.lake/fictionet_core.llbc"
(cd "$proof" && PATH=$HOME/.elan/bin:$PATH lake build)
