The proof work stopped at unsupported standard library operations.
`FictionetCore.lean` is unedited Aeneas output from the real core crate.
It translates the timer trait, the list, its default constructor, and its
trait implementation. The heap is outside this extraction.

`lake build` typechecks the translation, but no timer law has been proved.
The translation contains external axioms for vector `retain` and `pop`,
slice `last` and `partition_point`, tuple comparisons, and the option
question mark machinery. These are generated declarations, not verified
implementations. No assumptions about their behavior were added, and no
replacement models were written. Proving the requested laws requires
support for these operations in the translation setup.

The installed vector insertion model also rejects an index equal to the
vector length, although Rust accepts that index. In particular, the model
cannot represent setting the first deadline in an empty list successfully.
This also prevents a total correctness proof with the current setup.

Reproduce from the repository root with the installed tools:

```bash
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/timers-target
charon=/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon
aeneas=/home/souvik/tools/aeneas/bin/aeneas
proof=verification/aeneas/timers
sysroot=$("$charon" print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $sysroot" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-core --target x86_64-unknown-linux-gnu

deps=()
for dir in "$CARGO_TARGET_DIR"/x86_64-unknown-linux-gnu/debug/build/*/*/out; do
  deps+=(-L "dependency=$dir")
done
rand_meta="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/build/rand_chacha/4753afcfcca3c227/out/librand_chacha-4753afcfcca3c227.rmeta"
sha_meta="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/build/sha2/e62be84c6398bab6/out/libsha2-e62be84c6398bab6.rmeta"
mkdir -p "$proof/.lake"
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::timers::Timers \
  --start-from crate::timers::TimerList \
  --start-from '{impl crate::timers::Timers for crate::timers::TimerList}' \
  --start-from '{impl core::default::Default for crate::timers::TimerList}' \
  --dest-file "$proof/.lake/fictionet_core.llbc" -- \
  --crate-name fictionet_core --crate-type lib --edition=2024 core/src/lib.rs \
  "${deps[@]}" --extern "rand_chacha=$rand_meta" --extern "sha2=$sha_meta"
"$aeneas" -backend lean -no-progress-bar -warnings-as-errors -abort-on-error \
  -dest "$proof" "$proof/.lake/fictionet_core.llbc"
(cd "$proof" && lake build)
```
