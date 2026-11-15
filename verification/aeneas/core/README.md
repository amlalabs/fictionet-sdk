Files deleted before writing replacements, in deletion-only commits:

| File | Old lines |
| --- | ---: |
| `core/src/timers.rs` | 125 |
| `core/src/entropy.rs` | 295 |
| `verification/aeneas/core/FictionetCore.lean` | 311 |
| `verification/aeneas/core/README.md` | 77 |
| `verification/aeneas/core/lakefile.lean` | 9 |

Files written:

| File | Lines | Purpose |
| --- | ---: | --- |
| `core/src/timers.rs` | 177 | Rebuild the list with explicit slot movement; retain the heap implementation. |
| `core/src/entropy.rs` | 301 | Parameterize `Stream` by its generator, retain block copies, and read words directly. |
| `verification/aeneas/core/FictionetCore.lean` | 1651 | Unedited Aeneas output from the real source. |
| `verification/aeneas/core/Proofs.lean` | 1167 | Statements, proofs, and axiom audits. |
| `verification/aeneas/core/lakefile.lean` | 11 | Make the proofs the default build target. |
| `verification/aeneas/core/README.md` | 426 | The complete report and reproduction commands. |

No other source files or dependency manifests changed. The existing tests are
unchanged. A temporary commit-message file was used with `git commit -F` and
removed. No translation script was present in this directory; the reproduction
commands below preserve the previous README's translation procedure. The
protocols translation script is unchanged.

Both required checks pass. Coverage remains incomplete for the heap and SHA
derivation. The exact omissions are recorded below; a successful Lake build
does not establish the missing laws.

Commands and their output follow. Every Cargo invocation used
`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target`
and the required systemd scope. Proof builds ran one at a time.

`git merge --no-commit --no-ff main`:

```text
Already up to date.
```

The translation and proofs were rerun after this merge. `cargo fmt -p
fictionet-core` exited successfully with no output.

`cargo test -p fictionet-core`:

```text
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core/core)
    Finished `test` profile [optimized + debuginfo] target(s) in 0.21s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/debug/deps/fictionet_core-8389cbcbeb2e9dbb)

running 3 tests
test entropy::tests::fork_and_rand_reads_keep_partial_bytes ... ok
test entropy::tests::children_do_not_consume_or_depend_on_parent_draws ... ok
test entropy::tests::labels_separate_protocols_and_connection_counts ... ok

test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/timers.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/debug/deps/timers-4eff482332569ff1)

running 1 test
test seeded_operations_agree_and_obey_pending_deadlines ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.14s

     Running tests/use_ratelimit.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/debug/deps/use_ratelimit-5b7f2799bda1745d)

running 3 tests
test burst_is_bounded_and_blocked_traffic_stays_at_the_host ... ok
test fractional_refills_preserve_order_and_obey_the_token_envelope ... ok
test idle_credit_is_capped_and_invalid_inputs_report_errors ... ok

test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/world.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/debug/deps/world-8635a0d03d3b299c)

running 3 tests
test an_unread_peer_leaves_writes_at_the_writer ... ok
test byte_events_preserve_owned_data_and_the_selected_end ... ok
test both_directions_deliver_each_write_in_order ... ok

test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fictionet_core

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

The final translation reported:

```text
[Info ] Imported: verification/aeneas/core/.lake/fictionet_core.llbc
[Info ] Generated: verification/aeneas/core/FictionetCore.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 0.665372 seconds
```

`lake build` in this directory reported the following build lines, together
with the `#print axioms` results described below:

```text
✔ [3591/3595] Built FictionetCore (992ms)
ℹ [3593/3595] Built Proofs (3.5s)
Build completed successfully (3595 jobs).
```

`cargo bench -p fictionet-core --lib`:

```text
   Compiling typenum v1.20.1
   Compiling zerocopy v0.8.63
   Compiling cpufeatures v0.3.1
   Compiling rand_core v0.10.1
   Compiling cfg-if v1.0.5
   Compiling hybrid-array v0.4.15
   Compiling block-buffer v0.12.1
   Compiling crypto-common v0.2.2
   Compiling digest v0.11.3
   Compiling sha2 v0.11.1
   Compiling ppv-lite86 v0.2.21
   Compiling rand_chacha v0.10.0
   Compiling fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core/core)
    Finished `bench` profile [optimized] target(s) in 1.70s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/release/deps/fictionet_core-ce5ce3c22434b4f1)

running 3 tests
test entropy::tests::children_do_not_consume_or_depend_on_parent_draws ... ignored
test entropy::tests::fork_and_rand_reads_keep_partial_bytes ... ignored
test entropy::tests::labels_separate_protocols_and_connection_counts ... ignored

test result: ok. 0 passed; 0 failed; 3 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

There are no benchmark cases. The benchmark harness omits ordinary tests;
the normal test invocation above runs them. No ignore attributes were added.
This command establishes no performance measurements.

`cargo doc -p fictionet-core --no-deps`:

```text
 Documenting fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core/core)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.10s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core-target/doc/fictionet_core/index.html
```

`cargo clippy -p fictionet-core --no-deps` exited successfully with two style
warnings about the explicit option matches:

```text
    Checking fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-core/core)
warning: manual implementation of `Option::map`
   --> core/src/timers.rs:162:9
    |
162 | /         match self.entries[position].take() {
163 | |             Some((_, key)) => Some(key),
164 | |             None => None,
165 | |         }
    | |_________^ help: try: `self.entries[position].take().map(|(_, key)| key)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map
    = note: `#[warn(clippy::manual_map)]` on by default

warning: manual implementation of `Option::map`
   --> core/src/timers.rs:172:9
    |
172 | /         match &self.entries[self.len - 1] {
173 | |             Some((deadline, _)) => Some(*deadline),
174 | |             None => None,
175 | |         }
    | |_________^ help: try: `self.entries[self.len - 1].as_ref().map(|(deadline, _)| *deadline)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map

warning: `fictionet-core` (lib) generated 2 warnings (run `cargo clippy --fix --lib -p fictionet-core -- --no-deps` to apply 2 suggestions)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.07s
```

What did not fit, and functions without a theorem:

| Function | Reason |
| --- | --- |
| `Stream::child` | SHA's `Digest` interface reaches `hybrid_array::ArraySize`, whose generic associated types Charon cannot lift; explicitly excluded. |
| `hash_ip` | The same SHA digest interface prevents extraction; explicitly excluded. |
| `hash_socket` | The same SHA digest interface prevents extraction; explicitly excluded. |
| `Stream::random_f64` | Aeneas rejects the floating-point division with `Invalid inputs for binop`; explicitly excluded. |
| `TimerHeap::default` | The map and heap constructors are external declarations with no empty-container laws. |
| `TimerHeap::discard_stale` | Map lookup, heap peek/pop, and option equality have no behavioral models. |
| `TimerHeap::set` | Map insertion and heap push have no behavioral models. |
| `TimerHeap::cancel` | Map removal has no behavioral model. |
| `TimerHeap::pop_due` | Stale-entry removal, heap operations, and option question-mark operations lack models. |
| `TimerHeap::next_deadline` | Stale-entry removal and heap peek lack models. |
| `entropy::tests::children_do_not_consume_or_depend_on_parent_draws` | A test-only example, excluded from the library MIR; its SHA-dependent claims remain outside the proof. |
| `entropy::tests::labels_separate_protocols_and_connection_counts` | A test-only finite example of SHA outputs, excluded from the library MIR; no collision-freedom theorem is claimed. |
| `entropy::tests::fork_and_rand_reads_keep_partial_bytes` | A test-only example, excluded from the library MIR; general byte-consumption properties are proved by `fill_spec` and the word-read theorems. |

The heap bodies are included in the checked translation to make the missing
models visible. No behavioral assumptions about these external container
declarations were invented. Completing their proofs needs verified library
models or an approved dependency interface. `TimerList` uses neither those
declarations nor the previously unsupported vector operations in its proofs.

SHA remains concrete and unproved. Making the existing `Digest` trait a type
parameter would still expose the unsupported associated types; an alternative
hashing interface was not introduced. This part of the requested dependency
generalization remains unfinished. The generator dependency is parameterized
using the existing `Rng` and `SeedableRng` traits, with ChaCha20 as its default.

Derived implementations have no separate theorems, as requested: the generated
`clone`, `fmt`, `eq`, and `assert_fields_are_eq` methods on `Label` and `Bytes`;
the same methods plus `partial_cmp`, `cmp`, and `hash` on `Time`; and `Stream`'s
derived `clone`. Empty marker implementations and trait declarations have no
handwritten method body. `Bytes::End` and `Bytes::Reset` have no transition
code in core, so there is no absorbing-state theorem to prove for that enum.

Remaining limits include crypto quality, SHA domain separation, unconditional
termination and probabilistic uniformity of rejection sampling, and heap laws.
An arbitrary deterministic generator can reject forever. The range theorem
allows divergence and proves that any returned result is in range; it does
not assume fairness or assert uniform randomness. No test failure was hidden,
and no test input or assertion was changed.

The statements and their assumptions follow. All operational theorems use
the Aeneas translation of the real Rust functions. Mathematical helper
definitions are confined to Lean.

For machines, `FIFO` specifies that `next` removes the oldest held item and
leaves an empty source unchanged. `Pulls` records only successful calls to
that actual translated `Source.next`. `WellBehaved` quantifies over the actual
translated `SM.step`, a validity predicate, an ordered list of held items,
and a capacity. One step performs a finite sequence of front reads, retains
exactly those items after its previous items, respects remaining capacity,
preserves validity, and cannot return `Some(now)` without a transfer. Output
reads obey `FIFO`. The concrete one-slot witness uses the translated trait
types and is private proof support. No settle function was added to Rust.

| Theorem in `Machines` | Function or behavior | Assumptions |
| --- | --- | --- |
| `Pulls.empty` | A trace with no reads preserves the complete source state. | An empty `Pulls` trace. |
| `Pulls.prefix` | Reads remove exactly one prefix and preserve the suffix, including multiplicity. | `FIFO`, valid initial state, and the recorded finite trace. |
| `transfer` | `b.step(now, a)` transfers exactly the prefix removed from `a` into `b`, in order, within its room. | Both machines satisfy `WellBehaved`; both initial states are valid. |
| `backpressure` | A full `b` preserves the complete `a` state and its own held sequence, without immediate rescheduling. | The preceding machine assumptions and held length equal to capacity. |
| `slot_wellBehaved` | The private one-slot buffer satisfies the contract for every item type. | None about the item type or source beyond the source contract quantified by `WellBehaved`. |
| `fromIter_next` | `FromIter::next` forwards the result and iterator state without a second read, including failure/divergence. | Any supplied iterator implementation; no iterator law is assumed. |

For timers, `Represents` says that active entries occupy a prefix of the
vector and every remaining reusable slot is empty; the logical length is the
active length. `Valid` adds strictly descending deadline/key order and unique
keys. Both properties are established by the constructor. The operation
theorems establish their preservation, so they apply inductively to reachable
states. Key comparisons must return normally and match a Lean linear order;
equality must match equality in that order. No assumption about clock direction
is made. Growth requires active length below `Usize.max`, as required by the
imported vector model; allocator exhaustion is outside that model.

| Theorem in `TimerProofs` | Function or behavior | Assumptions |
| --- | --- | --- |
| `value_of_spec` | Extract a successful result and its postcondition. | A total Aeneas specification. |
| `left_shift` | The cancellation loop moves the suffix left once without loss or duplication. | A hole followed by the supplied suffix, and indices matching its bounds. |
| `cancel_search` | The search/shift loops erase the first matching key and preserve the prefix and suffix order. | Representation and index bounds; key equality law. |
| `cancel_spec` | `TimerList::cancel` removes exactly that first entry. | Representation; key equality law. |
| `next_deadline_spec` | `next_deadline` returns the last active deadline, or none exactly when empty, and preserves all state. | Representation. |
| `pop_due_spec` | `pop_due` removes the last active entry once if due, otherwise preserves all state. | Representation of the nonempty list. |
| `pop_empty` | An empty list returns none and remains unchanged. | Empty representation. |
| `right_shift` | The insertion loop moves the suffix right once without loss or duplication. | A suffix followed by a hole, and indices matching its bounds. |
| `set_search` | The search finds the insertion split at the first smaller deadline/key. | Representation and index bounds; key less-than law. |
| `set_spec` | `TimerList::set` cancels the old key then inserts exactly one new entry at that split. | Representation, lawful key equality/less-than, and room for growth. |
| `earlier_trans` | The deadline/key ordering used by `set` and `pop_due` is transitive. | A linear order on keys. |
| `earlier_total` | Two entries compare in that order or are equal. | A linear order on keys. |
| `insert_perm` | The logical insertion preserves every old occurrence and adds one new occurrence. | A linear order on keys. |
| `insert_sorted` | The insertion used by `set` preserves descending order. | Sorted input and absence of the new key; a linear order on keys. |
| `erase_absent` | The cancellation used by `cancel` and `set` leaves no occurrence of the key. | Unique input keys. |
| `erase_valid` | Cancellation preserves sorting and key uniqueness. | `Valid` input. |
| `set_rules` | `set` preserves both invariants and leaves exactly the new deadline for its key; all other entries remain. | Representation, `Valid`, lawful comparisons, and room for growth. |
| `cancel_rules` | `cancel` preserves both invariants and leaves no returnable occurrence of the key. | Representation, `Valid`, and lawful key equality. |
| `default_spec` | The actual default constructor establishes empty representation and the timer invariants. | Any linearly ordered key type. |
| `earliest` | The last active entry is the unique minimum, with ascending-key ties. | `Valid` nonempty input. |
| `pop_rules` | A due pop returns that minimum, removes its key entirely, and preserves both invariants; the same key cannot return again without a set. | Representation and `Valid` nonempty input. |

For entropy, the cache invariant is `at <= 64`. `GeneratorLaw` states the
dependency rules explicitly: drawing a full block returns normally, supplies
64 bytes independently of the output buffer's old contents, and advances its
byte stream by exactly those 64 bytes. `fill_blocks` constructs that byte
stream from any deterministic block and successor functions, so the stream
interpretation is available for every such implementation. No ideal-randomness
or collision-free-hash assumption appears in the byte-consumption proofs.

`streamView` joins the unread cache to the generator's remaining bytes.
`sample` takes a finite prefix of that infinite byte sequence. Repeated equal
byte values are permitted; the proofs preserve positions, order, and counts.

| Theorem in `EntropyProofs` | Function or behavior | Assumptions |
| --- | --- | --- |
| `advance_view` | Advancing within the cache leaves exactly the corresponding suffix. | Cursor and advance remain within the block. |
| `refill_view` | Refilling an exhausted cache preserves the remaining byte stream. | `GeneratorLaw` and exhausted cache. |
| `from_seed_spec` | `SeedableRng::from_seed` installs the generator state produced for that seed and exhausts the cache. | The supplied seed initializer returns the stated generator state. |
| `fill_empty` | `Stream::fill` with empty output preserves every field and consumes nothing. | Empty output; no cache invariant is needed. |
| `debug_hides_state` | `Stream::fmt` is independent of generator and cache contents, even across generator types. | The same formatter state; the opaque standard formatting operations are listed below. |
| `prepared` | The refill branch uses the dependency's new generator and full block. | `GeneratorLaw`. |
| `ready_valid` | The state entering a copy has an unread cache byte. | Initial cursor bound. |
| `ready_view` | Preparing that state preserves its remaining byte stream. | `GeneratorLaw`. |
| `sample_slice` | A cached slice is the corresponding finite prefix of the remaining stream. | The requested slice is within the block. |
| `fill_body` | One loop iteration copies a positive number of correct bytes, preserves lengths and bounds, and advances exactly by that count. | `GeneratorLaw`, cache invariant, and remaining output space. |
| `sample_add` | Two successive finite prefixes concatenate to one combined prefix. | Arbitrary byte sequence and finite lengths. |
| `take_update` | Copying a chunk after a written prefix preserves that prefix and appends exactly the chunk. | Ordered in-range indices and matching chunk length. |
| `fill_spec` | `Stream::fill` terminates, fills every position in order, preserves output length and cache bounds, and leaves exactly the remaining suffix. | `GeneratorLaw` and cache invariant. |
| `fill_split` | Two reads equal one combined read in output bytes and future byte stream. | The preceding assumptions and equal combined buffer lengths. |
| `fill_blocks` | The full read property holds for any total deterministic block implementation, using its canonical byte-stream interpretation. | Only the dependency's full-block draw law and the cache invariant. |
| `random_u64_spec` | `random_u64` consumes exactly eight bytes and decodes them little-endian. | `GeneratorLaw` and cache invariant. |
| `try_next_u64_spec` | `try_next_u64` has the same consumption and result and returns no entropy error. | The preceding assumptions. |
| `try_next_u32_spec` | `try_next_u32` consumes exactly four bytes, decodes them little-endian, and returns no entropy error. | The preceding assumptions. |
| `try_fill_bytes_spec` | `try_fill_bytes` fills the entire output, consumes its exact length, and returns no entropy error. | The preceding assumptions. |
| `eq_spec` | `PartialEq::eq` compares generator state and exactly the unread cache suffix. | Valid cursors and a generator equality implementation that returns normally and reflects equality; decidable generator equality. |
| `rejection_spec` | A returning rejection loop accepts a word above its threshold and consumes a positive whole number of eight-byte draws, preserving the exact remaining stream. | `GeneratorLaw` and cache invariant; partial correctness allows divergence. |
| `random_below_zero` | A zero bound returns zero and preserves the entire stream. | None; it also holds for an arbitrary cache state. |
| `random_below_range` | A returning nonzero-bound sample is strictly below the bound and preserves cache validity; zero preserves state. | `GeneratorLaw` and cache invariant; partial correctness allows divergence. |
| `new_spec` | `Stream::new` uses the supplied seed conversion and initializer and starts with exhausted cache. | Both the conversion and concrete opaque ChaCha initializer return the stated values. |
| `hash_unread` | `Stream::hash` ignores consumed cache contents and gives the same hasher state for equal generator states and unread suffixes. | Valid cursors, equal generator states, equal unread suffixes, and the explicit hasher-state model; no hashing algorithm law is assumed. |

The axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`. There
are no project axioms or proof holes. All machine, list, generic stream,
equality, and rejection-sampling proofs depend only on those logical axioms.
The three concrete boundary proofs have these additional dependencies:

| Proof | Additional generated declarations used |
| --- | --- |
| `debug_hides_state` | `core.fmt.Formatter.debug_struct`, `core.fmt.builders.DebugStruct`, `core.fmt.builders.DebugStruct.finish_non_exhaustive` |
| `new_spec` | `rand_chacha.chacha.ChaCha20Rng`, `rand_chacha.chacha.ChaCha20Rng.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed` |
| `hash_unread` | `rand_chacha.chacha.ChaCha20Rng`, its `get_seed`, `get_stream`, `get_word_pos`; `Array.Insts.CoreHashHash.hash`, `Slice.Insts.CoreHashHash.hash`, `U8.Insts.CoreHashHash.hash`, `U64.Insts.CoreHashHash.hash`, `U128.Insts.CoreHashHash.hash` |

These declarations are emitted by Aeneas for untranslated library items;
no definitions or correctness axioms were supplied for them. The concrete
boundary theorems require no claims about their internals. They establish
the constructor's cache handling and formatting/hashing independence only.

The complete additional standard-library declarations in the generated file
are below. The heap-related ones are unused by the proved list laws:

```text
Array.Insts.CoreHashHash.hash
core.cmp.Reverse.Insts.CoreCmpPartialEqReverse.eq
core.cmp.Reverse.Insts.CoreCmpEq.assert_fields_are_eq
core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.gt
core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.lt
core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.partial_cmp
core.cmp.Reverse.Insts.CoreCmpOrd.cmp
Never.Insts.CoreFmtDisplay.fmt
Never.Insts.CoreFmtDebug.fmt
core.fmt.builders.DebugStruct
core.fmt.builders.DebugStruct.finish_non_exhaustive
core.fmt.Formatter.debug_struct
U8.Insts.CoreHashHash.hash
U64.Insts.CoreHashHash.hash
U128.Insts.CoreHashHash.hash
Slice.Insts.CoreHashHash.hash
core.option.Option.Insts.CoreCmpPartialEqOption.eq
core.option.Option.Insts.CoreOpsTry_traitTry.branch
core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
Pair.Insts.CoreCmpOrd.cmp
Pair.Insts.CoreCmpPartialOrdPair.gt
Pair.Insts.CoreCmpPartialOrdPair.lt
Pair.Insts.CoreCmpPartialOrdPair.partial_cmp
Pair.Insts.CoreCmpPartialEqPair.eq
alloc.collections.binary_heap.BinaryHeap
alloc.collections.binary_heap.BinaryHeapTGlobal.new
alloc.collections.binary_heap.BinaryHeap.pop
alloc.collections.binary_heap.BinaryHeap.push
alloc.collections.binary_heap.BinaryHeap.peek
alloc.collections.btree.map.BTreeMap
alloc.collections.btree.map.BTreeMapKVGlobal.new
alloc.collections.btree.map.BTreeMap.get
alloc.collections.btree.map.BTreeMap.insert
alloc.collections.btree.map.BTreeMap.remove
```

The remaining generated declarations are the ChaCha type, constructor and
three accessors already listed in the concrete boundary proofs. The imported
Aeneas library also provides its abstract formatter and standard models;
the per-theorem `#print axioms` commands check the transitive dependencies.

To reproduce, run from the repository root. First build the actual crate's
dependencies using Charon's full-MIR sysroot:

```bash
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
rand_meta="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/build/rand_chacha/4753afcfcca3c227/out/librand_chacha-4753afcfcca3c227.rmeta"
sha_meta="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug/build/sha2/e62be84c6398bab6/out/libsha2-e62be84c6398bab6.rmeta"
items=(--start-from crate::Time --start-from crate::Source --start-from crate::SM
  --start-from crate::FromIter --start-from '{impl crate::Source for crate::FromIter}'
  --start-from crate::kind::Bytes)
for timer in TimerList TimerHeap; do
  items+=(--start-from "{impl crate::timers::Timers for crate::timers::$timer}"
    --start-from "{impl core::default::Default for crate::timers::$timer}")
done
for method in new fill random_u64 random_below; do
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
  --exclude 'crate::entropy::_::child' \
  --exclude crate::entropy::hash_ip --exclude crate::entropy::hash_socket \
  --dest-file "$proof/.lake/fictionet_core.llbc" -- \
  --crate-name fictionet_core --crate-type lib --edition=2024 core/src/lib.rs \
  "${deps[@]}" --extern "rand_chacha=$rand_meta" --extern "sha2=$sha_meta"
/home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar \
  -warnings-as-errors -abort-on-error -dest "$proof" "$proof/.lake/fictionet_core.llbc"
(cd "$proof" && lake build)
```
