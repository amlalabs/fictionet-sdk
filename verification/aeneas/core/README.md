The proofs in `Proofs.lean` apply to the Rust functions translated in
`FictionetCore.lean`. Regenerate that file with `translate.sh` when changing
core; the fork proofs use the existing translation without changing Rust.

`EntropyProofs.fork_spec` reuses `fill_spec` and `from_seed_spec`.
It proves that a fork takes exactly the first 32 remaining bytes as its seed,
leaves exactly the suffix starting at byte 32 in the parent, and returns
exactly the child produced by `Stream::from_seed` for that seed. The child's
generator is the dependency's seed initializer result and its cache is
exhausted.

`EntropyProofs.fork_equal` uses that specification to prove that parents with
equal remaining byte streams produce equal children and retain equal remaining
byte streams. Both resulting parent cursors remain valid, allowing the same
theorem to apply to each subsequent fork. Parent cache layouts and already
consumed cache contents need not be equal.

These theorems quantify over any generator satisfying the existing
`GeneratorLaw` and any seed initializer satisfying `seedLaw`: initializing
each seed returns normally with `init seed`. They do not assume that distinct
seeds or forks give distinct children, or that the generator is cryptographically
secure. The seed equality is proved from all 32 bytes in order.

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
| `fork_spec` | `Stream::fork` terminates, consumes exactly the next 32 bytes, leaves exactly the parent suffix, and returns the stream obtained by seeding with those bytes. | `GeneratorLaw`, valid parent cursor, and a total seed initializer satisfying `seedLaw`. |
| `fork_equal` | Equal remaining byte streams produce exactly equal children and leave equal remaining parent streams with valid cursors, so the theorem applies repeatedly. | The preceding assumptions for both parents and pointwise equality of their remaining bytes. |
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

The fork axiom audits list only `propext`, `Classical.choice`, and
`Quot.sound`. There are no added axioms or proof holes. The machine, list,
generic stream, equality, and rejection-sampling proofs use those same standard
logical axioms. The existing concrete boundary proofs additionally use the
following generated declarations:

| Proof | Additional generated declarations used |
| --- | --- |
| `debug_hides_state` | `core.fmt.Formatter.debug_struct`, `core.fmt.builders.DebugStruct`, `core.fmt.builders.DebugStruct.finish_non_exhaustive` |
| `new_spec` | `rand_chacha.chacha.ChaCha20Rng`, `rand_chacha.chacha.ChaCha20Rng.Insts.Rand_coreSeedable_rngSeedableRngArrayU832.from_seed` |
| `hash_unread` | `rand_chacha.chacha.ChaCha20Rng`, its `get_seed`, `get_stream`, `get_word_pos`; `Array.Insts.CoreHashHash.hash`, `Slice.Insts.CoreHashHash.hash`, `U8.Insts.CoreHashHash.hash`, `U64.Insts.CoreHashHash.hash`, `U128.Insts.CoreHashHash.hash` |

These declarations are emitted by Aeneas for untranslated library items;
no definitions or correctness axioms were supplied for them. The concrete
boundary theorems require no claims about their internals. They establish
the constructor's cache handling and formatting/hashing independence only.

The heap operations remain outside the proved list laws. Rejection sampling
has partial correctness only: an arbitrary generator can reject forever.

Run the proof build from this directory:

```bash
lake build
```

The build includes `#print axioms` for both fork theorems.
