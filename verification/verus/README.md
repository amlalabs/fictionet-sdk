# Verus verification of the shipping containers and budget updates

The containers and exact numeric budget updates now have checked
implementation contracts. This is partial coverage, not a proof of all of
Fictionet. The ownership/holdings lifecycle theorem and world step guarantee
remain open. The earlier negative adoption trial is
described in [budget.md](budget.md) and [world.md](world.md).

## Running the proofs

Use the existing xtask runner from the repository root:

```sh
systemd-run --user --scope -p MemoryMax=16G env CARGO_BUILD_JOBS=8 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/step-verus-target cargo xtask verus store
```

The selections are `store`, `fixed`, `arena`, `budget`, and `world`.
With no selection, the runner attempts them all and fails if any fails.
Each selection has a separate build directory beneath `CARGO_TARGET_DIR`.
This matters: Cargo Verus reused another selection's cached diagnostics
when the selections shared a directory. Results from that reuse are not
counted as proofs. The times below come from runs that actually selected
the named modules.

The container selections use Cargo Verus focus mode on `fictionet-buf`.
An `arena` run checks Arena bodies using Seq contracts; it does not recheck
the Seq bodies. The combined claim requires the successful `store` run too.
The budget selection uses verification of dependencies and imports their
proof metadata, rather than compiling the containers as ordinary opaque
Rust dependencies. It must pass the container obligations before reaching
the ledger. The budget source no longer redeclares those containers as
opaque external types.

The budget selection checks construction, queries, charging, refunds,
retirement and their proof helpers together. The temporary narrower query
selection was removed after the complete numeric update run passed.

The verifier reads `buf/src/lib.rs` and the actual container implementations.
There is no copied executable algorithm. Specifications and proof statements
are erased from ordinary builds. `verus_store`, `verus_fixed`, and
`verus_arena` select annotations; `fixed` compiles the existing array module
alongside the normal module without selecting Kani. The SDK remains on
Rust 1.99.0 and needs no new runtime dependency.

## Where the proofs live

The proofs sit in this directory, one file beside each production file it
proves, and each is a child module of that file, compiled only under its
Verus selection, the way the Kani proofs are included:

| Production file | Proof module |
| --- | --- |
| `buf/src/store/grown.rs` | [`buf/store/grown.rs`](buf/store/grown.rs) |
| `buf/src/store/fixed.rs` | [`buf/store/fixed.rs`](buf/store/fixed.rs) |
| `buf/src/arena.rs` | [`buf/arena.rs`](buf/arena.rs) |
| `src/world/budget.rs` | [`world/budget.rs`](world/budget.rs) |
| `src/world/mod.rs` and `src/world/env.rs` | [`world/world.rs`](world/world.rs) |

Each proof module holds the views, the specification functions, the
invariants, the lemmas and the trusted standard-library contracts. The
production files keep only what Verus reads on the item itself:

- the `verus_verify` and `verifier` attributes that select an item;
- each function's `requires` and `ensures`, and the contract of a closure
  passed to `and_then`;
- each loop's invariant, written with predicates from the proof module
  where it was long;
- a ghost copy of the state where a lemma must compare the state before
  and after a step of a loop (`let before`, `current`, `changed` and
  `refunded`);
- one-line `proof!` calls of the lemmas that prove a step.

All of these are under `cfg(verus_keep_ghost)` and the selection's cfg, so
ordinary builds see none of them. A specification function keeps the body
visibility it had: one that was `closed` in the production module is now
`open(super)`, so its body is visible to the production module and to its
proof module and hidden everywhere else. `--verify-module` selects a module
together with its child modules, so the runner needs no list of proof
modules.

## Measured results

Times are measured for complete module proof runs, not estimated per-method
times. Runner wall time includes Cargo work and contention with other builds.
The solver time is Verus's aggregate SMT time.

| Selection | Runner wall time | Verus time | SMT time | Result |
| --- | ---: | ---: | ---: | --- |
| Normal containers | 11.547 s | 2.138 s | 0.129 s | Verus reports 32 verified, no errors. |
| Array containers | 14.584 s | 4.398 s | 2.353 s | Verus reports 45 verified, no errors; partial method coverage. |
| Arena | 13.301 s | 3.543 s | 2.089 s | Verus reports 41 verified, no errors. |
| Numeric budget updates | 82.813 s | 48.678 s | 1.376 s | Verus reports 72 verified, no errors, over verified container dependencies. |

These runs started from empty build directories, so they rebuilt the
selected proof crates rather than replaying cached diagnostics. The budget
row's Verus and SMT times describe the ledger crate; its runner time also
includes the dependency proof. That combined normal-container and Arena
dependency run reported 73 verified, no errors, with 5.419 s Verus time
and 3.599 s SMT time. The counts include the lemmas, so they rose when the
proof steps that were inline became lemmas in the proof modules.

The count is a diagnostic, not a measure of correctness coverage. The
contracts and exclusions below define what was checked.

## Normal containers

The proof module of `buf/src/store/grown.rs` defines the specification
views directly from the bundled vstd views of the wrapped standard
collections.

For `Seq`, the verified methods are `new`, `with_capacity`, `default`,
`len`, `is_empty`, `capacity`, `push`, `pop`, `get`, `get_mut`, `insert`, and
`iter`. They specify empty construction, exact sequence changes, out-of-range
lookup, and exact remaining iteration contents. Mutable lookup specifies
the final borrowed value and preserves every other element. Insertion
requires an index at most the old length. Capacity observes the standard
vector's capacity; allocation growth and fork capacity preservation are not
proved. `with_capacity` proves empty contents, not an allocation guarantee.

`Seq::partition_point` remains open. Its `FnMut` argument can change its own
state, so a proof cannot silently identify its pre-call and post-call
predicates. The original standard-library delegation is retained. It has
no assumed Fictionet contract and cannot be called from verified code.

All inherent `Fifo` and `Table` operations and their `default` constructors
have contracts. Queue mutations specify exact append and front removal.
Table mutations specify exact map updates and return values. Mutable lookup
preserves all other keys. Ordered table access specifies the least key;
iteration covers the map exactly, without duplicates, in key order.
Table comparison operations require `vstd::laws_cmp::obeys_cmp::<K>()`
and concrete equality consistent with the mathematical map keys.
That condition must be discharged for concrete key types; an arbitrary Rust
implementation of `Ord` is not automatically a proof of comparison laws.

## Arena

The proof reads `buf/src/arena.rs`, using the proved normal `Seq` contracts.
Its abstract storage is a sequence of generation and optional-value pairs,
with a proved finite map from index/generation pairs to live values. Exact
map updates and map cardinality are proved from the slot representation.
Identifier identity is the index and generation pair. The invariant relates
the stored live count to occupied slots and requires a distinct descending
free list that names empty slots and covers every reusable slot.

The constructors establish the invariant. Insertion requires the invariant
and either a free slot or room below the actual `u32::MAX` slot capacity.
Insertion, removal and mutable access preserve the invariant and specify
their exact changes. The checked properties include:

- Lookup reads only the identifier's slot at its generation.
- Successful removal returns the old value and permanently retires its
  identity. The retirement predicate is preserved by later insertions,
  removals and mutable access, and implies that lookup returns none.
- The live count equals occupied slots. Insertion adds one and successful
  removal subtracts one; unsuccessful removal changes nothing.
- Insertion takes the lowest reusable free slot, or appends when none is
  reusable. A removed slot at generation `u32::MAX` is never reused.

These statements are unbounded in the number of calls and are not restricted
to the Kani proof size. They retain machine-integer capacity conditions.
They exclude `renumber`, whose documented purpose deliberately invalidates
the normal generation history, and exclude switching to a different arena.
`renumber` has a separate verified contract: it preserves values and count
and sets generations to zero. It does not preserve the retirement invariant.
Iteration is verified to cover all and only live slots, in increasing index
order, with the correct identities and values. Its `next` and size bound
are also checked. The empty default constructor has the constructor contract.
`Fork`, `Audit`, hashing, formatting and the unrelated buffer types are not
covered by these Arena proofs.

The production free-list search now spells out binary search instead of
calling the generic stateful-predicate `partition_point`. Its loop proves
the partition directly from the descending free indices. The search remains
logarithmic, and insertion into the sorted free list still moves entries.
Other production adjustments expose branches and the capacity assertion
directly to the verifier without changing the public API.
Iteration now uses an explicit scanning iterator in place of the standard
zip/filter composition. The existing behavior tests cover this change.
Kani formula cost for the changed scan has not been measured.

## Array containers

The fixed methods are checked against their shipping array implementations
for arbitrary const `N`, with explicit well-formedness and room preconditions.
They are not Kani runs and do not assume that comparison tests prove API
equivalence.

The checked `Seq` methods are `len`, `is_empty`, `capacity`, `push`, `pop`,
`get`, `get_mut`, and `insert`. Their view is the occupied prefix. Mutation
preserves the invariant that precisely the prefix below the length is
occupied, and specifies the same sequence updates as the normal form.
Insertion requires both an in-range insertion index and a free place.

The fixed `Fifo` proofs give a logical sequence view of its occupied ring.
They check length, emptiness, front, exact append, and exact front removal,
including preservation of the ring invariant and other array places.
The addition used to choose a ring position must fit `usize`; this is an
explicit precondition, not an assumed absence of overflow.

The fixed `Table` has a mathematical map view and a sorted, unique occupied
prefix invariant. Length and emptiness agree with map cardinality. Lookup,
mutable lookup, insertion, removal, least-key access and least-key removal
have exact map contracts. Insertion proves both replacing an existing key
and shifting entries for a new key. The internal search and removal loops
are verified, as are preservation of other entries and key order. Comparison
contracts require both comparison laws and concrete key equality.
The minimum operations cover zero capacity too, without a positive-capacity
precondition. They test the length before they read the first place, and
return `None` when it is empty. The slice calls they replaced returned
`None` for an empty array as well, and a test checks the zero-capacity
behavior.

Fixed constructors remain open because this Verus release does not support
the existing non-`Copy` array expression `[const { None }; N]`. They have no
trusted constructor contracts. Consequently the fixed method proofs are
conditional preservation results, not a completed initialization-and-calls
induction. Generic `FnMut` partitioning and the fixed `map_while` iterator
also remain open. Complete fixed/normal refinement is not claimed.
The fixed queues and tables also have unproved constructors, default
construction and iterator contracts. The equality, hashing, Fork and Audit
trait implementations are outside the checked fixed-method coverage.

## Numeric budget updates

Verus checks the actual `src/world/budget.rs` implementation over Arena's
proved finite map and mutation contracts. Keys are index/generation pairs,
so no equality of opaque phantom markers is assumed. The query and mutation
proofs use the actual live-node count, not a fixed proof size.

The checked contracts establish:

- `new`, `add` and `contains` describe the actual initialized and inserted
  nodes, zero counts, storage validity, membership and preservation of limits.
- `room` returns the minimum available bytes on the bounded parent walk;
  `is_under` agrees with its bounded parent query. Finite acyclic-walk lemmas
  connect those walks to the complete ancestor relation.
- `charge`, `count` and `count_held` change exactly the requested node and
  its ancestors by the requested bytes, preserve every other node and the
  graph, and keep each count within its limit. Refusal leaves the map unchanged.
- `release`, `uncount` and `uncount_held` subtract exactly the returned bytes
  from the old ancestor chain, with the specified zero/stale return behavior.
- `retire` removes exactly the old subtree, returns its complete,
  duplicate-free identity list, and refunds the retired node's old total
  exactly once from each surviving ancestor. Missing-node retirement is
  unchanged. Remaining nodes retain their limits and valid parent graph.
- `count_at_root` performs the exact root transfer under its root and room
  preconditions. Its runtime root assertion is proved, not assumed.

The internal `count` and `uncount` bodies are proved too; the successful
wrapper proofs do not rest on unproved helper contracts. Loop invariants
track exact changes to a duplicate-free visited ancestor prefix. Finite-map
cardinality proves traversal exhaustion and ancestor coverage. Retirement
tracks the filtered iterator prefix and exact successive map removals.

The caller conditions matter. `valid_tree` means valid Arena storage,
counts within limits, live parents and no parent cycles. It permits a
forest: it does not establish a unique world root. Charging checks room;
the unchecked counting helper and root transfer require sufficient numeric
room. Returning bytes requires every affected ancestor to hold at least
that amount. Retirement requires that numerical refund condition for the
retired node's old total. These are explicit preconditions, not assumed
postconditions.

**Still open:** the `ledger` predicate connecting counts to an actual
sequence of owned holdings is not established through the whole lifecycle.
Numerical refundability does not prove that a Charge belongs to this world,
is owned by the caller, or is returned only once. Creating nodes with valid
parents, preserving the unique world root, transferring held bytes to that
root, and forking charges only with their whole world remain caller/ownership
obligations. `add` accepts arbitrary parents and its current contract does
not establish that lifecycle theorem. `whole`, `compete`, rebase and Fork
are outside the verified budget method coverage. The world step theorem
has not been advanced in this pass; [world.md](world.md) records its original
open trial.

## Trust boundary

All results rely on the pinned Verus implementation, its solver, Rust's
compilation and ownership semantics, and vstd's mathematical definitions and
standard-library specifications. Standard-library allocation and collection
implementations are not themselves verified here. The ordinary allocation
and execution environment remains outside these functional proofs.

The normal wrappers use the bundled vstd specifications for vector
construction, length, emptiness, push, pop, slice access, mutable slice
access, insertion and iteration; deque construction, length, push, pop and
iteration; and ordered-map construction, length, emptiness, insertion,
lookup, mutable lookup, removal and iteration. They also use vstd's Option,
array, slice, iterator, arithmetic and comparison contracts where referenced.

The pinned vstd lacks six standard-library contracts used here. The source
adds explicit `external_fn_specification` declarations for:

- `Vec::capacity`: the capacity observation, at least the vector length.
- `VecDeque::is_empty`: true exactly when the sequence view is empty.
- `VecDeque::front`: the first item, or none exactly when empty.
- `BTreeMap::first_key_value`: an entry at the least key, or none when empty.
- `BTreeMap::pop_first`: the least entry and the exact map with that key
  removed, or an unchanged empty map.
- `std::mem::replace`: returns the old destination and replaces it with the
  supplied value. The fixed table uses this when replacing an existing value.

These are additional trusted standard-library assumptions, not newly proved
standard-library functions. No Fictionet collection operation is given an
assumed behavioral contract.

Verus cannot represent the function-pointer type inside the identifier's
phantom marker. A private zero-sized `IdType<T>` retains the original
`PhantomData<fn() -> T>` representation, variance and auto traits. Its datatype
representation and its zero-sized constructor are trusted. Neither supplies
identifier equality or slot behavior. Identifier reasoning uses the index
and generation fields, not an assumed equality of opaque markers.

Functions marked `verifier::external` have no verified or assumed contract;
they are open and unavailable to verified callers. This is different from
the explicitly trusted standard-library specifications above.

## Toolchain

The pinned tool is [Verus 0.2026.11.02.8bf68ee](https://github.com/verus-lang/verus/releases/tag/release/0.2026.11.02.8bf68ee),
commit `8bf68ee741df833ea5d0fe6a2255126fdea87e47`, installed at
`/home/souvik/tools/verus/0.2026.11.02.8bf68ee/verus-x86-linux`.
The release archive SHA-256 is
`f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c`.
It uses Rust 1.99.1 and its bundled vstd and solver. The SDK's ordinary
builds still use the pinned Rust 1.99.0. Ghost builds enable macro hygiene
and allocator type signatures only for verification.

Lifetime checking and erasure checking remain enabled. The runner uses
eight verification threads and a 16 GiB scope. Proof failures are not
suppressed. No scripts, output-pinning checks, or
generated proof registries were added.

## Ordinary Rust validation

The shipping execution code builds on the SDK's pinned Rust 1.99.0.
All Cargo commands use the requested memory scope, eight jobs, disabled
incremental compilation and the home-volume target directory.

- The `fictionet-buf` tests pass, including normal/fixed comparison tests,
  Arena identity/count/order tests and the new zero-capacity regression.
- `cargo test -p fictionet --lib world::` passes the existing world tests,
  including ancestor charging, refunds, retirement, forks and wake behavior.
- `cargo test -p xtask --all-targets` passes.
- Clippy passes for all three changed crates with `--all-targets -- -D warnings`.
- `cargo doc -p fictionet-buf -p fictionet -p xtask --no-deps` passes with
  the pre-existing redundant-link warning in `src/stdlib/network/packet.rs`.
- `cargo bench -p fictionet-buf --lib` builds and exits successfully. There
  are no benchmark functions in that target; this supplies no speed result.

No existing test was weakened, skipped or given an added wait. These checks
cover the ordinary builds and exercised behavior; they do not establish the
open formal claims.
