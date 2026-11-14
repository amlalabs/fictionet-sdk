# Verus verification of the shipping containers and budget updates

## Where it stands

On the current core, the containers verify: the normal and array forms of
`Seq`, `Fifo` and `Table`, the `Arena`, both forms of `IndexedArena`
and `IndexedTable`, and the `PairedArena`. Verus reads the tree form of the indexed containers,
the one that ships. The scan form, which Kani reads, is proved against
the same contracts, so for every call but `Fork` both forms give what the
same specification fixes ("Indexed containers" below). The budget
selection verifies on the current core, with the ledger, `retire`, and
a charge's `grow` and `shrink`: a charge that grows counts exactly the
bytes more against its node and every node above it, or changes
nothing; one that shrinks gives exactly the bytes fewer back; and the
tree holds the charge at its new size either way. The world selection
verifies the calls listed below, and not yet the whole world.

Open on the current core, each with what it needs:

- The buffer table (`src/world/buffers.rs`) has no contracts. Verus
  reads `Buffers` as an opaque type and `Buffers::new` as an external
  body, so the core's contracts say of it only that a call which does
  not name it leaves it as it was. Its calls on `Room` are not in any
  selection. The table makes and gives back its charges only through
  `Budgets::charge`, `Core::charge` and `Core::release`, which are
  proved, so the ledger's invariant does not rest on it. What its own
  contracts must state: every buffer has one payer whose charge is its
  capacity (`keep`, `block`, `copy_of`, `take`); `admit` either leaves
  the table and the tree as they were or leaves the new payer charged
  and the old one given back, with the count of pieces unchanged;
  `let_go` takes one piece off and, at the last, gives the payer back
  exactly the capacity; a window's `used` is the sum of the buffers it
  pays for and never passes its bytes; and credit owed is returned to
  its window once. The exploration `world-core` checks these on every
  order of seven calls (`verification/world/README.md`, "The buffer
  table").

- The calls on waits for room are in the budget selection, each with a
  contract: `wait`, `renew`, `settle`, `unwait`, `end_waits`, `passed`,
  and under them `place`, `unplace`, `note`, `watch_above` and
  `set_watch`. Each keeps the tree valid and the queue of waits in
  order (`Budgets::kept`), and leaves the held charges and every node
  as they were but for what a node knows of its waits
  (`Budgets::rewatched`): no count, limit or parent changes, so a call
  on the waits takes and gives back no byte, and the ledger holds after
  it as before (`rewatched_tracks`). The calls that only read
  (`admits`, `admits_beside`, `promise`, `waiting`, `wait_for`,
  `waits_of`, `waits_on`, `oldest_short`, `whole`, `limited`) are
  proved to end and not to overflow. What they answer is not stated in
  Verus: that a reservation holds back exactly the charges that eat
  into its room, and that an unreserved wait holds back none, are the
  four room Kani harnesses, and that a wait whose bytes go through is
  readied is the world-core exploration's RoomFits. `Budgets::absorb`,
  which folds one held charge into another on its node, is proved to
  change no node, and the ledger to hold across it (`absorb_tracks`):
  the two holdings count, under every node, what the one holding of
  both counts. The core retires a budget node in three calls: `under`
  lists the subtree, `end_waits` ends the waits for room that name a
  node in it, and `retire` gives back what the node held and takes the
  subtree out. All three are proved. Not in the selection yet: `hold`
  and `held`, which count the procs whose own node is at or under a
  node, and `let_go_of_all`, which lets go of the charges against
  retiring nodes; `Core::retire_budget` waits on them.
- The world selection compiles and verifies its first part: the world's
  `advance` and `deadline`, the core's `fire`, `first_wake`,
  `next_ready` and `ready`, `Env::wake_at`, and the bell, `Env::ring`,
  which keeps `Core::kept` and leaves the step's declarations as they
  were, each against a contract
  over the core (`Core::kept()`, in [world/core.rs](world/core.rs)): the
  procs' and links' paired arenas, the asks' arena and the posts table
  each keep their own invariant, and the ready queue names each proc at
  most once, a live proc exactly when its rest says it is queued
  (`queued_kept`), and each link end's count is the sum of what its
  queued packets counted, within the link's limit if it has one
  (`links_kept`). Each queued packet carries the count it was queued
  with, and a take gives back that count. The attachments' arena keeps
  its invariant, and no two attachments have the same name
  (`names_unique`). `Core::attached_as` finds the attachment called a
  name, or proves none is (`named`), and `Core::attach` is proved
  whole: it keeps `Core::kept`, and either makes the attachment and its
  new link, paid for by the node it is given, holding nothing, with
  both ends belonging to no proc, or changes nothing and says why
  (`attach_done`): a bad name, a name taken, or a full arena of links
  or of attachments. `Core::add_budget` keeps `Core::kept` and adds a
  node, of the limit asked for, under the parent asked for or the root,
  changing nothing else; `Core::end` gives an attachment's inside end.
  `Env::attach_outside` is proved in its two steps. `attach_room`
  finds the stale attachment under the name, and when the budget
  nodes', the links' or the attachments' arena is full (the last unless
  a stale attachment gives up its place) it is the step's
  `Misstep::ArenaFull`, with nothing else changed. `attach_paid` adds a
  node of the limit under the root, declares nothing, and is
  then exactly `Core::attach` paid for by that node, giving back the
  attachment, the node and the inside end, or the node and the refusal.
  `Core::detach`, the step between them that detaches the stale
  attachment, is proved: it keeps `Core::kept`, the attachment is gone,
  and the others are as they were. Retiring the node on a refusal rests
  on `Core::retire_budget`, which is left out (see the `verifier::external` list under "Trust boundary").
  The wake keys' order is proved from the
  instants' and the proc ids'; the links' keys' order from the proc ids'
  and budget ids' ([world/link.rs](world/link.rs)); and the posts table's
  keys' order from the link ids' and armings'. The core's calls on
  waits for room are proved: `wait_room`, `served`, `end_wait`,
  `end_waits`, `rooms_freed` and `reservations_freed` keep `Core::kept`
  and leave the core as it was but for which procs are queued, the
  arming count, and the budget tree as a call on its waits leaves it
  (`Core::roomed`): a wait made, renewed or ended moves no byte and
  changes no link, attachment, ask or post. `wait_goes`, `room_fits`,
  `charge_wait` and `goes` are proved to end and not to overflow.
  `Core::absorb` keeps `Core::kept`, changes nothing but the budget
  tree's held charges, and readies no proc. `Core::charge` and
  `Core::release` are proved whole. A charge that goes through is on
  the proc's own node for the bytes asked, the tree holds it, and
  `Core::kept` holds after, which says the counts are exactly the
  holdings with the new one among them (`charge_held_tracks`); one that
  does not changes nothing. A charge given back is held no more, and
  the counts are exactly the holdings without it (`release_held_tracks`),
  whether its node is there or has retired. Either leaves the links,
  attachments, asks and posts as they were, and of the procs changes
  only which are queued (`Core::paid`). `Core::kept` also says that
  every proc that has not retired charges a node that is there
  (`budgeted`), and that every link end that belongs to a proc belongs
  to one that has not retired (`owned`); every call with a contract is
  proved to keep both. The two calls around a proc's step are proved to
  keep `Core::kept`. `Core::clear_waits`, which forgets what a proc
  waited for at its ends, in the lines of posters and for answers, with
  its wake, leaves the budget tree, the attachments, the clock and the
  arming count as they were, each link itself as it was, and the same
  procs, each charging the node it charged (`Core::unwaited`). It is
  three calls, `clear_posts`, `clear_ends` and `clear_asks`, each with
  that contract; `clear_ends` changes each end where the owner index
  finds it, through `PairedArena::change_matching`, whose contract says
  what one call of the closure may do to a rest. `Core::install`, which
  registers what a step declared, changes only the arming count, the
  procs, the ready queue and the budget tree's waits. `ready_posters`
  is proved with them. Of what a packet's path calls, `Core::take`,
  `put` and `queue` are proved to keep `Core::kept`, the ledger with
  it: a take gives the front packet's count back to the link's paying
  node as the end stops counting it, and `queue` counts a packet
  against that node and queues it in one call, or hands it back with
  nothing changed (`recounted_kept`, over `uncount_tracks` and
  `count_tracks` in [world/ledger.rs](world/ledger.rs)). `take`'s
  contract also says what it takes (`Core::took`): the front packet,
  with the packets behind it still queued in their order and the end
  counting what it counted less that packet's count, or no packet and
  both queues as they were. `after_take` and `ready_sender` ready procs
  and change nothing else. `put` takes the packet's cost from its
  caller, `Env::send`, since Verus does not read a packet. Both say
  what they leave. A packet `queue` takes is at the back of the end's
  queue, behind the packets that were there in their order, with the
  end counting that much more and every other queue as it was; one it
  does not take, because the link is gone, the end has closed or the
  paying node refused the count, leaves every queue, count and proc as
  it was, and is handed back in the last case (`Core::queue_left`). A
  packet `put` refuses is handed back with every queue and count as it
  was, and with nothing changed at all when the link's limit refused
  it; one it takes is dropped with nothing changed, or is at the back
  of the other end's queue (`Core::put_left`). Not stated of `put`:
  which of the two a taken packet meets, since the rule for room it
  asks (`Budgets::admits`) has no contract on its answer. The core's
  calls that make, hand over and close links are proved to keep
  `Core::kept`. `link` and `inbox` put in
  a link that holds nothing, with both ends open and belonging to no
  proc, paid for by the node asked for, and leave every other link and
  the rest of the core as they were (`linked`). `hand_over`, with
  `let_go` and `give` over it, leaves the end's link as it was but for
  that end's owner, every queue and count as it was, and the rest as a
  call for room leaves it (`Core::handed`). `close` takes what the end
  held off the link's paying node in the call that empties the end, so
  the ledger holds at every call between (`recounted_kept`), and takes
  out a link both of whose ends are closed, whose ends then hold
  nothing (`unlinked_kept`): `Core::kept` now says that a closed end
  holds no packet, and `queue` drops a packet for a closed end. `close`
  leaves the attachments as they were. Its contract does not yet say
  which procs it readies. `World::step` and `step_one` are left out
  until every call on their call graphs has a contract: `retire_proc`
  and `Core::retire_budget`, which wait on `Budgets::hold` and
  `let_go_of_all`. `hold` counts, at a node and every node above it,
  the procs whose own node is at or under it, and takes one off when a
  proc retires: its contract needs `Budgets::kept` to say that each
  node's count is the number of such procs, which it does not say yet.
  A step lent to a proc is the same step by
  another caller, so it waits on the same two calls: `World::enter`
  and `stepped`, which `step_one` and `enter` share, are left out with
  them, and `Env::enter` has no contract yet. What its contract will
  say is `kept` before and after, given a body that keeps `kept` as a
  proc's step does, with the entered proc's waits cleared before the
  body and what the body declared installed for that proc after it,
  and the caller's own declarations unchanged but for the procs the
  body ended and a misstep it made. Until then the world's tests state
  it (`a_step_lent_to_a_proc_charges_and_waits_as_that_proc` and
  `the_owner_enters_a_proc_it_keeps_for_what_it_holds`, in
  `src/world/tests.rs`). `World`'s fork has a test and no contract:
  that the fork's tree holds exactly the charges its procs hold
  (`a_charge_given_back_in_a_fork_stays_held_in_its_original`). The proc's own step and cancel have their
  trusted contract (see "Trust boundary"), and the env a step is handed
  is made by a proved `Env::new`.
- The env's calls on links, on charges and on procs have no contract
  yet. Each waits on one of three groups, by what it needs proved
  first:
  1. `room`, `recv`, `recv_paid` and `send`: the core's `take` and
     `put` are proved (above), and `take_paid` is not. It gives the
     queue's count back and then calls `Core::charge`, whose contract
     asks for `Core::kept`, which does not hold between the two: the
     tree counts less than the end does. To prove it the take must come
     first, as `Core::take` does it, with the packet put back at the
     front when the charge is refused, which needs the tree's proof that
     bytes just given back fit again. `take_paid`'s contract will say that it takes
     the front packet exactly when it makes the charge, with the queue's
     count moved from the link's paying node to the reader's node, and
     otherwise changes nothing in the core. Until then the world-core
     exploration checks it (Paid, with the control `PaidTakeDrops`).
  2. `link`, `link_in`, `inbox`, `inbox_in`, `close`, `give`, `take`,
     `take_over` and `let_go`: the core's `link`, `inbox`, `hand_over`,
     `let_go`, `give`, `close` and `remove_link` are proved (above).
     Left are the wrappers on `Env` themselves, which add the misstep
     checks.
  3. `charge`, `release`, `resize`, `absorb`, `child_budget`, `retire`,
     `cancel`, `spawn`, `spawn_in`, `spawn_free`, `ask`, and `Room`'s
     `charge`, `try_charge`, `release`, `resize` and `absorb`: the waits
     they make and end are proved (`Core::wait_room`, `end_wait`,
     `rooms_freed`), and so are `Core::charge`, `release` and `absorb`,
     with the ledger. Left are the wrappers on `Room` and `Env`
     themselves, which add the misstep checks; `Core::resize`, whose
     contract must say that the ledger holds with the holding resized
     (`Budgets::grow` and `shrink` are proved, and do not yet say what
     they leave of the other held charges); and `Budgets::hold` for the
     spawns. `Core::kept` already says
     the ledger tracks: the budget tree's counts are exactly the
     holdings, each held charge and each link end's count against its
     link's paying node (`Core::holdings`, listed from those maps by
     `listed` in [world/ledger.rs](world/ledger.rs)). `Core::new` is
     proved to keep it, so `Core::kept` holds of a real core.

  A call that breaks a rule of the env records a `Misstep` and changes
  nothing in the core. The checks each call makes first are proved to
  say so: `mine`, `in_tree`, `room_in` and `post_taken` change nothing
  when the rule holds, and when it is broken they change nothing in the
  core and note the misstep, unless the step noted one before
  (`unmoved` and `misstepped`, in [world/env.rs](world/env.rs)).
  `wait_taken`, the wait a send declares with no packet refused, is
  proved whole on them: it keeps `Core::kept`, and when its end is
  another proc's it is that proc's misstep and changes nothing in the
  core. That a take at the other end then readies the waiting proc is
  not proved here: it rests on the world-core exploration's
  `Action::WaitTaken` and its control `TakeSkipsTaker` (see
  [../world/README.md](../world/README.md)). Each call above gets the same clause in its contract as its
  group lands. A call that must hand
  back an id but made nothing returns `Id::detached()`, whose slot
  index is `u32::MAX`: Verus proves it resolves in no arena that fits
  (`detached_never_resolves`, in [buf/arena.rs](buf/arena.rs)), and
  `Arena::insert`'s contract says it never gives it out.
- The budget tree holds each charge not given back, and a proc gives
  back only a charge the tree holds, against its own node or one under
  it (`Budgets::returnable`, proved). The stdlib's callers give back
  only charges their own proc made: `Works` in
  `src/stdlib/layer/work.rs` and `Charges` in
  `src/stdlib/network/charges.rs` start empty in the proc that keeps
  them and fill only from that proc's own `Env::charge`, and the stack
  in the test at `src/stdlib/layer/driver.rs` gives back the charge it
  made through its own proc's `Room`. A fork of a world forks the
  tree's held charges with the charges its procs hold, so a charge
  given back in the fork is given back to the fork's tree alone, and
  its original still holds it
  (`a_charge_given_back_in_a_fork_stays_held_in_its_original`, in
  `src/world/tests.rs`). A charge forked in place, inside one world, is
  a copy of a charge the tree holds once: the second giving back finds
  nothing and is the proc's misstep
  (`a_proc_that_gives_back_a_charge_twice_is_ended`, in
  `src/world/tests/missteps.rs`).
- Fixed, a separate fork case: the bytes a socket's or a connection's
  stack keeps came out of a fork paid by nothing, so the forked node
  did not count them. A stack now forks with `Fork::fork_into` and the
  fork's own budget ([buf/src/fork.rs](../../buf/src/fork.rs), and the
  `Chunk` fork in [buf/src/chunk.rs](../../buf/src/chunk.rs)). The test
  is `a_fork_pays_for_what_its_stack_keeps`, in both
  `src/stdlib/network/udp/proc.rs` and `src/stdlib/network/tcp/proc.rs`.

Earlier negative adoption trials are described in [budget.md](budget.md)
and [world.md](world.md).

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
counted as proofs. A build Cargo finds fresh runs no Verus at all, so
the runner first cleans the checked packages out of the selection's
directory, and every run verifies.

For each selection the runner prints Verus's own count of verified items
and errors, one line for each crate Verus checked, and fails a run that
reports none. It then prints what the selection rests on without proof:
each axiom, standard-library contract (`external_fn_specification` or
`assume_specification`), opaque type and external body,
and each trait contract an implementation Verus does not read keeps,
in the sources the selection compiles, and each `assume` or `admit` in their Verus code. Last, it lists the items the selection leaves out
(`verifier::external`): they have no contract, and verified code cannot
call them, so no result rests on them. It finds both lists by reading the
sources from the crate roots through every module whose `cfg` holds for
the selection, as Cargo Verus builds it: for the host's architecture and
system, with each package's default features. A `verifier::` attribute it does not know fails the run, so
code cannot be left unproved by an attribute the lists do not show.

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

The verifier reads `buf/src/lib.rs` and the actual container
implementations, the forms that ship. For `IndexedArena` and
`IndexedTable` it also proves the scan form, which a switch in
`buf/src/store.rs` selects for Kani alone. No algorithm is copied or
swapped for Verus. Specifications and proof statements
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
| `buf/src/store/fixed/indexed.rs`, the scan form | [`buf/store/fixed/indexed.rs`](buf/store/fixed/indexed.rs) |
| `buf/src/store/grown/indexed.rs`, the tree form | [`buf/store/grown/indexed.rs`](buf/store/grown/indexed.rs) |
| `buf/src/store/paired.rs` | [`buf/store/paired.rs`](buf/store/paired.rs) |
| `buf/src/store/indexed.rs`, the ordering both forms are proved against | [`buf/store/indexed.rs`](buf/store/indexed.rs) |
| `src/time.rs` | [`time.rs`](time.rs) |
| `src/packet.rs` | [`packet.rs`](packet.rs) |
| `src/world/budget.rs` | [`world/budget.rs`](world/budget.rs), with the ledger in [`world/ledger.rs`](world/ledger.rs) and the subtree `under` lists in [`world/subtree.rs`](world/subtree.rs) |
| `src/world/mod.rs` | [`world/world.rs`](world/world.rs) |
| `src/world/core.rs` | [`world/core.rs`](world/core.rs) |
| `src/world/link.rs` | [`world/link.rs`](world/link.rs) |
| `src/world/env.rs` | [`world/env.rs`](world/env.rs) |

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

Every selection as last run, with the runner cleaning each selection's
packages first: `store` and `fixed` on 2026-11-13, and `arena`, `budget`
and `world` on 2026-11-14:

| Selection | Runner wall time | Result | Trusted items | Left out |
| --- | ---: | --- | ---: | ---: |
| `store` (normal containers, with `Keys` and `Places`) | 5.310 s | 36 verified, no errors. | 12 | 2 |
| `fixed` (array containers) | 13.101 s | 45 verified, no errors; partial method coverage. | 9 | 10 |
| `arena` (`Arena`, both forms of `IndexedArena` and `IndexedTable`, and `PairedArena`) | 8.236 s | 279 verified, no errors. | 15 | 5 |
| `budget` | 43.635 s | 300 verified, no errors, with the ledger, `retire` and the waits for room. Its dependency pass verifies `fictionet-buf` (313 verified, no errors). | 20 | 5 |
| `world` | 39.782 s | 466 verified, no errors, for the part named under "Where it stands". Its dependency pass verifies `fictionet-buf` (313 verified, no errors). | 25 | 12 |

The trusted items are those in "Trust boundary" below that the selection
compiles; the budget and world selections add the two `Duration`
contracts, the `one_duration` axiom, the opaque packet and the `Keys`
contract as an implementation in the SDK Verus does not read keeps it,
and the world selection adds `str_eq`, `Poll`'s shape, the `Step`
contract, and the buffer table's two: `Buffers`, which it reads as an
opaque type, and `Buffers::new`, an external body.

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
and concrete equality consistent with the mathematical map keys; `get`
states its result under those two conditions rather than requiring them,
as vstd's own contract for the map does, so that an iterator, whose `next`
can require nothing, can call it. Iteration also states the walk's
length, that each entry it gives is the map's and that it gives every
entry, and its iteration laws and measure, all from vstd's contract.
`range` gives exactly the entries whose keys are within its bounds, each
with the map's value, in increasing order of key, with its iteration laws
and measure; it requires bounds that do not cross, as the standard map
does. It rests on the `BTreeMap::range` contract under "Trust boundary",
through `Within`, a name of the crate's own for the standard map's range,
whose `next` is checked against that contract.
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
are also checked. The walk behind it, `scan`, needs only that the slots fit
an id's 32-bit index (`fits`), which a valid arena meets, so it also
walks a renumbered arena.
The empty default constructor has the constructor contract.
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

## Indexed containers

Each indexed container has two forms. The tree form
(`buf/src/store/grown/indexed.rs`) keeps a set of key and id pairs
beside its values, ships, and is what Verus reads wherever the
containers are used. The scan form (`buf/src/store/fixed/indexed.rs`)
keeps the values alone and scans them; Kani reads it, over the array
containers. Verus proves both forms, each against the same contracts
over the same specifications (`buf/store/indexed.rs`), so a call's result
is the one its specification fixes in either form. The comparison tests
in `buf/src/store/indexed/tests.rs` run the two side by side as well.

The scan form of `IndexedArena` keeps the values in an `Arena` and
nothing beside them. Its `new`,
`insert`, `get`, `replace`, `remove`, `iter`, `len`, `is_empty`,
`live_generation` and `renumber` carry the `Arena`'s own contracts,
restated over its values as an arena (`arena()`). `matching`
is proved to yield exactly the values whose keys name the key, in id
order, for keys whose equality obeys its specification: one pass over the
arena's values through `ArenaIter::advance`, whose contract holds from any
position. `Keys` and `Places` state their results as specifications, and
Verus checks each `keys` implementation in the world against its
specification. `range` and `first` carry the tree form's contracts, stated
over the same specifications (`buf/store/indexed.rs`): `range` gives the
pairs the values name within its bounds, by key and then id, each with
its value, and `first` the least of them. Each step of `Range` scans
every slot for the least pair left after the last one it gave; the proof
keeps the least pair seen so far through the scan of slots and of each
value's keys.

The tree form's set of pairs is proved (`buf/store/grown/indexed.rs`):
adding, taking out and rekeying an
id change the pairs held by exactly that id's keys, `range` gives the
pairs held within its bounds, by key and then id, and `first` gives the
least pair held. These rest on the `BTreeSet::range` contract under
"Trust boundary".

The tree form's `IndexedArena` keeps an invariant (`indexed()`): its set
holds exactly the pairs of key and id that its live values name
(`pairs_of`), and no bound. `new`, `insert`, `replace` and `remove` keep
it, with the same `Arena` contracts as the scan form. On it, `range` is
proved to give the pairs the values name within its bounds, by key and
then id, each with its value; `first` the least of them; and `matching`
the ids of the values that name its key, in id order, each with its
value. The walk behind `range` gives each pair of the set whose id names
a value here; the invariant makes that every pair, so it passes none
over: the skip in `Found::next` is dead code, by that proof.

Both forms carry the same contracts for `range`, `first` and
`matching`, over the same specifications, and the scan form proves its
pass of `matching` gives the ids the tree form names (`named_in_ids`, in
`buf/store/fixed/indexed.rs`). Each contract fixes its result: a list in
order of exactly a set's elements is that set's one listing
(`sorted_unique`), and each value is the one its id names.

The tree form's `renumber` keeps the invariant too: it renumbers the
values, then rebuilds the set by a walk of the renumbered arena, and the
set it builds is the pairs the renumbered values name. The queries'
contracts need a valid arena, which a renumbered one is not: as its
documentation says, it is not an arena to go on with.

`IndexedTable` is a `Table` that also answers which of its values name a
key. Its calls carry the `Table`'s contracts, restated over its entries as
a map (`table()`), in both forms. `matching` gives the keys of the entries
whose value names the key, in key order, each with the value under it
(`found_keys` equals `named_keys`, and `stored`). In the scan form each
step of `Matched` scans the table for the least such key after the last
one it gave, and the proof keeps the least key seen so far through the
walk of the table. `Matched` keeps, as a type invariant, that the table's
keys and the keys values name obey their order laws, which the walk needs
to end. In the tree form the table keeps an invariant (`indexed()`): its
set holds exactly the pairs of a key a value names and that value's table
key (`table_pairs`), and no bound. `new`, `insert`, `replace`, `remove`
and `pop_first` keep it. Its `Matched` walks the set's pairs under the
key and gives each with the value under its table key, passing over a
pair whose table key the table does not hold. The invariant makes the
table hold every one, so the skip never fires on a state the calls reach:
the proof of `matching` shows each pair the walk gives is kept
(`matched_named`). That pass replaced an `expect` that would have
panicked on such a pair; on every reachable state the two do the same.
In the tree form, `range` carries the normal `Table::range` contract,
stated over the table. The scan form's `range` is left out: its walk of
the array has no contract yet.

Still open: `Fork`, in the tree form of both containers. A fork clones
the set of pairs beside the forked values, which is right only if each
value's fork names the same keys as the value. `Fork` states no such
contract, and giving it one would make every `Fork` implementation Verus
cannot check (the capacity of `Vec` and `VecDeque`, `String`, the derive's
output) a trusted fact, so it stays open. For every other call, that the
tree form returns what the scan form does is proved, from a state that
the calls above reach.

## Paired arena

A `PairedArena` keeps the keyed part of each value in an `IndexedArena`
and the rest in an `Arena`, at the same id. It keeps an invariant
(`paired()`): both arenas are valid, the indexed one's set holds the
pairs its values name, and the two are shaped alike (`shaped_alike`, in
`buf/arena.rs`): as many slots, each at the same generation and full
or empty alike, and the same free list. Two arenas shaped alike put a
value in at the same slot and generation, so the `debug_assert!` in
`insert` that both parts sit at the same id is proved, and so is the
`expect` in `remove` that the rest of a live keyed part is there. `new`,
`insert`, `remove`, `replace`, `rest_mut` and `parts_mut` keep the
invariant, and each call carries the contracts of the arena calls it
makes, over the keyed parts as an arena (`keyed_arena()`) and the rest
of each id (`rest_at`). `matching` gives the ids of the keyed parts that
name the key, as `IndexedArena::matching` does. `IndexedArena::replace`
now also states, in both forms, that it changes its arena in place
(`value_updated`), which keeps the two shaped alike.

## Instant

An `Instant` is its time since the start, a natural number of nanoseconds
(`verification/verus/time.rs`), and instants compare as those numbers. Its
comparisons in `src/time.rs` are written out, with the derived behavior,
and Verus checks them against that specification. It trusts two standard
library contracts: `Duration` is equal, and orders, as its length.

## Budget ledger

`world/ledger.rs` states `tracks`: the tree is valid, every node lies
under the root, every holding names a live node, and each node's count is
exactly the sum of the holdings in its subtree. For each call that changes
the tree there is a lemma from `tracks` before the call and the call's
contract to `tracks` after it: `add` under a live parent, `charge`,
`count_held` and `count_at_root` adding a holding, `release` and
`uncount_held` taking one out, and `retire` of a node other than the root
dropping its subtree's holdings. `tracks` also gives the numeric conditions
`release` and `retire` require. These verify on the current core, and
each lemma's call carries the contract the lemma is about.

## Numeric budget updates

Verus checks the actual `src/world/budget.rs` implementation over the
proved contracts of the tree form of `IndexedArena`, which holds the
nodes and finds each node's children by its parent. Its calls need the
node arena's index to hold exactly the pairs the live nodes name
(`indexed()`), which `storage_valid` includes, and budget ids to obey the
order laws. `BudgetId`'s comparisons are written out, comparing the arena
ids as the derive did, so that Verus checks them against their
specification, and `BudgetId::ordered` proves the laws from the arena ids'.
Keys are index/generation pairs, so no equality of opaque phantom markers
is assumed. The query and mutation proofs use the actual live-node count,
not a fixed proof size.

`under` lists `id` and every node under it, each once, breadth first: for
each node listed it walks the node arena's `matching` of that node, whose
contract gives the ids of the live nodes whose parent it is
(`named_ids_live`, in `buf/store/indexed.rs`), and the proof in
`world/subtree.rs` keeps that the list starts at `id`, names live nodes
under it once each, and has every child of each node already walked.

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
- `under` returns exactly the subtree, as a duplicate-free identity list.
- `retire`, given the list `under` returned, gives back what the node
  held to the nodes above it and takes out exactly the listed nodes,
  keeping the tree valid; a node already gone changes nothing. Its loop
  keeps that the nodes taken so far are the list's prefix and the rest
  are as the refund left them.
- `count_at_root` performs the exact root transfer under its root and room
  preconditions. Its runtime root assertion is proved, not assumed.

The internal `count` and `uncount` bodies are proved too; the successful
wrapper proofs do not rest on unproved helper contracts. Loop invariants
track exact changes to a duplicate-free visited ancestor prefix. Finite-map
cardinality proves traversal exhaustion and ancestor coverage.

The caller conditions matter. `valid_tree` means valid Arena storage,
counts within limits, live parents and no parent cycles. It permits a
forest: it does not establish a unique world root. Charging checks room;
the unchecked counting helper and root transfer require sufficient numeric
room. Returning bytes requires every affected ancestor to hold at least
that amount. These are explicit preconditions, not assumed
postconditions.

**Still open:** `tracks` is a lemma per call, not
yet an invariant the core keeps, so no theorem says the world's charges
and queued bytes are the holdings. Numerical refundability does not prove
that a Charge belongs to this world, is owned by the caller, or is
returned only once. `whole`, `compete`, rebase and Fork are outside the
verified budget method coverage.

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

Beyond vstd, the proofs trust the items below and nothing else. The
runner prints, for each selection, the ones it compiles. There is no
`assume` and no `admit` in any selection.

The pinned vstd lacks eight standard-library contracts used here, and the
source adds them as `external_fn_specification` declarations
(`buf/store/grown.rs`):

- `Vec::capacity`: the capacity observation, at least the vector length.
- `VecDeque::is_empty`: true exactly when the sequence view is empty.
- `VecDeque::front`: the first item, or none exactly when empty.
- `BTreeMap::first_key_value`: an entry at the least key, or none when empty.
- `BTreeMap::pop_first`: the least entry and the exact map with that key
  removed, or an unchanged empty map.
- `std::mem::replace`: returns the old destination and replaces it with the
  supplied value. The fixed table uses this when replacing an existing value.
- `BTreeSet::range`, in two contracts with the range itself as an opaque
  type: the range starts with exactly the set's elements within the
  bounds left to give, each once, in increasing order (`set_range`), and
  each `next` gives the first element left and leaves the rest, or gives
  nothing once none is left (`set_range_next`). Its precondition is the
  standard library's own: the bounds must not cross. The tree form's index
  of pairs is proved on this contract, so what its `range` and `first`
  return rests on it. That `next` never panics is not part of the
  contract: this Verus release refuses an unwind specification on a
  contract for a trait method's implementation, which `next` is.
- `BTreeMap::range`, in two contracts written the same way, with the
  range as an opaque type: the range starts with exactly the map's
  entries whose keys are within the bounds left to give, each with the
  map's value, in increasing order of key, so each once (`map_range`),
  and each `next` gives the first entry left and leaves the rest, or
  gives nothing once none is left (`map_range_next`). It says nothing of
  entries outside the bounds, and its precondition is the standard
  library's own: the bounds must not cross. The normal `Table::range`,
  and the tree form's `IndexedTable::range` through it, rest on it.

The world and budget selections add two more, for `Duration`
(`time.rs`): it is equal, and it orders, as its length. They also read
the packet type as opaque (`packet.rs`). One axiom extends the two
`Duration` contracts: `one_duration` (`time.rs`) says two durations of
the same length are the same duration, which holds because the standard
library keeps a duration as whole seconds and the nanoseconds under one
second. `Instant`'s equality then is the values' own equality
(`Instant::ordered`), which the procs' wake keys need to obey their
order laws, as every call on the procs' arena requires.

The world selection adds one more standard-library contract,
`str_eq` (`world/core.rs`): two `&str` are equal exactly when they hold
the same characters, as vstd's own contract says of `String`.
`Core::attached_as` compares attachment names with it.

The world selection states `Poll`'s shape (`world/world.rs`): its two
variants, as vstd states `Option`'s and `Result`'s, so that
`World::step_one` can match on what a proc's step returns. It trusts no
behavior of `Poll`'s methods; the world's code calls none of them.

The world selection trusts the contract on the `Step` trait's `step` and
`cancel` (`src/world/step.rs`), since Verus does not read the procs'
steps: under the SDK's trust model, the world's code is trusted, and
only the agent in a sandbox is not. The contract states two things of a
step handed `&mut Env`. Before and after, the env's core keeps what
every call on the core keeps (`Core::kept`, in
[world/core.rs](world/core.rs): now the procs' arena's pairing). And the
env lands where it was made: what its core, state, spawned procs and
declarations end with is what the places `Env::new` was given end with
(`Env::landing`, in [world/env.rs](world/env.rs)), so a step does not
put another env in its place. A step reaches the core only through the
env's methods, which keep the first; the proof that each of them does is
part of the remaining work. `Env::new` and the lemma `Env::resolved`,
which says an env that is gone has left in its places what it reached,
are proved.

The runner lists a trait's contract as trusted wherever an
implementation of the trait in the sources it reads is one Verus does
not read: `Step`'s, whose implementations are the procs, and `Keys`'s,
which the timer table in `src/stdlib/layer/timers.rs` implements outside
Verus. Every implementation of `Keys` in the world's core is read and
checked against the contract.

Verus cannot be told `Duration`'s two fields in place of the
`one_duration` axiom: this release refuses a type specification with
private fields for a type whose fields it reads ("private fields not
supported for transparent datatypes"), and vstd already states
`Duration` as an opaque type. So `one_duration` stays a trusted fact.

These are trusted standard-library assumptions, not proved
standard-library functions. No Fictionet collection operation is given an
assumed behavioral contract.

Verus cannot represent the function-pointer type inside the identifier's
phantom marker. A private zero-sized `IdType<T>` retains the original
`PhantomData<fn() -> T>` representation, variance and auto traits. It is an
opaque type to Verus, and its zero-sized constructor is an external body.
One axiom, `one_marker` (`buf/arena.rs`), says the marker has one value:
it has no size, which `IdType::new` asserts at compile time, but Verus
cannot see that through the opaque type. Two ids with the same index and
generation are then the same id, which the tree form needs to put ids in
a set.

One check rests on the order in which Verus states facts to the solver,
in Verus 0.2026.11.02.8bf68ee. `Id`'s `Ord::cmp` is checked against the
order's specification (`cmp_spec`, in `buf/arena.rs`), and Verus
gives the solver that specification only when it happens to emit it
before the check: nothing in its dependency graph orders the two, and
naming the specification from `cmp` is refused as a cycle. Verus picks
the order from that graph. `Id`'s `partial_cmp` writes its comparison
out rather than calling `cmp`, because the call led Verus to check
`cmp` first; Verus proves both give `id_order`. A different order can
only make the check fail, never pass it wrongly. A minimal reproduction
is kept for the Verus developers.

Functions marked `verifier::external` have no verified or assumed contract;
verified callers cannot call them, so no result rests on them. This is
different from the trusted items above. These remain, each open:

- The fixed `Seq::new`, `Seq::with_capacity` and `Fifo::new`: this Verus
  release does not support the array expression `[const { None }; N]`
  (see "Array containers").
- `Seq::partition_point` and `Seq::retain`, in both forms: each one's predicate is a generic
  `FnMut`, which has no specification here.
- The fixed `Seq::iter` and `Fifo::iter`: they are built from standard
  iterator adapters (`map_while`, `filter`) that vstd does not specify.
- The scan form's `IndexedTable::range`, which returns the array
  table's range: that walk has no contract yet.
- `PairedArena::iter` and `renumber`: `iter` maps the keyed arena's walk
  through a closure, and `renumber` renumbers both arenas, which the
  shape invariant does not yet follow. Neither is called from verified
  code yet. `PairedArena::first` carries the tree form's `first`
  contract.
- `World::step`, `World::step_one`, `World::enter` and `stepped`,
  until every call on their call graphs has a contract (see "Where it
  stands").
- `Core::retire_budget`, until `Budgets::hold` and `let_go_of_all`
  have contracts.
- `Env::attach_outside`, which calls it on a refusal, between its
  proved steps `attach_room` and `attach_paid`.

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
