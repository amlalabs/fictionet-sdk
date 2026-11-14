# The world core

Kani harnesses over the world core in `src/world/` (`kani/core.rs`,
compiled as a child of `src/world/mod.rs`, so a harness can build an
`Env` and read the core). Each is one call on plain data. Orderings of
calls, such as which proc a release readies first, are the explorer's,
not Kani's. A harness must finish in 60 s and 4 GiB on the workstation,
or the code it touches gets simpler until it does.

Run one with `cargo xtask kani fictionet lib world::proofs::<harness>`.

| Harness | Claim | Status |
| --- | --- | --- |
| `wake_at_refuses_a_time_not_after_now_and_keeps_the_earliest` | for any time now and any two wake times asked for in one step, `Env::wake_at` refuses each that is not later than now, naming it and now, accepts each that is, and the step's wake is the earlier of those it accepted | Passed: 1.8 s in CBMC |
| `one_step_of_one_proc_keeps_the_step_guarantee` | one proc, which asks for any wake time or none and is done or not, stepped once at any time: `World::step` returns `Ok`, nothing is ready, the deadline is none or later than the time of the step, a proc that was done has retired, and otherwise the deadline is the time it asked for if that was later | Passed: 13.8 s in CBMC |
| `an_unreserved_wait_allows_every_charge_that_fits` | a proc that holds 3 bytes of a node of 4 and is refused 2 more waits there without the node's reservation, and any charge by a second proc whose own node is under that node goes through exactly when it fits beside the 3 bytes | Passed: 11.4 s in CBMC |
| `a_reservation_holds_back_every_charge_that_eats_into_its_room` | with the skip bound at 0, a proc refused 2 bytes in a node of 4 that a second proc holds 3 of holds the node's reservation at once; while the 3 are held, any charge of a byte or more by the second proc is refused, and a charge of nothing goes through | Passed: 9.0 s in CBMC |
| `a_reservation_holds_back_exactly_the_charges_that_eat_into_its_room` | in the same world, once the 3 are given back, any charge by the second proc goes through exactly when it leaves the 2 free | Passed: 13.9 s in CBMC |
| `a_reserved_wait_gets_its_room_once_it_is_given_back` | in the same world, once the 3 are given back, the waiter gets its 2, and the index of waits and the watches keep their invariant | Passed: 18.7 s in CBMC |
| `a_wait_for_room_holds_back_no_charge_through_other_nodes` | with the unreserved wait, any charge by a second proc whose own node is under the root alone goes through exactly when it fits there | Passed: 13.4 s in CBMC |
| `a_charge_that_could_never_fit_holds_back_nothing` | a proc refused 5 bytes in a node of 4, which could never fit, waits under no node and reserves nothing, and any charge by a second proc under that node goes through exactly when it fits beside the 3 bytes held | Passed: 12.0 s in CBMC |

Each was run alone on 2026-11-14, on the tree with the waits for room
found by proc, node and link. Before that the four room harnesses timed
out at the 60 s limit. The cause was the walk a wait was found by: a
fourth key on every wait, by proc and want, which the array form of the
index scans, behind `Option::into_iter` and `flatten`. A wait is now
found by its proc, and the want is compared in the loop. One claim the
old reservation harness made is in no harness now: that after a charge
by the second proc that left the reserved room free, the waiter still
gets its room. In one harness with the release and both charges, CBMC
does not finish in 60 s. The harness was split in three, and that
sequence is left to the world-core exploration's two shared-node cases
(RoomFits and NoStarvation, with the skip bound at 0 and at 3).

Under Kani each of the core's containers is an array, and its number of
places is its proof size, declared with the container in
`src/world/core.rs`. The sizes are shared by every harness, and the
largest harness sets them: the room harnesses' two procs and four budget
nodes (the root, the limited node and each proc's own), two waits for
room, and one of each thing no harness makes (links,
packets queued at an end, attachments, asks, procs spawned in a step).
Sizes that differ by harness would need a size parameter on the core's
type, or a second switch beside the one in `buf/src/store.rs`. A harness
that needs more fails when a container fills, and raises the size there.
Before the sizes, every container had five places, mostly empty, and the
step harness took 66 s with 7.1 GiB in the solver; at one proc and two
nodes it took 8.4 s with 392 MiB. Since the indexes moved into the
containers, retiring a proc finds the nodes under its node by a scan of
the four node slots, so the step harness unwinds to 5, as the room
harnesses do, and takes 13.8 s in CBMC (25.6 s with 414 MiB in the
solver before, with the children kept in a table of their own).

The room harnesses fix the node's limit and what the waiter holds, and
leave the second proc's charge to the solver. With the limit, the bytes
held and the second proc's place left to the solver too, one harness ran
past five minutes in symbolic execution and was stopped.

There is no harness on the wake set, because there is no wake set: a
proc's wake is a field of its slot, the only place the core keeps it.
So a proc has one wake at most, and a retired proc, which has no slot,
has none. The earliest wake is the procs' arena's answer to "which
value names the least key".

The core keeps each fact once, in the value it belongs to: a proc's wake
and parent in its slot, an end's owner and a link's paying node in the
link, an ask's proc in the ask, a node's parent in the node, a wait to
post in the inbox's queue of posters, and a wait for room, for a charge,
a send or a post, in the one queue of waits for room that `Budgets`
keeps beside the tree. A node's reservation is one field of the node,
which names the wait by its age. The lookups the other way (the
wakes in order, a proc's children, ends, asks and posts, a node's links
and children) are answers of the container that holds those values, an
`IndexedArena` or `IndexedTable` from `fictionet-buf`. Each value names
its keys. In a normal build the container keeps a tree of key and id
beside its values and puts a value's pairs right on every insert,
remove, change through its guard, fork and renumbering
(`buf/src/store/grown/indexed.rs`); under Kani it keeps the values alone
and finds each answer by a loop over their slots
(`buf/src/store/fixed/indexed.rs`), with no standard container in it.
So a proof reads no tree and no second copy, and no core call keeps a
table in step: relabeling a state for the explorer reads each value
once, and the container follows. `buf/src/store.rs` picks the form with
the `cfg` it uses for the other containers, and nothing else does. A
comparison test in `buf/src/store/indexed/tests.rs` runs the tree's
lookups beside the scan's over every sequence of five calls at two sizes
and checks they answer alike; it ties the normal build to the form the
proofs read, within those sequences.

One lookup is not a container's: the waits for room a release at a node
may serve, which are the waits under any node with a limit at or above
it. A wait cannot name every such node as a key, since a tree has no
fixed depth, so `Budgets` keeps an index of its own, the age of each
wait under each node with a limit at or above the wait's node. Only the
calls that put a wait in, change what it needs, and take it out (which
a node's retirement calls too) change it, and all of them are in
`Budgets`.

## The browser build

The core builds for the browser with the rest of the library:
`cargo check --locked -p fictionet --lib --no-default-features --target
wasm32-unknown-unknown`, run on 2026-11-14, finishes with no error. Of
the files in `src/world`, that build leaves out `poll.rs`, the epoll
wait, and in `real.rs` the loop on the host's clock and its bell
(`Real`, `Bell`), each behind `cfg(not(target_arch = "wasm32"))`. The
lock in `lane.rs` is `fictionet::sync`'s, which builds there. They are
the edge beside the core: nothing in `core.rs`, `budget.rs`, `link.rs`,
`env.rs` or the world's own `step` names them.

## The rule for room

Bytes counted against a node, a charge or a queued packet, go through
when every node at or above it has room, unless a node there holds a
reservation for another proc's wait and the bytes would eat into the
room that wait needs. Refused bytes wait, alone: a later charge that
fits still goes through. A release readies every wait whose bytes now go
through, oldest first. Each node with a limit watches the oldest wait
under it that it has no room for, and counts the times bytes of other
procs, none of whose waits is older, go through it while that wait
waits; at the skip bound (`ROOM_SKIP_BOUND`, 4, which only a check of
the reservation builds a world without) that wait holds the node's one
reservation until it is served, its step does not ask again, or its proc
retires. A proc's own timer ends any wait. The bound is a count, not a
time, so a world with no traffic reserves nothing.

## In the explorer

Orderings are checked by `fictionet-explore` on the real `World<S, P>`,
with the world itself, its times taken relative to its clock and its ids
relative to what they name, as the key of a state. Run them with
`cargo xtask explore world-core world-edge`.

| Exploration | Claim | Controls | Status |
| --- | --- | --- | --- |
| `world-core` | Free procs on the core's primitives, stepped one at a time. At each step of each proc the explorer chooses what it does: sleep 1 or 2 ms, read, send or close on the link it holds (and, in the world the core's mutations run in, wait for the other end to take a packet it sent, `Env::wait_taken`, or read a packet with its charge, `Env::recv_paid`), charge 1 or 8 bytes or give the charge back, spawn a child into a node of 10 bytes its children share or into its own, read or close the inbox its children post to, post to its parent's inbox, ask the outside or look for the answer, or end, which cancels its children. A step that made progress goes again; a step that waits does so with a wake 2 ms out. The bound: three procs at the start, two of them on a link with room for one packet; two spawns; five steps in all, after which the procs may only end. The lab moves time to the deadline or one or two milliseconds past it once no proc is ready, and answers asks at any turn. On every state: once the ready queue is empty the deadline is none or later than now (StepPost); a proc waiting to read an end with a packet, or a closed link, is ready, and so is the oldest poster to an inbox once its packet fits there (NoLostWake, with PostLost); a fired wake is out of its slot and is delivered before time moves again (WakeOnce); no wait, post, wait for room or ask names a retired proc (NoStale); a proc whose wait for room the core's own rule says goes through (`View::rooms`), or that waits to send a packet `View::fits` says fits, is ready (RoomFits); in the shared node's cases, the large wait is served or ended by its timer within 32 ms (NoStarvation). Beside the free procs, two cases of a node of 10 bytes shared by a large wait for all of it and a small proc that must charge a byte to give one back: with the skip bound at 0, where the small proc's own timer is the only way out, and with the bound at 3, where the small charges pass the wait three times before it holds the reservation. And a tree: a root that ends its branch, whose twig is under it, at 2 ms with `Env::cancel` and is done at 3 ms while its own twig waits; a proc of it that has retired has no live proc under it (CancelReaches), and each child's cancel comes before its parent's (ChildrenFirst). On the graph: no cycle keeps the clock still, and no state with procs left has nothing to do (TimeMoves). | beside two free procs, one spawn and two steps: a proc that declares nothing (deadlock); a proc that goes again for nothing, one that also arms a wake on every step, and one that also spawns a child on every step (each a cycle with the clock still); two procs that each wait for the other (deadlock); a lab that moves time with procs ready (WakeOnce); an allocator that sleeps and retries (RoomFits); the shared node with a skip bound its small charges never reach (NoStarvation, at 32 ms); a root that spawns the branch's twig under itself and says it is the branch's (CancelReaches); a branch that notes its end before its twig's (ChildrenFirst) | Holds: 1,764,195 states, 4,134,927 transitions, depth 12, 21 s, within the explorer's ceiling of 2,000,000 states. The timer case: 3,046 states, depth 15. The bound of 3: 6,890 states, depth 21. Each control finds what it names. |
| `world-edge` | Two attachments of four frames each, through devices, lanes, the core's `Edge` and a world that echoes them, paid by nodes with room for one frame. On every state: each attachment's frames reach the world and come back in order (InOrder); every frame sent is in its device, a lane, the adapter, the world or back in its sandbox, once (NoLoss); a device and its ingress lane hold no more than the lane, and the world no more than the paying node (Bounded). | an adapter with one shared queue that puts a refused frame at the back and goes on (InOrder); a device that pulls into a full lane (Bounded) | Holds: 2,410 states, 6,803 transitions, 285 ms. Each control finds what it names. |

### The core with a rule taken out

The controls above are wrong procs or a wrong lab. The core itself is
checked too: built with the `explore` feature, `World::set_mutation`
takes one rule out of it, and `world-core` runs a world on the core
without each rule in turn. That world is the free procs in
`Bound::MUTATIONS` (two procs on the link, two spawns, four steps), the
tree, and a node of 10 bytes with two allocators that each charge 8, the
second refused while the first holds. The free procs share a node with
room for one packet and a byte (`World::spawn_in`), so one's paid read
is refused while the other, or a child, holds a charge. Each run must
break the property `world_core::CONTROLS` names for its rule. The same
world with every rule kept must hold: 1,339,603 states, 2,308,691
transitions, depth 28.

In that world alone, the lab also reads the clock once to use late,
closes a waiting end from outside, and keeps the order wakes at one
instant were armed in. After a free proc's paid read it checks Paid: the
proc holds more bytes than before exactly when one packet fewer waits at
its end, and otherwise as many wait as before and it holds what it held.
A proc that holds a charge when it reads folds the packet's charge into
it (`Env::absorb`), so Paid also says that a fold keeps the bytes of
both. The free procs keep an account of their reads,
and a proc refused a charge says so. So the run with every rule kept and
each control see the same choices. The Holds run has none of these, and
its key none of their state.

The rules are those the deleted runtime, cable and region tree models'
controls took out, and those round 5 of the verification review asked
for, on the new core. "States" is how many states the run kept when it
found the break.

| Rule taken out (`Mutation`) | Breaks | States | The control it stands for |
| --- | --- | ---: | --- |
| `DeadlineIgnoresReady`: the deadline is the earliest wake while a proc is ready | OuterIsWoken | 0 (the first state) | `Executor_without_morewake` |
| `KeepsQueued`: taking a proc off the ready queue leaves its queued flag | WakeOnce | 11 | `Executor_without_resetqueued` |
| `KeepsArming`: a wake armed again keeps its old arming number | WakesInOrder | 42,637 | `LabClock_without_freshid` |
| `MovesBack`: `advance` takes a time before the last | Monotonic | 28 | `LabClock_without_max` |
| `DropsCancelled`: a cancelled part is dropped without its `cancel` | CancelSeen | 11 | `Region_without_cancelfirst` |
| `EndsLeftOpen`: a retired proc's ends stay open | EndsClose | 1 | `Region_without_donewake` |
| `ParentFirst`: a proc's cancel runs before its children's | ChildrenFirst | 11 | `Region_without_finishfirst` |
| `CloseSkipsOwner`: a close does not ready the closed end's waiting owner | NoLostWake | 445,681 | `Timers_without_closenotify` |
| `FireSkipsReady`: a wake that comes does not ready its proc | WakeOnce | 11 | `Timers_without_notify` |
| `CloseSkipsPeer`: a close does not ready the other end's waiting owner | NoLostWake | 445,653 | `Cable_dropsilent` |
| `RecvForgetsWait`: a receive that finds nothing notes no wait | NoLostWake | 208,367 | `Cable_norecheck` |
| `FullLinkDrops`: a send to a full link drops the packet and says it went | Delivered | 215,013 | a send to a full link dropped without a refusal |
| `TakeSkipsSender`: a take does not ready the proc waiting to send to it | RoomFits | 502,083 | a waiter not rechecked when room frees |
| `TakeSkipsTaker`: a take does not ready the proc waiting for a take there (`Env::wait_taken`) | NoLostWake | 502,330 | a proc waiting for a take not readied by the take |
| `PaidTakeDrops`: a paid read refused its charge takes the packet all the same (`Env::recv_paid`) | Paid | 490,300 | a packet read before there is room to keep it |
| `FoldDropsBytes`: a charge folded into another goes without its bytes going to the one that took it (`Env::absorb`) | Paid | 490,234 | a charge folded into another without its bytes |
| `CancelsSiblings`: ending a proc ends its siblings too | CancelIsolated | 11 | `RegionTree_without_errorisolation` |
| `CountsOwnOnly`: a charge counts against its own node only | Counts | 7 | `RegionTree_without_ancestorcounts` |
| `AdmitsOwnOnly`: a charge goes through when its own node has room | Counts | 8 | `RegionTree_without_ancestoradmission` |
| `RefusalKeepsCount`: a refused charge stays counted against the proc's node | Rollback | 8 | `RegionTree_without_rollback` |
| `ReusesIds`: a proc spawned into a retired proc's slot gets its id | FreshIds | 1,136 | a retired proc's id reused |
| `RetireLeavesChildren`: a proc that finishes retires before its children are cancelled | NodesHeld | 15 | a proc that finishes retires before its children |
`JobContext_without_borrow` has no mutation: the rule it took out, that
a job's context is not retired while it is lent, is held by the borrow
of `Env`, which lends a step the core for the length of the step and no
longer, so the compiler refuses a program that keeps it.

`LabClock_without_idlewoken` took out the rule that a task waiting for
idle in a loop does not keep the clock still. The new core has no such
rule to take out. A proc that calls `again()` says it made progress and
has more, and the world steps it again in the same turn: only the proc
knows what its progress is, and a rule that read it from the core's
calls was passed by a proc that takes a charge and gives it back
(`Spins`, below), and ended a proc whose progress was between its own
parts. A proc that calls `again()` for good is a program that does not
halt, as two procs that send each other packets with no delay are, and
the three spinning controls (`Spins`, `ArmsAndSpins`, `SpawnsAndSpins`)
show the explorer finds it: TimeMoves, as a cycle with the clock still.

A proc that breaks a rule of its calls is ended (MisstepEnds). In the
world the mutations run in, a free proc may give its charge back twice,
which is `Misstep::ForeignCharge`.

### The buffer table

`world-core` also runs the world's buffer table (`src/world/buffers.rs`)
under two holders, in `explore/src/world_core/buffers.rs`. The world has
two budget nodes with a holder proc in each: the first has room for a
receive window of two bytes and two blocks of two bytes, the second for
one block. The first holder owns the window and a pool that keeps one
block. At each choice one holder makes one call on the real table,
through `World::enter`: keep a block, take one from the pool, take in a
byte the peer sent (into the window, or into its node and then the
window), split a piece, hand a piece to the other holder, which admits
it or lets it go if refused, let a piece go, write a piece's bytes in
place, take the window's returned credit, close the window or the pool,
or retire, which drops what the holder holds. Once, the world is forked
and the fork left alone. The bound: seven calls in all, and at most
three things held at once.

On every state: no node holds more than its limit (WithinLimit); each
node holds exactly the buffers, windows and pooled blocks the table says
it pays for, and each piece held is paid for by its holder's node or a
window (OnePayer); no holder holds bytes nothing pays for (Paid); the
table's count of pieces is the pieces held, each names a buffer, and a
window pays for exactly the buffers that name it (Tracks); the bytes the
peer may send, the credit live buffers owe and the credit returned and
not taken add up to the window (CreditOnce); the fork's nodes, table and
bytes read as they did when it was made (NoSharedWrite); and once
nothing is held and the window and pool are closed, the table is empty
and every node holds nothing (Empties).

Holds: 2,308,474 states, 5,476,146 transitions, depth 7, 93 s, within
the explorer's larger ceiling of 40,000,000 states. Three controls, each
a holder written wrongly in the exploration against the same table: one
that lets the old piece go before it pays for its copy (Paid), one that
keeps a piece it did not admit (OnePayer), and a window owner that
counts credit as back at hand-off and again at release (CreditOnce).
WithinLimit, Tracks, NoSharedWrite and Empties have no control of their
own here. The explorer's key does not place buffers afresh by what they
are, as it places held charges, so two states that differ only in which
slot a buffer sits in are kept apart: that costs states and merges
nothing wrongly.

### What Holds does not check

The Holds run is the free procs alone. These properties are checked only
in the world the core's mutations run in, so not in Holds:

- WakesInOrder, Monotonic, Rollback, FreshIds, NodesHeld, Paid and
  MisstepEnds: the lab's order of armings, its late clock reading, the
  allocator pair, the tree, the paid read and the misstep exist only
  there.
- NoLostWake by a free proc's own account of its read and of its wait
  for a take (`Env::wait_taken`, a choice only there), and NoLostWake
  for a waiting end the outside closes: the account and the close exist
  only there. NoLostWake by the core's own account of a wait is checked
  in Holds.
- CancelSeen and CancelIsolated need the tree, which Holds does not
  spawn: they are checked in the tree's variants and the mutations'
  world.

OuterIsWoken, EndsClose, Counts and Delivered are checked in Holds as
well.

### Why Holds grew from 1,168,793 to 1,764,195 states

Each commit of main below was built in a worktree of its own and its
`world-core` run, with the explorer's state ceiling raised to 10,000,000
for the measurement only, under the 6 GiB cap.

| Commit on main | What it changed for Holds | Holds states |
| --- | --- | ---: |
| `9b031db5e` | the baseline; its run kept whole keys, 12 GiB in all, and is killed at 6 GiB | 1,168,793 (by its own README) |
| `af4318974` | 128-bit fingerprints: the same states in 0.55 GiB | 1,168,793 |
| `40835c3a2` | the first core controls: the lab's late clock reading, its close of a waiting end, its order of armings, and the free procs' read account, all in every variant | 2,273,795 |
| `821fbba2b` | nothing for Holds | 2,273,795 |
| `681a355a0` | the carriers: free procs may also spawn a proc under no proc (`Action::SpawnFree`) | 3,217,710 |
| `6728478eb` | the lab's extras and the read account only in the mutations' world; the order of armings only among wakes due at one instant | 1,764,195 |
| `1591bb68f` | nothing for Holds | 1,764,195 |

The tree of `1591bb68f` with `Action::SpawnFree` taken out of the free
procs' choices gives 1,168,793 states: all the growth that is left is
the carriers' new spawn, which the bound's two spawns may now take as a
proc under no proc.

### Why it grew to 1,998,527, and came back

Holds stood at 1,998,527 states, 1,473 under the ceiling, from
`aaac1f41b` (1,764,195 at `48ace8099`, the commit before it on main).
That merge kept each charge not given back in an arena of the budget
tree, and a rebased world read a held charge by its slot there, which
says which other charges were held when it was made. Two worlds holding
the same charges read apart. A rebased world now places held charges
afresh, by node and then bytes (`Budgets::charge_places`), and Holds is
1,764,195 again. Each commit was built and run in a worktree of its
own: `ab08243d9`, `77f6dda74` and `48ace8099` give 1,764,195;
`aaac1f41b`, `130f18dd5`, `c1c0baeda`, `13507d24c` and `383e03fc2` give
1,998,527.

### Beside the runtime's TLC models

The models in `verification/runtime/tla` let any task of the old runtime
do anything within a bound. The free procs of `world-core` do the same on
the new core. What each config had, and the world-core bound beside it:

| Config | Bound | Distinct states | Depth | World core |
| --- | --- | ---: | ---: | --- |
| `Executor_base` | two tasks, spawned and woken from outside, and a cancel of all | 1,369 | 16 | Three procs, two spawns, and a parent's end that cancels its children while they wait. |
| `LabClock_base` | two tasks and a harness timer, deadlines 1 and 2, one stale wake, two harness arms | 526,048 | 39 | Three procs; sleeps of 1 and 2 ms and waits of 2 ms, so a wake on any step; a proc readied by a packet or an answer before its wake, which the core takes out, as a stale wake readies a task early. |
| `Timers_base` | instants 0 to 3, deadlines 1 to 3 | not run | | Wakes 1 and 2 ms from any instant, so every instant 1 to 3 and past it. |

Procs, spawns, cancels, deadlines and wakes reach the configs, and the
world core has more distinct states than any of them: 1,764,195. Its
depth does not: 12, against 16 and 39. One choice of the explorer is a
whole step of a proc, where TLC counts each locked section of a poll, so
the depths do not count the same thing, but 12 is short either way. Each
step added multiplies the states by about eight: with two procs at the
start, five steps give 400,957 states in 13 s, and six steps passed
1,500,000 states in 70 s without finishing. A key that keeps only a
fingerprint of each state, as TLC's does, would make room for a step or
two more, not for a depth of 39.

The free steps found a lost wake the scripted world did not reach: a
poster readied for room in a full inbox that then ended, or posted
nothing, left the posters behind it waiting while the room was there.
A proc that stops waiting to post now readies the posters behind it.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| world core with an end let go while a send on it waits for room | 1,354 | 2,269 | 916 | 23.26ms | Holds, key audited | 3353fe6f3 |
| lab clock beside a task that spins (control) | 4 | 4 | 1 | 213.98µs | ClockStill, key audited | 3353fe6f3 |
| lab clock beside a task that sleeps | 5 | 4 | 0 | 16.87µs | Holds, key audited, no merges | 3353fe6f3 |
| world edge | 2,410 | 6,803 | 4,394 | 419.77ms | Holds, key audited | 3353fe6f3 |

The sleeping lab-clock graph has no merges; the spinning control audits a
cyclic merge and retains its expected ClockStill verdict. World-core uses
relative Advance durations so shifted clocks offer the same choices. Its
normalized key excludes absolute time. The replay test checks equal keys,
choices, and successor keys for both shifted paths. Earlier world-core
counts above remain unchanged.
