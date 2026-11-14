# Layer foundation

How `Chain`, `Switch` and the `Driver` route items between layers, and how
`Children` runs one layer on each child of a multiplexed connection whose
children live in `Slots`, are checked by exploring the real code with
`fictionet-explore`: `cargo xtask explore route` (`explore/src/route.rs`)
and `cargo xtask explore children` (`explore/src/children.rs` and
`explore/src/child_memory.rs`). Here are the remaining TLA+ growth model
(`tla/Growth.tla`) and the Kani proofs over `Slots`,
`Budget` and `Charge`, the driver's `Timetable` and `WorkOwner`
(`kani/mod.rs`). The budget's wake, which runners rely on to be woken
once memory frees, is explored on the real code by `cargo xtask explore
budget-wake` (`explore/src/budget_wake.rs`). The code is in
`src/stdlib/layer/`. What each model
covered and found, including the routing and `Children` models the
explorations replaced, is in [VERIFICATION.md](VERIFICATION.md).

## Routing: `cargo xtask explore route`

The exploration runs the real `Chain<L, Switch<A, B>>` under a real
`Driver`, with the explorer as the owner of the carrier on both sides.
Every byte is a token: the n-th sent from below is `n`, and so is the n-th
sent from above. `L` and `B` pass tokens on. `A` may use tokens from below
as its own protocol, pass tokens either way, and reach its boundary, after
which it hands over what it holds in pieces of any size. Each part takes
as many tokens as the room the explorer gave it, so it answers an offer
with `Taken`, `Partial` or `Blocked`, and with `Closed` once the explorer
closes that input. Room is given, and an input closed, only where tokens
wait. The owner's sinks take tokens the same way. After each thing it
does, the owner runs the stack and offers its output to its sinks until
they take nothing more.

What the stack holds between its parts, in the chain's slots, the
switch's leftovers and the driver's held output, is read with `Audit`:
each token is visited under a budget of its own, so the visit says how
many times the stack holds each token, in what order and in what pieces.
The state's key is the parts' state, the owner's, that visit, and where
each token was last seen.

Checked on every state:

| Property | What it says |
| --- | --- |
| `UpConserved`, `DownConserved` | every token sent is in exactly one place: the owner's queue, a part, the stack between parts, the other side's sink, used by `A`, or dropped by an input that closed; what each sink took and each part holds is in the order sent |
| `HandoverOnce` | `A` hands over at most once |
| `RunEnds` | a run of the driver ends because nothing moved: with five tokens, a run that uses all its 1,024 steps is going round |

Beside it, the urgent edge: a write completion goes from a lower part
through the chain's urgent slot, an upper part and the driver's urgent
slot to the owner, while the upper part refuses the lower part's data and
the owner refuses the upper part's, each until the completion comes. The
completion must be in exactly one place (`UrgentConserved`) and everything
must arrive (`UrgentProgress`: a state that has not got there and has
nothing left to do is a deadlock).

Results of `cargo xtask explore route` on November 13, 2026, in the test
profile:

| Exploration | Verdict | States | Transitions | Time |
| --- | --- | --- | --- | --- |
| three tokens up and two down | holds | 297,848 | 1,272,999 | 13.9 s |
| the urgent edge | holds | 8 | 9 | 0.05 ms |

The same with three tokens each way held too, with 2,208,221 states and
10,645,782 transitions, in 462 s in the development profile. It is left
out of the command for its time.

Each control is a wrong part written in the exploration, kept with the
verdict it must give. A wrong part of the chain sits between the chain and
the switch and does what the chain's `offer` would do with a statement
changed; the switch's are a switch written as `Switch` is with one
statement changed; the driver's sits between the driver and the owner's
sinks.

| Control | Replaces | Must break | Broke it, after |
| --- | --- | --- | --- |
| a part that drops what the switch refuses | `Route_without_keepblocked` | `UpConserved` | 7 states, 0.1 ms |
| a part that hands back the whole of what the switch took part of | `Route_without_keeprest` | `UpConserved` | 260,355 states, 12.8 s |
| a part that counts a refusal as progress | `Route_without_blockedisstill` | `RunEnds` | 7 states, 0.2 ms |
| a switch that lets new input pass the leftovers | `Route_without_leftoversfirst` | `UpConserved` | 34,280 states, 1.7 s |
| a switch that puts a rest behind the other leftovers | `Route_without_restfirst` | `UpConserved` | 3,173 states, 84 ms |
| a switch that drops the handover's commands | `Route_without_moveabove` | `DownConserved` | 52 states, 0.5 ms |
| a switch that keeps running `A` after the handover | `Route_without_switchonce` | `HandoverOnce` | 27 states, 0.2 ms |
| a carrier side that says `Taken` for a rest and drops it | `Route_without_driverkeepsrest` | `UpConserved` | 542 states, 12 ms |
| parts that hand the completion behind their data | `Route_without_urgent` | `UrgentProgress`, as a deadlock | 6 states, 0.01 ms |

The replay of the code against the model that the exploration also
replaces (`RouteTrace.tla` and `route_trace.rs`) is gone with the model:
the exploration runs the code itself.

Left out: `L` and `B` move all they hold in one piece at each advance, so
pieces are cut only by the owner and by partial takes; within one run a
part answers by the room it was given before it; `A`'s leftovers are
inherited whole, so `Switch::owed` is not reached. Resets, ends of input,
timers and work are checked by the unit tests in `chain.rs`, `switch.rs`
and `driver.rs`.

## Children: `cargo xtask explore children`

The exploration runs the real `Children` in a real `Driver` over a mux
written in the exploration, which keeps its children in the real `Slots`
and applies every command `Children` issues to the child its id names,
through them. Each child's layer is a small scripted layer. The explorer
is the environment: the mux opens children, sends their events within
the credit `Children` granted or past it, grants credit for their
commands, closes them as a peer reset does, and takes `Children`'s
commands; the layer above sends a control command and the peer sends
connection traffic; a result arrives late for any id ever handed out;
memory on a child's budget is taken and given back; and a runtime runs
the children's work. After each move the runner runs the stack, offers
an event `Children` handed back again, and takes what is ready for it.
The real queue of 64 places, 8 of them kept for control and credit, is
used throughout.

Checked on every state: `NoStaleDelivery`, `EventCredit`,
`MuxEventCredit`, `CommandCredit`, `SendsLeaveReserve`, `BoundedItems`,
`MuxNeverHeld` (where memory never runs out), `BoundedJobs`,
`NoCancelledPoll`, `InOrder` (a child takes its events in the order the
mux sent them) and `RunEnds`. Where a setup calls for them, with every
move of the environment bounded, `ControlProgress`,
`ConnectionProgress`, `CommandsGo`, `CompletionProgress`,
`CancelledWorkLeaves` and `CreditReturns` must be met: a state that has
not met them and has nothing left to do is a deadlock. What each says is
in the module's documentation (`explore/src/children.rs`).

Most of `Children`'s state is private, so a state's key is built from
what can be read: the mux, the children's scripts, the runtime, the
budgets' counts, and the explorer's account of each child. After a move
that ends with a full run, nothing waiting for memory, nothing woken and
the queue read, `Children` holds nothing in its lists or queues and the
key is that record alone. Anywhere else it is the record at the last
such state with the moves made since.

Results of `cargo xtask explore children` on November 13, 2026, in the
test profile. Each setup holds:

| Setup | Replaces | States | Transitions | Time |
| --- | --- | --- | --- | --- |
| `Ids` | `Children_base` | 115,525 | 391,920 | 14.9 s |
| `Refuse` | `Children_refuse_base` | 34,032 | 114,524 | 1.5 s |
| `Budget` | `Children_budget` | 20,483 | 46,604 | 0.6 s |
| `Stalled` | `Children_stalled_base` | 10,105 | 32,004 | 0.4 s |
| `BudgetStalled` | `Children_budget_stalled` | 40,635 | 85,746 | 1.2 s |
| `Commands` | `Children_commands_base` | 339 | 754 | 6 ms |
| `LargeCommand` | `Children_large_command` | 178 | 366 | 2 ms |
| `Readiness` | `Children_readiness` | 15,587 | 52,415 | 1.0 s |
| `RefuseFull` | `Children_refuse_full` | 96 | 175 | 2 ms |
| `Isolation` | `Children_isolation` | 298 | 711 | 17 ms |
| `Queue` | the full queue, new | 57 | 56 | 0.4 ms |

Each control is a wrong part written against the public traits, kept
with the verdict it must give.

| Replaces | Wrong part | Must break | Broke it, after |
| --- | --- | --- | --- |
| `Children_without_muxchecksgeneration` | a mux that finds a child by its slot alone | `NoStaleDelivery` | 199 states, 6 ms |
| `Children_without_keybywholeid` | a runner that routes late results by slot | `NoStaleDelivery` | 205 states, 6 ms |
| `Children_without_checkcommandcredit` | writes that say they cost no credit | `CommandCredit` | 12 states, 0.1 ms |
| `Children_without_checkoverrun` | a mux that sends past credit with data that says it is free | `EventCredit` | 4 states, 0.1 ms |
| `Children_without_wakeoncredit` | a runner that does not run after a `Credit` event | `CommandsGo`, as a deadlock | 567 states, 8 ms |
| `Children_without_keepwaiting` | a runner that does not run after the mux reads the queue | `CommandsGo`, as a deadlock | 41 states, 0.3 ms |
| `Children_without_wakeonrelease` | a runner that ignores the wake from released payload | `CreditReturns`, as a deadlock | 17,213 states, 1.1 s |
| `Children_without_urgent` | completions not marked urgent | `CompletionProgress`, as a deadlock | 18,621 states, 0.8 s |
| `Children_without_workownership` | a runtime that polls work without checking `cancelled()` | `NoCancelledPoll` | 1,364 states, 52 ms |
| `Children_without_joblimit` | a runtime that does not count cancelled jobs still running | `BoundedJobs` | 1,363 states, 57 ms |
| `Children_without_isolate` | a holder that takes a stuck child's budget room for good | `ConnectionProgress`, as a deadlock | 1,002 states, 56 ms |

`Children_without_reserveforcontrol` has no control: the reserve is a
constant inside `Children`, and a child's command reaches the queue only
through `Children`'s own visit, so no part outside can put one in a kept
place. The `Queue` setup checks the real reserve instead: one child's
writes fill every place they may, and the control command is still
taken. The isolation statement, that a full place gets its child one
visit and then the child is refused, is inside `Children` too; its
control is the one wait the design keeps, an event the child's own
budget cannot pay for, which goes back to the mux and holds up what is
behind it.

Left out: timers. Late arrivals are results (`on_done`) only. The
environment's budgets are smaller than the model's constants in places:
`Ids` opens three children, which still reuses a slot, since four
openings with two data events reached 790,000 states.

`Children::budgets` may select a separate budget per child before its
receive window and application are allocated; the `Budget` and
`BudgetStalled` setups take and give back that budget's room. The Rust
child-budget tests check allocation order, payload refusal, factory
refusal, reservation release and independent sibling admission.

## The budget's wake: `cargo xtask explore budget-wake`

The exploration runs the real `take_with`, `release` and
`wake_when_freed` (`buf/src/budget/protocol.rs`) for runners that charge
through views of their own, sleep when refused, hold, may keep their
bytes for good, and release. Every atomic operation of the protocol is a
step the explorer orders. It replaced the TLA+ model of the wake, and its
checks carry that model's properties:

- `WithinLimit` and no charge lost or counted twice: checked on every
  state.
- A need past the limit is refused as any other is and sleeps; no
  release meets it (the `PastLimit` case), and `NoSpin` below catches a
  runner woken over and over for it.
- `AllServed` and `WakeWhenRoom`: a run that stops with a runner asleep
  while its need fits is a deadlock, which the controls name a lost wake.
  Runners that keep their bytes for good are among the choices, as the
  model's `SpinSpec` allowed.
- `NoSpin`: the clock is the number of releases, and a cycle that keeps
  it still fails.

Its controls: without the last try a wake is lost; an asker that ignores
a wake since its mark loses one; an asker that wakes itself at once
instead of waiting spins.

Operations that give the same in every order with the other runners' (a
runner's own view, and the list, the read of the wakes and the unlock
while it holds the lock) are made at once rather than as steps of their
own. Three runners reach the same 17 places to stop with every operation
a step and with that reduction.

Its bounds against the model's: the model ran four runners on a limit
of 3, needing 3, 1, 2 and 4, each charging twice. The exploration runs
those four once each, and the three that fit the limit twice each. Every
case runs again with a weak compare-exchange that fails spuriously once.

A runner whose need passes the limit is refused and waits like any
other, and every release that meets a smaller need wakes it to try
again, in every order with the others. That multiplies the states of
every case with such a runner: four runners once each went from 116,783
states to 5,566,315 (618,561 to 34,480,208 with a spurious failure),
and a runner past the limit beside two others from 335 to 4,991 (862 to
17,617). The cases without one are unchanged.

The graph walk keeps about 240 bytes a state, so the cases of four
runners and of three runners twice each take the set walk
(`explore_set`), which keeps only a 16-byte fingerprint a state, in a
table of 2^28 places, and the path it is on. The graph walk carries
every property up to three runners once each and a runner past the
limit beside two others, with and without a spurious failure.

The set walk checks every state, and every lost wake at a dead end. It
keeps no graph, but it keeps the fingerprints of the path it is on, and a
choice that leads back to a state on that path closes a cycle: one that
keeps the clock still is a runner woken in a loop while nothing frees
(the model's `NoSpin`). A depth-first walk finds a cycle this way
whenever the graph has one, but not always the one that keeps the clock
still, so this check is complete only where the clock follows from the
key: then every cycle keeps the clock still. It is claimed for one model,
budget-wake, whose clock is its count of releases, which each runner's
stage in the key fixes. Its control, an asker that wakes itself at once
instead of waiting, is found on the set walk as a cycle with the clock
still.

Each verdict below names the commit it ran on and whether it had the
cycle check.

- Four runners once each, on 6c30249ba with the cycle check: holds on
  the set walk at 5,566,315 states and 16,674,219 transitions (97 s):
  every state checked, no lost wake, no runner woken in a loop.
- Four runners once each with a spurious failure, on 6c30249ba with the
  cycle check: holds on the set walk at 34,480,208 states and 106,803,937
  transitions (903 s), with the same three checks.
- Three runners twice each, on 6c30249ba with the cycle check: holds on
  the set walk at 14,555,530 states and 38,354,444 transitions (267 s,
  4.3 GiB), with the same three checks, in its own 6 GB scope.
  Its runners need 3, 1 and 2 on a limit of 3, so none passes the limit
  and the rule that a runner past the limit waits does not touch it: its
  count matches the earlier graph walk's, as 4b1201860 notes for every
  case without such a runner. The earlier "passes 6 GB on the set walk"
  came from 4b1201860, whose set walk is 920b7b5ac's, from before the
  cycle check, with the cases running in turn in one exploration; this
  run gave the case its own 6 GB scope on 6c30249ba.
- Three runners twice each with a spurious failure, on 6c30249ba with
  the cycle check: holds on the set walk at 109,172,142 states and
  294,651,211 transitions (1,879 s, 4.3 GiB), with the same three
  checks, in its own 6 GB scope.
- Four runners twice each, as the model ran them, on 6c30249ba with the
  cycle check: no verdict. The set walk reached its bound of 230,000,000
  states (751,469,771 transitions, depth 119, 5,615 s, 4.3 GiB) with no
  violation, lost wake or loop found on the way, and stopped there. That
  bound is budget-wake's set-walk bound, chosen so the set's table of
  2^28 places fits inside 6 GB.
  Under the old model this case had 76,293,347 states: the runner that
  needs 4 against a limit of 3 was refused once and ended at once. Now it
  is refused as any other runner is and sleeps, and every release that
  meets a smaller need wakes it to try again, in every order with the
  other three runners' two rounds each. The same rule took four runners
  once each from 116,783 states to 5,566,315. Safety, deadlock and
  liveness are open at this bound.
  Stopped there on 2026-11-14, when verification paused for Step. Next
  step: run it again on the set walk with a bound past 230,000,000
  states, which needs a larger set table and so a scope above 6 GB.

Counts and the room check that went are in
[VERIFICATION.md](VERIFICATION.md).

## Memory admission and waits

`cargo xtask explore children` also runs the real router through its memory
boundaries. Initial admission checks count, factory, receive-window and router
place refusals. Every refusal must emit the same cause in its close and report.
Two admitted children then share a budget. A separate holder fills the remaining
room, releases before or after either request, and the children finish or fail in
either order after that release. Both inboxes stay alive through the pressure
phase, so no unmodeled retirement frees space. Requests run during a visit or
while an incoming event is admitted. Another case places a request beyond the
whole limit beside a sibling whose request fits.

Live children never close for memory alone, their refusal records are isolated,
and a release that makes room wakes the runner and lets each request complete
exactly once. The impossible request remains waiting while its sibling completes.
The complete choice path is the key; private router state is not approximated.

Four baselines pass: admission has 5 states, and each two-child case has 120.
Five production-branch controls report the intended violations: a changed refusal
cause, closing a live child on refusal, sharing its refusal view, and omitting
either the visit or event release-wake registration. Each counterexample is also
replayed by the unit tests. These finite cases replace the old child-memory TLA+
model. `Starved` and the separate memory-wait counters no longer exist; their
current obligations are no-close isolation and actual wake delivery. Arbitrary
concurrent release schedules remain covered by `budget-wake`.

The Kani harnesses are compiled into `src/stdlib/layer/mod.rs` under
`cfg(kani)` and call the production code:

```sh
cargo kani -p fictionet --harness slots_refuse_past_the_limit
cargo kani -p fictionet --harness slots_never_answer_a_stale_id
cargo kani -p fictionet --harness slots_never_answer_another_connections_id
cargo kani -p fictionet --harness charges_split_and_drop_within_the_limit
cargo kani -p fictionet --harness charges_sum_to_the_budget_and_never_pass_its_limit
cargo kani -p fictionet --harness arm_refuses_a_time_not_after_now
cargo kani -p fictionet --harness take_due_removes_what_it_returns
cargo kani -p fictionet --harness a_terminal_stacks_table_is_empty
cargo kani -p fictionet --harness stream_credit_splits_keep_the_allocation_owned
cargo kani -p fictionet --harness charges_sum_to_the_budget_and_never_pass_its_limit
cargo kani -p fictionet --harness work_cancellation_stays_with_its_owner
```

None stubs anything: every call reaches the
production code. The proofs of `Chunk` itself moved with it to
[`verification/buf`](../buf/README.md).

Run Cargo under `systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=10G -p MemorySwapMax=0`
with `CARGO_BUILD_JOBS=4` and the worktree's `CARGO_TARGET_DIR`. Measured results
and proof scope are recorded in [VERIFICATION.md](VERIFICATION.md).

`Chunk::make_mut` reuses unique charged backing and reserves before copying a
shared view. Its receive-credit token is shared by all edited and original
pieces, so copying cannot release receive credit early. The Kani harness (now
in `verification/buf`) `a_shared_chunk_edit_preserves_ownership_and_budget`
checks a symbolic four-byte
payload, both sufficient and insufficient budgets, sibling immutability and
final charge release. Child routing tests also check credit return exactly once
after every edited piece is released. `Layer::take_command` now receives the
same scoped `Env` as admission; the proof harnesses extract through `Driver`.

The November 9 Kani rerun completed all nine selected ownership, cursor,
charge and slot harnesses, including the new shared-edit property; the
interrupted TLS accounting harnesses are tracked in the TLS verification area.

## Resource properties

The method is in `verification/README.md`, "Resource properties". This
area adds all three layers for the runtime and layer machinery: the
charged containers (`ChargedDeque`, `ChargedVec`, `ChargedBytes`), the
budget's charges and refunds, `Children`'s places and the spares a closed
child leaves, and the report store (`Observations`). The cable queues,
the packet queues and the split of the whole world's memory are in
`verification/world-net/README.md`, "Resource properties"; SSH and
WebSocket in their own READMEs. One command runs them all:

```sh
cargo xtask layer-verify resources   # Kani, TLC and the costed replays of all four
```

**The bug, fixed (84530d0d5).** A charged container grew by reallocating
after charging only its new size. `Vec` and `VecDeque` move their items
into the new allocation before they free the old one, so for that moment
both were live, past the charge: a deque of four 16-byte places on a
budget of 130 bytes doubled to eight while its four were live, 192 bytes
against the limit. `Children`'s places grew every table the same way, and
gave places back by making each new table before the old one went.
`Budget`'s own rule says the limit holds at every moment, not only when
someone checks. Now a growth takes the old allocation's bytes with the new
ones, in one step (`Charge::grow_by_units_moving`, `Charge::grow_to_moving`),
so a refusal notes the growth and move together as its need. A retry waits only for the additional growth and move charge,
which gives the moving bytes back once the items have moved. A shrink
moves the items too: it charges the smaller allocation first with
`Budget::try_charge`, which records no refusal, and
does not happen while there is no room. `Places::make_room` charges what
the places are charged now for the moment its tables move, and
`Places::release` the new tables. Test:
`a_growth_is_paid_for_while_the_old_places_are_live` (`charged.rs`), which
grew to eight places against a limit of eleven before; the budget's own
tests are `a_growth_that_moves_takes_the_old_allocation_with_it` and
`a_charge_tried_without_room_is_no_refusal`.

**Storage that never moves.** The move is real memory, so storage that
grows by much, such as HTTP/2's header blocks and request bodies
(`verification/http/README.md`), is kept in `ChargedSegments`: a growth
charges and allocates one more segment, copying nothing, and the room
left is in the last segment alone, under an eighth of what is held or
256 bytes. A new segment's start and its place are charged before the
rest of it, so a segment that fits with its place is never refused. The
places are a `ChargedVec`, which moves as it grows like any other.
Tests: `segments_grow_without_moving_what_they_hold` (no segment written
before moves, the capacity stays within that bound, the charge is the
allocation, a refusal changes nothing),
`a_segment_that_fits_with_its_place_is_taken` and
`segments_keep_their_floor_and_take_a_known_length_once` (`charged.rs`).
The random calls of the containers' model do not include them.

**What is charged.** Each container pays from a `Budget` before it
allocates; the harnesses give it a budget of its own, so its limit is the
charge. The report store has a budget of its own (`Observations::bounded`)
and charges a report's heap, then its place.

| Bound | Constant | Why |
| --- | --- | --- |
| no moment of a growth holds more than the budget's limit | the limit | the old allocation is charged while the items move |
| after a step, a container holds what its budget counts | | its charge is its capacity outside its own methods |
| a push asks for at most what the container is charged after it | | one new allocation, of the places charged |
| a refused growth allocates nothing | | the charge comes first |
| after a report, the store keeps at most what its budget counts, beside the budget's record | the record: what `Budget::new` allocates | the heap and the place are charged before the report is kept |
| no moment holds more than the record, the store's limit and the report being made | one report | the report exists before the store sees it |
| `Children`: open children and spares together never pass the places paid for | the places | see the TLA+ model below |

| Layer | Check | Result |
| --- | --- | --- |
| Kani (`kani/resources.rs`) | `a_full_charged_deque_grows_within_a_tight_budget` (four 8-byte places on a budget of 65 bytes, one more pushed), the same for `ChargedVec`, `charged_bytes_grow_within_their_budget_100` and `_160` (60 bytes, then 80), `kept_reports_are_charged_to_the_store` and `reports_past_the_store_are_omitted_with_nothing_kept`, with every allocation counted | all pass; times below |
| TLA+ (`tla/Growth.tla`) | a container's places and `Children`'s two tables of places and their spares as stores, in the code's order: `ContainerPaid`, `PlacesPaid`, `PartsPaid`, `BudgetWithinLimit`, and `Tracks` for each | `Growth_base` passes, 3,686 distinct states |
| replays | the costed replays of this command are SSH's and WebSocket's | |

The `Children` cap on spares (`Places::keep` keeps one only while a place
no child fills has room) turned out to be implied: opening a child takes a
spare when there is one, and closing turns a child into a spare, so open
children and spares never pass the places whatever `keep` checks. With
the cap removed, `PartsPaid` still holds. So the model has no control for
it; the cap stays as a guard.

`cargo xtask layer-verify resources` passed in full on November 10, 2026
(`comp/res-ssh-runtime`), each Kani harness in a `cargo kani` of its own
under a 14 GiB scope, with `-Z restrict-vtable` and one harness at a time
(`xtask/src/resources.rs`): run in one `cargo kani`, after the others,
the deque's harness ran out of 14 GiB, though alone it fits. The four
models' configs and the costed replays ran in the same command
(`world-net`, `ssh-layer` and `websocket` READMEs).

| Harness | Time |
| --- | --- |
| `the_counter_sees_every_allocation` | 12.0 s |
| `a_full_charged_deque_grows_within_a_tight_budget` | 437.3 s |
| `a_full_charged_vec_grows_within_a_tight_budget` | 212.0 s |
| `charged_bytes_grow_within_their_budget_100` | 33.4 s |
| `charged_bytes_grow_within_their_budget_160` | 10.2 s |
| `kept_reports_are_charged_to_the_store` | 143.2 s |
| `reports_past_the_store_are_omitted_with_nothing_kept` | 147.0 s |
| WebSocket's two and SSH's two | 0.8 to 6.1 s |

Controls, each run and then dropped:

| Control | Layer | Fails |
| --- | --- | --- |
| `charge_places` and `grow_to_moving` without the old allocation (the code before 84530d0d5) | Kani: `a_full_charged_deque_grows_within_a_tight_budget`, `a_full_charged_vec_grows_within_a_tight_budget`, `charged_bytes_grow_within_their_budget_100` | `the deque held more than its budget` (179 s), `the vector held more than its budget` (161 s), `the bytes held more than their budget` (13 s) |
| `Observations::observe` keeping a report without charging its heap | Kani: `kept_reports_are_charged_to_the_store` | `the store keeps more than it is charged` (69 s) |
| `Growth_without_chargemove` | TLA+ | `ContainerPaid` |
| `Growth_places_without_chargemove` | TLA+ | `PlacesPaid` |

**Not covered.** `Children`'s places have no Kani harness: one needs a
router with a mux, a factory and children, and none was attempted. The
TLA+ model and the unit test
`full_places_grow_every_table_by_the_places_that_fit` cover them. A
deque or vector pushed from empty through a doubling ran CBMC out of
14 GiB, so each harness starts from a full container of the first four
places, made inside the measurement. A full deque with room for its
doubling and the move (16-byte items, 200 bytes) did not finish: CBMC
ran 31 minutes at 11 GiB before it was stopped, and the vector's twin was
not run. So the growth that fits with its move is proved for
`ChargedBytes` only (`charged_bytes_grow_within_their_budget_160`); for
the deque and the vector, the harnesses prove the refusal, and the unit
test `a_growth_is_paid_for_while_the_old_places_are_live` the growth.
With 16-byte items, the deque's tight harness passed once (270.7 s) and
once ran out of 14 GiB, so its items are `u64`s.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| children over a mux, RefuseFull | 96 | 175 | 80 | 5.58ms | Holds, key audited | 3353fe6f3 |
| children over a mux, Queue | 57 | 56 | 0 | 333.51µs | Holds, key audited, no merges | 3353fe6f3 |
| two budget retries on one count, Needs, CompareExchange | 12 | 14 | 3 | 38.57µs | Holds, key audited | 3353fe6f3 |
| the budget's wake, TakerAndReleaser, a spurious failure false | 883 | 1,556 | 674 | 95.81ms | Holds, key audited | 3353fe6f3 |
| the datagram runner | 5,111 | 6,100 | 990 | 95.16ms | Holds, key audited | 3353fe6f3 |
| urgent edge | 8 | 9 | 2 | 69.17µs | Holds, key audited | 3353fe6f3 |

Queue has no merges; RefuseFull supplies the merging children baseline.
