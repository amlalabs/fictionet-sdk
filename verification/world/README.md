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
| `wake_at_refuses_a_time_not_after_now_and_keeps_the_earliest` | for any time now and any two wake times asked for in one step, `Env::wake_at` refuses each that is not later than now, naming it and now, accepts each that is, and the step's wake is the earlier of those it accepted | Passed: 4.8 s, 165 MiB in the solver |
| `one_step_of_one_proc_keeps_the_step_guarantee` | one proc, which asks for any wake time or none and is done or not, stepped once at any time: `World::step` returns `Ok`, nothing is ready, the deadline is none or later than the time of the step, a proc that was done has retired, and otherwise the deadline is the time it asked for if that was later | Passed: 25.6 s, 414 MiB in the solver |
| `a_wait_for_room_holds_back_every_charge_through_its_node` | a proc that holds 3 bytes of a node of 4 and is refused 2 more waits in the node's line, and any charge, of any size, by a second proc whose own node is under that node is refused | Passed: 11.9 s, 295 MiB in the solver |
| `a_wait_for_room_holds_back_no_charge_through_other_nodes` | with the same wait, any charge by a second proc whose own node is under the root alone goes through exactly when it fits there | Passed: 12.0 s, 281 MiB in the solver |
| `a_charge_that_could_never_fit_holds_back_nothing` | a proc refused 5 bytes in a node of 4, which could never fit, stands in no line, and any charge by a second proc under that node goes through exactly when it fits beside the 3 bytes held | Passed: 10.1 s, 259 MiB in the solver |

Under Kani each of the core's containers is an array, and its number of
places is its proof size, declared with the container in
`src/world/core.rs`. The sizes are shared by every harness, and the
largest harness sets them: the room harnesses' two procs and four budget
nodes (the root, the limited node and each proc's own), one place a proc
in the lines for room, and one of each thing no harness makes (links,
packets queued at an end, attachments, asks, procs spawned in a step).
Sizes that differ by harness would need a size parameter on the core's
type, or a second switch beside the one in `buf/src/store.rs`. A harness
that needs more fails when a container fills, and raises the size there.
Before the sizes, every container had five places, mostly empty, and the
step harness took 66 s with 7.1 GiB in the solver; at one proc and two
nodes it took 8.4 s with 392 MiB.

The room harnesses fix the node's limit and what the waiter holds, and
leave the second proc's charge to the solver. With the limit, the bytes
held and the second proc's place left to the solver too, one harness ran
past five minutes in symbolic execution and was stopped.

There is no harness on the wake set: a proc's wake is a field of its slot,
so a proc has one wake at most, and a retired proc, which has no slot,
has none.

## In the explorer

Orderings are checked by `fictionet-explore` on the real `World<S, P>`,
with the world itself, its times taken relative to its clock and its ids
relative to what they name, as the key of a state. Run them with
`cargo xtask explore world-core world-edge`.

| Exploration | Claim | Controls | Status |
| --- | --- | --- | --- |
| `world-core` | A world of a pinger and a ponger on a link with room for one packet, a napper, an asker, two allocators that share a node with room for one and give their bytes back before they end, a proc that is done while its child waits to read, and a reader that makes an inbox with room for one packet, spawns two posters to it and reads both after a nap, stepped one proc at a time, with time moved to the deadline or one or two milliseconds past it and the ask answered at any turn. On every state: once the ready queue is empty the deadline is none or later than now (StepPost); a proc waiting to read an end with a packet, or a closed link, is ready, and so is the oldest poster to an inbox once its packet fits there (NoLostWake); a fired wake is out of its slot and is delivered before time moves again (WakeOnce); no wait, post or ask names a retired proc (NoStale); a proc waiting for room that fits is ready (RoomFits). On the graph: no cycle keeps the clock still, and no state with procs left has nothing to do (TimeMoves). | a proc that declares nothing (deadlock); a proc that goes again for nothing, one that also arms a wake on every step, and one that also spawns a child on every step (each a cycle with the clock still); two procs that each wait for the other (deadlock); a lab that moves time with procs ready (WakeOnce); an allocator that sleeps and retries (RoomFits) | Holds: 196 states, 241 transitions, 4 ms. Each control finds what it names. |
| `world-edge` | Two attachments of four frames each, through devices, lanes, the core's `Edge` and a world that echoes them, paid by nodes with room for one frame. On every state: each attachment's frames reach the world and come back in order (InOrder); every frame sent is in its device, a lane, the adapter, the world or back in its sandbox, once (NoLoss); a device and its ingress lane hold no more than the lane, and the world no more than the paying node (Bounded). | an adapter with one shared queue that puts a refused frame at the back and goes on (InOrder); a device that pulls into a full lane (Bounded) | Holds: 2,410 states, 6,803 transitions, 285 ms. Each control finds what it names. |
