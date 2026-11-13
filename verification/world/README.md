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
| `wake_at_refuses_a_time_not_after_now_and_keeps_the_earliest` | for any time now and any two wake times asked for in one step, `Env::wake_at` refuses each that is not later than now, naming it and now, accepts each that is, and the step's wake is the earlier of those it accepted | Passed: 1.5 s, 140 MiB in the solver |
| `one_step_of_one_proc_keeps_the_step_guarantee` | one proc, which asks for any wake time or none and is done or not, stepped once at any time: `World::step` returns `Ok`, nothing is ready, the deadline is none or later than the time of the step, a proc that was done has retired, and otherwise the deadline is the time it asked for if that was later | Passed: 9.9 s, 380 MiB in the solver |

Under Kani each of the core's containers is an array, and its number of
places is its proof size, declared with the container in
`src/world/core.rs`: one proc, the root and that proc's own budget node,
and one of each thing the harnesses do not make (links, packets queued at
an end, attachments, asks, procs spawned in a step). A harness that needs
more fails when a container fills, and raises the size there. Before the
sizes, every container had five places, mostly empty, and the step
harness took 66 s with 7.1 GiB in the solver.

There is no harness on the wake set: a proc's wake is a field of its slot,
so a proc has one wake at most, and a retired proc, which has no slot,
has none.
