Regenerate this crate's translation from the repository root with
`cargo xtask aeneas core-examples`, then run `lake build` in this directory.
The translation is `core-examples/verification/FictionetCoreExamples.lean`; it imports `FictionetCore`
for the core items it names.

- `ExampleSpec.lean`, `Example.lean`: `stack_refines` applied twice, to a
  stack of three layers of small machines translated from
  `core-examples/src/stack.rs`. `three_layers_hold_evens` and
  `three_idle_step_rests` are about that translated stack.
- `PoolExample.lean`: the example engine of `core-examples/src/pool.rs`, whose
  connections own the buffers they were opened with. `open_close`: over any
  pool with the laws of `PoolProofs.Laws`, a connection opened on two buffers
  and closed hands back exactly those buffers.
- `LinesExample.lean`, `LivenessExample.lean`, `AnswersWorked.lean`: the
  `Line` under a `Keep` read in place, the liveness of the three-layer stack,
  and worked examples of `Answers` on the example spec.
