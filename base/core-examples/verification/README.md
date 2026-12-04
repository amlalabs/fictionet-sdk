Regenerate this crate's translation from the repository root with
`cargo xtask aeneas core-examples`, then run `lake build` in this directory.
The translation is `base/core-examples/verification/generated/FictionetCoreExamples.lean`; it imports `FictionetCore`
for the core items it names.

- `PoolExample.lean`: the example engine of `base/core-examples/src/pool.rs`, whose
  connections own the buffers they were opened with. `open_close`: over any
  pool with the laws of `PoolProofs.Laws`, a connection opened on two buffers
  and closed hands back exactly those buffers.
- `DiscardExample.lean`: RFC 863's Discard service of
  `base/core-examples/src/discard.rs` as a layer, whose top theorem
  (`discard_meets_rfc`) has the shape `#stack_shape` accepts.
- `QuietStackExample.lean`: the four-layer stack of
  `base/core-examples/src/quiet_stack.rs`, `Chain<Discard, Chain<Middle,
  Pair<Top, Top>>>`, built by one constructor. `quiet_stack_meets_rfc`: it
  meets the stack form `Machines.Calls.StackMeetsRfc` from the state its
  constructor builds, on every port it accepts.
- `CoreExamplesAcceptance.lean`: `#stack_shape` on both top theorems, and on variants
  that break one rule each.
