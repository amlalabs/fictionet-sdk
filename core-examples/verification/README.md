Regenerate this crate's translation from the repository root with
`cargo xtask aeneas core-examples`, then run `lake build` in this directory.
The translation is `core-examples/verification/FictionetCoreExamples.lean`; it imports `FictionetCore`
for the core items it names.

- `PoolExample.lean`: the example engine of `core-examples/src/pool.rs`, whose
  connections own the buffers they were opened with. `open_close`: over any
  pool with the laws of `PoolProofs.Laws`, a connection opened on two buffers
  and closed hands back exactly those buffers.
