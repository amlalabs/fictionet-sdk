Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `core/verification/FictionetCore.lean`.
Run `lake build` in this directory after regeneration. Before a merge, run
`cargo xtask verify core`: it checks the translation, then builds this package
and every Lean package that requires it.

The proofs establish ordered machine transfer and backpressure, timer-list
ordering and cancellation, and exact entropy consumption, splitting and forks.
They use the generated trait implementations and explicit dependency laws.
Heap timer laws, cryptographic security, and termination of rejection sampling
are not proved.
