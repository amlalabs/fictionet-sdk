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

- `Machine.lean`: what a machine's spec is (`Spec`, its `Laws`) and the spec
  of a lower and an upper machine stepped together (`Spec.over`). Reads no
  translation.
- `Settle.lean`: what it means for a translated machine to refine its spec
  (`Refines`), and `settle_refines`: two machines stepped by `settle` refine
  the pair's spec when what the lower guarantees is what the upper assumes.
- `ExampleSpec.lean`, `Example.lean`: that theorem applied to two small
  machines translated from `core/src/settle/example.rs`.

The timers and the entropy stream have no proofs yet.
