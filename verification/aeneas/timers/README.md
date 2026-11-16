Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `verification/aeneas/core/FictionetCore.lean`.
Run `lake build` in this directory after regeneration.

Timer proofs live in `verification/aeneas/core/Proofs.lean`; this package
builds the same whole-core translation.
