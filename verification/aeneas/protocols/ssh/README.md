Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `verification/aeneas/protocols/FictionetProtocols.lean`.
Run `lake build` in `verification/aeneas/protocols` after regeneration.
