Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

Each engine's Lean lives in `engines/<name>/verification` and uses `FictionetEngines.lean`.
Run `lake build` in an engine's `verification` folder after regeneration.
