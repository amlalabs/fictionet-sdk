Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.

This library uses `verification/aeneas/protocols/FictionetProtocols.lean`. That
file holds only protocols items; it imports `FictionetCore` from `../core` and
`FictionetCodec` from `../codec`, so the codec functions the protocols call
are the ones the codec proofs are about.
Run `lake build` in this directory after regeneration.
