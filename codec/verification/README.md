Regenerate the whole source translations from the repository root:

```bash
cargo xtask aeneas
```

Use `cargo xtask aeneas --check` to regenerate beside the build output and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator runs detached under the shared lock.
Each successful crate is updated or checked even when another crate fails;
any failure makes the command exit nonzero and identifies the crate, tool,
and first diagnostic with its source span when the tool supplies one.
Only bounded log tails remain under `CARGO_TARGET_DIR`.

This library uses `codec/verification/FictionetCodec.lean`. That file holds
only codec items; it imports `FictionetCore` from `core/verification` for the core
items it names, so core is defined once.
Run `lake build` in this directory after regeneration. Before a merge, run
`cargo xtask verify codec`: it checks the translation, then builds this package
and every Lean package that requires it.
