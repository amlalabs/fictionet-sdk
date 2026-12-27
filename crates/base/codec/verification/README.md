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

This library uses `crates/base/codec/verification/generated/FictionetCodec.lean`. That file holds
only codec items; it imports `FictionetCore` from `crates/base/core/verification` for the core
items it names, so core is defined once.
Run `lake build codec` at the root after regeneration. Before a merge, run
`CARGO_TARGET_DIR=<dir> cargo xtask verify` at the root: every check of the
workspace, this library's included.

`CodecMeaning/` states what each parser and emitter reads and writes in the
wire prelude's terms. `CodecRfc/` holds codec's top theorems, each a
translated function against the wire prelude (`prelude/`, the RFC spec every
`rfc/` package builds on): the Internet checksum of RFC 1071, unsigned
numbers in either byte order, and spans. `CodecAcceptance.lean` checks them with
core's RFC acceptance test (`crates/base/core/verification/README.md`, "The RFC
acceptance test"). The SIMD checksum's proof needs the SIMD spec, so it is a
package of its own, `checksum-simd/`, and no package that requires codec
depends on that spec.
