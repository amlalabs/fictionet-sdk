# Contributing

Issues and pull requests are welcome. For a large change, open an issue first.
Report security problems privately as described in [SECURITY.md](SECURITY.md).

Use the Rust toolchain pinned in `rust-toolchain.toml`.
Run tests with `cargo test -p <package> --all-features` and lint with
`cargo clippy -p <package> --all-features --all-targets -- -D warnings`.
Format with `cargo fmt -p <package>`.
Build a package's documentation with `cargo doc -p <package> --no-deps`.

## Lints

Every crate takes the workspace lints with `[lints] workspace = true` in its
`Cargo.toml`: clippy's `all`, `pedantic` and `nursery` groups, documentation
on every public item, and no unsafe code. `clippy.toml` limits a function to
70 lines and seven arguments. A function that needs more is split into named
steps, or its arguments become a struct.

A crate that Aeneas translates may allow, in one block at the top of its
`lib.rs`, a lint whose fix Aeneas cannot translate (`?` on an `Option`, say,
which becomes an axiom). Each one says which Aeneas limit it works around.
Allow nothing else.

## Style

A quantity carries its unit in its name: `timeout_ms`, `size_bytes`,
`capacity_segments`. A limit puts its qualifier last: `window_bytes_max`,
`retries_min`. Names then sort with the quantity they limit, and a mix of
units shows at the call.

Per-packet and per-record work allocates nothing: buffers come from the
constructor. A benchmark of such an operation calls
`Bench::steady_state`, which fails it when a call after the first allocates.
