# Contributing

Issues and pull requests are welcome. For a large change, open an issue first.
Report security problems privately as described in [SECURITY.md](SECURITY.md).

Use the Rust toolchain pinned in `rust-toolchain.toml`.
Run tests with `cargo test -p <package> --all-features` and lint with
`cargo clippy -p <package> --all-features --all-targets -- -D warnings`.
Format with `cargo fmt -p <package>`.
Build a package's documentation with `cargo doc -p <package> --no-deps`.
