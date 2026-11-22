# Fictionet

Fictionet is a network simulation framework. Think of it like a sandbox, but for the internet.

This repository holds its crates:

- `buf` provides seeded random streams.
- `core` provides the layer joins, addresses, pieces, and time.
- `crypto` provides cryptographic traits and TLS and QUIC key schedules.
- `codec` provides `Parse`, `Emit`, `layout!`, and the byte machines (`SM`, `Source`).
- `protocols` provides protocol parsers and encoders.
- `smoltcp` provides the network stack.

The Rust toolchain is pinned in `rust-toolchain.toml`.
See [CONTRIBUTING.md](CONTRIBUTING.md) for checks and
[SECURITY.md](SECURITY.md) to report security problems.
