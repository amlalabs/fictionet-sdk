# Fictionet

Fictionet is a Rust library of state machines and protocol codecs.

- `buf` provides seeded random streams.
- `core` provides machines, `Over`, `Each`, `Either`, `Then`, the allocator,
  and the driver.
- `crypto` provides cryptographic traits and TLS and QUIC key schedules.
- `derive` provides the `Fork` derive.
- `codec` provides `Parse`, `Emit`, and `layout!`.
- `protocols` provides protocol parsers and encoders.
- `smoltcp` provides the network stack.

The Rust toolchain is pinned in `rust-toolchain.toml`.
See [CONTRIBUTING.md](CONTRIBUTING.md) for checks and
[SECURITY.md](SECURITY.md) to report security problems.
