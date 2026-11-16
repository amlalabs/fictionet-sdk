# Fictionet

Fictionet is a network simulation framework. Think of it like a sandbox, but for the internet.

This repository holds its crates:

- `buf` provides seeded random streams.
- `core` provides machines, `Over`, `Each`, `Either`, `Then`, the allocator,
  and the driver.
- `crypto` provides cryptographic traits and TLS and QUIC key schedules.
- `derive` provides the `Fork` derive.
- `codec` provides `Parse`, `Emit`, and `layout!`.
- `protocols` provides protocol parsers and encoders.
- `smoltcp` provides the network stack.
- `engines` provides the protocol engines.
- `tokio` provides tasks, timers and tokio-shaped sockets for async code in a
  world.
- `axum` serves axum and tower services over the HTTP/1 engine.

The Rust toolchain is pinned in `rust-toolchain.toml`.
See [CONTRIBUTING.md](CONTRIBUTING.md) for checks and
[SECURITY.md](SECURITY.md) to report security problems.
