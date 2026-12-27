# Engines

Eight protocol state machines with no I/O, each a Rust crate (`src/`,
`tests/`, `benches/`). Three of them, DHCP, DNS and HTTP/1, also have a Lean
verification package under `verification/`: the Aeneas translation of the
crate and its proofs. The other five are not translated yet.

| Folder | Package | Role |
|---|---|---|
| `crates/engines/dhcp` | `fictionet-engine-dhcp` | DHCP client state machine for one interface |
| `crates/engines/dns` | `fictionet-engine-dns` | DNS stub resolver and primary server over UDP and TCP |
| `crates/engines/http1` | `fictionet-engine-http1` | HTTP/1 client or server connection over a byte stream |
| `crates/engines/http2` | `fictionet-engine-http2` | HTTP/2 client or server connection over a byte stream |
| `crates/engines/http3` | `fictionet-engine-http3` | HTTP/3 endpoint over a QUIC stream provider |
| `crates/engines/modbus` | `fictionet-engine-modbus` | Modbus TCP connection and transaction state |
| `crates/engines/mptcp` | `fictionet-engine-mptcp` | Multipath TCP mapping checks and subflow binding |
| `crates/engines/ssh` | `fictionet-engine-ssh` | SSH server transport, user authentication, and connection layers |

## Commands

A translated crate (DHCP, DNS, HTTP/1) translates to
`crates/engines/<name>/verification/generated/FictionetEngine<Name>.lean`:

```bash
cargo test -p fictionet-engine-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas engine-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas --check engine-<name>
CARGO_TARGET_DIR=<dir> cargo xtask verify
```

Use `cargo xtask aeneas --check` to regenerate in a temporary directory and
reject differences. `cargo xtask aeneas --help` documents the tool paths and
environment variables. Every translator takes the shared translation lock.
Run `lake build` in `crates/engines/<name>/verification/` after regeneration.
