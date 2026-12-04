# Fictionet SDK

Rust network stack, protocol crates, and Lean 4 specifications and proofs.

## Repository layout

| Folder | What lives here | Details |
|---|---|---|
| `base/` | Foundation crates: core state machines and layer joins (`fictionet-core`), codecs (`fictionet-codec`), cryptography and KDFs (`fictionet-crypto`, `fictionet-kdf`), packet pool (`fictionet-packet-pool`), provable zerocopy (`fictionet-pz`), byte-lane SIMD (`fictionet-simd`), and core examples (`fictionet-core-examples`). | [`base/README.md`](base/README.md) |
| `protocols/` | Twenty-six `no_std` wire-format parser and encoder crates with no I/O, each with its Lean verification folder. | [`protocols/README.md`](protocols/README.md) |
| `interfaces/` | Seven boundary crates holding the records neighboring layers and engines exchange, with their Lean translations. | [`interfaces/README.md`](interfaces/README.md) |
| `layers/` | Four fused-stack network layers: link (`fictionet-layer-link`), IP (`fictionet-layer-ip`), UDP (`fictionet-layer-udp`), and TCP (`fictionet-layer-tcp`), each with its Lean RFC reading and proofs. | [`layers/README.md`](layers/README.md) |
| `engines/` | Eight protocol state machines with no I/O: DHCP, DNS, HTTP/1, HTTP/2, HTTP/3, Modbus, MPTCP, and SSH. | [`engines/README.md`](engines/README.md) |
| `stack/` | Aeneas-translatable fused TCP/IP/UDP/link stack core (`fictionet-stack`), with benchmarks, tests, and stack-level proofs. | [`stack/README.md`](stack/README.md) |
| `net/` | smoltcp-shaped facade (`fictionet-net`: `Interface`, `SocketSet`, TCP and UDP sockets, `Device`, `poll`) over `stack/`, with integration tests, benchmarks, and verification. | — |
| `wire/` | Simulated network between hosts (`fictionet-network`): ports, links with delay and queue limits, longest-prefix routes, and refinement proofs. | [`wire/README.md`](wire/README.md) |
| `fictionet/` | Umbrella crate (`fictionet`) re-exporting core, codec, crypto, SIMD, packet pool, protocol modules, and `net` behind one name. | — |
| `rfc/` | Formal Lean 4 RFC specifications (39 libraries of the Lean package) and unmodified vendored RFC and Internet-Draft texts in `rfc/texts/`. | [`rfc/README.md`](rfc/README.md) |
| `tools/` | Build and verification driver (`tools/xtask`), differential test harness (`tools/difftest`), benchmark helpers (`tools/bench/`), Lean checking tools (`tools/lean/`), and the layout move script (`tools/repo-move/`). | [`tools/README.md`](tools/README.md) |
| `docs/` | Design notes under `docs/design/`. | [`docs/README.md`](docs/README.md) |

## Toolchains and commands

The Rust toolchain is pinned in `rust-toolchain.toml` (workspace manifest in
`Cargo.toml`). The Lean 4 toolchain is pinned in `lean-toolchain`; `lakefile.lean` is the
one Lean package, with one library per tree of Lean files.

```bash
# Rust tests, lints, formatting, and docs
cargo test --workspace
cargo test -p <package> --all-features
cargo clippy -p <package> --all-features --all-targets -- -D warnings
cargo fmt --check
cargo doc -p <package> --no-deps

# Lean workspace build
lake build

# Rust-to-Lean translation and full verification gate (requires CARGO_TARGET_DIR)
CARGO_TARGET_DIR=<dir> cargo xtask aeneas [--check] [<crate>...]
CARGO_TARGET_DIR=<dir> cargo xtask verify [<target>...]

# Check RFC quotes in Lean specs against rfc/texts/
cargo xtask rfc-quotes

# Differential tests of the TCP/IP stack (in-process; drop --sim-only to include Linux in QEMU)
cargo xtask difftest --sim-only
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for lint, style, and verification rules,
and [SECURITY.md](SECURITY.md) to report security problems.
