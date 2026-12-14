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
| `net/` | The host API (`fictionet-net`: `Interface`, a socket set of TCP and UDP tables on caller memory sized at run time, typed handles, `Device`, `poll`) over `stack/`, with integration tests and verification (its benchmarks are in `tools/bench/net`). | [`net/README.md`](net/README.md) |
| `wire/` | Simulated network between hosts (`fictionet-network`): ports, links with delay and queue limits, longest-prefix routes, and refinement proofs. | [`wire/README.md`](wire/README.md) |
| `fictionet/` | Umbrella crate (`fictionet`) re-exporting core, codec, crypto, SIMD, packet pool, protocol modules, and `net` behind one name. | — |
| `rfc/` | Formal Lean 4 RFC specifications (39 libraries of the Lean package) and unmodified vendored RFC and Internet-Draft texts in `rfc/texts/`. | [`rfc/README.md`](rfc/README.md) |
| `tools/` | Build and verification driver (`tools/xtask`), differential test harness (`tools/difftest`), benchmark helpers (`tools/bench/`), and Lean checking tools (`tools/lean/`). | [`tools/README.md`](tools/README.md) |
| `docs/` | How the proofs of every package are laid out and written. | [`docs/README.md`](docs/README.md) |

## Toolchains and commands

The Rust toolchain is pinned in `rust-toolchain.toml` (workspace manifest in
`Cargo.toml`). The Lean 4 toolchain is pinned in `lean-toolchain`; `lakefile.lean` is the
one Lean package, with one library per tree of Lean files.

```bash
# The one check: every check of the workspace, all at once (see CONTRIBUTING.md)
CARGO_TARGET_DIR=<dir> cargo xtask verify

# The one way to land: rebase onto rel/main-candidate, verify, move
# rel/main-candidate and main
cargo xtask land

# While working: one Lean library or module, one crate's tests
lake build <library>
lake build +<Module>
cargo test -p <package>

# Set RFC acceptance pins again, for a reason that fits what changed
cargo xtask update-pin <theorem|library>... --reason <ruling:#N|refactor|native>

# Regenerate the Rust-to-Lean translations after a Rust change
CARGO_TARGET_DIR=<dir> cargo xtask aeneas [<crate>...]
```

See [CONTRIBUTING.md](CONTRIBUTING.md) for lint, style, and verification rules,
and [SECURITY.md](SECURITY.md) to report security problems.
