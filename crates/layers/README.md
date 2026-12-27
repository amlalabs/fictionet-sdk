# Layers

The four layers of Fictionet's fused network stack, each written with no I/O
over the boundary records in `crates/interfaces/` and joined by `crates/base/core`'s
`Chain` and `Pair`.

| Folder | Package | Role |
|---|---|---|
| `crates/layers/link` | `fictionet-layer-link` | Ethernet with ARP and IPv6 Neighbor Discovery, or a bare IP link |
| `crates/layers/ip` | `fictionet-layer-ip` | IPv4 and IPv6 host layer with ICMP and fragment reassembly |
| `crates/layers/udp` | `fictionet-layer-udp` | UDP datagram sockets over IP |
| `crates/layers/tcp` | `fictionet-layer-tcp` | TCP host connections between IP and sockets |

Each layer has:

- `src/` and `tests/`: the Rust layer and its tests (`crates/layers/tcp/benches/` also holds TCP benchmarks).
- `verification/`: its Aeneas translation (`verification/generated/`) and Lean refinement proofs against the layer's RFC reading.
- `verification/rfc-form/`: the Lean package reading the matching spec under `rfc/` as a `crates/base/core` `Rfc`.

## Commands

```bash
cargo test -p fictionet-layer-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas layer-<name>
CARGO_TARGET_DIR=<dir> cargo xtask verify
```
