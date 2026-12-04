# Layers

The four layers of Fictionet's fused network stack, each written with no I/O
over the boundary records in `interfaces/` and joined by `base/core`'s
`Chain` and `Pair`.

| Folder | Package | Role |
|---|---|---|
| `layers/link` | `fictionet-layer-link` | Ethernet with ARP and IPv6 Neighbor Discovery, or a bare IP link |
| `layers/ip` | `fictionet-layer-ip` | IPv4 and IPv6 host layer with ICMP and fragment reassembly |
| `layers/udp` | `fictionet-layer-udp` | UDP datagram sockets over IP |
| `layers/tcp` | `fictionet-layer-tcp` | TCP host connections between IP and sockets (`layers/tcp/trace-derive` provides `fictionet-layer-tcp-trace-derive` for the `trace` feature) |

Each layer has:

- `src/` and `tests/`: the Rust layer and its tests (`layers/tcp/benches/` also holds TCP benchmarks).
- `verification/`: its Aeneas translation (`verification/generated/`) and Lean refinement proofs against the layer's RFC reading.
- `verification/rfc-form/`: the Lean package reading the matching spec under `rfc/` as a `base/core` `Rfc`.

## Commands

```bash
cargo test -p fictionet-layer-<name>
CARGO_TARGET_DIR=<dir> cargo xtask aeneas layer-<name>
CARGO_TARGET_DIR=<dir> cargo xtask verify layer-<name>
```
