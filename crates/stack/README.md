# Stack

The `fictionet-stack` crate: Fictionet's Aeneas-translatable fused
TCP/IP/UDP/link stack core over `crates/layers/link`, `crates/layers/ip`, `crates/layers/udp`,
and `crates/layers/tcp`. See the [Fictionet SDK README](https://github.com/amlalabs/fictionet-sdk/blob/main/README.md) for the overall architecture.

## Configuring arena sizes

The default `Stack` type has reassembly and ICMP message arenas sized for a
1500-octet IP MTU. To choose a different IP MTU at compile time, use the
capacity helpers to define a stack type:

```rust
use fictionet_stack::{Stack, message_arena, reassembly_arena};

type StandardStack = Stack;
const IP_MTU: usize = 9000;
type LargerStack = Stack<{ reassembly_arena(IP_MTU) }, { message_arena(IP_MTU) }>;
```

Use `StandardStack::new` or `LargerStack::new` with the desired IP MTU and
the other constructor arguments. The direct stack constructor returns
`None` if the requested MTU exceeds the arena capacity or the underlying
layers reject the configuration. `arena_mtu` reports the MTU supported by
the two arena sizes. These sizes are compile-time choices, not buffers
that grow at runtime.

## Layout

- `crates/stack/src/`: `lib.rs` (stack core, configuration, monotonic millisecond clock watermark), `facade.rs`, `tx.rs` (transmit planning and emission), and `compose.rs` (compile-fail doctests for layer ordering).
- `crates/stack/tests/`: `swap.rs` (layer swap tests).
- `crates/stack/benches/`: `direct.rs` (direct fused-stack benchmarks).
- `crates/stack/verification/`: Aeneas translation (`generated/`), stack proofs (`StackProofs/`), `StackAcceptance.lean` (the RFC acceptance test), and stack consequence statements (`consequences/`).
- `crates/stack/verification/counted.roots`: translated entrances used by the counted generator.
- `crates/stack/verification/counted/`: generated counted twins and erasure lemmas; regenerate rather than edit.
- `crates/stack/verification/work/`: authored work bounds and traversal round bounds. See the [proof guide](https://github.com/amlalabs/fictionet-sdk/blob/main/docs/proofs.md) for the cost model and proof conventions.

## Commands

```bash
cargo test -p fictionet-stack
cargo bench -p fictionet-stack
CARGO_TARGET_DIR=<dir> cargo xtask aeneas stack
CARGO_TARGET_DIR=<dir> cargo xtask counted --check
lake build --wfail stackWork
CARGO_TARGET_DIR=<dir> cargo xtask verify
```
