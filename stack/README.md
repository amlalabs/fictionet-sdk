# Stack

The `fictionet-stack` crate: Fictionet's Aeneas-translatable fused
TCP/IP/UDP/link stack core over `layers/link`, `layers/ip`, `layers/udp`,
and `layers/tcp`.

## Layout

- `stack/src/`: `lib.rs` (stack core, configuration, monotonic millisecond clock watermark), `facade.rs`, `tx.rs` (transmit planning and emission), and `compose.rs` (compile-fail doctests for layer ordering).
- `stack/tests/`: `swap.rs` (layer swap tests).
- `stack/benches/`: `direct.rs` (direct fused-stack benchmarks).
- `stack/verification/`: Aeneas translation (`generated/`), stack clock and headline join proofs (`StackClock.lean`, `StackDifftest.lean`, `StackHeadlineJoin.lean`, `StackHeadlineJoinCore.lean`), `StackAcceptance.lean` (the RFC acceptance test), and stack consequence statements (`consequences/`).

## Commands

```bash
cargo test -p fictionet-stack
cargo bench -p fictionet-stack
CARGO_TARGET_DIR=<dir> cargo xtask aeneas stack
CARGO_TARGET_DIR=<dir> cargo xtask verify stack
```
