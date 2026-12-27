# Wire

The `fictionet-network` crate: the simulated network between a world's hosts.
Hosts attach at ports on links with per-link delay and queue room, and the
network forwards whole IP packets by longest-prefix IPv4/IPv6 routes with
caller-supplied memory and no allocation.

## Layout

- `crates/wire/src/`: `lib.rs` (`Network`, `Memory`, `Tables`, `Delivery`, `Dropped`), `header.rs`, `heap.rs`, `lookup.rs`, `setup.rs`, and `tests.rs`.
- `crates/wire/verification/`: Aeneas translation (`generated/FictionetNetwork.lean`), network specification (`spec/`), and refinement proofs. See [`verification/README.md`](verification/README.md).

## Commands

```bash
cargo test -p fictionet-network
CARGO_TARGET_DIR=<dir> cargo xtask aeneas network
CARGO_TARGET_DIR=<dir> cargo xtask verify
```
