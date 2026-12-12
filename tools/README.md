# Tools

Build, verification, differential testing, and benchmarking tools for the
workspace.

| Folder | Package / tool | Role |
|---|---|---|
| `tools/xtask` | `xtask` | Workspace driver aliased as `cargo xtask` in `.cargo/config.toml`: `aeneas`, `verify`, `design`, `land`, `update-pin`, `rfc-quotes`, `lemmas`, `lint`, `difftest`, and `counted`. Each library's release theorems live in `tools/lean/required/Required/<Lib>.lean`. |
| `tools/difftest` | `fictionet-difftest` | Differential tests of Fictionet's stack against Linux in QEMU, smoltcp, and optional lwIP and FreeRTOS-Plus-TCP builds, plus the guest init crate in `tools/difftest/guest` (`fictionet-difftest-guest`). See [`difftest/README.md`](difftest/README.md). |
| `tools/bench/support` | `fictionet-bench-support` | Shared benchmark harness: divan runner, allocation counting (`Bench::steady_state`), and instruction counting. |
| `tools/bench/checksum` | `fictionet-checksum-bench` | Internet checksum benchmarks against C, smoltcp, and Fuchsia references. |
| `tools/bench/net` | `fictionet-net-bench` | `fictionet-net` benchmarks against smoltcp and, with `bench-lwip`, lwIP. |
| `tools/lean/` | Lean tooling | Lean libraries and helpers: `acceptance` (`#rfc_acceptance`, `#rfc_coverage`, `#stack_shape`, `#rests_on_foundations`), `required` (each library's release theorems), `lemmas`, and `requirements`. |

## Commands

```bash
cargo xtask --help
CARGO_TARGET_DIR=<dir> cargo xtask verify
cargo xtask land
cargo xtask update-pin <theorem|library>... --reason <ruling:#N|refactor|native>
cargo xtask difftest --sim-only
```
