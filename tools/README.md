# Tools

Build, verification, differential testing, and benchmarking tools for the
workspace.

| Folder | Package / tool | Role |
|---|---|---|
| `tools/xtask` | `xtask` | Workspace driver aliased as `cargo xtask` in `.cargo/config.toml`: `aeneas`, `verify`, `mutants` ([`xtask/mutants/README.md`](xtask/mutants/README.md)), `rfc-quotes`, `review-doc`, `lemmas`, `difftest`, and `clause-traces`. Required theorems live in `tools/xtask/required-theorems.txt`. |
| `tools/difftest` | `fictionet-difftest` | Differential tests of Fictionet's stack against Linux in QEMU, smoltcp, and optional lwIP and FreeRTOS-Plus-TCP builds, plus the guest init crate in `tools/difftest/guest` (`fictionet-difftest-guest`). See [`difftest/README.md`](difftest/README.md). |
| `tools/bench/support` | `fictionet-bench-support` | Shared benchmark harness: divan runner, allocation counting (`Bench::steady_state`), and instruction counting. |
| `tools/bench/checksum` | `fictionet-checksum-bench` | Internet checksum benchmarks against C, smoltcp, and Fuchsia references. |
| `tools/lean/` | Lean tooling | Lean packages and helpers: `acceptance` (`#rfc_acceptance`, `#rfc_coverage`, `#stack_shape`), `axioms`, `lemmas`, `mutants`, `requirements`, and `review-doc`. |
| `tools/repo-move/` | `move.py` | Layout migration script and TSV move tables (`crates.tsv`, `packages.tsv`, `paths.tsv`). |

## Commands

```bash
cargo xtask --help
cargo xtask verify xtask
cargo xtask difftest --sim-only
```
