# Tools

| Folder | What it is |
|---|---|
| `xtask` | The build tool, `cargo xtask`. `cargo xtask --help` lists its commands. |
| `difftest` | Tests of the stack against Linux, smoltcp and others. See its [README](difftest/README.md). |
| `bench` | Benchmarks: `net` compares the speed with smoltcp and lwIP, `size` the size, `checksum` the Internet checksum. |
| `lean` | Checks on the proofs themselves: `acceptance` on what a main theorem may say, `required` with the list of main theorems, `lint` and `envlint`. |

To run the stack's benchmarks:

```sh
cargo bench -p fictionet-net-bench
```
