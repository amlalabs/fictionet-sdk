# difftest

Runs the stack against other TCP/IP stacks on the same scenarios and compares
what each one does. smoltcp takes part in every scenario, so a failure that only
Fictionet shows is Fictionet's.

```sh
cargo xtask difftest --sim-only      # in this process only, under a minute
cargo xtask difftest                 # everything, about 4 minutes
cargo xtask difftest --part tcp --only duplex --verbose
```

Run `rustup target add x86_64-unknown-linux-musl` first. Without it the first
command prints build errors for the Linux program, which it does not need, and goes
on. The other two run Linux in a virtual machine and need `qemu-system-x86_64`,
`/dev/kvm` and your own kernel's image (`--kernel FILE` names
another). The virtual machine is joined only to the test: your machine's network
is not touched, and no special rights are needed.

A column such as `ours>smol` names the stack under test, then its peer. Many
rows of `smol>ours` fail: those are smoltcp's failures. The command itself fails
only when a row with Fictionet under test does.

## The parts (`--part`)

| Part | What it tries |
|---|---|
| `tcp` | Whole connections: opening, bulk data with loss and reordering, shut windows, closing, resets, timers |
| `probes` | Single crafted segments, each with the answer the RFC asks for |
| `send` | What the stack sends to a difficult receiver: small segments, lost and partial answers, a window that shrinks |
| `configs` | Every setting of a socket, in combination (`--every-setting` for all of them against Linux) |
| `net` | UDP, ping, fragments, ARP and neighbor discovery, the DHCP and DNS clients |
| `router` | The router beside Linux as a router, on the same packets |
| `dst` | Random scenarios from a seed, not run by default |
| `long` | Two hosts for 3 to 30 simulated minutes, not run by default |

A failed run prints its frames and leaves a capture in `target/difftest/pcap/`.
`src/monitor.rs` has the rules checked on each frame, and `src/dst/judge.rs`
those on each random scenario.

## Random scenarios

```sh
cargo xtask difftest --sim-only --part dst --seeds 1000
cargo xtask difftest --sim-only --part dst --seed 441 --seeds 1 --verbose
```

A seed gives the same run each time. `--shrink` makes the first failing scenario
of each kind as small as it can. Against Linux, `--linux-jobs N` runs N
virtual machines at once, `--linux-fresh` starts one for every seed, and
`--linux-setup "cc=bbr sack=0"` sets Linux up by hand.

## Other stacks

Each is a feature of `fictionet-difftest`, off by default:

| Feature | Stack | Set |
|---|---|---|
| `smoltcp-main` | smoltcp's main branch, in place of 0.14 | |
| `lwip` | lwIP, commit `a33328d0ee` | `LWIP_SRC` |
| `freertos` | FreeRTOS-Plus-TCP 4.4.2 on kernel 11.1.0 | `FREERTOS_TCP_SRC`, `FREERTOS_KERNEL_SRC` |
| `gvisor` | gVisor's network stack, needs Go 1.27.3 or later | |
| `rattle` | [rattle-network](https://github.com/roflcopterpanda/rattle-network) 0.3.0, built by you | `RATTLE_NETWORK_DIR` |
| `formal-tcpip` | [Formal-TCPIP](https://github.com/briliant-ben/Formal-TCPIP), commit `c712455af280` | `FORMAL_TCPIP_SRC` |

```sh
LWIP_SRC=/path/to/lwip cargo run --release -p fictionet-difftest \
    --features lwip --bin difftest -- --sim-only
```

`rattle` and `formal-tcpip` run other people's native code in this process. Run
them as a user without rights, with no network and no secrets in reach.

### Formal-TCPIP

It is compiled from the source tree that `FORMAL_TCPIP_SRC` names. None of its
code is in this repository.

```sh
FORMAL_TCPIP_SRC=/path/to/Formal-TCPIP cargo run --release -p fictionet-difftest \
    --features formal-tcpip --bin difftest -- --sim-only
```

It adds the columns `formal>ours`, `formal>smol`, `ours>formal` and
`smol>formal`, and `formal>linux`, which stays empty with `--sim-only`. It takes
part in `dst`, where a seed may draw it as the simulated peer. `DST_PEER=formal`
makes it that peer for every seed; `ours`, `smol`, `lwip`, `gvisor` and `rattle`
name the others.

## packetdrill

`cargo run -p fictionet-difftest --features packetdrill --bin packetdrill --
fictionet FILE.pkt` runs a small part of packetdrill's scripts: one IPv4
connection that opens, writes 1000 bytes and closes. It stops with status 2 at a
line it does not know, and with status 1 when a check fails.
