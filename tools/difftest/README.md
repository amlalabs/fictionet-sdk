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
| `stations` | Random runs of a host among other stations on its link, see [below](#a-host-among-other-stations), not run by default |
| `long` | Two hosts for 3 to 30 simulated minutes, not run by default |
| `http` | HTTP/1.1 on whole connections, beside other servers and clients, not run by default |
| `ssh` | The SSH server, see [below](#ssh), not run by default |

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

## A host among other stations

```sh
cargo xtask difftest --sim-only --part stations --seeds 4000
```

A seed draws the other stations on the host's link: a router that advertises in
bursts, a station that claims the address the host is testing, neighbors that
answer late or never, strangers that open connections, and fragments that are
incomplete or differ in their ECN marks. `src/stations/judge.rs` has the rules.
What an RFC asks for without a MUST is printed as a note and fails nothing.

The part finds three faults in Fictionet today. The first and the last fail the
command, the second is a note:

- When a burst of Router Advertisements arrives while the host tests an IPv6
  address, the report that the test has passed can be lost. The host then answers
  Neighbor Solicitations for the address but never uses it.
- A neighbor that does not answer an IPv6 address lookup holds up the replies to
  other neighbors, for seconds.
- When another station's claim of the address arrives just before the test ends
  and the program polls only after it, the host ends the test first and keeps an
  address that is already in use.

## HTTP/1.1

```sh
cargo xtask difftest --sim-only --part http --seeds 100000
cargo xtask difftest --sim-only --part http --seeds 2000 \
    --http-peer go=/path/to/go --http-peer node=/path/to/node \
    --http-peer nginx=/path/to/nginx \
    --http-client curl=/path/to/curl --http-client go=/path/to/go
```

The first command compares Fictionet with hyper, in this process. The second adds
programs of yours. They get no environment and talk over Unix sockets, so they can
run without a network. Each external HTTP or SSH client runs in its own
network namespace with only loopback up. This needs Linux user and network
namespaces, `unshare` and `ip`. If setup fails the client does not run.

A seed draws up to four requests on one connection and cuts their octets
anywhere: bodies with a length or in chunks, trailers, `Expect: 100-continue`, HEAD,
HTTP/1.0, `keep-alive` and `close`, and a stream that ends early. In 70% of the runs one
request then gets one of the changes in `src/http/odd.rs`, most of which break a
rule. Each server gets the same octets, and its application says in the response
what it understood.

`src/http/reading.rs` has every way in which RFC 9110 and RFC 9112 let a server read
the octets. `src/http/judge.rs` holds each server to these. Where two servers differ
and both may, the report names the passage that lets them. A difference without a passage
fails the command, and so does a rule that Fictionet broke. A test looks up each
quoted passage in the RFC's text.

Then each seed draws up to five requests for the clients: Fictionet's client sends them to
every server, and curl and Go's client send them to Fictionet's server. The same judge reads
what went over the connections, and it must be what the client was asked for and what
it says it got.

`--shrink` makes the first run of each finding small. With outside programs this
takes long, since a server that says nothing costs a second each time.

Not covered: CONNECT, Upgrade, TRACE, timeouts, interim responses other than 100,
trailers in responses, broken responses to a client, HTTP/1.0 clients, HTTP/2 and
HTTP/3.

| Program | Version | Runs so far |
|---|---|---|
| hyper | 1.13.1 | 23 million |
| Go's net/http | 1.27.5 | 25,000 as a server, 25,000 as a client |
| Node's http | 26.15.1 | 25,000 |
| nginx | 1.30.9 | 25,000 |
| curl | 8.24.0 | 25,000 |

## Other stacks

Linux and smoltcp 0.14 are always there. The others are features of
`fictionet-difftest`, off by default:

| Feature | Stack | Set | Random runs so far |
|---|---|---|---|
| | Linux, seven kernels from 5.10 to 7.3 | `--kernel` | 1.7 million |
| `smoltcp-main` | smoltcp's main branch, commit `7de37764f7`, in place of 0.14 | | 15.9 million, with 0.14 |
| `lwip` | lwIP, commit `a33328d0ee` | `LWIP_SRC` | 125,000 |
| `freertos` | FreeRTOS-Plus-TCP 4.4.2 on kernel 11.1.0 | `FREERTOS_TCP_SRC`, `FREERTOS_KERNEL_SRC` | 144,000 |
| `gvisor` | gVisor's network stack of 2026-11-29, needs Go 1.27.3 or later | | 107,000 |
| `rattle` | [rattle-network](https://github.com/roflcopterpanda/rattle-network) 0.3.0, built by you | `RATTLE_NETWORK_DIR` | 141,000 |
| `formal-tcpip` | [Formal-TCPIP](https://github.com/briliant-ben/Formal-TCPIP), commit `c712455af280` | `FORMAL_TCPIP_SRC` | 170,500 |

A random run is one seed with one pair of stacks, counted for both when they
differ. The numbers are at least so many, from the results kept up to 2027-01-01.
Every stack is held to the same rules in the parts `tcp`, `probes`, `send`, `net`
and `dst`. Linux also takes part in `configs` and `router`.

What the difftest found in them, and how to see it, is in
[other-stacks.md](other-stacks.md).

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
makes it that peer for every seed; `ours`, `smol`, `lwip`, `gvisor`, `rattle`
and `freertos` name the others.

## A second judge

The feature `smollet` has Fictionet's connections in the parts `tcp`, `probes`,
`send` and `configs` judged a second time, by the RFC 9293 specification that
[smollet](https://github.com/ausimian/smollet) states in Lean (commit `6e68b93`,
MIT). Its three files are compiled as they are from the source tree that
`SMOLLET_SRC` names; none of them is in this repository. `lean` and `leanc` have
to be on `PATH`.

```sh
SMOLLET_SRC=/path/to/smollet cargo run --release -p fictionet-difftest \
    --features smollet --bin difftest -- --sim-only
```

It follows a whole connection: the program's calls and what they gave, every
segment taken and sent, and the state after each step, and refuses the first
step the RFC does not allow. Where Fictionet departs from the RFC on purpose,
`smollet/Departures.lean` has the entry of
[DEVIATIONS.md](../../rfc/tcp/DEVIATIONS.md) by its title, and the run says how
many connections it read with it. Judging takes longer than the runs do;
`--judge-one-in N` has one run in N judged, and says how many were left out.

Fictionet may give a connection up only for a cause the record shows: the user
timeout, R2 or keep-alives without an answer. An out-of-order segment may be
held or dropped, so a record can be read in many ways. When there are too many
to follow, the judge stops there and says so. The last line of the run has how
many connections it judged to the end, stopped in and did not read.

It asks for the ACK that these segments draw: one with an old timestamp (RFC 7323
5.3), one that is not acceptable (RFC 9293 3.10.7.4, a small "should"), a SYN on
an open connection (RFC 5961 4.2, a MUST), and an ACK that is too old or of
something not yet sent (RFC 5961 5.2, a MUST). It takes any segment with an ACK
sent at that moment for it, one with data too. It sees no other answer that never
comes. It says nothing on SYN cookies, a connection
opened again from TIME-WAIT, urgent data, SACK or congestion control. The parts
`dst` and `long`, with many connections on a host, are not judged by it.

The judge proves nothing about Fictionet's stack, and no theorem rests on it. It
builds only with smollet's sources, so `cargo xtask verify` does not build it.

## SSH

The part `ssh` puts packets and cryptography below the SSH engine and small
programs above it, which makes it a whole server.

- Real clients log in to it and use it: OpenSSH's, Dropbear's and the one in
  `ssh-client`, over Go's `golang.org/x/crypto/ssh`. They try each cipher and key
  exchange, keys and passwords, right and wrong, a shell, commands and a
  subsystem, full windows, many sessions at once, and new keys from either side.
  In one case a session that isn't read gets its whole window in packets of 100
  octets, and another one beside it has to go on. The same goes to OpenSSH's `sshd`.
- A client that goes by a script says the same to it, to OpenSSH's `sshd` and to
  Dropbear's server. A seed makes the script: a whole connection, most often with
  one or two messages missing, doubled, out of order, added or of the wrong size.
  Some fail to log in about as often as the servers allow, and some forward ports
  to the client itself and connect to them through the server.

`src/ssh/judge.rs` holds each server by itself to RFC 4251 to 4254, RFC 8268 and
the draft for strict key exchange. Where the servers differ, the report has what
each of them did and names the passage that one breaks (`OursWrong`, `TheirsWrong`)
or that allows them all (`BothRight`). Once a script has sent something that no text
gives a meaning, the rest of it is only compared, and a difference there is
`NotPlaced`. The command fails when Fictionet's server is wrong. Its last lines count
the scripts that were judged to the end, among them those that stopped early
because Fictionet's server ended the connection there, as it may or must. They also
count the scripts that have a change in the key exchange or the login, and those that
go on after so many failed logins that a server may, or has to, have ended the
connection.

Fictionet's engine has no ports of its own. For a forwarded port the rules judge what
the engine does: that it grants the request, refuses a low port and cancels, and what
goes over the channels. The listener, the port that it picks, the connection to it and
the copying between its two ends are the harness's (`src/ssh/server.rs`).

Build the programs yourself. The other servers run for one connection at a time,
over a socket, with keys made for the run. Each is behind a wall (`src/ssh/wall.rs`):
Linux namespaces of its own, where it finds its program and its keys, but no home, no
other process, no environment and no network except a loopback. The part needs a
system on which every user may make namespaces (`unshare --user`) and stops without
one. The servers can log in only the account that runs the test, and no password, so
logins by password are tried with the real clients alone.

A test looks from behind the wall. It is ignored, since not every system allows such
namespaces, so run it by name:

```sh
cargo test -p fictionet-difftest -- --ignored a_server_sees_no_home_and_no_network
```

Dropbear needs the options below, so that it has the harness's algorithms and
likes them in the same order. It has no `hmac-sha2-256-etm@openssh.com`; scripts with
that MAC go to the others alone, and the report counts them.

```sh
(cd openssh-10.7p1 && ./configure --without-zlib --without-pam && make)
cat > dropbear-2026.95/localoptions.h <<'END'
#define DROPBEAR_CURVE25519 0
#define DROPBEAR_ECDH 0
#define DROPBEAR_SNTRUP761 0
#define DROPBEAR_MLKEM768 0
#define DROPBEAR_DH_GROUP14_SHA1 1
#define DROPBEAR_DH_GROUP1 1
#define DROPBEAR_DH_GROUP1_CLIENTONLY 0
#define DROPBEAR_ENABLE_GCM_MODE 1
#define DROPBEAR_SHA1_HMAC 1
#define SFTPSERVER_PATH "/bin/cat"
END
(cd dropbear-2026.95 && ./configure --disable-zlib && make)
(cd tools/difftest/ssh-client && go build -o ../../../target/ssh-client/ .)
export OPENSSH_DIR=$PWD/openssh-10.7p1 DROPBEAR_DIR=$PWD/dropbear-2026.95
export GO_SSH_CLIENT=$PWD/target/ssh-client/ssh-client
cargo xtask difftest --part ssh --seeds 1000
cargo xtask difftest --part ssh --only scripts --seed 7 --seeds 1 --shrink
```

Dropbear and Go may be left out. `--only clients` leaves the scripts out.

The engine knows no key exchange but Diffie-Hellman over groups 1 and 14, so
curve25519 is not tried.

## smoltcp issues

We filed these at smoltcp. The difftest found the first three:

- [#1276](https://github.com/smoltcp-rs/smoltcp/issues/1276): when only the
  FIN is unacknowledged and three duplicate ACKs arrive, the FIN is never sent again.
- [#1277](https://github.com/smoltcp-rs/smoltcp/issues/1277): when the peer sends
  old data again together with its FIN, the FIN is dropped.
- [#1279](https://github.com/smoltcp-rs/smoltcp/issues/1279): data that arrived but
  was not read yet is lost when the TIME-WAIT timer ends.

Two came from checking smoltcp against a TLA+ model of RFC 9293:

- [#1244](https://github.com/smoltcp-rs/smoltcp/issues/1244): a FIN repeated in
  TIME-WAIT can go unanswered.
- [#1245](https://github.com/smoltcp-rs/smoltcp/issues/1245): during the handshake,
  a wrong ACK that carries PSH or FIN gets no reset.

One came from reading its integer conversions:

- [#1251](https://github.com/smoltcp-rs/smoltcp/issues/1251): with an MTU above
  65,535, lengths wrap around, and a UDP send panics.

## packetdrill

`cargo run -p fictionet-difftest --features packetdrill --bin packetdrill --
fictionet FILE.pkt` runs a small part of packetdrill's scripts: one IPv4
connection that opens, writes 1000 bytes and closes. It stops with status 2 at a
line it does not know, and with status 1 when a check fails.
