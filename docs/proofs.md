# What is proved

The TCP/IP stack is written in Rust and translated to Lean 4, a language in
which a computer checks every step of a proof. This page says what the proof
covers, what it does not, what it rests on, and how to check it.

## The final theorem, in everyday words

Take any network that `fictionet::net` makes. Let any packets arrive, in any
order, damaged or hostile. Let the program make any calls, with any arguments,
and poll early, late or not at all. After every call:

- **What it does is allowed.** Everything the link, IP, UDP and TCP layers did
  is allowed by their RFCs, at the settings the program asked for.
- **The packets are the real ones.** The frames that the RFC rules are checked
  on are the ones the device gave and took in that call. An IPv4 packet on
  Ethernet goes to the station that is its next hop.
- **Nothing due is left undone.** A poll does all that is due, however late it
  comes. It leaves nothing ready to send, unless the device refused a frame.
- **It asks to be woken in time.** `poll_at` and `poll_delay` name a time that
  is early enough for the next thing due.
- **The program is told the truth.** Each answer, refusal and status agrees
  with what happened, and a setting changes only by the call that changes it.

The theorem is `StackAccept.programMeetsRfc` in
[Final.lean](../crates/stack/verification/StackProofs/Top/Accept/Final.lean).
What it says, `ProgramMeetsRfc`, is in
[WholeStack.lean](../crates/stack/verification/StackProofs/Acceptance/WholeStack.lean),
whose first pages explain each part. Files named `Wrong*.lean` beside it have
broken stacks, and proofs that the statement refuses them.

A second theorem, `public_net_calls_return` in
[PollReturnsWhole.lean](../crates/stack/verification/StackProofs/Top/Glue/PollReturnsWhole.lean),
says that after any such run the next call returns. So no call panics, overflows,
indexes out of bounds or loops for ever, on 32-bit and 64-bit machines. Three
things are asked for: the device's own functions return, the device runs out of
waiting frames, and the random stream for port numbers has bytes left.

## What it does not cover

**Other code**

- The router, TLS, and every protocol and engine crate. Many of the protocol
  crates and the DHCP, DNS and HTTP/1 engines have proofs of their own, apart
  from this theorem. The router is tested beside Linux.
- The C API.
- Your device and the program around the stack.
- `Builder::build_in` (memory you declare yourself), `phy::Loopback`, and the
  calls that take a closure to write or to set options (`send_with`,
  `listen_with` and the like). They are not translated.

**The thin layer on top**

The theorem is about the calls of the `stack` crate. The calls of
`fictionet::net` pass them on, and that is proved apart, in
[`NetProofs`](../crates/net/verification/NetProofs/): for the calls that move
data, for the calls on an open socket, and for `Builder::build`. For the rest
it is proved in part. Open are what a refused `listen` or `connect` leaves
behind, that a `connect` with no route is refused, and, stated but not proved
as a whole, the polls and the interface settings.

**Parts of the behavior**

- A run is a finite list of calls. Nothing says that a connection makes
  progress for ever.
- After the device refused a frame, what still waits may stay until the next
  poll. If the device takes one frame a poll and the program joins or leaves a
  multicast group before each, data may wait for ever.
- A packet that needs an answer is lost if the queue of answers is full.
- A frame is tied to the record of TCP by its content, but the refusal of a
  segment by IP is not tied to that one segment. A stack that swapped the fate
  of two segments, one refused and one sent, would not be caught.
- The octets of the answers to pings and to closed ports are compared with the
  frames for plain IPv4. All other messages, and the next hop over IPv6, are
  judged by the layers' rules alone.
- Later keep-alives, later Router Solicitations, and data behind an unanswered
  window probe have no time limit once a deadline was missed.
- The first Router Solicitation, when the first poll comes more than a second
  after the address was given.
- For IPv6, `source_for` gives an address of the interface, not always the best
  one by RFC 6724. Nothing is said of what `draw_port` and `udp_max_sizes` give.
- That secrets cannot be guessed.
- How much work a whole poll takes. There are bounds for many single calls, in the
  `work` folders, but they are not among the main theorems.
- Floods. No table grows, so memory cannot run out, but an attacker can fill
  the places for new connections and for fragments.

`WholeStack.lean` has the full list, under "What it does not say".

## What it rests on

- [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust correctly.
- Lean is correct. The proof uses only Lean's three standard axioms:
  `propext`, `Classical.choice` and `Quot.sound`.
- Aeneas's model of the Rust standard library is right about slices and `Vec`.
  The theorem holds for all memory that reads back what was written to it. This
  is proved for arrays, slices and `Vec` from that model. That the types
  `build_in` borrows are such memory is by reading, not by proof.
- Memory allocation answers equal requests equally. A run in which the
  allocator grants a request and later refuses the same one is not covered.
- The rules in Lean say what the RFCs say. People have to judge that, and the
  next section is for them.

## The RFC rules, and where we depart

The rules are in [`rfc/`](../rfc/), one folder for each protocol. They quote the
RFC beside each rule; the RFC texts are in `rfc/texts/`, and
`cargo xtask rfc-quotes` checks every quote against them. Where the stack does
something else than the RFC says, or picks one of several readings, a file lists
it with the reason:
[TCP](../rfc/tcp/DEVIATIONS.md), [IP](../rfc/ip/DEVIATIONS.md) and
[link](../rfc/link/DEVIATIONS.md).

| Layer | Rules | RFCs |
|---|---|---|
| TCP | `rfc/tcp` | 9293, 7323, 5681, 9438, 5961, 3168, 6298, 2018, 6675, 6582, 1122, 6528 |
| UDP | `rfc/udp` | 768, 1122, 6056, 6936, 8085 |
| IP | `rfc/ip` | 791, 792, 8200, 4443, 1122, 1191, 8201, 4291, 2675, 4884 |
| Link | `rfc/link` | 826, 894, 2464, 4861, 4862 |

## From Rust to Lean

Each crate that is proved has its translation in `verification/generated/`,
written by `cargo xtask aeneas`. `cargo xtask aeneas --check` translates again
and compares. The proofs beside it are about that translation.

The final theorem is built from one theorem for each layer:

| Layer | Theorem | File |
|---|---|---|
| TCP | `TcpTop.tcp_meets_rfc` | `crates/layers/tcp/verification/TcpLayer/Top/Calls/MeetsRfc.lean` |
| UDP | `udp_meets_rfc` | `crates/layers/udp/verification/UdpLayer/Top/CallForm.lean` |
| IP | `ip_meets_rfc` | `crates/layers/ip/verification/IpLayer/Top/Rfc/Reasm6Delivers.lean` |
| Link | `link_meets_rfc` | `crates/layers/link/verification/LinkLayer/Top/Nd/Bridge.lean` |

To change a proof, read [writing-proofs.md](writing-proofs.md).

## Check it yourself

Install [elan](https://github.com/leanprover/elan), which brings the right
version of Lean, and `git` and `curl`. Then:

```sh
git clone https://github.com/amlalabs/fictionet-sdk
cd fictionet-sdk
ulimit -n 65536        # with many cores, the next step opens many files
lake exe cache get     # Mathlib, already built; without it Lake builds all of it
lake build +StackProofs.Top.Accept.Final
```

The last command checks the final theorem and all it uses, and prints the axioms
it rests on. It is a large build, for a machine with many cores.

`lake build` checks every proof in the repository, and `lake build layerTcp` (or
`layerIp`, `layerUdp`, `layerLink`) one layer.

To check also that the Lean code is the translation of the Rust code, install
[rustup](https://rustup.rs) and OCaml 5 with [opam](https://opam.ocaml.org), and
the packages [Aeneas](https://github.com/AeneasVerif/aeneas#installation--build)
asks for. Then:

```sh
export CARGO_TARGET_DIR=$PWD/target
cargo xtask aeneas --check   # translate again and compare
cargo xtask rfc-quotes       # the quotes against the RFC texts
cargo xtask verify           # both of these, all proofs, all tests, the speed
```
