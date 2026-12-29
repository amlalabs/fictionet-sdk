# What is proved

The TCP/IP stack is written in Rust and translated to Lean 4, a language in
which a computer checks every step of a proof. This page says what the proof
covers, what it does not, what it rests on, and how to check it.

## The final theorem, in everyday words

Take any network that `Builder::build` makes. Let any packets arrive, in any
order, damaged or hostile. Let the program make any calls, with any arguments,
and poll early, late or not at all. After every call:

- **What it does is allowed.** Everything the link, IP, UDP and TCP layers did
  is allowed by their RFCs, at the settings the program asked for, apart from the
  [departures](#the-rfc-rules-and-where-we-depart) we list.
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
[Final.lean](../crates/stack/verification/proofs/StackProofs/Top/Accept/Final.lean).
What it says, `ProgramMeetsRfc`, is in
[WholeStack.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/WholeStack.lean),
whose first pages explain each part. Files named `Wrong*.lean` beside it have
broken stacks, and proofs that the statement refuses them.

A second theorem, `public_net_calls_return` in
[PollReturnsWhole.lean](../crates/stack/verification/proofs/StackProofs/Top/Glue/PollReturnsWhole.lean),
says that after any such run the next call returns. So no call panics, overflows,
indexes out of bounds or loops for ever, on 32-bit and 64-bit machines. Three
things are asked for: the device's own functions return, the device runs out of
waiting frames, and the random stream for port numbers has bytes left.

## One TCP connection between two hosts

Two programs, each with its own network, talk over one TCP connection. What one
program reads is the start of what the other wrote, in both directions and after
every call: nothing out of order, twice, missing or made up. The network between
them may lose, repeat, reorder and delay packets. The theorem is `pairDelivers`
in [Delivers.lean](../crates/stack/verification/proofs/StackProofs/OnePair/Delivers.lean),
and [OnePair.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/OnePair.lean)
has what it says.

It is about one given connection on each host, and asks two things of them:

- **They talk to each other.** Every segment that one end processes, the other
  end sent in an earlier call. Resets, and segments that TCP drops, may come from
  anywhere.
- **No segment is too old.** From the call that sends a segment to the one that
  processes it, neither end sends more than 2^30 bytes of new data. TCP's sequence
  numbers have 32 bits and repeat, so they cannot tell a very old segment from a
  new one.

It does not say that the data arrives, when a program learns that the other end
has finished, or which connections belong together when ports are used again. It
does not cover a connection that was opened with a SYN cookie. An example in the
proofs shows that both conditions can hold: the segments of a real run of two
networks, with data in both directions and a lost segment that is sent again. Lean
checks the logs we wrote from that run, not the run itself.

## What it does not cover

**Other code.** The router, TLS, the other protocols, the C API, your device and
your program. Many of the protocol crates and the DHCP, DNS and HTTP/1 engines
have proofs of their own. `ConnectedUdp`, a public type of the UDP crate that the
stack does not use, has none.

**The calls of `fictionet::net`.** The theorem is about the calls of the `stack`
crate, which these pass on. That they do is proved, in
[`NetProofs`](../crates/net/verification/proofs/NetProofs/), for the calls that open,
use and close sockets. For the polls and the calls on addresses, routes and groups
it is stated, and not yet proved as a whole. Nor is it proved what a refused
`listen` or `connect` leaves behind. A `connect` to an IPv4 address with no route is
taken and waits, where its documentation says it is refused. `phy::Loopback` and the
calls that take a closure to write (`send_with`) are not translated, so nothing is
proved of them. For the calls that make a network, see
[heap or memory of your own](#heap-or-memory-of-your-own).

**What the statement leaves open.**
[WholeStack.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/WholeStack.lean)
lists it under "What it does not say". Three points are not in that list. If IP
refuses one TCP segment and sends another, a stack that mixed up the two would not
be caught. Nothing is said of how much work a poll takes. And an attacker can fill
the places for new connections and for fragments, though never use more memory.

## Heap or memory of your own

The final theorem holds for any memory that reads back what was written to it.
Arrays, slices and `Vec` are proved to be such memory. There are two ways to
make a network, and one setup inside:

- **`Builder::build`** allocates the memory, on any allocator. Whatever the
  allocator refuses, it is proved to make the network you asked for, or to answer
  `Allocation` with every block given back.
- **`Builder::build_in`** makes its blocks in an array of octets that you lend.
  `Limits::memory_bytes` is proved to be what those blocks need together. With as
  many octets, `build_in` is proved to make the network you asked for, and never to
  lack memory. With fewer it answers `TooSmall`.

[The memory of a network](#the-memory-of-a-network) says what stays trusted.

## What it rests on

- [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust correctly.
- Lean is correct. The proof uses only Lean's three standard axioms:
  `propext`, `Classical.choice` and `Quot.sound`. The translated UDP and IP code
  declares four more, for comparing pairs, `mem::take` and `Option::default`, and
  the theorem uses none of them.
- Aeneas's model of the Rust standard library is right about arrays, slices and
  `Vec`.
- The memory of a network does what the proofs assume of it, on an allocator that
  keeps its contract or in octets you lend. The [next
  section](#the-memory-of-a-network) says what is
  assumed, and what checks it.
- The rules in Lean say what the RFCs say. People have to judge that, and
  [the RFC rules](#the-rfc-rules-and-where-we-depart) is for them.

## The memory of a network

`Builder::build` takes its memory from any allocator, in Rust or, through
`fnet_create`, in C. It is proved for a heap that may refuse any request,
whatever it answered before
([Heap.lean](../crates/net/verification/proofs/NetProofs/Acceptance/Heap.lean)).
When everything is granted, the network owns every block. When a request is
refused, the answer is `BuildError::Allocation`, and every block has gone back.

`Builder::build_in`, and `fnet_new` in C, take their memory from octets you lend.
It is proved for a heap that grants every request while it has octets enough
([LentMemory.lean](../crates/net/verification/proofs/NetProofs/Acceptance/LentMemory.lean)).
Lean does not know the size of a Rust type, so the proof holds whatever the sizes
are.

Between those heaps and your allocator or octets there is code that Aeneas does not
take. It is trusted: the proofs rest on it, and other checks look at it.

| Trusted | Where | What checks it |
|---|---|---|
| A room keeps the values put in it, in order, and `push` refuses past its places | `crates/base/block/src/room.rs`, assumed as in [Room.lean](../crates/base/block/verification/proofs/BlockModels/Room.lean) | Kani: `octets_stay_in_order`; Miri |
| A room's block has the size and alignment asked for, and goes back once, with both; nothing is left after a refusal | `room.rs` | Kani: `one_octet_in_any_length`, `one_wide_value_in_any_length`, `one_empty_value_in_any_length`, `too_large_a_layout_is_refused`; Miri |
| Each value is dropped once | `room.rs` | Kani: `each_value_is_dropped_once`; Miri, also when a `drop` or a `clone` panics |
| A room cut from lent octets lies inside them, aligned, and shares no octet with another; what is left stays whole when there is too little | `crates/base/block/src/room/borrowed.rs` | Kani: `octets_then_wide_values_cut_anywhere`, `wide_values_then_words_cut_anywhere`, `empty_values_then_octets_cut_anywhere`; Miri |
| As many octets as `octets_for` says are always enough, wherever they begin, and no more are used | `room/borrowed.rs`, a number Lean knows nothing of: [OctetsFor.lean](../crates/base/block/verification/proofs/BlockModels/OctetsFor.lean) | the same Kani proofs; a test at every offset from 0 to 16 |
| `Filling::new`, `Filling::cut`, `Block::repeat` and `clone` | `crates/base/block/src/block.rs`, safe code | tests, under Miri |
| `HeapOf` answers as the heap of the proof does, `build` hands its allocator to it, and `DEFAULT_ALLOCATOR` is the global one | `crates/net/src/iface/heap.rs`, `net/builder.rs`, `memory.rs`, safe code | tests with an allocator that refuses its n-th request, for every n |
| A `Region` answers as the heap of the proof for lent octets does, and `build_in` hands it all of them, and their number | `crates/net/src/iface/borrowed.rs`, `net/builder.rs`, safe code | tests, one with an octet too few |
| `fnet_new` hands the network all the octets after its own | `crates/fictionet-c/src/memory.rs` | tests; Miri |
| Three C functions are one Rust allocator | `crates/fictionet-c/src/allocator.rs` | Kani: `a_block_goes_back_as_it_came`, `a_changed_block_keeps_its_octets`; Miri; tests |

When the stack refuses the memory it was given (`BuildError::ArenasRefused`,
more sockets than it can number), Rust drops that memory. A test shows that it goes
back, not a proof.

[Kani](https://github.com/model-checking/kani) tries every answer an allocator may
give. The proofs named `in_any_length`, `too_large_a_layout_is_refused` and
`a_block_goes_back_as_it_came` hold for every length. `octets_stay_in_order` and
`each_value_is_dropped_once` go up to 3 values, and
`a_changed_block_keeps_its_octets` up to 8 octets: they say nothing of longer
ones. Those named `cut_anywhere` hold for up to 2^40 octets that begin at any of 128
offsets. Kani stops at a panic, so what happens after one is checked by Miri only.
To run both:

```sh
cargo install --locked kani-verifier --version 0.69.0 && cargo kani setup
cargo kani -p fictionet-block && cargo kani -p fictionet-c
cargo +nightly miri test -p fictionet-block --test block
cargo +nightly miri test -p fictionet-c --test main -- --skip c::
```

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
| TCP | `TcpTop.tcp_meets_rfc` | `crates/layers/tcp/verification/proofs/TcpLayer/Top/Calls/MeetsRfc.lean` |
| UDP | `udp_meets_rfc` | `crates/layers/udp/verification/proofs/UdpLayer/Top/CallForm.lean` |
| IP | `ip_meets_rfc` | `crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean` |
| Link | `link_meets_rfc` | `crates/layers/link/verification/proofs/LinkLayer/Top/Nd/Bridge.lean` |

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
