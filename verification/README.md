# Verification

Formal models and proofs of the Fictionet SDK, one folder per area. Each
folder's README says what its models cover, what they leave out, what they
found, and which claims have passed; a VERIFICATION.md, where there is
one, keeps the longer account. This page is the index: for every area, what
is claimed, how the proof is tied to the Rust, how to run it again, and what
is known not to be covered.

Run an area with `cargo xtask verify <area>`. It discovers every TLA+
config and Rust Kani harness under that area and calls its existing Lean
and replay runner. Use `cargo xtask verify <area> kani`, `tla`, or `lean`
to run one kind. `cargo xtask verify qpack rust` selects its Rust explorations
and allocator replay. The `tla` selection includes generated trace replays;
`lean` includes vectors and replay tests. A missing tool, unbound harness, ambiguous control,
failed proof, or empty requested kind fails the command. A control must
violate its named property; unrelated errors fail. Kani runs one
harness at a time, through `cargo xtask kani`, with the area's time
limit for CBMC: sixty seconds, or for an area whose README records a
longer pass (`buf`, `layer`, `layer-runtime`, `http`, `packet-udp`,
`hpack-grpc`) a little more than that pass, set in `xtask/src/verify.rs`.
A harness stopped before it finishes has no verdict and is never a
proof.

An exploration baseline row without `key audited` has a weaker verdict:
state merging has not been checked for equivalent futures.

The Kani harnesses are the ones `cargo kani list` gives for the area's
files, after every macro is expanded, so a harness a macro makes runs
like any other. The command fails when a `#[kani::proof]` written in the
area is not in Kani's list, or a file of the area holds one and Kani
lists no harness from it. Harnesses known to be open (the TLS layer's
three and the PLC's 18, see Known gaps) are reported as open when they
do not pass, and neither pass nor fail the command.

To check one harness, use
`cargo xtask kani <package> lib|tests <harness>`,
one harness at a time. It builds the harness first, in a scope of its
own capped by `--build-memory-gib` (16 by default), and then checks it
in a scope capped by `--memory-gib` (12 by default), with sixty seconds
for CBMC unless `--timeout-secs` gives another limit: CBMC reading the
harness's program, its symbolic execution, which unwinds loops and
recursion, and the SAT solve. The default is there because a harness
run with no limit once went 350 s and took 4.6 GB. The check gets 12 GiB
because Kani links and instruments the whole `fictionet` crate in the
same scope, before CBMC starts, and that takes more than 4 GiB; CBMC
stays held to sixty seconds. Kani's work before CBMC has no time limit;
xtask prints its time beside CBMC's, so a slow one shows, and names each
harness that timed out. Still open: a slimmer proof crate for each
harness, so that the work before CBMC fits in a few GiB again. The codec, observer and dissector replacements ran
with a 4 GiB check and record timeouts as open proofs. Their Rust
exploration commands are in the area table below.

Set `TLA2TOOLS` to `tla2tools.jar`, `JAVA` to Java, and `LAKE` to `lake`.
Run Cargo in the work slice with its own target directory:

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice \
  -p MemoryMax=8G -p MemorySwapMax=0 \
  env CARGO_BUILD_JOBS=4 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=target-verify \
  cargo xtask verify buf
```

Three kinds of artifact appear:

- **TLA+** (`tla/*.tla`, checked with TLC): a hand-written model of a part
  of the code, with `*_base.cfg` configs of the code as it is, which must
  pass, and `*_without_<flag>.cfg` controls that break one part and name
  the one property TLC must then violate. A control that fails for another
  reason, or a base that passes vacuously, is a bug in the model. Every
  model header names the source lines it describes; those were checked
  against the tree at `e2858ccc4` on 2026-11-09.
- **Kani** (`kani/*.rs`): bounded proofs compiled into the production
  module under `cfg(kani)` with `#[path]` or `include!`, so they call the
  production functions. Where a harness stubs something (memchr in the
  HTTP harnesses, a few WebSocket helpers), its README says so.
- **Lean 4** (`lean/`): proofs about a protocol's wire format or algorithm,
  with `Gen.lean` reference vectors that a Rust test replays against the
  implementation.

## Where a prover sees other code than the build

In these places a prover reads a simpler form of the code than the one a
normal build ships, chosen by a compile switch. A proof about the prover's
form is a proof about the build only as far as the two agree; the last
column says what holds them together. A comparison test checks every
sequence of a bounded number of calls, which samples the agreement and
does not prove it.

| Prover's form | Seen by | Ships | Switch | Tied by |
| --- | --- | --- | --- | --- |
| The array containers `Seq`, `Fifo`, `Table` of a fixed number of places (`buf/src/store/fixed.rs`), with the proof sizes in `src/world/core.rs` | Kani | The standard containers, `Vec`, `VecDeque`, `BTreeMap` (`buf/src/store/grown.rs`) | `buf/src/store.rs`, `cfg(kani)` | The comparison tests in `buf/src/store/tests.rs`: every sequence of six calls, at two sizes. Verus proves both forms against the same contracts (`verus/README.md`), but not that they agree on calls past a full array |
| The scan form of `IndexedArena` and `IndexedTable`, which keeps the values alone and scans them (`buf/src/store/fixed/indexed.rs`) | Kani | The tree form, with a set of key and id pairs beside the values (`buf/src/store/grown/indexed.rs`), which Verus reads | `buf/src/store.rs`, `cfg(kani)` | Verus proves both forms against the same contracts over the same specifications, so every call but `Fork` gives what the same specification fixes in either form; the tree form's proof rests on a trusted `BTreeSet::range` contract, and `Fork` in the tree form is open (`verus/README.md`, "Indexed containers"). The comparison tests in `buf/src/store/indexed/tests.rs` also run every sequence of five calls, at two sizes |
| `Budget`'s update in one pass, a load and then a store (`update_in_one_pass`, `buf/src/budget.rs`) | Kani | The stepped retry `Retry` (`buf/src/retry.rs`), which loads the count and tries a weak compare-and-swap, and reads again when another thread changed the count between the two | `buf/src/budget.rs`, `cfg(kani)` | `one_pass_update_matches_the_stepped_retry` in `buf/src/budget.rs` compares the one-pass form, the stepped retry and `AtomicUsize::try_update` on one thread. Under other threads, the explorer runs the stepped retry: `budget-retry` steps two retries on one count in every order, with and without a weak compare-and-swap that fails spuriously once, and `budget-wake` runs the whole wake protocol around it (`explore/src/budget_retry.rs`, `explore/src/budget_wake.rs`) |
| `Mutex::lock` as a lock taken when no other thread exists (`lock_alone`, `buf/src/sync.rs`) | Kani | `std`'s `Mutex::lock`, which waits for another thread to let go | `buf/src/sync.rs`, `cfg(kani)` | `locking_alone_gives_what_lock_gives` and `locking_alone_a_held_lock_fails` in `buf/src/sync.rs` |
| A child's wake with one visit place, the child's own (`VISIT_PLACES`, `buf/src/wake.rs`): no harness builds children, and one that nests them fails on a full sequence and raises the size | Kani | Up to `MAX_DEPTH` visits, one for each router the child runs inside, in a `Vec` | `buf/src/store.rs`, `cfg(kani)` | `a_child_wakes_visits_are_the_same_in_both_forms_to_its_full_depth` in `buf/src/store/tests.rs`, at one place and at `MAX_DEPTH` |
| The fv targets built with the `proved` feature (`fv/Cargo.toml`): the sandbox target without its settle check, its turn limit at one instant (`MAX_TURNS`), or the clock read behind it | The binary proofs (`plain_halts`, Rocq, from `cargo xtask fv` and the OSS Verify build, which both set `proved`) | The test form, without `proved`: native, libFuzzer and breakage runs, where a stall fails the settle check by name instead of hanging | `fv/src/sandbox.rs`, `feature = "proved"` | Nothing needs tying: the left-out check only turns a stall into a named failure. In the proved form a stall is a run that never halts, so `plain_halts` is false on it. The turn limit is measured from runs, not derived, so it stays out of anything proved |

## Areas

| Area | Claim and status | Tied to the code by | Rerun |
| --- | --- | --- | --- |
| [`layer`](layer/README.md) | In the explorer, on the real code: `Chain`, `Switch` and `Driver` carry every token once and in order across a handover, hand over once, and end every run with nothing moving, and a write completion passes data that waits for it (holds, with nine controls); `Children` over a mux in the real `Slots` keep stale ids, credit both ways, the reserve for control, bounded places and jobs right, and make control, connection, command, completion and credit progress (holds in eleven setups, with ten controls); the budget's wake, every atomic operation of the real protocol in every order, holds in five cases with three controls (`budget-wake`). Admission causes and live child memory waits are explored on the production router in four cases with five controls; the remaining growth rules are in TLA+ (`Growth.tla`); `Slots`, `Budget`, the driver's `Timetable`, `WorkOwner` in Kani | the explorations run the production `Chain`, `Switch`, `Driver` and `Children` with scripted parts; Kani harnesses with no stubs | `cargo xtask explore route children budget-wake`; TLC per config; `cargo kani -p fictionet --harness <name>` |
| [`buf`](buf/README.md) | Chunks and packets in Kani, over the short call sequences the area README gives. Chunks, over four-byte backings: the cursor, pieces and headroom; a pooled backing is paid by one budget at a time and goes back only from its last piece. Packets, over three steps: checksum flags clear on any byte change. Arenas, in Kani, for one call on any reachable state of up to four slots at any generations, and in the explorer, for every order of up to seven calls from empty: a removed id never resolves; no id resolves to another value; the count matches the slots in use; an insert takes the lowest free slot. The empty-view and arena harnesses and the arena exploration pass. The others have never finished. | production `fictionet-buf` and `Packet` APIs, without stubs | `cargo xtask verify buf`; `cargo xtask explore arena` |
| [`layer-runtime`](layer-runtime/README.md) | the stream and datagram runners that run layer stacks on live sockets, in the explorer: every byte read is taken once and in order, the connection is read only while the stack has taken what it read, each write is reported once, the end goes out after every write, the idle and write limits give up only after their whole time, a broken connection is reported once, every run ends with its cause, a cancelled run ends cancelled; every datagram is taken in order once, each one sent goes out at once in order, nothing after the stack's close, a closed socket gets everything the stack has, a timer goes off, a closed socket ends the run (all hold, with five controls, a layer that never arms its timer as the runners' control, and each rule internal to the runner broken once by hand); `Framed`, the PLC and time servers in Kani | the explorations run the real `stack::stream` and `stack::datagrams` in a lab, keyed on what fixes the runner's state; Kani harnesses with the stubs the area README names | `cargo xtask explore stream datagrams runners`; `cargo kani` |
| [`lifecycle`](lifecycle/README.md) | one TCP connection's life, from handshake to retirement (`Conn.tla`) | model named to `tcp/engine.rs` and the handles in `tcp.rs` | TLC per config |
| [`tls`](tls/README.md) | TLS layer accounting, handshake failure, ordered plaintext, close/reset, and write cancellation at bounded Rust schedules; ownership models remain for the Verus replacement | production TlsLayer with a real rustls client, Opened with controlled backpressure, and wrong public adapters; existing Kani and entropy tests unchanged | `cargo xtask explore tls-layer tls-write`; retained resource models and Kani |
| [`tls-rfc`](tls-rfc/README.md) | the vendored rustls against RFC 8446 and RFC 5246/7627: the server handshake (`Handshake.tla`, refined by `ServerHs.tla`), the record layer with the budget's refusals (`Record.tla`, refined by `RecordCode.tla`): plaintext only after authentication, no nonce used twice, no gap on the wire, key update order, refusals change nothing; Lean: record checks before decryption and nonce use (16 theorems, standard axioms only) | `hs_trace.rs` handshakes and `record_trace.rs` schedules replayed by `HandshakeTrace.tla` and `RecordTrace.tla`; `Gen.lean` vectors replayed by `record_vectors` and `nonce_vectors` in rustls's tests | `cargo xtask tls-verify handshake-trace`, `record-trace`, `lean`, `vectors`; TLC per config |
| [`tls-contract`](tls-contract/README.md) | deferred construction, ordered plaintext, sticky failure, negotiated metadata, STARTTLS, listener isolation and encrypted DNS response order | production Secure, Switch and shared mail session; complete listener and DNS world episodes; wrong public components with exact expected violations; API-excluded controls documented | `cargo xtask explore tls-contract tls-starttls tls-dns`; existing Kani |
| [`ssh-layer`](ssh-layer/README.md) | transport and authentication order, key changes, completion ownership, channel lifecycle, windows and honeypot policy; window lemmas in Lean; production channel and transport arithmetic in Kani | `ssh-adjust` explores all receive, release and advertisement schedules for a full 64 KiB window on the real channel, keyed on every channel field; the per-release control breaks the count bound and coverage reaches it. Ten TLA+ models remain: complete transport and whole-service explorations are still open. Encrypted transport traces and existing regression tests remain; Lean and real-peer tests are unchanged. | `cargo xtask explore ssh-adjust`; TLC per retained config; existing Kani harnesses; `lean lean/Adjust.lean` |
| [`http`](http/README.md) | HTTP/1 pipelining and the switch to a tunnel (`Pipeline.tla`), HTTP/2 flow control and stream states (`Flow.tla`, `Streams.tla`), the tunnel's room and charges (`Tunnel.tla`); framing in Lean; no request smuggling between the HTTP/1 decoder and any RFC 9112 recipient (`request_agrees`, Lean); body decoding and request smuggling in Kani | `Gen.lean` vectors replayed by `tests/http1_vectors.rs` against `RequestEvents` and `ResponseEvents`, and `Request.lean` tied by `wire_framing_is_request` and `framing.json`; models named to `web/httpd/native.rs`, `http2.rs`, `stack/tunnel.rs`; Kani on the production decoder and `Reader` (memchr stubbed) | `cargo xtask http-verify lean` and `diff`; TLC per config; `cargo kani` |
| [`http2-layer`](http2-layer/README.md) | explorations of the production code: the switch to HTTP/2 (prior knowledge, `h2c`, HTTP/1), RFC 9113's stream rules and its flow control and SETTINGS as Rust specs judging both `Http2` and `Session`, and `Http2` under `Children` (flow control, lifecycle, refusals), `Http2` flow control at `Http2Rfc_base`'s five client frames on its small values; existing Kani arithmetic and parser harnesses | standing controls break each production rule under the `explore` feature; deleted: every TLA+ model (`H2cSwitch`, `StreamRules`, `H2Streams`, `SessionStreams`, `Settings`, `SessionRfc`, `Http2Rfc`, `RfcFlow`, `Flow`, `Lifecycle`, `Http2Refusal`, `RfcGoaway`); three old controls have no exploration control: one rule the composed switch never reaches, and two that Kani harnesses check (the README says why) | `cargo xtask explore http2-switch http2-streams http2-flow-rules http2-composition http2-layer`; existing Kani harnesses |
| [`hpack-grpc`](hpack-grpc/README.md) | Lean: RFC 7541 integers, Huffman with its padding and EOS rules, the dynamic table, size updates, and encoder-decoder round trips (34 theorems, standard axioms only); TLA+: encoder and decoder table sizes stay in step through SETTINGS and size updates (`HpackSync.tla`); resources: neither table holds more than its charge at any moment, in TLA+, in counted Kani harnesses on the production insertion, and on every replayed block, whose copying stays linear | `Gen.lean` vectors replayed by `tests/hpack_vectors.rs`; `cargo xtask hpack-verify lean|vectors|diff`; model named to `hpack.rs` and `http2.rs` | `cargo xtask hpack-verify lean`, `diff` and `resources`; TLC per config |
| [`websocket`](websocket/README.md) | message ordering, control frames, measured assembly allocation and close; existing parser and writer Kani harnesses | exploration on the production decoder and the actual test echo handlers, with public caller, decoder and handler controls; Kani on production functions | `cargo xtask explore websocket`; existing Kani harnesses retained, not rerun under this lane's resource bound |
| [`codec`](codec/README.md) | demultiplexer accounting, scheduling and excess ownership under bounded owner calls; codec stream, buffers and limits in existing Kani harnesses | exploration of production `Demux` with complete typed snapshots; private owner mutations cannot be supplied through its public API | `cargo xtask explore codec`; existing Kani harnesses |
| [`dissector`](dissector/README.md) | stream framing and placement, HTTP request pairing, passive HPACK agreement, authenticated TLS records and inner stream gaps and ends | bounded explorations of production drivers and readers, wrong public adapters with exact expected violations, independently sealed TLS records; existing framing Kani harnesses | `cargo xtask explore dissector dissector-tls`; `cargo xtask kani fictionet lib <harness>` |
| [`dns`](dns/README.md) | Lean: the wire format, request checks, TCP framing, size limits, the answer algorithm, signature windows in serial arithmetic, key tags, the negative cache with the NXDOMAIN cut, and QNAME minimisation (86 headline theorems, standard axioms only); TLA+: exchanges, resolution (bailiwick, work bounds, negative caching, spoofing), DNSSEC validation | `Gen.lean` vectors replayed by `tests/dns_vectors.rs`; `cargo xtask dns-verify lean|vectors|diff`; models named to the resolver's functions; one control per property | `cargo xtask dns-verify lean` and `diff`; TLC per config |
| [`mptcp`](mptcp/README.md) | Lean: options, sequence mapping, crypto and IPv4 handling (42 theorems); TLA+: the join handshake, data mapping, the listener's backlog with cookies, the honeypot's observation | `Gen.lean` vectors replayed by `tests/mptcp_vectors.rs`; `cargo xtask mptcp-verify lean|diff`; models named to `extras/src/linux/mptcp.rs`, `tcp/engine.rs`, `demos/honeypot` | `cargo xtask mptcp-verify lean` and `diff`; TLC per config |
| [`ot`](ot/README.md) | industrial protocols: Modbus read device identification, Omron FINS over UDP and TCP, MELSEC MC protocol 3E frames. Readers never panic and what they read writes back (Kani); every device identification answer is one a device may send (Kani); FINS/TCP answers frames only after the node address exchange (Kani on the production server); servers agree with nmap's modbus-discover and omron-info, pymodbus, the fins library and pymcprotocol | Kani on the production codecs and servers, no stubs; differential tests over real sockets; no TLA+ or Lean models | `cargo xtask ot-verify kani`, `resources`, `diff` |
| [`tcp-layer`](tcp-layer/README.md) | the TCP layer's handshakes, accept, close and orphan handling over smoltcp (`Layer.tla`) | model named to `tcp/engine.rs`; SYN cookies are left to `mptcp/tla/Listener.tla` | TLC per config |
| [`tcp-rfc`](tcp-rfc/README.md) | the smoltcp socket refines RFC 9293 segment arrival with RFC 5961 (`Rfc9293.tla`, `Engine.tla`), with eight named departures; Lean: the arrival rules over the full 32-bit space | `Engine.tla` named to `process`; logs of the real socket replayed against `Rfc9293.tla` (`RfcTrace.tla`, `smoltcp/src/socket/tcp/rfc_trace.rs`); `Gen.lean` vectors replayed through `process` (`rfc_vectors.rs`) | `cargo xtask tcp-rfc-verify trace`, `lean`, `diff`; TLC per config |
| [`tcp-port-zero`](tcp-port-zero/README.md) | Literal port identity, socket admission and reset restoration, port reservation conservation and exclusion, allocation and host preparation; bounded Rust explorations and socket/wire Kani harnesses | Production socket, TCP layer and host APIs; complete replay identities avoid merging private states; a wrong reset adapter must lose the passive listener | `cargo xtask explore tcp-port-zero`; bounded `cargo xtask kani` invocations and outcomes in the area README |
| [`tcp-store`](tcp-store/README.md) | the TCP socket's receive and send stores of retained chunks: what they hold, the window, acknowledgements, and pieces within one chunk. The store and allocation harnesses have never finished. | harnesses compiled into smoltcp call its receive and transmit stores | `cargo xtask verify tcp-store` |
| [`observer`](observer/README.md) | ordered bytes and holes, FIN ordering, incomplete ends and eventual child closure after finite capture | production observer exploration with relative packet ages and complete flow and queue keys; six wrong event adapters; existing `Flow` Kani harnesses | `cargo xtask explore observer`; existing Kani harnesses |
| [`quic`](quic/README.md) | handshake amplification allowance, datagram completion ordering and progress, typed directional cancellation, connection-layer send ownership, application datagram wire admission and retirement, stream final-size validation, HTTP/3 critical-stream and completion rules, and shared-listener admission, routing lifetime and send ownership; partial transport coverage | Rust explorations of production receive, completion, token and decision state with wrong adapters; existing Kani helpers and carriers; retained TLA+ models for claims not yet replaced; existing adverse-delivery and independent-peer tests | The area README maps every replacement and remaining model. Whole-engine resource bounds and full transport verification remain incomplete; this lane does not rerun independent peers |
| [`s7`](s7/README.md) | S7comm (`protocols/s7comm.rs`): the readers never panic on any input up to a bound, items, block names and length fields read back as written, setup settles within both sides (Kani; the item round trip has a control); against python-snap7's client and server and nmap's `s7-info` over real sockets, all 57 decoded values agree. The read answer bound and the counted harnesses do not finish yet. | Kani on the production readers and writers; `tests/s7_diff.rs` | `cargo xtask s7-verify` (`kani`, `resources`, `diff`) |
| [`packet-udp`](packet-udp/README.md) | TLA+: IP reassembly with the overlap kill, expiry and the cap (`Reassembly.tla`) and the IP layer's slots (`Dispatch.tla`), each checked to refine a spec written from the RFCs (`RfcReassembly.tla`, `RfcIpInput.tla`); UDP sockets and their queues (`UdpSockets.tla`); the trusted-checksum flag, ready for the core `Packet` (`TrustedChecksum.tla`). Lean ([lean/](packet-udp/lean/README.md)): the RFC 1071 checksum and the RFC 1624 hop update, IPv4 header checks, UDP, reassembly (any order and copies give the original; overlaps kill; limits; Time Exceeded on timeout), IPv6 extension headers, and the ICMP and ICMPv6 the engine sends (81 headline theorems, standard axioms only). Headers and checksums in Kani. Resources, for all of TCP and below: reassembly, UDP sockets, the blocks from attach, the TCP stores, DNS parsing and the resolver's cache hold no more than they are charged at any moment (`Holding.tla`, counted Kani harnesses, costed sessions) | `Gen.lean` vectors replayed by `tests/ip_vectors.rs`, each reassembly step costed; `cargo xtask ip-verify lean|vectors|diff|all`; models named to `network/ip.rs`, `packet.rs`, `udp/proc.rs` and `udp/queue.rs`; Kani on the production parsers and stores | `cargo xtask ip-verify all` and `resources`; TLC per config; `cargo kani` |
| [`world-layers`](world-layers/README.md) | per-peer admission with holds and releases (`Admission.tla`), staging a machine's ports (`Staging.tla`); packet dispatch in Kani. TLA models and their controls pass; the current dispatch harness has never finished. | models named to `world/net/hosts.rs`, `tcp.rs`, `children.rs` | `cargo xtask verify world-layers` |
| [`world-net`](world-net/README.md) | attachments and routes (`Attachments.tla`), the port table (`Ports.tla`), and the routing table (`Table.tla`); prefixes in Kani | models named to `world/net/attachments.rs`, `network/route.rs` (prefixes) and `network/net/router.rs` (the routing table) | TLC per config; `cargo kani` |
| [`world`](world/README.md) | the world core in `src/world`, in Kani: `Env::wake_at` refuses a time not after now and keeps the earliest (passes); one step of one proc keeps the step guarantee (passes). In the explorer, one proc's step at a time: the step guarantee, no lost wake, a fired wake delivered once, no stale wait, a proc waiting for room readied once its bytes fit, and time moving (holds, with five controls); frames through the lanes and the edge stay in order, are not lost and stay bounded (holds, with two controls) | harnesses compiled into `src/world/mod.rs`, no stubs; the explorations on `World<S, P>` and the core's `Edge` and `Lane` | `cargo xtask kani fictionet lib world::proofs::<harness>`; `cargo xtask explore world-core world-edge` |
| [`qpack`](qpack/README.md) | Encoder and decoder agreement, acknowledged references, protected eviction, ordered feedback, and charged bounded table and blocked-section storage | Explorations of the production public API with complete logical state keys and allocation capacities; twelve wrong caller controls; nine private guard mutations cannot be expressed through that API | `cargo xtask explore qpack`; `cargo xtask verify qpack` also runs the allocator replay; finite bounds and scope are in the area README |

## Resource properties

The models above check what a protocol does. Resource properties check
what a step costs: that storage grows only after it is paid for, and that
the bytes a step copies stay linear in its input. A step can be RFC-correct
and still break them. The HPACK decoder copied an entry's name and value,
up to 64 KiB each, before it evicted, outside its charge, even for an entry
larger than the table. Joining a TLS handshake message was quadratic and
uncapped, and so was HTTP/1 head assembly.

The shared pieces are in [`resources/`](resources). An area adds all three
layers:

1. **TLA+: storage is reserved before it grows.** A step in TLA+ is
   atomic, so an entry added and the old ones dropped in one step look
   the same as the reverse order. `resources/tla/Resources.tla` makes the
   transient visible. A model keeps a store `[held, peak, reserved,
   short]` for each part of the code that holds storage, where `short`
   is the most it held past what was reserved at any moment of the step.
   Each step starts with `Begin`. The model threads the store through every allocation and
   free with `Grow` and `Shrink`, in the code's order, and through every
   charge with `Reserve`, `ReserveTo` and `Release`. Then it checks three
   invariants. `Paid`: no moment held more than was reserved at that
   moment; `Grow` and `Release` record the shortfall, so a step that moves
   storage (reserve the new block, grow it, free the old one, release its
   charge) is judged at each moment, not by its peak against the
   reservation it ends with, and a copy made before its charge fails even
   when the charge comes later in the same step. `WithinLimit`:
   the reservation stays within the budget's limit. `Tracks`: the store
   holds what the model's state says, which catches a step that forgot to
   thread it. Add `EXTENDS Resources`, and give TLC
   `-DTLA-Library=<repository>/verification/resources/tla`. Give the
   resource configs a control that does the old order and must violate
   `Paid`.
2. **Kani: production code allocates no more than its charge.** Kani
   ignores `#[global_allocator]`, so `resources/kani/counting.rs` stubs
   the standard library's allocation functions with ones that count. To
   use it, include the file at the crate root as `counting` (see its
   header). Write each harness as `counted_proof! { ... }` instead of
   `#[kani::proof]`, and run it with `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates -Z restrict-vtable`
   (the last keeps a harness that charges a `Budget` within memory, and
   proves no less).
   Inside the harness, build the state inside `measure` so that the
   counter sees all of it. Take the charge the code pays (the area's
   `most_held()`, or whatever the code charges), then run one step on any
   input of up to N bytes. Then state two bounds as inequalities. The
   step's `Cost.peak` is at most the charge. The bytes the step asked for
   (read `so_far()` before and after) are at most `per × input + fixed`.
   Name `per` and `fixed`, and say where each comes from. Never assert an
   exact count. The harness `the_counter_sees_every_allocation` fails if a
   toolchain routes allocations around the stubs. Make every allocation
   size and every collection length a constant on its path: use a choice
   among a few fixed shapes, and a concrete loop over counts. Leave the
   state undropped at the end (`mem::forget`). With symbolic sizes or
   counts, or with the drop glue, the HPACK harnesses ran CBMC out of
   16 GiB. A harness that still does not fit can be split into one per
   count.
3. **Replays: every step of a trace or vector run is costed.**
   `resources/alloc.rs` is the counting global allocator. It is the one
   `tests/it` uses, now shared. `resources/cost.rs` is the recorder.
   Include both with `#[path]` in the replay's test binary, and run each
   step through `Costs::step(input, charge, linear, ...)`. The step fails
   if the bytes live at once (counted from the session's start) pass the
   charge, or if the bytes asked for pass the `Linear` bound. On a
   reallocation the replay allocator moves the bytes live by the change
   in size, so a replay never sees the old and new allocations live at
   once; the Kani counting allocator does. Build what
   the session replays inside its steps. Make what the caller pays for
   before the step, such as the budget or a block sized to its bound.
   `Costs::held_charge` keeps a charge the way a holder keeps one that it
   never gives back. A step returns `Charged::new(value, charged)`, with
   `charged` the bytes it charged to a budget; `.moved(n)` adds what a
   reallocation moved into storage it charged, allowed in the linear
   bound only.
   `Costs::amortized` holds the linear bound over a session's steps
   together, for a holder that copies each byte a bounded number of
   times but not in the step that brought it (a store joining blocks).
   Each test ends a session with `Costs::print`, which prints a
   `CostLine` (`resources/line.rs`), and the area's command reports it.

Bytes copied are measured as bytes asked of the allocator. Every copy
into fresh storage is asked for first, so a step that copies all it holds
on each delivery breaks a linear bound once the input is long enough. A
copy into storage the step already holds is not counted. Where that
matters (a pool that recycles blocks), state the bound on what the pool
is charged instead.

Show that each layer catches the bug it is for. In a scratch commit,
restore the old code and confirm the Kani bound and the replay fail. For
the TLA+ model, the control config does the same. Record all of it in the
area's README. A bound that fails on the current code is a finding: report
it and fix the code. Never loosen the bound until it passes.

Wire the layers into the area's verify command with `xtask/src/resources.rs`.
`resources::kani` runs the named harnesses with the counting stubs and
`-Z restrict-vtable`, one at a time (`-j 1`). `resources::tlc` runs the
named configs and checks each against its first line (`\* Must pass` or
`\* Must violate <invariant>`). `resources::replay` runs the named tests,
which must pass and print at least one `CostLine`; a line that starts
like one but does not read back fails. Each area's command runs all three
layers, except where the table says a replay runs with the area's `diff`.

| Area | Command | Bounds proved | What each layer caught | Open gaps |
| --- | --- | --- | --- | --- |
| HPACK ([`hpack-grpc`](hpack-grpc/README.md)) | `hpack-verify resources`; replays in `hpack-verify diff` | neither table holds more than its charge at any moment; copying per block is linear (`HpackSync.tla`, Kani on the production insertion, every replayed block) | TLA+: `_without_evictfirst` and `_without_encevictfirst` violate `DecoderPaid` and `EncoderPaid`; Kani and replay: the allocate-before-evict decoder (d914d14e9) | none open |
| TLS ([`tls`](tls/README.md)) | `tls-verify resources` | both join buffers and the parse are charged before they grow, within 2 × and `ParsePer` × what was joined; bytes allocated ≤ 4 × bytes delivered (`Join.tla`); rustls's `DeframerVecBuffer::resize` for 1, 3 and 8 records (Kani); every replayed session of rustls and of the layer | TLA+: four controls (no doubling, charging the difference, no 64 KiB cap, no parse room); Kani: no doubling, charging the difference; replays: 600,410,229 bytes for 60,018 read with the old `resize`, 717,760,840 against 299,810 with the old layer join, and the parse and deframer fixes reverted | the layer's own join harness does not fit (Kani); client-auth buffers uncharged between steps (one 64 KiB message each); rustls's QUIC path has no budget, unused by the SDK |
| HTTP ([`http`](http/README.md)) | `http-verify resources`; replay in `http-verify diff` | HTTP/1 heads are paid before they grow and copy at most `CopyPer` × what was received; HTTP/2 header blocks and bodies are kept in segments that never move, a body of known length reserves at most the window with its first byte, a segment that fits with its place is never refused, and no moment holds more than what arrived, a share of it and a fixed term, or twice a body handed on whole (`Assembly.tla`, `HeldBound`, `NoRefusalWithRoom`); a body's first byte stays within its charge (Kani); the response queue stays within `SEND_CREDIT`, the receive window within its charge, a stalled stream waits at most `WriteTimeout` (`SendHold.tla`); every request vector, costed (replay); every HPACK block decodes alike whole and in pieces (`hpack-verify diff`) | TLA+: the head before 3271cfe52 and at 3271cfe52, `Respond` before bf20d67f4, allocate-before-charge, `ChargedBytes` before 84530d0d5, HTTP/2 storage that moves (`Assembly_block_moving`, `Assembly_body_moving`), a body reserving its whole length (`Assembly_body_length_whole`), a segment charged before its place (`Assembly_block_without_placefirst`, `Assembly_body_without_placefirst`), and three `SendHold` controls; replay: 1,877,416,964 and 260,172,451 bytes against 8,445,148 for the two old heads | Kani checks only a body's first step, and the head assembly not at all: longer harnesses do not fit; a budget that frees room in step with the pieces makes a head copy once a piece (`Assembly_head_budgetmoves`); an HTTP/2 body in more than one segment is copied once when handed on (known gaps) |
| TCP and below ([`packet-udp`](packet-udp/README.md)) | `ip-verify resources`; reassembly vectors in `ip-verify diff` | reassembly within its 4 MiB, a UDP socket within its budget, a TCP store within its charges plus `PLACES` (`Holding.tla`); a UDP socket holds and asks for no more than it was charged (Kani); reassembly, UDP floods, TCP stores, DNS queries and the resolver cache, costed (sessions) | TLA+: room-first, move-first, charge-first and headers controls; Kani: `Socket::keep` without its header charge; sessions: each of the five fixed bugs' old code, and a store that copies all it holds on each delivery | the reassembly, TCP store and third UDP harnesses do not fit (Kani); the cache's deduplication is quadratic in time; the count of queries the resolver holds at once is unchecked |
| Industrial protocols ([`ot`](ot/README.md)) | `ot-verify resources` | each server's answer holds no more than the `MOST_HELD` its responder charges first, and asks for no more than that (Kani on the largest shape of each command; every step of a long seeded session of each server) | see the area README | see the area README |
| Runtime, layers, SSH, WebSocket ([`layer`](layer/README.md), [`world-net`](world-net/README.md), [`ssh-layer`](ssh-layer/README.md), [`websocket`](websocket/README.md)) | `layer-verify resources`; `explore websocket` | a charged container never holds more than its budget while it grows, and a refusal allocates nothing; the report store, a limited cable and `PacketQueue` stay within their charges; the WebSocket decoder keeps ≤ `held()` ≤ its limit; SSH decoding before keys asks for at most the packet; the world's memory splits into charged payload, bounded overhead, topology the world makes and trusted application storage (`Memory.tla`, `Growth.tla`, `TransportMemory.tla`; 11 Kani harnesses; SSH and WebSocket replays; WebSocket allocation exploration) | TLA+: `Growth_without_chargemove`, `Growth_places_without_chargemove`, three `Memory.tla` store controls and `Memory_agentonpair`, two SSH controls; exploration: WebSocket copy before admission, unclamped growth and length reporting; Kani: the old container growth, an unpaid report, the old WebSocket growth, an SSH read that copies the packet first; replays: `exchange_scratch` returning 0 (2,784 bytes against 1,460), the old WebSocket code | a full deque with room to double, pushes from empty through a doubling, the whole of WebSocket `decode` (Kani, out of memory); no harness for `Children`'s places, SSH channels or encrypted SSH packets; this lane did not rerun WebSocket Kani under its smaller resource bound |
| S7comm ([`s7`](s7/README.md)) | `s7-verify resources` | costed server sessions and message reassembly at PDU lengths 240 to 960 stay within what the budget held and copy one byte a byte of input plus what they charged (replays) | replays: reassembly that grows a message a segment at a time, and answers written before their charge | the counted Kani harnesses do not finish yet; the world's own allocations (the records `Plc::szl` returns, block lists) are outside the connection's budget |

## What the models found in the code

Each area's README lists its own findings with the commits that fixed
them. The audit of 2026-11-09 found and fixed two:

- `Switch` held a write completion behind the leftovers of the layer it
  replaced, so a successor that waits for its writes before it reads (the
  HTTP/2 layer at its output bound) never read them: an h2c upgrade with
  pipelined requests whose responses passed 64 KiB hung. Fixed by
  `Port::urgent`, asked alike by `Chain`, `Children` and `Switch`, with a
  test in `switch.rs` (`layer/VERIFICATION.md`).
- The TCP listener let the connections waiting for accept pass the backlog
  when SYN cookies were in use: a kept handshake's ACK completed unchecked
  while a cookie's was refused. `ingress` now drops it, as Linux does, and
  the handshake sends its SYN-ACK again (`mptcp/tla/Listener.tla`,
  `tcp-layer/README.md`).

The RFC 9293 pass of 2026-11-10 (`tcp-rfc/README.md`) found six bugs in
the smoltcp socket, each fixed with a test: an ACK half the sequence space
from SND.UNA was taken as new, which stalled a connection and, on a socket
closed in SYN-RECEIVED, panicked the stack; a retransmitted bare FIN went
unanswered behind the challenge-ACK rate limit; SYN-SENT dropped a bad ACK
with PSH or FIN without a RST; text held past the peer's FIN was read
before the end of the stream; a second FIN dropped the ACK beside it; and
TIME-WAIT left a closed window's segment unanswered.

The TLS audit of 2026-11-10 (`tls-rfc`) found and fixed, in the vendored
rustls, each with a test that fails before: a record lost after
encryption that left the connection sending after the hole, and a record
under new keys sent without the KeyUpdate before it (both needing an
encrypter that over-allocates); record sizes and alerts that departed
from RFC 8446 §5 and RFC 5246 §6.2 (unprotected records up to 2^14 + 2047,
oversize TLS 1.3 records decrypted, a legal 2^14 + 2048 TLS 1.2 record
refused, decode_error where record_overflow or unexpected_message is
named); and EndOfEarlyData taken without ending its record, so a Finished
in the same record went under the early keys (RFC 8446 §5.1, upstream
too). Departures left as they are, and what to re-check after the move to
rustls's unbuffered API, are in its README.

And two found by reading a model's abstractions or a harness against the
code: an NXDOMAIN's copy under the type it answered outlived the entry
under ANY when a later NXDOMAIN of another type replaced that entry with a
shorter one, so data at the name no longer ended it (fixed in
`Cache::exists`, with a test in `tests/it/dns/cache.rs`); and
`Stream::with_next` judged a `Need` against the buffer's room before the
limit followed a capacity the decoder had just raised, so such a decoder
was reported `Stuck` (fixed, with a test in `codec/tests.rs`; the Kani
harness `an_honest_decoder_is_never_stuck` covers it).

The RFC 9113 models of 2026-11-10 (`http2-layer/README.md`) found and
fixed eleven departures, each with a test that failed before its fix. In
`Http2`: the reset list forgot a stream a second after its reset, so late
trailers ended the connection; a full reset list remembered no new reset;
a reset of a stream already closed was remembered, so HEADERS on a
skipped stream was ignored; RST_STREAM followed a 431 on a closed stream;
a refusal during graceful shutdown queued the shutdown's PING after the
final GOAWAY; and an ended response still moved with an initial window
change, so a window at 2^31 - 1 failed the connection. In `Session`: a
client PUSH_PROMISE was refused only at the end of its block, or not at
all on a reset stream; a stream window overflow and a zero increment on a
stream stopped the direction instead of ending the stream; overflow was
judged against the wrong initial window while a smaller one waited for
its ACK; and ended streams moved with an initial window change. The HPACK
Lean model found no departure.

The HPACK resource properties of 2026-11-10 (`hpack-grpc/README.md`)
found three more ways a table held more than its charge for a moment,
all now fixed:

- `Encoder::write_block` still copied an entry and then evicted, the
  decoder's bug that d914d14e9 fixed. It now does as the decoder does,
  with a test that fails before the fix.
- `Table::index` copied a literal or static name before the eviction
  that made room. Only a name the dynamic table holds has to be read
  first, and sharing it allocates nothing. Any other name is now copied
  after the eviction.
- `DynamicTable::most_held` left out the moment the entry slots double,
  when the old and the new are both allocated. It now counts that moment.
  The server's charge at 4096, 12,288 bytes, is unchanged: the most slots
  that can double there are 64, and three times 64 is within the 256
  already counted.

Three more were fixed after them, each with a test on the counting
allocator that fails before its fix (`tests/it/hpack_codec.rs`):

- `Table::most_held()` understated a table's storage once its limit had
  fallen, because the entry slots it grew stay allocated: 2,073 bytes
  held against 192. `DynamicTable::most_held_at` counts the slots held.
  The server charges once at open and never lowers its own limit, so it
  was not affected.
- `DynamicTable::held()` left out each shared name's allocation header,
  up to 23 bytes an entry.
- The capture dissector's `PartialBlocks::held()` reported the table's
  RFC 7541 size and the length of a waiting block, not their storage:
  1,757 bytes against 3,335 allocated.

The resource properties of the runtime and layer machinery, SSH and
WebSocket (`cargo xtask layer-verify resources`; `layer/README.md`,
`world-net/README.md`, `ssh-layer/README.md` and `websocket/README.md`)
found three more, each fixed with a test that fails before:

- A charged container (`ChargedDeque`, `ChargedVec`, `ChargedBytes`) and
  `Children`'s places grew by reallocating after charging only the new
  size, so for the moment the items moved the old allocation and the new
  were both live past the charge: 192 bytes against a limit of 130. A
  growth now charges the old allocation with the new in one step, and a
  shrink charges the smaller allocation before it moves (84530d0d5).
- `PACKET_COST` left out the backing's record each queued packet keeps
  alive, so a limited cable of tiny packets held about twice what it
  counted. `PacketQueue` and the `delay` and `bottleneck` queues kept
  their packets in a `VecDeque` nothing paid for, and the link queues
  counted a packet's length, not its capacity. The cost now counts the
  record, and both queues charge their places as they grow.
- The WebSocket message decoder grew a fragmented message past its limit
  by doubling, while `held()` reported its length: twelve bytes allocated
  at a limit of ten, `held()` nine. The growth now stops at the limit,
  and `held()` reports the allocation.

`world-net/README.md` also splits the whole world's memory four ways:
charged payload, bounded engine overhead, topology state and trusted
application allocations, checked in `world-net/tla/Memory.tla`.

And one difference of order. Since the buffers round, `Representations`
borrows strings without decoding them, so of two faults in one literal a
truncated value, a bad index or an owed size reduction is reported before
an invalid Huffman name, where the Lean model decoded as it parsed and
reported the Huffman error first. RFC 7541 orders no decoding error
before another (each is `COMPRESSION_ERROR`), so the code's documented
order stands and the model now takes it; `decodeBlock_ok_iff` proves the
model's two readings accept the same blocks. All eight seeds of
`hpack-verify diff` pass.

The TLS resource properties of 2026-11-10 (`tls/README.md`, "Resource
properties"; `cargo xtask tls-verify resources`) found three more in the
vendored rustls, each fixed with a costed test that fails before:

- rustls's read buffer, which reads every ClientHello through the
  Acceptor, grew to exactly the record arriving, so a hello sent a byte a
  record was moved once a record: 600,410,229 bytes asked of the allocator
  for 60,018 read, the layer's bug of the security review on the buffered
  path. It also held the old and the new allocation with only the new
  charged. It now doubles, charged in full while the old one is held
  (3675b51f1).
- Parsing a handshake message charged nothing, and a hello parses into up
  to 15.7 times its size in the replays: 590,984 bytes held uncharged by
  the `Accepted` the layer keeps while the world picks a config. Room for
  what parsing allocates is now charged before a message is taken
  (db6df25cc).
- The handshake deframer cut a whole record into one span a message: a
  record of 4,000 empty messages held 180,768 bytes against 21,346
  charged. It now cuts a message at a time (6c37525d7).

The HTTP resource properties of 2026-11-10 (`http/README.md`, "Resource
properties") found two joins that copied everything they held once a
piece, both fixed in bf20d67f4 with a test on the counting allocator
that fails before:

- HTTP/1 head assembly, when the budget had no room to double its block,
  took one of exactly what the delivery needed, so every later byte of a
  head copied the head: 297 MB asked of the allocator to join 41 KB. It
  now takes the largest block the budget has room for.
- `Respond` grew a request body to exactly its length on every DATA
  frame: 202 MB for 20,000 one-byte frames. It now doubles.

They also found `ChargedBytes` growth holding the old allocation and the
new one with only the new one charged, which the layer area's 84530d0d5
fixed (above), and that a client that frees its budget a little before
each piece can still make a tight head copy once a piece (known gaps
below).

Once growth paid for its move, three `serve_limits` HTTP/2 tests failed
on their budgets: an 8,800-byte echoed body got a 503 (its last growth
needed 6,425 bytes against 4,926 free), and a 4,096-byte header could
no longer be joined (growing out of the 2,057-byte floor needed 2,841
bytes against 2,048 free). HTTP/2 storage now never moves. Split header
blocks are kept in `ChargedSegments`, one more segment charged for each
growth, and decoded across the segments where they lie (`codec::Pieces`);
a body whose `content-length` is known takes one allocation of that
length, or of the exchange's window if that is less, with its first
bytes; past that, and for a body of unknown length, it is kept in
segments. The three tests pass on their budgets as they were.

The resource properties of TCP and below (November 10,
`packet-udp/README.md`, "Resource properties") found five more, each
fixed with a test that fails before its fix:

- Fragment reassembly counted a third of what it held against its
  4 MiB: 40,000 one-fragment packets held 15.2 MB. Its maps are now
  `BTreeMap`s, its costs cover each entry's share of its trees, it makes
  room before it copies a fragment in (for the same packets, so the Lean
  vectors still agree), and a first fragment kept for its answer is moved,
  not copied. `Reassembly::MOST_HELD` is the bound.
- A UDP socket charged 64 bytes a datagram for a chunk header and a queue
  place of 176, in a queue that never gave places back: one-byte
  datagrams held 228 bytes each against 65 charged. The queue is a
  `ChargedDeque` now, and each datagram charges `Chunk::HEADER`.
- A packet from attach longer than a block was copied into storage
  nothing paid for. It is paid from the sandbox's budget first, or
  dropped.
- `PLACES`, a TCP socket's open charge, left out the header of each
  backing its stores retain: up to 12 KiB a connection beside the 5 KiB
  charged.
- A parsed DNS query kept every record it carried, each compression
  pointer decoded to a name of up to 255 octets: a 64 KiB query kept
  2.2 MB while the resolver answered it. It keeps none of them now.

## Known gaps

- **A budget that frees room in step with the pieces.** An HTTP/1 head
  that the budget cannot double takes the largest block that fits. A
  client whose other connections free a little of the budget before each
  piece makes each such block a piece larger, so each piece copies the
  head again (`Assembly_head_budgetmoves`). With the budget as it is, a
  head moves at most once more. HTTP/2 header blocks and bodies are kept
  in segments that never move, so the same budget changes nothing there
  (`Assembly_block_budgetmoves_base`).
- **An HTTP/2 body of unknown length is copied once when it is handed
  on.** A handler reads a body in full as one chunk
  (`Body::bytes`), so a body without `content-length` kept in more than
  one segment is copied into a chunk of its length, charged first, when
  it is handed on (`Body::from_segments`), or answered `503` if there is
  no room. For that moment the budget needs the body twice. A body of
  known length is reserved once and handed on where it lies; a body of
  unknown length that fits its first segment is not copied.

- **Reported, not fixed.** From the models and their audit, each with its
  scenario in the area's README or VERIFICATION: `offer` in `tcp/engine.rs`
  returns at `UP_ROOM` and a second ready connection with accept credit
  waits for the next `completed`, `housekeeping` or `Accept`; the
  default-route fallback (`on_unreachable`) is not restored once an
  internet sandbox was attached and detached (`world-net`); a host placed
  at an address an outside peer was using keeps that peer's connections
  through the route alive at detach (`world-net`); HTTP/1 dissection skips every later head after a gap inside a
  body instead of resyncing at the next request line (`dissector`);
  application packets from an SSH client past 128 or 256 KiB between the
  server's rekey KEXINIT and the client's fail the connection, and an
  unknown SSH channel type is refused with reason 1 rather than 3
  (`ssh-layer`); `native.rs`'s `after` buffer is dead code. (HEADERS on a
  stream the client itself reset ends the connection; RFC 9113 allows that,
  and the stream error once listed here is RFC 7540's rule, `http2-layer`.)
- **The TLS layer's three Kani harnesses and the 18 PLC harnesses are
  open.** Each reaches CBMC and runs out its 60 s without a verdict. Kani
  0.68 with CBMC 6.11 drops variants of a joined enum value that neither
  path built, so a harness drops a `Chunk` that does not exist. Its drop
  reaches `Chunk::drop`'s `Weak::upgrade` of the pool link, whose
  compare-and-swap retry CBMC unrolls without bound on unknown values.
  The reproductions are in the CRM at
  `crm/upstream-bugs/kani-empty-vec-drop-in-arc-20261113.md`, and the runs
  in `tls/VERIFICATION.md`. The harnesses move to the core's integer
  budgets in M7. The pool's `waiter: Option<Waker>` (`buf/src/pool.rs`) is
  the same fan-out through a waker's function table that the budget's
  waiters no longer have; M7 drops it.
- **Most of TCP and below's counted Kani harnesses do not fit.** Of
  the resource harnesses for reassembly, UDP and the TCP stores
  (`packet-udp/README.md`, "Kani"), two UDP ones and the counter's check
  in smoltcp finish; the third UDP one runs out of 14 GiB, and the three
  reassembly and five store harnesses run past 25 minutes (the
  `BTreeMap`s' node code, and the 64-piece array `RxStore::insert`
  keeps). The costed sessions check the same bounds on the same code.
- **Harnesses that drive a `Driver` or wake a `Waiter` do not finish.**
  `cargo kani -p fictionet` compiles again at 2aafab0c8 (the buffers round
  had broken `layer/kani/mod.rs`, `layer-runtime/kani/framed.rs`,
  `world-layers/kani/dispatch.rs` and `http/kani/smuggling.rs`), and
  `cargo xtask hpack-verify resources` passes with nothing switched off.
  Of the four areas' harnesses run on November 10: all 45 in
  `smuggling.rs` do as they must (32 proofs pass, 13 controls fail); in
  `layer/kani/mod.rs` 21 of 24 pass, nine of them with Kani's
  `-Z restrict-vtable`, which limits a trait object's calls to the types
  that make one. Not finished: `a_release_after_a_refusal_wakes_once` and
  `starved_is_a_need_over_the_limit_and_never_wakes` (out of memory at
  14 GiB), `stream_credit_splits_keep_the_allocation_owned`, the
  `Framed` harnesses that drive a `Driver` (two tried, the rest not run)
  and `a_host_packet_goes_only_to_its_transport` (25 minutes each). A
  `std::task::Waker`'s vtable is plain function pointers, which CBMC lets
  call every function of their type; `Driver` and those two harnesses
  hold one (`layer/VERIFICATION.md`, "Kani after the buffers round").
- **TLS allocations a client sets that stay uncharged between steps.**
  With a config that asks for client certificates, TLS 1.2 keeps every
  handshake message in `HandshakeHash`'s `client_auth` buffer until the
  client's CertificateVerify, and TLS 1.3 keeps the client's chain until
  the next message; each is at most one 64 KiB message. rustls's QUIC path
  has no budget; the SDK makes no rustls QUIC connection (`tls/README.md`).
- **Kani execution is incomplete.** Each area's README distinguishes
  successful proofs from harnesses that have never finished.
  The buffer, TCP store, and world dispatch commands report their actual
  verdicts; their presence in this index does not claim a successful proof.
- **The routing exploration covers data, refusals and closed inputs.**
  `cargo xtask explore route` runs the real `Chain`, `Switch` and
  `Driver` over those, and the urgent edge over one write completion;
  resets, ends of input, timers and work are checked by the unit tests.
  Besides the explorations, `ssh-layer`'s
  `Transport.tla` traces are replayed on the production SSH transport and
  `tls-rfc` has trace checks (handshakes and record-layer schedules of the
  vendored rustls); Lean vectors tie DNS, MPTCP, HPACK, the HTTP/1
  decoders, the TLS record checks, and the IP, UDP and ICMP code; the
  TLA+ models elsewhere are hand-written descriptions checked by reading.
- **Property-based tests of the tricky parts were not written in this
  pass**: byte-stream splits and coalescing through each layer and
  `Chain`, `Switch` handoff of unread bytes under random chunking,
  `Children` isolation, ready lists, the deadline heap and credit under
  random schedules, budgets charged before growth, TCP and the observer
  under loss, reordering, duplication and overlap, IP reassembly per
  scope, TLS records at every boundary, HTTP/1 framing, HTTP/2 flow control
  and HPACK tables, WebSocket fragmentation, DNS message parsing and
  compression pointers, SSH channel windows. The existing unit tests cover
  fixed cases of each; `src/stdlib/layer/tests.rs` has the seeded
  `cuts`/`segmentations` style to build on.
- **Two retained must-pass configs are documented expected failures**:
  `http/Tunnel_doc_room` and `http/Tunnel_empty_chunks`. The stronger DoT and
  HTTP/2 request-order claims are now expected Rust counterexamples in
  `cargo xtask explore tls-dns`; the area's README explains why.
- The abstractions each model makes, and which real behaviors they could
  hide, are listed under "What the model leaves out" in every README.
