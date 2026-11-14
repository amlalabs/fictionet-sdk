# SSH as a layer

The Rust replacement lane is incomplete. `cargo xtask explore ssh-adjust`
explores the production channel's receive accounting. The transport,
authentication, whole-channel lifecycle and honeypot models remain because
their complete Rust replacements have not landed. The Lean file and real-peer
tests are unchanged.

## Rust exploration

`explore/src/ssh_channel.rs` schedules every receive, child credit return and
advertisement for one 64 KiB window in 64 packets of 1 KiB. It calls the same
channel methods used by the service. Its key contains every field of the real
`Channel`, plus consumed packets, held input and the adjustment count. This
component has no clock or timers. The bound is one million states and the
runner rejects an unfinished search.

| Property | Check on Rust | Expected verdict |
| --- | --- | --- |
| `Few` | Adjustments never exceed floor(log2 64) + 1. | Holds. |
| `NeverDry` | With no advertised bytes and credit available, an adjustment is due. | Holds. |
| `WithinCredit` | Advertised bytes never exceed receive backing. | Holds. |
| Credit conservation | Receive backing plus input held by the child equals the initial window. | Holds. |
| `BelowBound` coverage | Require fewer than seven adjustments in every state. | Violated by `BoundReached`. |
| Per-packet control | A caller advertises every credit return through the same channel API. | Violated by `Few`. |

The coverage case is a reachability check, not a broken implementation. The
per-packet caller is the wrong part. Neither bypasses the real receive debit or
credit return. This is a safety exploration; it makes no claim that a peer
eventually sends or a child eventually releases its input.

The lane run of `cargo xtask explore ssh-adjust` finished every case without
reaching a ceiling:

| Case | States | Transitions | Time | Verdict |
| --- | ---: | ---: | ---: | --- |
| Production policy | 51,907 | 106,086 | 435.29 ms | Holds. |
| Bound coverage | 9,555 | 13,032 | 38.00 ms | `BoundReached`, as expected. |
| Per-release control | 248 | 304 | 1.20 ms | `Few`, as expected. |

The explorer test also replays both violation paths and checks the same
property again. The thirty SSH boundary regressions passed after extracting
the channel methods. Formatting and all-target clippy passed for the changed
crates. Documentation also passed with warnings denied after correcting three
existing documentation links. Commands used the lane target directory, eight build jobs and the
16 GiB systemd scope.

## Remaining replacement work

The following properties still have no complete Rust exploration. Existing
regressions and encrypted trace replays are useful evidence, but do not explore
all schedules. Their models and controls remain runnable.

| Model | Properties still needing exploration | Required production state |
| --- | --- | --- |
| Transport | `NoServerFault`, `SequenceAgreement`, `KeyAgreement`, `NoApplicationInExchange`, `ExchangeOrder`, `ExtInfoPlacement`, `StrictEnforced`, `ExchangeEnds`, `Established`, and full-run coverage. | Both directions' cipher, MAC and compression state, exchange state, queues and peer state. |
| Auth | `NoServerFault`, `AnsweredInOrder`, `NoServiceBeforeSuccess`, `NoSuccessWithoutProof`, `RequestsAnswered`, and pipelined-success coverage. | Real service authorization, challenge, delayed-failure timer, queues, handler decisions and client requests. |
| Boundary | `Authenticated`, `Negotiated`, `FactoryAfterOpen`. | Service and transport state together with the actual child factory. |
| Channel | `ReservedBeforeConfirmation`, `ReceiveWindow`, `AdvertisedCapacity`, `SendWindow`, `DirectionalEof`, `EofOnce`, `Retired`, `NoTimer`, `NoWork`. | Service channel slots and queues, receive reservation, child ownership, timers and work. |
| Close | `NoServerFault`, `OneOpenReply`, `ReasonCode`, `NothingAfterClose`, `NoDataAfterEof`, `RepliesSolicited`, `CloseAnswered`, and late-arrival coverage. | Real service, session and children, both FIFO links and client state. |
| Completion | `Fence`, `Exact`, `WireConservation`. | Flights and output ownership, queued notifications, live and retired children, and notification consumption. |
| Epoch | `EpochOrder`, `OutgoingOrder`. | Incoming key installation between decodes and outgoing encrypted flights. |
| Honeypot | `NeverExecute`, `StopInput`. | The actual demo application and shell, terminal editing, session callbacks and connection draining. |
| TransportMemory | `StatePaid`, `PacketPaid`, `BudgetWithinLimit`, `StateWithinLimit`, `StateTracks`, `PacketTracks`, `Shape`. | Transport storage and budget state, with allocation peaks inside decoding and handling. |
| Window | `ReceiveWindow`, `WindowAccounting`, `AdvertisedWithinCredit`, `AllClosed`. | Actual echo sessions and channels, both wire queues and the client's bounded queues. |

Transport keys cannot currently expose the opaque ring keys, expanded AES and
compression state. Counters or replay history would not be a snapshot of that
stored state. A substitute packet transport can exercise the service boundary,
but cannot replace checks on the standard transport. Whole-service snapshots
must also include charged queues, slots, scopes, child lifecycle and timers
relative to the clock; the adjustment key is not a substitute for them.

Many retained controls alter hardcoded service paths rather than a replaceable
public component. A bad handler cannot bypass the service's authentication
gate, and a malformed completion amount changes the carrier premise rather
than implementing the completion model's wrong accounting. These are not
implemented Rust controls. In particular, both transport memory controls,
`without_chargecopyfirst` and `without_chargescratch`, still need checks of
actual allocation peaks and remain in TLA+.

Kani was not run for this lane: `cargo xtask kani` currently launches its own
12 GiB scope, so an enclosing 4 GiB scope cannot enforce the requested limit.
No harness was changed, and no result within 60 seconds and 4 GiB is claimed.

These finite TLA+ models check the transport/authentication boundary, ordered
key changes, completion ownership, channel lifecycle and the honeypot policy.
The positive Kani harnesses call production Rust arithmetic in
`src/stdlib/services/ssh.rs`. Each model has source references in its header.
These are bounded checks of the specified transitions, not a refinement proof
of all Rust code or a cryptographic proof of SSH.

## Conformance with the RFCs (2026-11-10)

Four models put the server as written against any client the RFCs allow,
over FIFO links, and check what the RFCs require of both sides. The Rust
exploration above counts window adjustments at full scale. Each header names the RFC sections
and the source functions it follows.

| Model | What it checks | Bounds and why |
| --- | --- | --- |
| `Transport.tla` | RFC 4253 sections 6.4, 7, 7.1, 7.3; strict KEX; RFC 8308 section 2.4. Version, KEXINIT both ways, ECDH, NEWKEYS per direction, rekeys started by either side or both at once with data in flight, first_kex_packet_follows with a right or wrong guess, IGNORE. `SequenceAgreement` and `KeyAgreement` (every packet opens under the receiver's own number and key, across wraps and NEWKEYS), `NoApplicationInExchange`, `ExchangeOrder`, `ExtInfoPlacement`, `StrictEnforced`, `NoServerFault`; `ExchangeEnds` and `Established` under fairness. | Sequence numbers modulo 4, so every run wraps; one rekey started by each side; two application packets each way; one IGNORE and one guess. |
| `Auth.tla` | RFC 4252 sections 5, 5.1, 5.3, 7; RFC 4256 section 3. Pipelined requests of every kind, partial success, delayed failure, probes, signatures that do not verify, keyboard-interactive, connection messages before and after success. `AnsweredInOrder`, `NoServiceBeforeSuccess`, `NoSuccessWithoutProof`, `NoServerFault`; `RequestsAnswered`. | Three requests, below `max_attempts`; user and service names fixed (a change is a disconnect the RFC allows). |
| `Close.tla` | RFC 4254 sections 5.1, 5.3, 5.4, 6.10. One OPEN_CONFIRMATION or OPEN_FAILURE per open with the cause's reason code (limit, declined or refused: 1; failed before confirmation: 2; no memory for the opening or the child: 4); data, requests with and without want_reply, EOF and CLOSE from both sides, including what the client sent before it had the server's CLOSE. `OneOpenReply`, `ReasonCode`, `NothingAfterClose`, `NoDataAfterEof`, `RepliesSolicited`, `NoServerFault`; `CloseAnswered`. | One channel; two data packets and two requests from the client, two data from the server. Windows are `Channel.tla`'s and `Window.tla`'s subject. |
| `Window.tla` | RFC 4254 section 5.2 on echo channels against russh 0.64: one loop that pushes every channel message into a queue of `channel_buffer_size` places and sends nothing while a push waits. The client of `full_windows_on_open_channels_finish_with_an_adjustment_per_half_window` (all channels open, then each sends a full window and EOF before it reads) and one that reads while it sends. `ReceiveWindow`, `WindowAccounting` (what the peer may send equals what it was told, less data on the way, plus adjustments on the way), `AdvertisedWithinCredit`; `AllClosed` (no stall) under fairness. | Batch: 2 channels, window 4, 4 one-unit packets each, queue 8. Reads: 1 channel, window 2, 4 packets (so adjustments are needed), queue 2; two channels did not finish in 24 minutes. The queue is scaled with the window; see Adjust. |

So the half-window policy (df905b036) sends at most 7 adjustments per 64 KiB
window whatever the child's timing, and some order reaches 7. With the exec
reply and 64 echoes that is 72 messages per channel, under russh's 100; the
per-packet policy it replaced sends 64, which with the echoes is 129. Each
channel's queue is its own and the batch client reads a channel's queue only
after it has sent on it, so the bound holds for any number of channels;
`Window_batch` checks two. `Window_tight` shows the scaled bound is exact
(queue 7 stalls), and `Window_perpacket` that the old policy stalls with the
queue the new one needs. A client that sends more than one window before it
reads gets one echo per packet, so its queue fills whatever the adjustment
policy; that is outside what any server can promise.

| Baseline | Generated | Distinct |
| --- | ---: | ---: |
| `Transport_base` (strict, ext-info-c) | 190,337 | 74,659 |
| `Transport_loose` (neither) | 126,452 | 45,007 |
| `Transport_inject` (`StrictEnforced` only) | 178,268 | 71,038 |
| `Auth_base` | 84,922 | 30,986 |
| `Auth_badhandler` (a handler that accepts unverified signatures) | 89,313 | 32,274 |
| `Close_base` | 892,058 | 261,598 |
| `Window_batch` | 700,230 | 239,048 |
| `Window_reads` | 46,275 | 16,477 |

Controls. Each must fail the named property and did:

| Configuration | Mutation | Fails |
| --- | --- | --- |
| `Transport_reset` | reset sequence numbers at NEWKEYS without strict KEX | `SequenceAgreement` |
| `Transport_keep` | keep them under strict KEX | `SequenceAgreement` |
| `Transport_sendinkex` | `write_packet` while the server's KEXINIT is out | `NoApplicationInExchange` |
| `Transport_strictlax` | no strict checks; the client sends IGNORE during the initial exchange | `StrictEnforced` |
| `Transport_noguess` | handle a wrongly guessed ECDH_INIT | `NoServerFault` |
| `Transport_extrekey` | EXT_INFO after every exchange | `ExtInfoPlacement` |
| `Auth_nowait` | the code before cca5c2ae2: take a request while a failure waits | `NoServerFault` |
| `Auth_strictsig` | the code before cca5c2ae2: disconnect on a bad signature the handler rejected | `NoServerFault` |
| `Auth_trustsig` | let a handler's Accept of a bad signature through | `NoSuccessWithoutProof` |
| `Auth_deliver` | pass a connection message on before success | `NoServiceBeforeSuccess` |
| `Auth_answerafter` | answer requests after SUCCESS | `AnsweredInOrder` |
| `Close_latefault` | the code before cca5c2ae2: fail on data or a request after our CLOSE | `NoServerFault` |
| `Close_allone` | the code before 96688e01c: reason 1 for every refusal | `ReasonCode` |
| `Close_replyafter` | answer a request after our CLOSE | `NothingAfterClose` |
| `Close_doubleclose` | answer CLOSE after sending one | `NothingAfterClose` |
| `Window_perpacket` | the per-packet adjustment policy | `AllClosed` |
| `Window_tight` | queue 7 | `AllClosed` |
| `Window_never` | no adjustments | `AllClosed` |
| `Window_over` | advertise one unit more than owed | `AdvertisedWithinCredit` |

Coverage configurations must fail their predicate, which shows the runs the
baselines rely on exist: `Transport_coverage`, `_coverage_strict` and
`_coverage_wrong` (a quiet end after a rekey started by each side, all data
both ways, a right or a wrong guess, an IGNORE), `Auth_coverage` (success
after three pipelined requests), `Close_coverage` (data and a request with
want_reply arrive after the server's CLOSE).
All did.

`Transport_pending` models the former fixed holding cap as a failure.
The implementation now charges queue growth to the connection budget and
waits when that budget refuses a charge; the model still describes the old cap.

### Tied to the code

* `src/stdlib/protocols/ssh/transport/replay.rs` replays the coverage traces
  in `traces/` (TLC's action names, one per line, regenerated with the
  command below) on the production `Transport`, step for step, against a
  client written from the RFCs with real X25519, ChaCha20-Poly1305 and Ed25519.
  Every server packet must open under the client's own sequence number and
  key, the server must sign the exchange hash the client computed, and the
  model's order, EXT_INFO and §7.1 checks are made on the bytes. Without
  strict KEX the sequence numbers start at `u32::MAX - 1` and wrap. The
  `inject` trace must be refused at the injected IGNORE. With the incoming
  sequence number reset at every NEWKEYS the replay fails at step 18.
* `cargo xtask explore ssh-adjust` replaces the adjustment model and its
  three configurations, together with the old bespoke search in the service
  tests. The properties, control and complete key are described above.
* `lean/Adjust.lean` proves, for every u32 and u64 value, the facts the
  bounded models rely on: consuming and crediting keep advertised within
  receive, an adjustment tells exactly the credit and never overflows, a peer
  with no room hears of any room owed, each adjustment at least doubles what
  the peer may send, and none is due while the peer has more than half the
  credit. Core Lean 4.35, `omega` only; axioms `propext`, `Classical.choice`
  and `Quot.sound`.
* The Auth and Close models are tied by the three tests below, each run
  against the code before the fix.

### Departures found

Fixed in cca5c2ae2, each with a test that fails on the code before:

* Data, a request or EOF the peer sent before it had our CLOSE failed the
  connection and every sibling channel (RFC 4254 section 5.3). Now dropped,
  with no reply on the closed channel.
  `what_the_peer_sent_before_our_close_arrived_is_dropped`.
* A USERAUTH_REQUEST that arrived while an earlier failure waited out its
  delay failed the connection (RFC 4252 section 5 lets a client send
  requests without waiting). Nothing more is read until the delayed FAILURE
  is out. `a_request_sent_before_the_last_failure_waits_for_it`.
* A signature that did not verify ended the connection even when the handler
  rejected it (RFC 4252 section 7: answer with FAILURE). A handler that
  accepts an unverified signature still ends it.
  `a_signature_that_does_not_verify_is_answered_with_failure`.

Fixed:

* **Packets during a server-initiated rekey.** The held payloads keep their
  charges and queue places grow against the connection budget. A refused
  charge leaves the next packet in the transport until memory frees. After
  the exchange, every packet is handled in order.
  `rekey_holds_many_packets_until_their_ordered_replies_can_be_sent`,
  `rekey_holds_large_payloads_until_their_ordered_replies_can_be_sent` and
  `rekey_waits_for_queue_memory_without_taking_the_packet` cover both former
  caps and a refused growth followed by recovery.

Reported, not fixed:

* **Unknown channel types are refused with reason 1.** `SessionLayer`
  answers `Accept(false)` for a type it does not run, which becomes
  ADMINISTRATIVELY_PROHIBITED; RFC 4254 section 5.1 has
  UNKNOWN_CHANNEL_TYPE (3) for it. `ChannelCommand::Accept` carries no reason,
  so this is an API change.

### Not covered

Algorithm negotiation beyond the guess, key derivation inputs other than the
X25519 path the replay uses, AES-GCM in the replay, DISCONNECT, rekeys driven
by the real `needs_rekey` limits, user or service name changes, the
`max_attempts` disconnect, X11 and agent forwarding, global requests,
`exit-signal`, server send windows smaller than the echo (the output limit
and the client's window are taken as never binding in `Window.tla`), and two
channels in the reading-client configuration. The models are hand-written
from the code; `Transport.tla` is tied to it by replay. The adjustment
exploration runs on the production channel directly.

Rerun one configuration as below (from `tla/`), one at a time:

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=3G \
  -p MemorySwapMax=0 ~/.cache/adorably-fv/jdk/bin/java -Xmx2g \
  -cp ~/.cache/adorably-fv/tla2tools.jar tlc2.TLC -workers 2 \
  -metadir <dir outside the tree> -config Transport_base.cfg Transport.tla
```

Regenerate a trace by running its coverage configuration and keeping the
action names: `... -config Transport_coverage.cfg Transport.tla | grep -E
'^State [0-9]+: <' | grep -v 'Initial predicate' | sed -E 's/^State [0-9]+:
<([A-Za-z]+).*/\1/' > ../traces/loose.txt` (`_coverage_strict` gives
`strict.txt`, `_coverage_wrong` `wrong.txt`, `Transport_strictlax`
`inject.txt`). Check the Lean file with `lean lean/Adjust.lean`.

## Properties and negative controls

Every row has a passing baseline and a mutation configuration that must fail
**the named invariant**, not parsing, deadlock, an unrelated assertion or a
resource limit. Configuration names below are relative to `tla/` and include
`.cfg`. Each baseline checks every invariant of its module.

| Baseline | Property | Mutation configuration | Why the mutation fails |
| --- | --- | --- | --- |
| `Boundary_base` | `Authenticated` | `Boundary_authentication` | Deliver a connection open before authentication succeeds. |
| `Boundary_base` | `Negotiated` | `Boundary_failure` | Deliver queued application input after fatal negotiation failure. |
| `Boundary_base` | `Negotiated` | `Boundary_rekey` | Deliver queued application input while rekeying. |
| `Boundary_base` | `FactoryAfterOpen` | `Boundary_factory` | Construct an application child before an authorized open. |
| `Epoch_base` | `EpochOrder` | `Epoch_install` | Decode the packet after NEWKEYS before installing its incoming epoch. |
| `Epoch_base` | `OutgoingOrder` | `Epoch_fifo` | A later encoded packet overtakes the head of the output queue. |
| `Completion_base` | `Fence` | `Completion_fence` | Credit plaintext after only part of its encoded flight completes. |
| `Completion_base` | `Exact` | `Completion_take` | Leave an emitted credit pending and count it again. |
| `Completion_base` | `WireConservation` | `Completion_count` | Count two delivered bytes for one byte removed from a flight. |
| `Channel_base` | `ReservedBeforeConfirmation` | `Channel_reserve` | Confirm an accepted child before receive backing is reserved. |
| `Channel_base` | `ReceiveWindow` | `Channel_receive` | Consume data after the advertised receive window is exhausted. |
| `Channel_base` | `AdvertisedCapacity` | `Channel_advertise` | Advertise one byte more than the reserved receive credit. |
| `Channel_base` | `SendWindow` | `Channel_send` | Send without sufficient peer window or granted command credit. |
| `Channel_base` | `DirectionalEof` | `Channel_inputeof` | Deliver data after peer EOF. |
| `Channel_base` | `DirectionalEof` | `Channel_outputeof` | Send data after local EOF. |
| `Channel_base` | `EofOnce` | `Channel_eofonce` | Send EOF twice. |
| `Channel_base` | `Retired` | `Channel_retire` | Keep the application child alive after local close. |
| `Channel_base` | `NoTimer` | `Channel_timer` | Retain a child timer after retirement. |
| `Channel_base` | `NoWork` | `Channel_work` | Retain child work after retirement. |
| `Honeypot_base` | `NeverExecute` | `Honeypot_execute` | Execute a submitted line, exec or subsystem request instead of hanging up. |
| `Honeypot_base` | `StopInput` | `Honeypot_gate` | Invoke another application input callback while draining. |

All five baselines passed and all twenty-one negative configurations violated
the invariant named above. TLC used four workers and a 6 GiB Java heap.

| Baseline | Generated states | Distinct states |
| --- | ---: | ---: |
| `Boundary_base` | 132 | 57 |
| `Epoch_base` | 388 | 168 |
| `Completion_base` | 387 | 216 |
| `Channel_base` | 3,734 | 2,316 |
| `Honeypot_base` | 9 | 9 |

## Model boundaries

* **Boundary** has at most two queued opens and two deliveries. Authentication
  succeeds only when transport negotiation is established. Failure is terminal;
  rekey can begin and finish repeatedly. Auth rejection, probes and invalid
  signatures do not set authenticated state. Signature checking and encryption
  are assumptions supplied by the standard transport and authentication code,
  with real-client regression coverage. The application factory follows an
  authorized open. The **transport** factory intentionally runs at arrival,
  before negotiation, with a `transport::Opening` (connection, budget and
  deadlines); it is not the application factory. See `Server::with_transport`,
  `WithTransport::serve` and `tests/ssh_transport.rs`.
* **Epoch** checks three data packets separated by two NEWKEYS boundaries.
  Incoming decoding and outgoing queue delivery interleave independently.
  NEWKEYS is decoded using the old key, and installation precedes the next
  decode. Outgoing encoding is synchronous; the carrier preserves the packet
  order, including old-key packets already queued when keys change. This does
  not prove cipher correctness, sequence-number cryptography or key derivation.
* **Completion** has up to three two-byte flights, each carrying either zero
  control credit or one application credit. One-byte completions exercise
  partial delivery. Removing a flight creates its credit once; taking a
  notification consumes it once. Retirement explicitly accounts for discarded
  notifications, including completions arriving afterward. Carrier completion
  amounts are valid; the Rust regression also checks excess completion errors.
* **Channel** has one child, a two-byte receive reservation, up to three total
  peer-granted send bytes and up to three receives. Returned receive credit
  reflects release of retained data, not merely delivery to the child. EOF in
  either direction leaves the opposite direction open. Local or peer close
  retires the application, timers and work; a wire tombstone can remain until
  the peer acknowledges local close. The model treats routing of terminal reset
  through `Children` atomically. It relies on the foundation's owner cancellation
  and generation checks; it does not re-prove the runtime scheduler or isolation
  between siblings. Those are modeled under `verification/layer`.
* **Honeypot** abstracts terminal parsing into empty/edited lines and interrupts
  (prompt again), or nonempty line/EOF/error/exec/subsystem (hang up). It checks
  no execution and no further application callbacks. Echo and prior output may
  drain; window adjustments remain allowed. It does not claim eventual TCP
  close if a peer never replenishes a zero window. The terminal editor and real
  demo policy have their own Rust tests.

`CHECK_DEADLOCK FALSE` permits completed bounded traces. There are no fairness
assumptions or liveness claims. Resource refusal, arbitrary packet parsing,
cryptographic failure details, memory allocation and transport implementations
that violate `PacketTransport`'s documented contract are outside these models.

## Resource properties

The method is in `verification/README.md`, "Resource properties". The
transport has all three layers, run with `cargo xtask layer-verify
resources` (see `verification/layer/README.md`, which covers the
`Children` places the channels live in). They found no bug here. A
channel's received data is paid from its child's receive window, a charge
the chunks made in it share; `Channel.tla`'s `ReservedBeforeConfirmation`
and `ReceiveWindow` and the Kani harness `ssh_receive_window` check that
window, and the channels have no resource store of their own.

**What is charged.** `StandardTransport::poll` (`services/ssh/transport.rs`)
charges the transport's `most_held()` once, before it decodes anything.
For each packet it charges the copy decoding makes, the bytes buffered
and at most `MAX_PACKET + 16`, before decoding; then the payload's
capacity and `Transport::scratch(payload)` before handling, and a packet
it has no room for waits, held back with its charge.

| Bound | Constant | Why |
| --- | --- | --- |
| a decoding step holds at most what the transport holds (`held()`) plus the copy it is charged, and asks for at most the copy | `min(buffered, capacity())`, the longest packet the transport's `Limits` take plus the longest MAC | a packet is opened in the one vector it is copied into; a packet before keys copies its payload and padding and keeps the payload |
| a handling step holds at most `held()` before it, plus the payload's capacity and `scratch(payload)`, plus what the transport keeps after it beyond `held()` before | `scratch()` | what a KEXINIT's lists, an ECDH_INIT's exchange or a transport message's strings take, each freed before `handle` returns |
| a step asks for at most that, plus `held()` before it | `held()` | an exchange replaces the state it held: new keys for old, a proposal for none |
| `held()` never passes `most_held()` | `most_held()` | what the layer charges for the state |

| Layer | Check | Result |
| --- | --- | --- |
| Kani (`kani/resources.rs`) | `decoding_a_short_plain_packet_copies_only_the_packet` (16 bytes) and `decoding_a_longer_plain_packet_copies_only_the_packet` (32): `Direction::read` before keys, any payload bytes, with every allocation counted | both pass, 2.7 s and 6.1 s |
| costed replay (`protocols/ssh/transport/replay.rs`) | the four coverage traces on the production `Transport`, real keys and ciphers: every server step (making it, `start`, each decode and each handle, each write and rekey) held to the bounds above (`resources/cost.rs`) | 83 steps pass |
| TLA+ (`tla/TransportMemory.tla`) | the state and each packet as stores, in `poll`'s order: `StatePaid`, `PacketPaid` | `TransportMemory_base` passes |

Packets under keys are opened by ring's ChaCha20-Poly1305 and AES-GCM,
which the Kani harnesses do not run; the replay costs those. The replay's
transport is charged `held()`, not `most_held()`: `most_held()` allows a
peer's largest proposal and identification, far more than the traces
hold, so a step that left its scratch uncharged would still pass against
it.

Controls, each run and then dropped:

| Control | Layer | Fails |
| --- | --- | --- |
| `Transport::exchange_scratch` returning 0 | costed replay | trace `loose`, step 7, the ECDH_INIT: 2,784 bytes live at once against 1,423 held and 37 charged to the step |
| `Direction::read` copying the whole packet before parsing it | Kani | `decoding asked for more than the packet` |
| `TransportMemory_without_chargecopyfirst` | TLA+ | `PacketPaid` |
| `TransportMemory_without_chargescratch` | TLA+ | `PacketPaid` |

## Rust arithmetic

The positive harnesses are compiled as a child module of `ssh` under `cfg(kani)`.
They exercise production methods, not copied positive models:

| Harness | Scope | Negative harness |
| --- | --- | --- |
| `ssh_receive_window` | Full-width receive and advertised windows, arbitrary packet length, confirmation/EOF/close gates; exact subtraction or unchanged refusal. | `ssh_receive_without_bound`: the same subtraction without its guard, written in the harness (`wrapping_sub`), not `consume_receive`. |
| `ssh_send_window` | Full-width peer window, command credit and packet bound; exact subtraction or unchanged refusal after EOF/close. | `ssh_send_without_bound`: the same subtraction without its guard, written in the harness (`wrapping_sub`), not `consume_send`. |
| `ssh_output_buffer` | All reachable byte counts through the output limit and arbitrary `usize` input length; admission never overflows or exceeds the buffer, and exit refuses writes. | `ssh_output_without_count` calls `next_bytes` and subtracts the increment from its result in the harness; `ssh_output_without_limit` is the unguarded addition written in the harness (`wrapping_add`); `ssh_output_without_exit` asserts that an open buffer refuses an empty write. |

The negative harnesses are arithmetic written out in `kani/mod.rs`, or
assertions the production code is right to fail; none calls `consume_receive`,
`consume_send` or `next_bytes` with a guard removed. They show that the guards
matter, not that Kani would catch their removal from `ssh.rs`. A mutation of
`ssh.rs` itself has not been run against the positive harnesses.

The buffer proof calls `Output::next_bytes`, which `Output::push` uses before
allocation and commits only after reservation succeeds. It assumes the existing
byte count is within the buffer limit and abstracts previously queued storage.
It does not prove the allocator, the item-count bound, or concurrent budgets.
An initial attempt to prove allocated output queues did not complete; the final
proof isolates the requested arithmetic and leaves allocation paths to Rust tests.
The positive receive, send and buffer harnesses passed 95, 95 and 103 checks
respectively using Kani 0.68.0 and CBMC 6.11.0. Each negative harness fails only
its intended arithmetic or admission assertion.
Negative arithmetic harnesses are intentionally failing, separately selected
harnesses; do not run every SSH harness expecting overall success.

## Algorithms of OpenSSH 9.6 (2026-11-12)

The transport runs every algorithm Ubuntu 24.04's OpenSSH offers: the hybrid
`sntrup761x25519-sha512@openssh.com`, X25519, ECDH on P-256, P-384 and
P-521, the group exchange of RFC 4419 and the RFC 8268 groups 14, 16 and 18;
RSA, ECDSA and Ed25519 host keys; ChaCha20-Poly1305, AES-GCM and AES-CTR;
HMAC-SHA-1, -SHA-256 and -SHA-512 and UMAC-64 and -128, each over the
plaintext or the ciphertext; and `zlib@openssh.com`. These are checked three
ways, with no TLA+ or Lean: Kani on the new arithmetic and codecs, Rust tests
with deliberately wrong parts, and real clients.

| Harness | What it proves | Bound |
| --- | --- | --- |
| `transport_proofs::group_requests_are_clamped_within_the_limits` | `GroupRequest::clamped` refuses a request exactly when RFC 4419's order fails, the largest size is under 2048 or clamping leaves the bounds out of order; otherwise the bounds are in order within 2048..8192, and a request already within them is unchanged. | Every three `u32`s. |
| `transport_proofs::group_requests_read_exactly_three_bounds` | A KEX_DH_GEX_REQUEST reads only at 13 bytes, and reads back its bounds. | Payloads up to 14 bytes. |
| `transport_proofs::magnitudes_round_trip_as_mpints` | `put_mpint` writes an mpint `positive_mpint` reads back as the magnitude without leading zeros, with the length it states. | Magnitudes up to 4 bytes. |
| `transport_proofs::packets_pad_to_whole_blocks` | `padding` gives 4 to 4 + block - 1 bytes, within a byte, filling whole blocks with the length field kept apart or not. | Payloads up to the largest compressed one; blocks 8 and 16. |
| `dh::proofs::public_values_are_checked_as_integers` | The range check on a peer's Diffie-Hellman value is `1 < v < p - 1` as integers. | Values and odd primes up to 3 bytes. |
| `dh::proofs::the_closest_size_is_chosen` | `best_size` picks the smallest size at least the one asked for, else the largest. | Three sizes, any `u32`. |
| `dh::proofs::exponents_are_twice_the_key_material_and_below_the_prime` | The private exponent has at least 512 bits, twice the key material's, and fewer than the prime's. | Every group size the transport takes; up to 64 KiB of material. |
| `transport_proofs::version_lines_read_back_as_their_text` | A version line the reader takes is split into parts that, put back together with the minus sign and the space, are the line, byte for byte, as the exchange hash needs. | Every text of up to 3 bytes after `SSH-`; 15 s. Six bytes did not finish in 25 minutes before the line was kept as bytes, and were not tried again. |

Controls, each marked `should_panic` and failing as it must:
`transport_proofs::control_padding_with_the_wrong_length_rule_is_caught`
(padding as if the length field were kept apart when it is not, as mixing up
encrypt-then-MAC and MAC-then-encrypt would) and
`dh::proofs::control_preferring_larger_over_equal_is_caught` (RFC 4419's rule
with ties broken the wrong way). All nine finished in under seven seconds
each with Kani 0.68.0 and CBMC 6.11.0. The version line harness and its
control, `transport_proofs::control_text_without_the_space_is_caught` (the
text put back without the space before the comments), took 15 s and 9 s
once the line was kept as bytes (2026-11-12); about 150 s each before.
Rerun after the harness stopped checking `text()` against the line,
which held by construction, they took 37 s and 26 s counting the build,
and passed and failed as before.

Rust tests with a deliberately wrong part, each shown to fail it: UMAC with
its NH reading message words big-endian misses RFC 4418's vectors
(`umac::tests`); a P-384 user signature made with SHA-256 does not verify
(`auth::tests::ecdsa_signatures_verify_with_each_curves_hash`); a server
that skips the group exchange size check, only clamping the bounds, answers
requests the Noble server refused (`extras/src/ssh/moduli.rs`). A flipped
bit anywhere in an AES-CTR packet fails its MAC under every MAC
(`packet::tests`). A server that checks a group request's order only after
clamping serves (2000, 1500, 8192) and (2048, 9000, 8500), which the Noble
server refused (`moduli::tests::a_server_that_skips_the_order_check_is_caught`);
removing the order check from `GroupRequest::clamped` fails
`dh::tests::requests_are_checked_and_clamped` and the moduli comparison.
Moduli that say their groups are no larger than the request's largest, but
fall back to a larger one as Ubuntu's do, are refused before the larger
group is used (`heap_measure::moduli_that_understate_their_groups_are_refused`).
Removing the host-bound host key check lets a signature bound to another
host's key log in, and
`boundary_tests::a_hostbound_signature_for_another_host_key_ends_the_connection`
fails. The old terminal mode reader, which wanted TTY_OP_END, fails
paramiko and libssh2 in `every_client_reaches_a_shell_through_a_terminal`.

The comparisons with real clients and the Noble server below ran in
`tests/ssh_diff.rs`, which was removed on 2026-11-13; `git show
256f2f9a2:tests/ssh_diff.rs` has its last version.

Against real implementations: `tests/ssh_diff.rs` forces each of OpenSSH
10.5's `ssh`, paramiko 5.1, Go's x/crypto/ssh 0.55 and libssh2 1.11.1 to
each algorithm it shares with the Ubuntu persona, logs in with a password,
runs a command and reads the answer; between them every offered algorithm
is used. OpenSSH also logs in with Ed25519, ECDSA P-256, P-384, P-521 and RSA
user keys, signing host-bound. The persona's identification, KEXINIT, group
exchange answers (sizes, refusals, fallbacks) and EXT_INFO were compared with
`openssh-server` 1:9.6p1-3ubuntu13.20 running in QEMU from the Noble cloud
image, and agreed. With `SSH_DIFF_NOBLE` naming that server, ssh_diff sends
odd input to it and to ours and compares what comes back (`tests/ssh_diff/probe.rs`):
34 version lines from scanners, brute-force clients and malformed senders,
two of them not UTF-8; lines of 300, 8192 and 8193 bytes of text (OpenSSH
reads up to 8192, RFC 4253 allows 253); eleven lines that have not ended, to
see whether the server answers before the LF or waits for it: version
lines and other lines of 2000 to 8193 bytes, lines ending in one or two
CRs with or without a byte after them, and a NUL; seven ways a line ends or what comes before it (two CRs, 40000 CRs, more
than a packet holds, LF alone, an empty line first, two version lines,
`SSH-` alone, a tab before the software); packets with broken lengths,
padding or blocks, and input cut short;
message 0; messages strict key exchange does not allow, and KEXINIT not
first; group requests out of order and one the fallback answers; and two
clients silent past the login grace time. Every answer matched: the same
lines of text, packet numbers, DISCONNECT reasons and texts, and closes. The
same server with the core's own version rules and farewells is told apart
(`a_server_without_the_persona_is_told_apart`). After the key exchange,
`tests/ssh_diff/paramiko/script.py` sends messages one at a time to both
servers: `ssh-userauth` asked for a second and third time before
authentication, around failed attempts and the client's EXT_INFO, and once
after success. Both answer alike: SERVICE_ACCEPT each time before success,
UNIMPLEMENTED after it, and UNIMPLEMENTED for a client EXT_INFO sent after
a SERVICE_REQUEST
(`services_asked_for_again_are_answered_as_the_noble_server_answers_them`).
Before 2026-11-12 ours answered a second request UNIMPLEMENTED, which
stalled paramiko's `auth_none` followed by `auth_password`
(`paramiko_tries_none_then_passwords_on_one_connection`). Requests out of
turn are answered alike too
(`requests_out_of_turn_are_answered_as_the_noble_server_answers_them`): a
SERVICE_REQUEST for another service, by a name that is empty, 1100 bytes
long, not UTF-8 or holding NUL, gets DISCONNECT 2 "bad service request
<name>" (nothing for the NUL); a USERAUTH_REQUEST before `ssh-userauth`
gets UNIMPLEMENTED and the connection goes on. An INFO_RESPONSE with no
challenge out, or message 63 (the end of a GSS-API exchange) with none
begun, gets UNIMPLEMENTED before the first authentication request and
after success; between them both servers close without a word, because
OpenSSH's `input_userauth_request` takes the handlers for 61 and 63 away
(`OutOfTurn` in the core, which answers UNIMPLEMENTED; `OpenSsh` drops the
connection). An authentication request after success, whole or bare,
gets UNIMPLEMENTED from both, as OpenSSH's server loop has no handler for
it (the core's `Plain` ignores it, as RFC 4252 section 5.1 asks). Message
255 closes the connection without a word on both, before authentication,
during it and after it, as `ssh_dispatch_run` has no table entry for it;
messages 194 and 254 get UNIMPLEMENTED. After USERAUTH_SUCCESS both send
`hostkeys-00@openssh.com` with the RSA, ECDSA and Ed25519 keys in that
order, and neither sends it to a client whose version line names TeraTerm
2.72 or Cisco 1.25 (`SSH_BUG_HOSTKEYS` in compat.c)
(`host_keys_are_announced_as_the_noble_server_announces_them`). OpenSSH
10.5's `ssh`, trusting one key, takes the announcement, asks each server
to prove the keys it does not know (`hostkeys-prove-00@openssh.com`),
checks the signatures and writes all three keys down, from either server,
with SHA-512 or SHA-256 for the RSA key's proof
(`openssh_learns_every_host_key_as_from_the_noble_server`). paramiko asks
both for proofs directly, and both give the same signatures, each checked
against its key, and the same refusals: for every key, the RSA key alone,
a key blob with a byte after it, data that is not strings, a key followed
by a stray byte, no keys, a request wanting no reply, one before login,
and one from TeraTerm 2.72. A client that names no SHA-2 RSA signature,
offering only Ed25519 as its host key algorithm, gets an `ssh-rsa` (SHA-1)
proof for the RSA key from both, as `server_input_hostkeys_prove` makes it
(`host_key_proofs_are_answered_as_the_noble_server_answers_them`). Both
read the key blobs a proof is asked for as `sshkey_from_blob` does and
find the key by value, signing over the key as announced: an RSA key
named `rsa-sha2-256` or `rSa`, with a NUL after its name, or with leading
zeros in its bignums up to 2049 bytes; an Ed25519 key named `ED25519` or
`ed25519`; and an ECDSA key whose curve name ends in NUL are proved. Two
NULs, a 2050-byte bignum, a modulus without its sign byte, a 31-byte
Ed25519 key, the name `ECDSA` and a compressed point are refused
(`host_key_blobs_are_read_as_the_noble_server_reads_them`). Before
2026-11-12 ours closed the connection on every request out of turn, sent
no announcement, and refused the 300 and 8192 byte lines and the lines
that are not UTF-8. Each of these fixes was taken out again, one at a time,
and its comparison failed at the cases it covers: the old silent close for
another service (six of the scripts; the name with NUL closes silently on
both); the old close for early authentication requests (both scripts);
no host key rotation (the announcement and OpenSSH's learning); a proof
always refused (OpenSSH writes down one key and prints "Server failed to
confirm ownership of private host keys"); no `SSH_BUG_HOSTKEYS` (TeraTerm
2.72 and Cisco); RFC 4253's 253 bytes (the 300 and 8192 byte lines, and
the unended 8192 bytes and 2000 bytes); text kept only when UTF-8 (both
lines that are not); no refusal right after a stray CR (that unended
line); the CR before the LF counted as text (the 8192 byte line); and
other lines cut at 1024 bytes as before (the unended 2000 bytes). The
fixes that followed review were taken out the same way: `OpenSsh`
answering UNIMPLEMENTED to a stray message 61 or 63 after the first
authentication request (the three scripts that send one there); the
SHA-1 RSA proof refused as before (the three scripts whose client names
no SHA-2 RSA signature); `OpenSsh` taking one CR at most, as RFC 4253
does (two CRs, 40000 CRs and the unended two CRs); and the reader keeping
every CR until the LF instead of the line alone (40000 CRs, and
`client_lines_end_as_their_rules_allow`). So were the fixes of the
second review: proof blobs matched byte for byte (the blob script, where
ours refused every key written another way); an authentication request
after success ignored (its script); and `OpenSsh` answering message 255
with UNIMPLEMENTED (the three scripts that send it). After the third
review four more comparisons agree. A proof for one Ed25519 key named
400 times, and 1000 times, comes back from both as one REQUEST_SUCCESS
of 400 or 1000 signatures that check, with `zlib@openssh.com` on or off
(`long_host_key_proofs_are_answered_as_the_noble_server_answers_them`).
A second authentication request for another user, or for the same user
and another service, gets DISCONNECT 2 "Change of username or service
not allowed: (ubuntu,ssh-connection) -> (root,ssh-connection)" from
both, cut to 1023 bytes for a 1100-byte name; a first request for
service `x` gets USERAUTH_FAILURE, again for the same, and the change
DISCONNECT once a request names `ssh-connection` or another user
(`changes_of_user_or_service_are_answered_as_the_noble_server_answers_them`).
Both take a bare IGNORE, and IGNORE, UNIMPLEMENTED, DEBUG, PING and PONG
with a byte after their fields, and answer the message 254 that follows
with UNIMPLEMENTED; both close on UNIMPLEMENTED or DEBUG without their
fields and on a bare PONG. Neither answers PING before login, after a
failed attempt either, as Ubuntu's `CVE-2025-26466.patch` has it, and
both answer it after login
(`transport_messages_are_read_as_the_noble_server_reads_them`). Each fix
was taken out again: the 32768-byte limit on a proof (all four proof
scripts, and `a_proof_longer_than_a_payload_goes_in_one_packet`); the
old silent close on a change (all six change scripts and both unit
tests in `services/ssh/tests.rs`); the old silent close on another
service (the two scripts that name `x`, and both unit tests); a handler
obeyed when it accepts another service
(`a_request_for_another_service_never_succeeds`); the strict reading of
messages 2, 3, 4, 192 and 193 (the seven scripts that send extra bytes
or a bare IGNORE, and `transport_messages_are_read_only_as_far_as_their_fields`);
and PONG before login (the three scripts that ping before login, the
one with a byte after PING's data, and
`pong_after_authentication_waits_for_login`). With a fixed 64 bytes of
deflate growth for any length, a compressed payload of eight times 32768
bytes ran out of room (`long_payloads_deflate_within_their_bound`).
After the fourth review the last four differences were closed. During
the first exchange, without strict KEX, both read PING and PONG and
answer a transport message out of place (a SERVICE_REQUEST, EXT_INFO, a
second KEXINIT, NEWKEYS, message 49, message 30 during a group
exchange) with UNIMPLEMENTED, as `kex_protocol_error` does; a PING
before a strict KEXINIT gets DISCONNECT 2 "strict KEX violation: KEXINIT
was not the first packet" from both (`odd_input_is_answered_as_the_noble_server_answers_it`).
Before login both answer a client's KEXINIT with UNIMPLEMENTED and start
no exchange, as auth2.c's dispatch has it; after login both rekey, and
read a PING, a PONG or an IGNORE sent right after the client's KEXINIT
without a PONG and with the connection left open
(`key_exchanges_are_answered_as_the_noble_server_answers_them`). Both
read packets of up to OpenSSH's 256 KiB: an IGNORE of 40000 or 262000
bytes, before keys and after, compressed or not, a KEXINIT of 42000
bytes, and a proof asked for 1000 keys, about 55 KB; one of 262200 bytes
closes both (`long_host_key_proofs_are_answered_as_the_noble_server_answers_them`).
User names are any bytes, and the account is the name up to a colon:
"ubuntu:a" then "ubuntu:b" or "ubuntu" gets USERAUTH_FAILURE twice and
the connection goes on, "ubuntu:a" then "root:a" gets the change
DISCONNECT naming ubuntu and root, a name of the byte 0xff gets
USERAUTH_FAILURE, 0x7f then 0xff gets the change DISCONNECT with those
bytes, a name ending in NUL is the name without it, and NUL inside closes
both without a word. A request for another user is a change even when
its method's fields are missing, since both look before reading them
(`changes_of_user_or_service_are_answered_as_the_noble_server_answers_them`).
The Noble VM refuses passwords (`PasswordAuthentication no`), so a
password request without its fields for the same user, which it fails
without reading them, was not compared. Each fix was taken out again:
PING and PONG read only outside an exchange (the four PING and PONG
probes, the two scripts that send them during a rekey, and
`transport_messages_are_read_during_a_later_exchange`); RFC 4253's
dispatch for the persona (the seven probes of messages out of place
during the first exchange and the three scripts that send KEXINIT
before login); `Misplaced::Unimplemented` closing
(`messages_out_of_place_are_answered_as_the_dispatch_says`); a KEXINIT
before login taken (`a_client_starts_an_exchange_when_rekeying_allows_it`);
RFC 4253's limits for the persona (the four probes of long packets and
six of the nine scripts, all but the 400-key proofs and the 262200-byte
IGNORE); the transport reading RFC 4253's packet whatever its limits
(`packets_are_read_within_the_limits`); connection and authentication
messages refused past 32768 bytes (the two 1000-key proofs); the whole
name as the account (the three scripts with a style); the change
compared on whole names or after the method's fields are read
(`a_change_is_found_by_account_before_the_method_is_read`, and for the
latter the script that stops after `password`); and only UTF-8 names
taken (the two scripts with 0xff).

After the fifth review three more differences were closed. Under strict
KEX a NEWKEYS out of place gets UNIMPLEMENTED from both, before login
and after, and the client's next packet closes both without a word:
every NEWKEYS read sets the incoming sequence number back to zero, as
`ssh_packet_read_poll2` does, and the keys stay, so the client's MAC no
longer checks (`transport_messages_are_read_as_the_noble_server_reads_them`).
A method the server does not run is failed with its fields never read:
keyboard-interactive, which stock Ubuntu does not run, with no fields,
with an empty language and the submethods 0xff, or with three stray
bytes, and `none` after its first request with a byte after its name, as
OpenSSH's `userauth_none` turns itself off; a first `none` with that byte
closes both (`authentication_requests_are_read_as_the_noble_server_reads_them`).
The sixth and seventh reviews found that OpenSSH reads every string a
client sends as a name, text, a command or a password as a C string
(`sshbuf_get_cstring`: any bytes, one NUL at the end dropped, one
elsewhere refused); the persona now reads them so (`Strings::Cstrings`),
and the core keeps RFC 4251's names, UTF-8 text and strings of any
bytes. In an authentication request a service or method ending in NUL is
the name without it, an empty method and the service `ssh connection`
are taken and failed, a later request for `ssh-connection` after the one
ending in NUL is no change, `ssh connection` or a service with the byte
0xff followed by `ssh-connection` gets the change DISCONNECT naming both
as read, and NUL inside a service or method closes both without a word
(`authentication_requests_are_read_as_the_noble_server_reads_them`). A
`publickey` request's algorithm is read the same way, and one whose
algorithm the server does not take or whose key is not a key of it, as
`sshkey_from_blob` reads keys, is failed with what follows the key
unread: `ssh-ed25519` with a NUL after it gets PK_OK from both; `foo
bar`, 80 bytes, 0xff, an empty name, `foo` signed without a signature or
with bytes after the key, `ssh-rsa` (SHA-1, which Ubuntu does not take),
a key blob of `junk` with bytes after it or signed without a signature,
and a P-256 key whose point (0, 0) is not on the curve, alone or with
bytes after it, get USERAUTH_FAILURE; a NUL inside the algorithm closes
both. A host-bound request naming another host key closes both whatever
its algorithm, as `userauth_pubkey` checks the host key first. A
signature is checked over the user, service and algorithm as read and
the flag byte as sent, as `userauth_pubkey` puts them back together, so
a user, service or algorithm sent with a NUL after it logs in when the
client signed it without the NUL and fails when it signed the NUL, and a
flag of 2 logs in when it was signed as 2 and fails when it was signed
as 1 (`public_keys_are_read_as_the_noble_server_reads_them`). A
KEXINIT's name-lists are read as C strings split at their commas, up to
the first empty entry, as `match_list` reads them: a list ending in a
comma, with an empty entry inside, with a space, 70 bytes, 0xff or two
`@` in a name, or ending in NUL is answered with the server's KEXINIT
and the exchange goes on; a list starting with a comma matches nothing,
and one with NUL inside is refused, closing both
(`odd_input_is_answered_as_the_noble_server_answers_it`). After login a
global request named `foo bar` or with 80 bytes gets REQUEST_FAILURE, a
channel of type `x y` gets OPEN_FAILURE and one of type `session` with a
NUL after it opens, a terminal request for `xterm` with 0xff after it,
one named `pty-req` with a NUL after it and one with 7000 modes each get
CHANNEL_SUCCESS, and a command or an environment variable with a NUL
inside closes both (`connection_strings_are_read_as_the_noble_server_reads_them`).
The failure that reaches `MaxAuthTries` gets DISCONNECT 2 "Too many
authentication failures" from both, with no USERAUTH_FAILURE before it,
as `auth_maxtries_exceeded` sends it: seven `none` requests, six of
keyboard-interactive and six of an unknown method; one short of the limit
the connection stays open
(`failures_up_to_the_limit_are_answered_as_the_noble_server_answers_them`).
The honeypot records an authentication request, a connection message and
a KEXINIT as the server read them, whole, so one longer than 32768 bytes,
which the persona reads, a terminal request with 7000 modes, or one with
names RFC 4251 does not allow is no longer counted lost
(`what_a_server_reads_is_recorded_whole` in extras), and it fails a
public key signature that does not check, as OpenSSH does, rather than
accept one the core never obeys. A name that is not UTF-8 is held with
`?` for its other bytes in exactly its own length, so it stays within the
heap bound its parse was charged.
Each of these fixes was taken out again, one at a time: the stray
NEWKEYS no longer resetting the sequence number (the two scripts that
send one, and `messages_out_of_place_are_answered_as_the_dispatch_says`);
methods the persona does not run read as if it ran them, and `none` run
every time (the three keyboard-interactive scripts and the three that
send `none` with a byte after it, and
`a_method_the_server_does_not_run_is_failed_unread` and
`none_runs_as_often_as_the_server_says`); KEXINIT lists read as RFC 4251
names (the eight list probes the exchange goes on for), and read past an
empty entry (the list starting with a comma, and
`kexinit_lists_are_read_as_the_strings_say`); the service and method,
and the algorithm, read as RFC 4251 names (the eight scripts with odd
names, the five with odd algorithms and the two signed over an
algorithm with a NUL, and `service_and_method_names_are_read_by_the_servers_names`
and `public_keys_are_read_no_further_than_the_server_needs`); every
`publickey` request read whole (the ten whose key the server cannot use);
the user kept as sent, NUL and all (the two scripts signed over a user
with a NUL); the flag signed as 1 whatever was sent (the two scripts
with a flag of 2); a P-256 point not checked against its curve (the two
off-curve scripts); only a request read whole having its host key
checked (both host-bound scripts); connection messages read as RFC 4251
has them (the six scripts with odd names, and `names_and_text_are_read_as_the_strings_say`),
and a command read as any bytes (the command with a NUL inside); the
codec holding unusable keys unread, an RSA exponent of 0 refused and
passwords read as any bytes (`public_keys_are_read_no_further_than_the_server_needs`);
terminal modes held to 32768 bytes again (that test and
`what_a_server_reads_is_recorded_whole`); held strings grown as `collect`
grows them (the one-byte name's heap bound); the last failure sent
before the farewell, delayed or not (the three scripts that reach the
limit, `the_failure_that_reaches_the_limit_gets_the_farewell` and
`a_delayed_failure_that_reaches_the_limit_gets_the_farewell`); the
persona's farewell given RFC 4253's reason 14 (those three scripts); and
the honeypot accepting a signature that does not check
(`a_signature_that_does_not_check_fails`). Not compared: `sk-*` and
certificate algorithms, which OpenSSH reads to the end of the request
before it fails them and the server holds unread; a key a client
already failed with (`auth2_key_already_used`); the 1025th request,
which both answered with DISCONNECT 2 "Too many authentication
failures" when sent by hand but no `ssh_diff` script sends; and
passwords with a NUL, which the Noble VM
does not read.

Each client also
asks for a terminal and a shell, and types a command into it. From login to
the first prompt, `tests/ssh_diff/login.rs` has OpenSSH, paramiko and Go start
a shell on the Noble server and on ours, as root and as `ubuntu`, in `vt100`,
`xterm`, `xterm-256color` and `dumb` terminals and without one, and every
byte agrees: the message of the day with the time, figures and addresses the
Noble server showed, the last login, the sudo hint, bracketed paste and the
prompt, and bash's answers to an empty line, Control-C and Control-D
(`logins_show_what_the_noble_server_shows`). The same logins shown as in a
`dumb` terminal, which has no bracketed paste, are told apart
(`a_prompt_without_bracketed_paste_is_told_apart`). The honeypot shows
Canonical's EC2 AMI, which differs from that image in its kernel, the news
it caches, a temperature among its figures and the note on old package
lists. With `SSH_DIFF_NOBLE_IMAGE=ec2` the same comparison ran against a
real instance; on 2026-11-12 every login on a t3.nano from the
current AMI matched. Before the logins it waits for the instance to settle
and runs the news fetch its timer would run, and the test takes the disk
reading together with fresh system figures, since a new instance's disk
still fills in its first minutes. What each exchange
allocates is held to the transport's stated scratch for every method, host
key type and cipher family, and for a group exchange that falls back to a
group larger than the request's largest (`tests/it/heap_measure.rs`); the
EXT_INFO sent again once authentication starts allocates nothing
(`replay::client_extensions_and_ping_after_the_exchange`); and with
compression the connection holds no heap its budget does not cover
(`tests/it/budget_oracle.rs`).

Rerun the harnesses one at a time:

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=10G \
  -p MemorySwapMax=0 env CARGO_BUILD_JOBS=4 CARGO_TARGET_DIR=<dir> \
  cargo kani -p fictionet -Z stubbing -Z restrict-vtable -j 1 --exact --lib \
  --harness stdlib::protocols::ssh::transport::dh::proofs::the_closest_size_is_chosen
```

Not covered: `sk-*` security key signatures, which the persona names in
`server-sig-algs` as Ubuntu does but the server does not verify; Kani on the
ciphers and MACs themselves, whose arithmetic is `aes`, `ring` and the UMAC
code checked by its RFC vectors. The group
exchange limits compat.c sets for Cisco 1.x clients (`SSH_BUG_DHGEX_LARGE`)
and for old PuTTY, FuTTY and WinSCP (`SSH_OLD_DHGEX`) are not followed and
were not compared.

## Implementation corrections and tests

Local `ChannelCommand::Close` previously sent wire close without retiring the
application child until the peer replied. It now sends the same terminal reset
used by channel reset, allowing `Children` to cancel its owner and drop its
queues, timers and work immediately. The wire channel remains until peer close
so the close handshake is still accepted. Commands from that retired child are
ignored, just as commands for a removed child are ignored.

A repeated local EOF previously emitted another EOF. It now returns a protocol
state error without emitting another packet. The close and EOF regressions were
run with the original behavior restored: both failed at their intended
assertions, while the authentication/reservation and completion tests passed.
The fixes were then restored.

`src/stdlib/services/ssh/tests.rs` also checks that unauthenticated opens cannot
create children, confirmation waits for receive credit, partial ciphertext
completion cannot credit plaintext, and excess completion cannot credit twice.
The existing real-client tests cover authentication probes/signatures, rekey,
window backpressure, siblings, subsystems, stderr and connection shutdown policy.

## Validation results

Checked on 2026-11-08, under the requested 12 GiB systemd memory cap and no
swap, with six Cargo build jobs:

* TLC: five positive configurations passed; all twenty-one mutations failed
  their named invariants. The state counts above are from the final models.
* Kani: all three positive harnesses passed; all five negative harnesses failed
  exactly one intended assertion each, with no failed arithmetic safety checks.
* Rust: fourteen SSH unit tests, one custom-transport integration test, three
  honeypot policy tests and eleven child-runtime tests passed.
* `cargo clippy` for the core library and `cargo doc --no-deps`, both with
  warnings denied, passed. Formatting and `git diff --check` passed.
* `cargo bench --profile dev --bench decoders -- ssh_algorithm_selection`
  completed both cases (100 iterations each): median 5.496 ms for 12,500 names
  and 22.73 ms for 50,000 names. This is a dev-profile smoke benchmark, not a
  release-performance comparison.

The two regression tests were also run with the old implementation restored:
local close failed at the missing terminal-reset assertion, and repeated EOF
failed because the second command returned success. Neither test was weakened.

## Rerun

Run from the repository root. Keep state and build directories outside `/tmp`.
The following are commands to invoke the existing tools, not a separate checker.

```sh
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/target-vssh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=6

systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  ~/.cache/adorably-fv/jdk/bin/java -Xmx6g \
  -cp ~/.cache/adorably-fv/tla2tools.jar tlc2.TLC -workers 4 \
  -metadir /home/souvik/Projects/amlalabs/.fictionet-comp-work/vssh-states \
  -config Channel_base.cfg verification/ssh-layer/tla/Channel.tla
```

Substitute every configuration in the table and its matching module. Baselines
must exit successfully with no error; mutations must report the named invariant
violation. A parse error or resource termination is not a successful negative
control.

```sh
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_receive_window \
  --harness ssh_send_window --harness ssh_output_buffer

systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_receive_without_bound
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_send_without_bound
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_output_without_count
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_output_without_limit
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo kani -p fictionet --harness ssh_output_without_exit

systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo test -p fictionet --features tokio --lib stdlib::services::ssh
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo test -p fictionet --features tokio --test ssh_transport
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo test -p honeypot-world ssh::tests
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo test -p fictionet --features tokio --lib stdlib::layer::children
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo clippy -p fictionet --features tokio --lib -- -D warnings
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  env RUSTDOCFLAGS='-D warnings' cargo doc -p fictionet --no-deps --features tokio
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo bench -p fictionet --profile dev --bench decoders -- ssh_algorithm_selection
systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 \
  cargo fmt --all -- --check
```

Delete `CARGO_TARGET_DIR` after all commands have completed.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| SSH full window adjustments | 51,907 | 106,086 | 54,180 | 477.53ms | Holds, key audited | 9fd7baa1f with these changes |
