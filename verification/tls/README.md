# TLS layer

Run `cargo xtask explore tls-layer tls-layer-baselines tls-write`. The explorations run the
production `TlsLayer` under the `Driver`, with a real rustls client as the
peer, and the production `Opened` for writes. Baselines must finish with
`Holds`. Every control breaks one rule of the production code, behind the
`explore` cargo feature, which no normal build turns on, and must find the
property it names. An exploration that reaches a ceiling has no verdict.

The existing Kani harnesses and `entropy.rs` are unchanged and were not
rerun here. [VERIFICATION.md](VERIFICATION.md) records the historical model
work; [the contract area](../tls-contract/README.md) covers Secure, STARTTLS,
listener selection and encrypted DNS.

## TLS behavior

`explore/src/tls_layer.rs` is the old `Layer.tla` on the real code. The
layer starts before the client's hello, so the handshake is explored too.
The environment is what the model's was:

| `Layer.tla` | Exploration |
| --- | --- |
| `PeerSends`, `DeliverInput` (an input whole or split once) | The rustls client sends what its handshake has ready, a record of data, `close_notify`, a key update (TLS 1.3), a record with its last byte flipped, the end of its stream or a reset; the driver offers the input whole or its first byte alone |
| `UpperOffers`, `UpperCommand`, `UpperCancels` | The application writes, ends or resets; offers a refused command again; drops a refused write |
| `TakeWork`, `Done` (ok, err, reject) | The world takes the hello work and answers with the config, a config with no version in common with the client (the alert), or none (`unrecognized_name`) |
| `Timeout` | The clock passes the handshake deadline |
| `Advance` | `Driver::run`, which runs the layer until nothing moves |
| `TakeCommand`, `CarrierTakes` | The carrier takes the output whole, or its first byte and then the rest |
| `DeliverWritten` | The carrier reports what it took, and the client gets it then |
| `UpperTakes` | The driver hands the layer's events up |
| `CarrierLies` (`Layer_repeat_base`) | The carrier reports one byte it never took |

Any time, the environment may go quiet: from then on only the driver acts.
That is how a behavior of the model ends with only its fair actions left.
A choice that changes nothing is a stutter, and is not offered again until
something else changes.

The key is the state the code holds, never the path: the layer's fields
and what rustls holds of the connection (`TlsLayer::snapshot`, behind
`explore`: the handshake state, the record layer's keys and sequence
numbers, rustls's flags and queued bytes), the client's rustls state
(`rustls::explore::Snapshot`), the command the driver holds, and the
environment's counters. Plaintext is numbered by its place in each stream,
so a key does not record the order things happened in. The baselines run
with the key audited: every merge is replayed and must step alike.

| Old property | Check on the real code ([`check`](../../explore/src/tls_layer.rs)) |
| --- | --- |
| `TypeOK` | Typed commands, events and states. |
| `Conservation` | The layer's emitted ciphertext is what the carrier reported, took and has not reported, what the layer and the driver hold, and what a closed carrier dropped. |
| `Bounded` | The layer's completed ciphertext never passes what it emitted, also against a carrier that reports a byte it never took. |
| `ExactlyOnce` | Plaintext taken from the application is reported written, lost to a reset, pending or held as credit, and nothing more. |
| `CreditAfterDelivery` | The application is told no more is written than the client has decrypted. |
| `NoWriteBeforeHandshake` | No write is taken while the layer is handshaking. |
| `NoReadBeforeHandshake` | No plaintext reaches the application while the layer is handshaking, also with early data offered. |
| `NoPlaintextAfterClose` | No write is taken after the application's end was taken. |
| `NoWriteAfterEnd` | No ciphertext reaches the carrier after the end. |
| `EndAfterDrainInv` | When the carrier takes the end, it has reported every byte it took. |
| `OneEnd` | The carrier gets one end. |
| `ResetStops` | After a reset the layer holds no write for below, no credit and no pending write. |
| `FlushedMeansCredited` | With nothing held, nothing unreported and no output pending, no write waits for credit. |
| `PendingResolves`, `CloseCompletes`, `FailureReported`, `PlaintextDelivered` | Recurring predicates ([`owed`](../../explore/src/tls_layer.rs)) checked on the finished graph, with the driver's moves as the fair group: each `P ~> Q` has `P` stable until `Q`, so it holds when `~P \/ Q` recurs and holds wherever an execution ends. |
| (new) `InOrder` | Plaintext arrives in order each way. |

Each `Layer.tla` control is now a mutation of the rule it dropped
(`TlsMutation` in `src/stdlib/services/tls/layer.rs`, and
`rustls::explore::Mutation` for the alert after `close_notify`):

| Old control | Mutation of the production rule | Must find |
| --- | --- | --- |
| `without_quietafterclose` | rustls queues an alert after its `close_notify` (`LoudAfterClose`) | `NoWriteAfterEnd` |
| `without_droplatedone` | `done` answers a pick after the layer failed or was reset (`AnswerAfterFailure`) | `NoWriteAfterEnd` |
| `without_checkwritten` | a completion past what is out is taken (`UncheckedWritten`), with the lying carrier | `Bounded` |
| `without_countproduced` | the acceptor's alert is not counted as emitted (`UncountedAlert`) | `Conservation` |
| `without_fence` | a write completes at any completion (`NoFence`) | `CreditAfterDelivery` |
| `without_takecredit` | the credit handed up stays counted (`KeepCredit`) | `ExactlyOnce` |
| `without_checkhandshake` | a write is taken while handshaking (`WriteWhileHandshaking`), in the early data setup, whose config sends half-RTT data | `NoWriteBeforeHandshake` |
| `without_rustlsholdsearlydata` | early data the config accepted is handed up (`TakeEarlyData`), with a resumed client sending early data | `NoReadBeforeHandshake` |
| `without_checkclosing` | a write is taken after closing began (`WriteWhileClosing`), run through the two parts | `NoPlaintextAfterClose`, from the established layers |
| `without_endafterdrain` | the end goes while ciphertext is out (`EndBeforeDrain`) | `EndAfterDrainInv` |
| `without_endonce` | the end goes again (`EndAgain`) | `OneEnd` |
| `without_abortclears` | a reset keeps the output made and the connection (`AbortKeepsOutput`) | `ResetStops` |
| `without_creditonwritten_flush` | a completion does not complete the write (`IgnoreWritten`) | `FlushedMeansCredited` |
| `without_creditonwritten` | the same, in the live bounds, checking the leads-to properties alone as the old config did | `PendingResolves` |
| `without_clearalert`, `without_clearalert_close` | a written alert is kept as pending (`KeepWrittenAlert`), in the live bounds | `FailureReported` and `CloseCompletes`, both owed on the execution found |
| `without_readafterclose` | nothing is read once closing began (`NoReadAfterClose`), in the live bounds | `PlaintextDelivered` |

A state costs about a millisecond, most of it handshake cryptography: the
explorer reaches a state by replaying its path from the start, so every
backtrack redoes the key exchange, the server's signature and the client's
certificate checks (in a profile of the Layer_base run, x25519 about 23%,
P-256 signing about 20%, verification about 9%, SHA-384 about 7%). The
large baselines therefore start their second part from forks of
established states (below), which hold the rustls connections as they
were. Keeping forked states for every state, not replaying paths, comes
when the explorer moves to Stateright after M9.

A write while handshaking can only happen when the config sends data
before the client's Finished, and early data only reaches the layer when
the config takes it, so both run in a setup whose config does both
(`Setup::EARLY`, the `Layer_base` bounds with a resumed client that sends
early data). A write after the end makes rustls refuse to seal it, so the
connection fails; that failure breaks `NoPlaintextAfterClose` too.

What the model had and the exploration does not: the TLS 1.2
renegotiation input, since the rustls client never renegotiates. The budget
never refuses here either, as in the model.

## Writes through the opened stream

`explore/src/tls_write.rs` is the old `Write.tla` on the real `Opened`. A
caller makes five calls (`MaxCalls`): writes of strings of one to three
bytes over two letters (`Alphabet`, `MaxLen`) or flushes. After a Pending it
may retry or move on to other bytes. The stack takes at most two bytes of a
write (`Chunk`), or one, and the connection gets room for one or two bytes
at a time, three times, before a final drain. The key is the state the
code holds: the opened stream's snapshot (`Opened::snapshot`, behind
`explore`: its runner, what came up, the bytes outstanding), the stack's
fields, the connection's room and waker, and the bytes taken and not yet
confirmed or not yet on the connection. The baselines run with the key
audited.

The code has changed since the model. `Opened` no longer keeps a pending
write to confirm on a later call: a write returns `Ok(k)` as soon as the
stack takes `k` bytes, and the next write waits until those are written.
The model's properties hold of that code:

| Old property | Check on the real code |
| --- | --- |
| `ConfirmedOnce` | Every byte the stack took is confirmed to exactly one call. |
| `ConfirmedIsTheCallers` | `Ok(k)` only when the stack took the call's first `k` bytes. |
| `NoDuplicate` | A write is taken only once the bytes before it are all on the connection, and the connection gets only what the stack took, in order. |
| `NoHang` | A call returns Pending only with the caller's waker registered. |
| (new) `FlushFence` | A flush returns only once every confirmed byte is on the connection. |

Each control is a mutation of the rule in `Opened` that took the place of
the one the model dropped (`WriteMutation` in
`src/stdlib/services/stack/open.rs`):

| Old control | Mutation of the production rule | Must find |
| --- | --- | --- |
| `without_matchcontent` | a write the stack took in part is confirmed whole (`ConfirmWhole`) | `ConfirmedIsTheCallers` |
| `without_takepending` | a completion settles every byte outstanding (`SettleAll`) | `NoDuplicate`: the next write goes in before the earlier one is out |
| `without_rememberwrite` | a write taken is not counted as outstanding (`ForgetWrite`) | `NoDuplicate` |
| `without_pumpfirst` | a write looks at the earlier one before it runs the stack (`LookFirst`) | `NoHang` |

A connection that loses wakes must also fail `NoHang`.

## Retained ownership models

The plan explicitly keeps TLS memory models until the Verus ownership
replacement lands. Their files, controls, Kani harnesses and resource command
remain unchanged.

| Model | Properties still carried by the model |
| --- | --- |
| `Join` | `BufferPaid`, `ParsePaid`, `BufferWithinLimit`, `ParseWithinLimit`, `StoresTrack`, `ChargesHeld`, `Linear`, and type invariants. |
| `Keep` | `KeepPaid`, `KeepWithinLimit`, `KeepTracks`, `RefusalKeepsMessage`, and type invariants. |
| `SessionState` | `StatePaid`, `StateWithinLimit`, `StateTracks`, `RefusalPreservesState`, `ShareWaitsForOwners`. |
| `Spans` | `StoragePaid`, `StorageWithinLimit`, `StorageTracks`, `RefusalPreservesKeys`, and type invariants. |
| `Tickets` | `ConnPaid`, `CachePaid`, `ServerPaid`, `ClosedHoldsNothing`, `ConnTracks`, `CacheTracks`, `ServerTracks`, and type invariants. |

These ownership properties have not been replaced by the behavioral searches.

## Rust results

Runs on November 13, 2026, each under the explorer's 6 GB cap. Times
exclude compilation. The old models' runs are in
[VERIFICATION.md](VERIFICATION.md): `Layer_base` closed 19,096,165
distinct states at depth 78, `Layer_live_base` 1,193,240 at depth 58,
`Layer_repeat_base` 48,347,746 at depth 79, and `Write_base` 1,785,101 at
depth 18.

Writes:

| Exploration | States | Depth | Time |
| --- | ---: | ---: | ---: |
| `Write_base` bounds, a stack that takes two bytes a write, key audited | 935 | 9 | 680 ms |
| The same, a stack that takes one byte a write, key audited | 372 | 9 | 281 ms |

The write graph is small because the code is: a write is confirmed when
the stack takes it, with no pending write kept to confirm later. Its four
mutations and the connection that loses wakes each found their property
within 145 states.

The TLS layer's controls, each on TLS 1.3:

| Mutation | Setup | Found | States | Time |
| --- | --- | --- | ---: | ---: |
| `LoudAfterClose` | `Layer_base` | `NoWriteAfterEnd` | 100,780 | 127 s |
| `AnswerAfterFailure` | `Layer_base` | `NoWriteAfterEnd` | 360 | 42 ms |
| `UncheckedWritten` | `Layer_repeat_base` | `Bounded` | 14 | 0.1 ms |
| `UncountedAlert` | `Layer_base` | `Conservation` | 2,264 | 1.5 s |
| `NoFence` | `Layer_base` | `CreditAfterDelivery` | 34,692 | 33 s |
| `KeepCredit` | `Layer_base` | `ExactlyOnce` | 34,652 | 27 s |
| `WriteWhileHandshaking` | early data | `NoWriteBeforeHandshake` | 14,023 | 14 s |
| `TakeEarlyData` | early data | `NoReadBeforeHandshake` | 2,954 | 2.5 s |
| `WriteWhileClosing` | `Layer_base`, whole graph (the two-part run is in the runner) | `NoPlaintextAfterClose` | 656,651 | 1,014 s |
| `EndBeforeDrain` | `Layer_base` | `EndAfterDrainInv` | 590 | 37 ms |
| `EndAgain` | `Layer_base` | `OneEnd` | 20 | 0.1 ms |
| `AbortKeepsOutput` | `Layer_base` | `ResetStops` | 76 | 3 ms |
| `IgnoreWritten` | `Layer_base` | `FlushedMeansCredited` | 34,648 | 30 s |
| `IgnoreWritten` | `Layer_live_base`, leads-to only | `PendingResolves` | 294,219 | 330 s |
| `KeepWrittenAlert` | `Layer_live_base`, leads-to only | `FailureReported` and `CloseCompletes` | 316,899 | 346 s |
| `NoReadAfterClose` | `Layer_live_base`, leads-to only | `PlaintextDelivered` | 318,884 | 360 s |

The baselines, one line for each deleted base config:

| Deleted config | Rust run | Verdict | States | Transitions | Depth | Time |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `Layer_live_base.cfg` | TLS 1.3, `Setup::LIVE`, key audited | rerun pending (the audit failed under the earlier key at 320,947 states; see below) | | | | |
| `Layer_live_base.cfg` | TLS 1.2, `Setup::LIVE`, key audited | rerun pending | | | | |
| `Layer_base.cfg` | TLS 1.3, `Setup::BASE`, to the established layer, key audited, at 5fb4aaf9a | holds | 211,782 | 846,845 | 26 | 1,167 s |
| | TLS 1.3, `Setup::BASE`, from its 160 established layers, not audited (2,235,827 states), at 5fb4aaf9a | holds | 2,235,827 | 9,191,184 | 25 | 773 s |
| `Layer_base.cfg` | TLS 1.2, `Setup::BASE`, to the established layer, key audited, at 5fb4aaf9a | holds | 149,592 | 611,659 | 26 | 482 s |
| | TLS 1.2, `Setup::BASE`, from its 80 established layers, key audited, at 5fb4aaf9a | holds | 412,574 | 1,657,625 | 24 | 593 s |
| `Layer_repeat_base.cfg` | TLS 1.3, `Setup::REPEAT`, to the established layer, key audited, at 5fb4aaf9a | holds | 396,456 | 1,635,342 | 27 | 2,434 s |
| | TLS 1.3, `Setup::REPEAT`, from its 160 established layers, not audited (4,423,305 states), at 5fb4aaf9a | holds | 4,423,305 | 18,740,750 | 26 | 1,523 s |
| `Layer_repeat_base.cfg` | TLS 1.2, `Setup::REPEAT`, to the established layer, key audited, at 5fb4aaf9a | holds | 280,398 | 1,181,561 | 27 | 905 s |
| | TLS 1.2, `Setup::REPEAT`, from its 80 established layers, key audited, at 5fb4aaf9a | holds | 814,794 | 3,381,144 | 25 | 1,344 s |
| (none: `RustlsHoldsEarlyData` was a flag) | TLS 1.3, `Setup::EARLY`, whole: the layer refuses the early data and never establishes | not run at 5fb4aaf9a: the baselines run was stopped before it, for the fv wiring; rerun pending | | | | |
| `Write_base.cfg` | `Setup` of five calls, a stack that takes two bytes a write | holds | 935 | 11,820 | 9 | 680 ms |

The audit of `Layer_live_base` on TLS 1.3 failed (2026-11-14, on
main's runner): two paths of 14 choices reached one key and stepped
apart. One sent the client's hello with its last byte flipped, the
other sent it whole; both servers held the same hello work and the
same names, but the accepted connection held a different hello, and
the explore snapshot of an accepted connection left its hello out.
Answered with the config, the first fails and the second goes on. The
snapshot now carries the hello as read (`HeldHello`), and
`a_flipped_hello_held_is_another_state` replays the two paths. Every
baseline above ran under the key that missed it, or before the
`Layer::advance` contract changed the layer's step (e8bf17837), so each
is pending a rerun on the current code, and each row names the commit it
ran on; the TLS 1.2 audit had held
under that key, and its rows are rerun with the rest. The controls
ran on older code too, and are rerun with `tls-layer`.
The audit is the slow part of the live runs: on TLS 1.2 the audited
run took 1,019 s and the split walk of the same graph, unaudited,
283 s. It replays each state that merged into one already seen, steps
it beside that one, and requires the same choices, and the same key
and verdict under each.

`Layer_base` and `Layer_repeat_base` run in two parts. The first covers
every state up to the first established layer: the handshake done, the
deadline gone, no failure or reset, and no command held by the driver.
That run keeps a fork of each such state it reaches, and the second
starts from those forks, so it replays no handshake cryptography. A fork
copies the bytes the layer holds each way into chunks of its own and
carries the driver's entropy stream from where the state was. Two checks
hold the split to the whole
graph: at `Layer_live_base`, whose whole graph closes, `tls_layer::split`
walks the whole graph and both parts and requires the whole graph's states
to be exactly the parts' together; and
`a_fork_steps_as_the_state_it_was_taken_from` steps forks and the states
they were taken from side by side. With early data the layer refuses the
data and fails, so that setup never reaches an established layer and runs
whole.

The split check at `Layer_live_base`, TLS 1.2 and TLS 1.3: rerun
pending.

Under the earlier key, `Layer_base` on TLS 1.2 closed at 562,166 states in its two parts where
TLC closed `Layer_base.cfg` at 19,096,165; the parts reach exactly the
states the whole graph does, and a fork shares nothing with the state it
was taken from but the read-only configs and the client's hello, so the
difference is in what a state and a step are.

- **A driver run is one step.** `Layer.tla` took `advance` one call at a
  time (`Advance`), and let the peer, the application and the carrier act
  between any two calls. The real driver runs the layer until nothing
  moves, with nothing in between (`Driver::run`), so the model's states
  between two calls of one run do not exist here.
- **A command is offered and taken in one step.** The model offered a
  command (`UpperOffers`) and took it later (`UpperCommand`); here the
  application's call is the offer, as it is in the runner.
- **The carrier splits a command once.** The model's carrier took any
  number of units of a write, `k \in 1..n`; here it takes the first byte or
  the rest, as the peer's input is split once in both.
- **rustls is real.** The model chose what each delivery did freely
  (progress, done, a ticket, a failure with or without an alert,
  plaintext, `close_notify`, a key update, a renegotiation); here the
  client's bytes decide it, so one input has one outcome.
- **A step that changes nothing is a stutter**, not a state of its own,
  as in TLA+; only the choices known to change nothing are kept, in the
  state.

Where the handshake part ends, the recurring predicate is taken as met:
the end owes nothing in that part, and whatever it still owes (a write
not yet reported, bytes still to deliver) the established part checks
from its first state, the fork of that end, on. `Choice::Begin`, which
picks the start, is not in the fair group (`fair_choice` is the driver's
moves), and no execution comes back to the root, so it adds no cycle.

Open, with no verdict: the three Kani harnesses over the layer's write
accounting (`kani/LayerProof.rs`),
`a_completion_credits_the_pending_write_once_at_its_fence`,
`a_reset_drops_what_is_owed_and_sends_only_a_reset` and
`a_write_is_acknowledged_once_after_its_ciphertext_completes`, each end
with CBMC timed out at 12 GiB on November 13, 2026.

Depths count the exploration's own steps; one driver run is several of
the model's `Advance` steps.

The behavioral models and their configs were deleted with these checks.
There was no trace emitter or xtask subcommand used only by those models;
the resource command remains for the retained ownership models.

## Resource properties

The method is in `verification/README.md`, "Resource properties". TLS
has all three layers, over the SDK's layer and the vendored rustls
together: a TLS connection's buffers are rustls's and the layer's, paid
from one budget. Each layer fails on the code from before the fixes
below. These checks found three bugs in rustls, now fixed ("The bugs,
fixed").

```sh
cargo xtask tls-verify resources   # Kani, ownership models and costed replays
cargo xtask tls-verify resources admission # charge arithmetic and handshake descriptors
cargo xtask tls-verify resources keep      # peer chains, transcripts and encodings
cargo xtask tls-verify resources tickets   # tickets a server makes and opens, a client's session store
```

### What a connection allocates, by who sets its size

Every allocation of the server's path, from the client's first byte to
its last record: the SDK's layer (`src/stdlib/services/tls/layer.rs`),
the Acceptor that reads the hello and the unbuffered connection after it
(`rustls/src/server/server_conn.rs`, `conn.rs`, `conn/unbuffered.rs`), the
deframer (`msgs/deframer/`), the record layer, the output queue
(`vecbuf.rs`), the handshake states and the session store
(`server/handy.rs`).

| Allocation | Size set by | How it is held |
| --- | --- | --- |
| The bytes of a record arriving across chunks, and the parts of a handshake message being joined, in the layer (`take_input`, `join`) | the client: a record, and a message's parts up to `JOINED`, 64 KiB | charged before it grows (`Chunk::block`, `Chunk::repay`); a new buffer has room for twice what is held, so what is held moves a few times; a message whose parts need more than 64 KiB fails the connection (6371855ae) |
| rustls's read buffer, on the buffered path: every ClientHello, read by the Acceptor (`DeframerVecBuffer`) | the client: a record, and a message's parts up to 64 KiB | charged before it grows, the new allocation in full while the old one is held; grows to at least twice its capacity (3675b51f1) |
| What parsing a handshake message allocates: its lists of cipher suites, groups, key shares, protocols, PSK identities, CA names, certificate entries | the client: up to 37.5 bytes for each byte of the message | charged before the message is taken (`parse_room`, `reserve_parse`); an `Accepted` keeps its hello's room until it is answered (db6df25cc) |
| The deframer's spans, one for each handshake message it hands out | the client: a record may hold 4,000 messages | cut a message at a time; budgeted TCP connections reserve capacity before decryption and pay replacement overlap before allocating |
| A record's plaintext | the client | none made: decrypted where it lies and handed up as a slice of its chunk |
| The output a client's message makes: the server's flight, a KeyUpdate's reply, an alert | the config (the flight: certificate chain, CA names, tickets) and the protocol (control records) | room charged before the message (`reserve_step`, `handshake_room` from `ServerConfig::most_connection`), and the room for the final alert from the first byte |
| The session store's slots | the config: `size` slots of 32 + 1,024 bytes | made and paid for once (`ServerSessionSlots::with_budget`); a session put is copied into its slot, one found or taken is copied out, at most 1,024 bytes |
| The protocol-state allocation | concrete client or server enum layout | admitted before construction and retained across transitions and kernel export; nested allocations need separate ownership |
| Record ciphers, transcript hash contexts, active key exchanges, shared secrets, public keys, signers, signatures and their scratch | the provider's declared sizes (`encrypter_size`, `start_size`, `start_room`, `signing_size`) | admitted from the connection's budget before the provider runs, owned through deallocation (`budget::crypto`); old and new ciphers both paid across a key update |
| HKDF expanders of the TLS 1.3 and QUIC key schedules | none made: the pseudorandom key is a value in `Expander` | none needed |
| A chunk's shared backing (`Chunk::HEADER`) | constant for a chunk | not charged, by design; at most two chunks each way in the layer |

A peer's certificate chain, its OCSP response, a decompressed
certificate message, the TLS 1.2 client-authentication transcript and the
encodings of the handshake messages a step sends are paid too
("Kept handshake bytes", below).

rustls's QUIC path (`rustls/src/quic.rs`) has no budget: its read buffer
is `DeframerVecBuffer::default()`, and `Quic::hs_queue` holds the server's
handshake output, the config's flight, in an ordinary queue that
`write_hs` drains. The read buffer now grows by doubling like the others.
The SDK's QUIC engine now uses this path through
`quinn-proto/src/crypto/rustls.rs`. Its TLS storage is still outside the
buffer budget; TCP descriptor charging does not change that.

### Handshake descriptor admission

`HandshakeDeframer` owns both its descriptor vector and its payment. A
TCP connection reserves space for the next record's first message and
remainder before decrypting. This order matters: decryption edits the
input and advances the read sequence number. Refusal leaves the record
available for retry and sets `wants_budget`. A real TLS 1.3 KeyUpdate
test refuses the reservation, retries, and decrypts subsequent data with
the updated keys.

Admission itself allocates nothing. Only a decrypted handshake record
uses the reserved capacity; an application record returns the unused
reservation. Vector growth pays both old and replacement allocations,
then refunds the old storage after reallocating. Empty descriptor
storage is freed before refunding its charge. The initial capacity is
four descriptors (`JOINING_SPANS`, 160 bytes on this target). This
closes one buffer allowance, not the whole TLS-session accounting gap.

`kani/charge.rs` checks production charge growth for arbitrary machine
integers, including overflow, exact admission, refusal without mutation,
and release. `kani/spans.rs` counts the production descriptor allocation
at zero, one short of four descriptors, one short of the four-plus-eight
replacement overlap, and exact overlap capacity. Five one-byte fragments
reach the replacement branch. Both harnesses use the counting allocator;
the prebuilt budget fixture is outside their measured ownership.

`Spans.tla` separates admission, decryption, allocation, free and refund.
Its base configuration passes. Removing payment before allocation,
payment for the old allocation, or freeing before refund violates
`StoragePaid`; decrypting before admission violates
`RefusalPreservesKeys`. All four controls must fail for the command to
succeed. The model covers descriptor storage, not cryptographic state.

The costed replays now give the rustls ClientHello tests no uncharged
descriptor allowance. Separate cases check zero-allocation reservation,
refused ClientHello retry, and charge overflow. The SDK replays use the
merged ownership-aware recorder and no longer receive a descriptor allowance.

Production mutations were also run individually and restored:

| Mutation | Observed rejection |
| --- | --- |
| Wrapping addition in `Paid::grow_by` | charge admission Kani assertion and the overflow replay fail |
| No payment in descriptor reservation | descriptor Kani bound and the reservation replay fail |
| No descriptor admission before decryption | the real KeyUpdate retry test reaches the unpaid-descriptor guard |

These controls supplement the model's four ordering controls. They do
not establish bounds for the uncharged protocol state, cryptographic
objects, certificates, transcripts or caches listed below.

`rustls/src/budget/costs/sessions.rs` also measures real full and resumed
TLS 1.2/1.3 TCP and QUIC v1/v2 TLS, retaining exported QUIC keys. These
observations exclude prebuilt configuration and wire storage, include
cache insertions, and carry live bytes between phases and connections.
They are measurements, not charged whole-session bounds:

```sh
cargo test -p fictionet-rustls budget::costs::sessions -- --nocapture --test-threads=1
```

### Crypto ownership

A provider operation takes a `CryptoRoom` admitted from the connection's
budget before it starts. The provider takes each concrete layout from the
room before it builds the value, and the owner it returns keeps that
payment until its storage is freed:

- `CryptoBox<T>`: a record cipher, a hash context, an active exchange, a
  signer, an HPKE sealer. Erasing it to a trait object is a sealed
  coercion (`budget::crypto::Erase`), so a provider cannot swap the
  allocation the payment covers.
- `CryptoBytes`: a public key, a shared secret, a signature, an encoded
  key exchange. Provider output that the provider allocated itself goes
  through `BytePayment::adopt`, which can only refuse an oversized output
  after it exists: it frees it before the payment returns and fails the
  operation. The SDK's RSA signer, the TLS 1.2 `ServerKeyExchange` signing
  input and the ECH HPKE info, AAD and inner hello adopt; their replays
  run them at their largest inputs.
- `ActiveExchange` holds the shared secret's payment from the start, so
  completing an exchange never asks the budget after consuming it.
- `SigningStorage` pays the signature and the provider's scratch before
  any entropy is drawn; the scratch payment returns only after the
  provider has freed it.

HKDF needs no owner: `Hkdf` extracts the pseudorandom key as an
`OkmBlock`, and `Expander` holds it inline, so no step of the TLS 1.3 or
QUIC key schedule allocates (`tls13::key_schedule::costs`).

Counted Kani harnesses check each owner's admission, one-byte-short
refusal, overflow refusal, refund after free and adopt's refusal, on small
fixed shapes. Runtime replays run the real ring and SDK providers: every
cipher suite's encrypter and decrypter, key updates holding old and new
ciphers, every key exchange group with valid and invalid peer keys,
ECDSA P-256 and P-384, Ed25519, and RSA at 2048 and 4096 bits with every
scheme. Some claims are replays only, because CBMC does not finish them in
10 GiB: an error made from a handshake message, encoding a retry request
for its ECH confirmation, a TLS 1.2 client keeping the server's exchange
and signature past the parsing reservation, and ECH retry descriptor
growth against `parse_room`. One more is a replay only because its
harness passed 4 GiB, the limit a harness must finish in, even with the
real groups left out of the exchange: a shared secret outlives the
exchange that made it and refunds its payment after it is freed
(`crypto::ring::kx::costs`). That claim is open for Kani.

The SDK's RSA scratch bound (`rsa_signing_storage`) is derived from the
rsa crate's working set, not measured. At 4096 bits it charges about
91 KB; seeded signing peaks near 23 KB. No replay reaches it, and halving
its largest term still passes. The rsa crate also allocates inside its
sampling and invertibility retries, whose count has no bound. It needs a
tight derivation, or a signer that takes caller scratch.

Production mutations, each run alone on the merge tree and restored:

| Mutation | Detector |
| --- | --- |
| `CryptoRoom::boxed` pays half the layout | `record_layer::costs` (old and new keys across replacement) |
| ring HKDF expansion boxes its key | `tls13::key_schedule::costs` |
| ring exchange's shared-secret payment one byte short | `crypto::ring::kx::costs` |
| SDK exchange's declared room one byte short | `provider::key_exchange_costs` |
| server `parse_room` ratio halved | `budget::costs` (the hello one element past a growth boundary) |
| `adopt` keeps an oversized output | Kani `signing_storage_frees_an_oversized_output_before_refunding` |
| SDK RSA scratch's limb term halved | not detected (above) |

### TLA+: `tla/Join.tla`

`Join.tla` threads two stores through every allocation, free and charge,
in the code's order (`verification/resources/tla/Resources.tla`): the
buffer a handshake message is joined in, which is both the layer's input
and rustls's read buffer, and what parsing the message allocates. One
unit is a byte of the message. A message of any length up to
`MaxMessage` arrives in parts of up to `Piece`; one longer than `Joined`
fails at the cap. The code gives a charge back right after the free it
paid for; a TLA+ step's `Paid` compares its peak with the reservation at
its end, so a charge given back is a step of its own (`Settle`), which
must follow before anything else moves.

| Property | States |
| --- | --- |
| `BufferPaid`, `ParsePaid` | no moment of a step held more than was charged |
| `BufferWithinLimit` | the join buffer's charge stays within twice `Joined`: the old allocation and the new while both are held |
| `ParseWithinLimit` | the parse's charge stays within `ParsePer` times `Joined` |
| `StoresTrack`, `ChargesHeld` | each store holds what the model says, and once settled each charge is what its place holds |
| `Linear` | the bytes asked for the join buffer, in all, are at most four times the bytes delivered |

| Config | Result (`Joined` 16, `Piece` 4, `MaxMessage` 20, `ParsePer` 3) |
| --- | --- |
| `Join_base` | passes: 7,178 states generated, 3,818 distinct, depth 15 |
| `Join_without_doubling` | the buffer grows to exactly what it holds: violates `Linear` (depth 11) |
| `Join_without_chargeold` | a growth charges only the difference while the old allocation is held: violates `BufferPaid` (depth 3) |
| `Join_without_cap` (`MaxMessage` 36) | no cap on a message's parts: violates `BufferWithinLimit` (depth 7) |
| `Join_without_parseroom` | parsing charges nothing: violates `ParsePaid` (depth 3) |

### Kani

Each harness runs production code with every allocation counted
(`verification/resources/kani/counting.rs`), with `-Z restrict-vtable`:
without it, calls through a budget, a reader or an error's drop were
followed to every function of their shape, and the harnesses did not
finish.

`kani/deframer.rs`, compiled into rustls's `msgs/deframer/buffers.rs`,
sizes the read buffer as `DeframerVecBuffer::read` does for a message
joined from one-byte records (`resize` from `prepare_read`, every
allocation a read makes), on a budget whose limit is room for everything
or less room than the records need at three points. Harnesses on `read`
itself, with the headers parsed, did not finish in 20 minutes: CBMC
followed every error a header may give.

| Harness | Bound | Time |
| --- | --- | --- |
| `reading_a_record_stays_within_its_charge` | the most bytes live at once is at most the most the budget held at once; the bytes asked for are at most 4 × the bytes sized for + 2 × (a header and the body declared) | 7.1 s |
| `joining_three_records_stays_within_its_charge` | the same, three records | 32.4 s |
| `joining_eight_records_copies_linearly` | the same, eight records: enough that copying what is held once a record breaks the linear bound | 160.8 s |
| `the_counter_sees_every_allocation` (rustls) | the counter's own check, in this crate | 14.0 s |

| Mutation, in a scratch copy | Harness | Failed check |
| --- | --- | --- |
| `resize` grows to exactly the length (no doubling) | `joining_eight_records_copies_linearly` | `the buffer copied what it held once a record` (154.2 s) |
| `resize` charges only the difference while the old allocation is held, as before 3675b51f1 | `reading_a_record_stays_within_its_charge`, `joining_three_records_stays_within_its_charge` | `the buffer held more than its charge` (5.5 s, 23.8 s) |

`kani/join.rs`, compiled into the layer, runs the layer's `join`, which
`take_input` calls for each chunk while bytes are held, for a message of
one-byte records each in a chunk of its own: after each record, what the
step left allocated is at most what the budget is charged and one
backing; the bytes asked for are at most 4 × the bytes taken + 2 records
+ a backing for each buffer made (at most `blocks(N)`) and the first
record's. **It does not fit:** `joining_three_records_is_paid_for` did
not finish in 25 minutes under 14 GiB on November 10, 2026, with CBMC
still unwinding the budget's compare-and-swap loops, its lock's spin and
the drop of its list of runners to wake, which every release reads (an
earlier version with refusals, and one without the I/O error forgotten,
did not finish in 10). `joining_eight_records_copies_linearly` was not
run. Neither is in `tls-verify resources`. The layer's join is checked by
`Join.tla` and by the replay `a_message_joined_from_one_byte_records_is_moved_a_few_times`,
whose control is the code from before 6371855ae.

The constants: `Chunk::HEADER` is the backing's size, two counts and the
`Backing` struct (`buf/src/chunk.rs`); `blocks(N)` is one more than the
doublings from two records to `N`.

### The replays

The area's replays are run costed (`verification/resources/cost.rs`),
each session's steps within their charge and a linear bound, both stated
before the step runs. A step counts only what the session's steps
allocated (`verification/resources/alloc.rs`), so freeing input made
before it lowers nothing.

`rustls/src/budget/costs.rs` (`cargo test -p fictionet-rustls --lib budget::costs`):

| Session | Charge | Linear bound | Closest, November 10, 2026 |
| --- | --- | --- | --- |
| A ClientHello sent a byte a record into an Acceptor, one step | the most the budget held, and the deframer's spans (4 × `FragmentSpan`) | 4 × input + 2 × `MAX_WIRE_SIZE` + spans | 65,695 of 106,686 bytes; 147,610 of 383,632 |
| Hellos near 64 KiB of one-byte key shares, one-byte protocol names and cipher suites, accepted, then the `Accepted` held while the client's hello is read | the same; then what the budget is charged | 41.5 × input + `parse_room(0)` + the join's fixed | 942,659 of 2,321,184; 1,778,331 of 4,854,650 |
| A hello and 4,000 empty handshake messages in one record | the same | the same | 17,088 of 21,506; 17,101 of 728,101 |
| The session store made, then 200 seeded puts, gets and takes, some too large to keep | the store's own struct (256 bytes) and its slots | 0 × input + a slot's encoding (1,024) | 4,416 of 4,544; 1,005 of 1,024 |

`tests/it/tls_costs.rs` (`cargo test -p fictionet --test it tls::costs`),
the layer with rustls under it. Each step makes the chunk it delivers.
The charge is the room the budget had when the session started,
`HEADERS`, what the budget does not count (at most five chunk backings,
`Chunk::HEADER`), and the chunk being delivered, which
nothing pays for until the layer takes it. A record is its 5-byte header
and the largest TLS 1.2 body, 2^14 + 2048 bytes; the most joined is
`TlsLayer::JOINED`; the parse's fixed part is 16 lists of four 40-byte
elements and 2 KiB of extensions.

| Session | Linear bound |
| --- | --- |
| Application data of seeded sizes in chunks cut at seeded places, TLS 1.3 and TLS 1.2, a step a chunk | 2 × input + a record + `HEADERS`: the chunk made, at most one record gathered, and the rest of a chunk after a record gathered copied once as it is paid for (`Chunk::repay`) |
| The start of a record held, then a chunk of four more records | the same; the second step asks for more than the chunk and a record |
| A 60,000-byte message a byte a record, a step a record | 1 × input + twice `TlsLayer::JOINED` + a record: a step may move what is held |
| The same, one step for all | for each six-byte record, its chunk and backing and 4 × its bytes, + 2 records + `HEADERS` |
| A 60 KiB hello of one-byte protocol names on a 256 KiB budget, which waits, and on a 4 MiB one, which is taken | 67.5 × input (the chunk 1, the read buffer 4, parsing 50, the `Hello`'s copies 12.5) + fixed |

| Control, in a scratch copy | Session | Result |
| --- | --- | --- |
| rustls's `resize` from before 3675b51f1 | a ClientHello a byte a record | 600,410,229 bytes asked for on 60,018 read |
| no parse room, as before db6df25cc | the key shares hello | 656,515 bytes live against 98,504 |
| the deframer cutting a whole record at once, as before 6c37525d7 | a record of many messages | 180,768 bytes live against 21,506 |
| `take_input` copying what it holds on every chunk, as before 6371855ae | the joined message, one step | 717,760,840 bytes asked for on 65,526 against 299,810 |
| `reserve_parse` charging nothing | the hello on 256 KiB | 943,388 bytes live against 262,976 |

### The bugs, fixed

- **rustls's read buffer moved what it held once a record (3675b51f1).**
  `DeframerVecBuffer::resize` grew the buffer to exactly the record
  arriving, twice a record (its header, then its body). The Acceptor
  reads every ClientHello this way, so a hello sent a byte a record cost
  600,410,229 bytes asked of the allocator for 60,018 read. Each move
  also held the old and the new allocation while only the new was
  charged. Fixed as the layer's join was fixed after the security review:
  the buffer grows to at least twice its capacity, charged in full while
  the old one is held. Test:
  `budget::costs::a_hello_joined_from_one_byte_records_is_moved_a_few_times`.
- **Parsing a handshake message charged nothing (db6df25cc).** A client's
  hello of 55,096 bytes of one-byte key shares parsed into 590,984 bytes,
  31 of them charged, and the SDK's layer holds the `Accepted` while the
  world picks its config. Room for what parsing allocates is now charged
  before the message is taken; without it the message waits, whole, and
  the layer asks again when memory frees. Tests:
  `budget::costs::a_hello_is_charged_what_parsing_it_holds`,
  `tls::layer::a_hello_without_room_to_parse_waits_for_memory_and_then_goes`.
- **The deframer cut a whole record into spans at once (6c37525d7).** A
  hello followed by 4,000 empty handshake messages in one record held
  180,768 bytes against 21,346 charged. It now cuts a message at a time.
  Test: `budget::costs::a_record_of_many_messages_is_cut_a_message_at_a_time`.

### What the resource checks leave out

- rustls's QUIC path, which has no budget.
- `parse_room`'s rate, 37.5 bytes a byte, is from the elements' sizes (a
  24-byte vector and its byte for two bytes on the wire, at most twice
  that in a vector, three times while it grows). No harness parses: the
  parser is too large for CBMC. The replays' worst hello, of one-byte
  protocol names, held 15.7 bytes a byte at its peak.
- The Kani harnesses are bounded: one, three and eight records of one
  byte, a few budget limits, and rustls's only: the layer's does not
  finish (see above). The replays have no such bound but are finite.

### Protocol state and budget adapters

`cargo xtask tls-verify resources state` checks the protocol-state owner
and the budget adapter. The full `resources` command includes these checks.
The client and server each admit one concrete enum allocation before
construction. Transitions move values through that same allocation. The
payment stays outside consuming dispatch and follows the allocation into
`KernelConnection`, including fallible kernel construction. An `Accepted`
retains an admitted state reservation while flight admission waits, so
refunding a partial admission cannot make the runner repeatedly wake.
Conversion borrows the caller's `Accepted`; budget refusal leaves it in
place without allocating or carrying it in an error. Other conversion
failures are terminal. `take_alert` moves the output queue out separately,
freeing the retained hello before its parsing reservation is refunded.
The failure replay checks live allocations at every refund.

The adapter factory admits its concrete layout, shared counters and
alignment before allocating. Every handle releases through the same typed
operation; the final strong owner extracts the payload after the shared
allocation is freed, then drops its reservation. No weak reference escapes.
The SDK admits the adapter and its initial alert room together.

Counted Kani checks use the production storage operations with a small
arbitrary inline payload, covering exact admission, one-byte-short refusal,
last release and a consuming dispatch error. A three-state instance of
`protocol_states!` also runs the generated dispatch: its successor borrows
from the message, converts into an inline owned value and dispatches again.
Both transitions keep the original allocation and reservation and make no
allocation requests. The adapter proof uses its actual typed constructor
and final-owner release. These proofs do not verify cryptography. Kani cannot link the adapter's `Any`
downcasts, so counted runtime replays cover the erased handle. Attempts to
prove destruction of the full protocol enum exceeded the process memory
limit; they are not successful proofs.

Runtime replays construct both real state layouts under counting, refuse
buffered and direct unbuffered TCP constructors before initial extension
and crypto work, and run a real TLS 1.2 ChangeCipherSpec transition with no
new allocation. Other tests run full and resumed TLS 1.2 and TLS 1.3 on both ends, retain payment after
kernel export, and release it on failed kernel construction. Adapter replays
reach its exact layout including over-alignment, refuse one byte short,
check payment at the refund instant, and keep a handle after connection
destruction. SDK tests exercise the actual adapter, combined admission,
overflow and concurrent final handle drops.

`SessionState.tla` separates reservation, allocation, dispatch, export and
release. Its controls omit payment, refund before freeing, release on
export, return the Share while an owner lives, and advance on refusal.
Each must violate its named invariant. The Share rule models ownership;
these changes do not wire the QUIC listener's Share into rustls.

This is not a whole-session bound. Crypto ownership is the next section;
certificates, transcripts and encodings follow it, then tickets and host
outbound TLS. QUIC ownership requires separate work.

The production controls were run individually and restored:

| Mutation | Detector |
| --- | --- |
| Omit the state reservation | Both counted state harnesses and concrete constructor replays fail. |
| Refund the state before dropping its box | The state admission harness and the connection/adapter refund-time replay fail. |
| Box each successor state again | The generated-dispatch counted harness, real ChangeCipherSpec replay and full/resumed address-reuse test fail. |
| Refund hello parsing storage before freeing the hello | The accepted-failure replay fails at the refund instant, including live bytes retained from its earlier step. |
| Drop the adapter payload inside the shared allocation | The typed adapter harness and the aligned erased-handle replay fail at refund time. |
| Admit the adapter with zero payment | The adapter harness and the exact/short erased-handle replay fail. |

The ownership controls use `cargo xtask tls-verify resources state`. Runtime controls use the corresponding fork tests in
`conn::state::tests`, `budget::costs::adapter`, and
`ccs_transition_reuses_paid_state_without_allocating`. No production
mutation remains enabled.

### Kept handshake bytes

`cargo xtask tls-verify resources keep` checks what a handshake keeps of
the messages it receives and sends. The full `resources` command
includes it.

**The keep room.** Before a handshake message is taken, the connection
charges its parse room and its keep room together
(`CommonState::reserve_message`, `budget::keep::keep_room`). The keep
room is set by the message's type and, for a compressed certificate, the
length it declares: a Certificate message's chain and OCSP response, a
CertificateStatus's response, and a CompressedCertificate's decompressed
message, its parse and its chain. Refusal leaves the message whole for a
retry. Copies take their payment out of the room before they allocate
and keep it until they are freed (`keep_chain`, `keep_bytes`,
`keep_zeroed`). The chain room is tight: a TLS 1.2 message of empty
entries fills it exactly, each 3-byte entry becoming a 24-byte
descriptor.

**One chain, shared.** The copy is a `PeerChain`, a `PaidShared` chain:
the handshake state, the connection and a kernel connection share it,
and its payment returns only when the last of them frees it. No deep
clone remains on these paths. A client's session store keeps a copy of
its own ("Tickets", below). A compressed certificate is parsed from
its decompressed buffer, not copied into an owned message. A server
resuming a session copies the client's chain into storage charged before
it is allocated; a budget without room declines the resumption.

**Transcripts.** `TranscriptBytes` holds handshake messages as bytes
before the hash is chosen and, in TLS 1.2 with client authentication,
until the CertificateVerify that signs them. TLS 1.3 frees them when the
hash is chosen. Growth is admitted before the message that needs it is
taken (`State::admit`, the server's `with_certified_key` for an accepted
hello): the received message and the step's output room. The replacement
and the old allocation are paid together, and the old payment returns
after it is freed. Bytes past what was admitted are never allocated: the
transcript is freed and lost, and client authentication fails. A client
that picks a chain to authenticate with raises its flight room to cover
it (`bound_chain`), and a server admits again once its own chain is
known. A HelloRetryRequest restarts the transcript in its allocation.

**Encodings.** A step that may send handshake messages charges an
encoding room as large as its output room (`reserve_output`). Flights and
single messages (`send_handshake`) encode into storage with that room as
capacity and payment, freed after the records are made and only then
given back. Certificate messages are encoded from the borrowed chain
(`encode_certificate`); KeyUpdate is encoded in place. An encoding that
outgrows its room, which only output a config does not bound can do, is
charged the rest after it grew; if that is refused the connection fails.
The ClientHello is encoded into storage paid from its crypto room for
its encoded-length bound.

`tla/Keep.tla` separates reserving the room, taking the message, the
copy, the transcript's replacement, frees and refunds, the chain's
owners, and encoding output:

| Config | Result |
| --- | --- |
| `Keep_base` | passes |
| `Keep_without_roomfirst` | the room charged after the message is taken: violates `RefusalKeepsMessage` |
| `Keep_without_freefirst` | the old transcript and the parse refunded before they are freed: violates `KeepPaid` |
| `Keep_without_lastowner` | the connection refunds the chain while a ticket holds it: violates `KeepPaid` |
| `Keep_without_encodingroom` | output encoded with no room for the encoding: violates `KeepPaid` |

`kani/transcript.rs` counts the production transcript storage: exact
admission, one byte short refused with nothing changed, old and
replacement live together within the charge, the refund checked at the
refund instant, and bytes past admission never allocated.

The replays (`rustls/src/budget/costs/keep.rs`) run real connections on
budgets that check, at every charge and refund, that what the session
holds is already paid:

| Replay | What it reaches |
| --- | --- |
| `authenticated_handshakes_hold_only_what_they_paid_for` | mutually authenticated TLS 1.2 and TLS 1.3 handshakes, both ends checked: chains, transcripts, encodings, crypto and state |
| `a_chain_of_empty_entries_reaches_its_keep_room` | the largest TLS 1.2 Certificate message of empty entries: the copy uses the whole keep room; one byte short, the message waits |
| `a_compressed_chain_of_empty_entries_reaches_its_keep_room` | a CompressedCertificate declaring the largest TLS 1.3 message of empty entries: the decompressed buffer and the copy use the whole keep room; one byte short, the message waits |
| `a_compressed_chain_at_its_largest_is_paid_before_decompression` | a real TLS 1.3 handshake whose server chain compresses to a message declaring 64 KiB, decompressed, parsed and kept by a checked client |
| `a_client_with_a_large_chain_never_fails_its_handshake_for_memory` | a client authenticating with a chain larger than a message's room, its budget grown from nothing and cut back to what it holds after each step: it waits, and never fails |

The authenticated replay gives the client a 20 KB certificate beside the
test chain, so its flight and its TLS 1.2 transcript outgrow a message's
own room.

Production mutations, each run alone in a scratch worktree and restored:

| Mutation | Detector |
| --- | --- |
| The chain room's descriptor term one byte an entry short | `a_chain_of_empty_entries_reaches_its_keep_room` |
| The chain copy takes no payment from the keep room | `a_chain_of_empty_entries_reaches_its_keep_room` (the room is left over) |
| A compressed message's keep room without the decompressed buffer | `a_compressed_chain_of_empty_entries_reaches_its_keep_room` |
| The server admits no transcript growth | `authenticated_handshakes_hold_only_what_they_paid_for` (TLS 1.2 client authentication fails) |
| TLS 1.2 client states admit the message but not their output | `authenticated_handshakes_hold_only_what_they_paid_for` |
| A TLS 1.2 client does not raise its flight room for its chain | `a_client_with_a_large_chain_never_fails_its_handshake_for_memory` |
| No encoding room charged with the output room | `a_bounded_config_never_fails_its_handshake_for_memory` (an encoding charged late is refused) |
| The old transcript allocation refunded before it is freed | Kani `transcript_growth_is_admitted_paid_and_refunded_after_free` |
| Transcript growth pays only the difference | the same harness |
| A TLS 1.3 client does not raise its flight room for its chain | not detected: its oversized encoding and records are charged late, and in these replays the budget has room left from the step's crypto reservation |

What is still outside: sending a compressed certificate (the config's
compression cache and its probe encoding), ECH's inner-hello transcript
encoding and PSK binder encoding, and certificate verification inside
rustls-webpki.

### Tickets

`cargo xtask tls-verify resources tickets` checks what resumption keeps
on both ends. The full `resources` command includes it.

**A server's tickets.** A session is encoded from what the connection
holds and read from a ticket's plaintext where it lies
(`ServerSessionValue` borrows either), so making a ticket allocates only
its nonce, the session's encoding and the ticket, and opening one only
the plaintext (`budget::ticket`). Making a ticket charges one room before
anything is made: the nonce, the encoding at exactly its length, and the
ticket, which is what the ticketer declares it seals (`sealed_len`) or a
32-byte session id. All three are live while the session is sealed or
stored. The encoding is freed once sealed; the ticket and its nonce stay
paid until the message carrying them is sent. A TLS 1.3 ticket that
seals the client's chain can be larger than the config's output room,
so its message is admitted to the flight first (`HandshakeFlight::admit`):
room for its records, and the flight's encoding grown into a
replacement paid together with the old allocation. Opening a ticket
charges the ticket's length for a ticketer, whose plaintext is never
longer, or the store's largest value (`most_value`) for a store. A
store copies what it keeps (`put` borrows). The resumed session's chain
and application data are copied for the connection, charged first.
Refusal sends no ticket or declines the resumption; the connection goes
on. A ticketer's or store's output larger than declared is freed before
its charge returns, and the resumption is declined.

**A client's session store.** The store owns what it keeps, paid from
its own budget (`ClientSessionStore::budget`). A connection builds each
ticket in storage charged to that budget before it is made: the
ticket's bytes, the secret, the server's transport parameters over QUIC,
and a copy of the server's chain. So a ticket never keeps the connection
that received it charged. A resumed connection's chain is the ticket's,
paid by the store, and the tickets it receives share it. The memory
cache (`ClientSessionMemoryCache::with_budget`) pays for its array of
servers once, and for each server's entry as it is added; an evicted
server is freed before its payment returns. The cache compares names in
place, so every method borrows a `ServerName` of any lifetime. That
replaced a `RefCell` the old map needed because its mutable lookup could
not borrow a shorter-lived name. A TLS 1.2 client keeps a received ticket
paid until it saves the session.

`tla/Tickets.tla` separates the client's connection, the store and the
server, each with its own budget:

| Config | Result |
| --- | --- |
| `Tickets_base` | passes |
| `Tickets_without_copy` | a kept ticket shares the connection's chain: violates `ClosedHoldsNothing` |
| `Tickets_without_payfirst` | the store's copy is made before it is charged: violates `CachePaid` |
| `Tickets_without_freefirst` | an evicted ticket's payment returns before it is freed: violates `CachePaid` |
| `Tickets_without_roomfirst` | the nonce, encoding and ticket are made before their room: violates `ServerPaid` |
| `Tickets_without_admit` | the ticket's message grows the flight before it is admitted: violates `ServerPaid` |
| `Tickets_without_paiduntilsent` | the ticket's payment returns before its message is sent: violates `ServerPaid` |

Counted Kani harnesses: `kani/share.rs` checks storage shared after it
is paid for (`share_paid`): charged before it is made, a byte short
refused with nothing made, refunded after the last owner frees it.
`kani/encoding.rs` checks a flight's encoding grown for an admitted
message (`Encoding::grow_to`): the replacement paid with the old
allocation while both live, refunded after the old is freed, and
refusal changing nothing. A harness on the memory cache itself grew
past 8 GiB in CBMC (the drop glue of the sessions it holds); its
eviction order is replayed instead, on a budget of exactly one server's
room.

The replays (`rustls/src/budget/costs/tickets.rs`) run real connections:

| Replay | What it reaches |
| --- | --- |
| `a_kept_ticket_never_holds_its_connection_charged` | TLS 1.2 and 1.3, a full connection then a resumed one, each on its own budget and the store on a third, checked at every charge and refund. Once each connection is gone its budget is back to nothing, and what the client holds is exactly what the store paid for. |
| `a_store_keeps_a_session_only_with_room_for_it` | the store's own budget at exactly what one handshake leaves charged keeps the session; a byte less keeps none, and the connection goes on |
| `a_server_makes_and_opens_tickets_in_paid_storage` | TLS 1.2 and 1.3, sealed tickets carrying a 20 KB client certificate and stored ones, full and resumed, on a budget checked at every charge and refund |
| `a_cache_replaces_a_server_within_one_servers_room` | a cache with room for one server, on a budget of exactly that room checked at every charge and refund: a second server is kept only if the first is freed, and refunded, before it is charged |
| `a_ticket_takes_exactly_its_room` | a ticket made a byte short of its room makes nothing; with the room, the room is used to its last byte; opening one a byte short of the ticket's length or the store's largest value opens nothing and leaves a stored session |

The server replay's steps are allowed four copies of the session for each
ticket they make (its encoding, the sealed ticket, its message and the
records): a ticket copies state kept from earlier steps, not the step's
input.

Production mutations, each run alone in a scratch worktree and restored:

| Mutation | Detector |
| --- | --- |
| A kept ticket shares the connection's chain instead of copying it | `a_kept_ticket_never_holds_its_connection_charged` |
| A session's bytes charged one byte short | `a_kept_ticket_never_holds_its_connection_charged` |
| A server's entry charged without its tickets' array | `a_kept_ticket_never_holds_its_connection_charged` |
| The cache charges a new server before evicting the oldest | `a_cache_replaces_a_server_within_one_servers_room` |
| A server's entry returns its payment before it is freed | `a_cache_replaces_a_server_within_one_servers_room` |
| The TLS 1.2 client's received ticket copied unpaid (`copy_bytes`) | `a_kept_ticket_never_holds_its_connection_charged` |
| ring's `sealed_len` one byte short | the client replays: no ticket is sent, so nothing resumes |
| A session's `encoded_len` one byte short | the same |
| Opening a sealed ticket charges a byte less than its length | `a_ticket_takes_exactly_its_room` |
| A ticket's message added to the flight without admission | `a_server_makes_and_opens_tickets_in_paid_storage` |
| `share_paid` builds the value before charging | Kani `shared_storage_is_paid_before_it_is_made_and_until_the_last_owner_frees_it` |
| The encoding's growth pays only the difference | Kani `admitted_encoding_growth_is_paid_with_the_old_and_refunded_after_free` (the replays miss it: other rooms' slack covers the overlap) |
| The encoding's old payment returned before it is freed | the same harness |
| A ticket's payment returned before its message is encoded | not detected by the replays (the step's other rooms cover it); `Tickets_without_paiduntilsent` is the model of it |

What resumption still leaves outside: the server application's own
resumption data (`set_resumption_data`), which it sets; and the copy of
the server's transport parameters a resuming QUIC client takes from its
ticket.

SDK client configs get a paid store from `tls::client_session_store`,
the client's counterpart of `session_store`: a `ClientSessionMemoryCache`
for `SESSIONS` sessions, paid from its owner. `client_config_builder`
still leaves rustls's own store in a config it builds; a config that
resumes sets `resumption` from the helper. Test:
`stdlib::services::tls::provider::tests::a_client_session_store_is_paid_from_its_owner`,
and `world_tls_resumes_without_reusing_a_rotated_certificate`, which
resumes TLS 1.2 and 1.3 through it and checks the kept sessions are on
the store's budget.

### Host outbound TLS

`fictionet_host::Client` speaks TLS through this fork, not crates.io
rustls: a small connector (`host/src/client/tls.rs`) drives a budgeted
`ClientConnection` over the Tokio socket. `Client::new` takes a budget.
Each connection charges its own view of it for its state and buffers;
the client's session store is paid from it too
(`tls::client_session_store`). A refused charge (making the connection,
`read_tls`, `process_new_packets`, the writer, `send_close_notify`)
leaves the bytes where they were and waits until memory frees, through
the budget's `wake_when_freed`, as a runner in a world does. A charge past
the whole budget fails the request. Callers without a budget of their
own use `Client::TLS_BUDGET`.

The host tests run real handshakes against a rustls server on loopback:

| Test | What it checks |
| --- | --- |
| `a_tls_connection_waits_until_its_budget_has_room` | with the client's budget full, the exchange stays pending; once room is given back it is woken and finishes |
| `a_tls_response_waits_until_its_budget_has_room` | the same, with the budget filled after the server has the request and before it answers |
| `a_client_whose_budget_cannot_hold_its_session_store_is_not_made` | the store is paid from the client's budget |
| `a_new_tls_connection_resumes_the_session_the_client_kept` | a second connection resumes from the paid store |

Production mutations, each run alone in a scratch worktree and restored:

| Mutation | Detector |
| --- | --- |
| The connection made without its budget | `a_tls_response_waits_until_its_budget_has_room` (the adapter's own charge still waits at the start) |
| A refused `read_tls` fails the request instead of waiting | `a_tls_response_waits_until_its_budget_has_room` |
| A waiting connection never asks to be woken | both wait tests |
| The client keeps rustls's own unpaid store | `a_client_whose_budget_cannot_hold_its_session_store_is_not_made` |
| `client_session_store` makes an unpaid cache | `a_client_session_store_is_paid_from_its_owner` and `world_tls_resumes_without_reusing_a_rotated_certificate` |

Left out: hyper's own buffers and the connection's struct, which live on
the host and are not charged.

