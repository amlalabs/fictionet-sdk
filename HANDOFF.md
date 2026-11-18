# Rust QUIC wave handoff

## Continuation status

- Run 6 merged `rebuild/quic-complete` at `aa317b9712` in `6c983153ff`. That merge has no file changes. Main remains `5d3e2f1069`, and `rebuild/lints` is still outside its ancestry. The spec now reserves terminal offset space in scheduler Room, as the Rust room check already does.
- The run 6 Rust baseline passed 34 tests, engine-only Clippy for all targets and features with warnings denied, workspace formatting and engine rustdoc. The read-only Lean baseline failed when Lake tried to replace shared Aeneas and Mathlib build artifacts, starting with `Aeneas.Tactic.Step.DspecInduction`. The gate passed its translation phase and then failed during Lake workspace startup when a Mathlib hook tried to unpack 21 cache entries. The read-only mount prevented writes to the backend. The gate record `../engine-quic-target/verify-runs/1795017483943896708.json` names this worktree. Logs are `../engine-quic-scratch/run6-baseline-lean.log`, `run6-baseline-gate.log` and `run6-baseline-rust.log`. Resume verification when the shared backend is ready for a read-only build and gate startup.
- The sent-row lifetime mismatch below is separate from the verification blocker. The packet spike drops a lost head row immediately. The reference `Step.acked` still accepts the first observed ACK for that record. The reference `Step.forget` advances only the receive floor. This run made no Rust or theorem changes.

- Merged main at `5d3e2f1069` in `80673e036e` and `rebuild/quic-complete` at `3ab1167bc0` in `554d310aaa`. Main does not yet contain `rebuild/lints`.
- The post-merge Rust baseline passed all 34 tests. The Lean baseline and two retries stopped in shared Mathlib while Lake attempted to replace build artifacts. The first missing module was `Mathlib.Data.NNRat.Defs`. The read-only mount prevented changes to the shared library. The latest attempt is in `../engine-quic-scratch/run5-baseline-retry2.log`. The post-merge verification gate remains pending.
- Merged `rebuild/quic-complete` again through `a04a9a1fdd`. `7f38c84f99` adds the segment offset reserve to the scheduler storage spec and the connection CID issuance uniqueness contract. The spec lane also recorded a shared-cache failure for its gate of that change. Its root handoff remains available at its tip. This worktree keeps its engine handoff.
- Once the shared artifacts are available, rebuild the baseline and run the gate. Then resume the outstanding packet recovery finding before new feature work. Validated ACKs need to settle the owned stream ranges, and repair selection must stop at the first acknowledged byte. The connection's sent-record lifetime must account for late ACKs. Preserve the live-row, retirement and congestion-epoch spec issues below.

Branch `rebuild/engine-quic` in this worktree, started from main `46552cffa1`. Main `efc79a8126` was merged in `aa2eabf531` and `rebuild/quic-complete` `0a7c9732a5` in `4084f0af4b`. Those merges include the revised QUIC and TLS interface proofs. This implementation extends `engines/quic-shape`. All codec, spec, workspace manifest and lockfile changes on this branch came from upstream merges.

## Packet review

| Finding | Independent verdict |
| --- | --- |
| Partial packet updates after a fatal receive error | Confirmed and fixed in the packet path. ACK syntax and ECN counts are validated before effects. The packet reader stages mutations and commits after the entire frame sequence succeeds. A sole STREAM frame stages only stream state. A fatal receive stores the error and enters closing. Protected regressions check the sent ring, bytes in flight, proposed credit, opened rows and refusal of further ordinary sends. CONNECTION_CLOSE transmission and closing-period scheduling remain part of the connection engine work. [RFC 9000 §§10.2, 13.1 and 19.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.3) |
| Empty FIN refusal and data after final size | Confirmed and fixed for the packet writer's first FIN, final-size clamp and recovery of retained FIN verdicts. Empty FIN takes no credit, including after earlier data consumes all credit. Tracked ACKs settle FIN, and loss makes a repair at the original final size eligible. The protected Rust tests cover empty, separate and inline FIN, final-size extension refusal, and lost FIN recovery. The translated selection theorem is below. A full translated protected send run and late verdicts after a sent row has been retired remain open. [RFC 9000 §§3.1 and 4.5](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.5) |
| Sequence zero omitted from peer CID accounting | Confirmed and fixed in the packet path. The handshake CID occupies an active slot, admission checks the advertised limit after applying the retirement floor, and headers use a surviving active CID. A repeated sequence already in the retirement queue keeps one obligation. Tests cover limit two and inspect the emitted DCID after retiring sequence zero. Endpoint retirement transmission and acknowledgement remain open. [RFC 9000 §§5.1.1, 5.1.2 and 19.15](https://www.rfc-editor.org/rfc/rfc9000.html#section-5.1.1) |
| ACK deadline postponement and missing idle restarts | Confirmed and fixed in packet scheduling. Preserve the earliest deadline, expedite for a second outstanding eliciting packet, reordering, gaps or a CE mark, and restart idle timing on every processed receipt and the first subsequent eliciting send. Disabled idle timing stays disabled. Tests check the actual rows. The spike still lacks ACK transmission and a scheduled connection tick. [RFC 9000 §§10.1, 13.2.1 and 13.2.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-13.2.1) |
| Rewound send cursor crosses acknowledged ranges | Confirmed and open. In the borrowed path, send adjacent ranges in packets 0 and 1, then receive an ACK for packet 1 after the time threshold. The ACK walk settles packet 1, declares packet 0 lost and rewinds `send_next` to packet 0's start. With a long enough slice and packet, `sendable` extends past the ACKed boundary. The owned row already has ACK bitmaps. Route validated recovery verdicts through the owned row, record sent offset, length and FIN, and provide late-ACK lookup until a spec-authorized retirement. A repair must stop at the first ACKed byte, the original sent end, the owner boundary or the packet budget. [RFC 9000 §13.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-13.3) |
| Authentication failures past receive integrity limit | Confirmed and fixed for the 1-RTT receive path. The constructor now takes the negotiated integrity allowance independently of the send key limit. An excess failure enters closing with AEAD_LIMIT_REACHED and blocks further ordinary packet work. The protected Rust test checks the boundary. The translated run below starts at the failed-open verdict. Other key spaces and a protected translated witness remain open. [RFC 9001 §6.6](https://www.rfc-editor.org/rfc/rfc9001.html#section-6.6) |

| Translated theorem | Statement |
| --- | --- |
| `QuicPacketTransitions.frame_error_rollback` | If the translated reader returns a decoded frame error, it returns the original packet space, streams and peer CID inventory. |
| `QuicPacketTransitions.close_spec` | The translated close records the exact reason and closing phase, preserving all other connection fields. |
| `QuicPacketTransitions.authentication_failure_spec` | Below the configured allowance, the translated failed-open handler increments the count and discards. At or above the allowance it increments, reports AEAD_LIMIT_REACHED and enters closing. The machine count saturates at the integer ceiling. |
| `QuicPacketTransitions.closing_receive_spec` | With closing phase, the translated ordinary receive preserves the input packet and the whole connection. |
| `QuicPacketTransitions.authentication_failure_run` | The translated constructor produces a confirmed connection with limit one and zero failures. Its next failed-open verdict is tolerated, the following one closes the connection, and ordinary receive after closing refuses. |
| `QuicPacketTransitions.carries_fin_spec` | When the row exists and its end offset fits, the translated selector carries a first FIN after the full offered range at or above the greatest sent offset. On a sealed row it carries only a pending FIN at the original final size. The rule covers an empty offered range. |

Packet spike measurements use the release driver in `engines/quic-shape/examples/bench.rs`, pinned to CPU 10. Each workload ran five times at one and two million operations. Instructions are the difference of the two mean user-mode counts divided by one million. Time is the median elapsed time at two million operations, including the driver and its batched ACKs. The interposer reported 17 allocations at both counts for packet modes and 15 at both counts for the ACK workload. Null protection isolates engine work. The checksum mask is a test stand-in.

| Workload | User instructions/op | ns/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Send 1,200-byte STREAM, null protection | 1,302.10 | 53.83 | 0 |
| Send and receive 1,200-byte STREAM, null protection | 2,202.09 | 84.42 | 0 |
| Send 1,200-byte STREAM, checksum mask | 40,386.09 | 1,839.99 | 0 |
| Send and receive 1,200-byte STREAM, checksum mask | 80,343.11 | 3,715.99 | 0 |
| ACK sixteen ranges across 32 tracked packets | 5,349.00 | 251.75 | 0 |

Raw samples are in `../engine-quic-scratch/packet-perf.log`.

The packet changes passed 31 Rust tests, engine-only Clippy with warnings denied, formatting, rustdoc, Aeneas regeneration and freshness, and the full 7,993-job Lean build with warnings treated as errors. The gate record `../engine-quic-target/verify-runs/1795013225664209153.json` names this worktree and reports zero translation axioms.

Packet receive, CID and timer changes are in `abbb8951f8`. FIN changes are in `67c3dfbdaa` and passed 34 Rust tests and the same checks. The full Lean build passed 8,001 jobs. Gate record `../engine-quic-target/verify-runs/1795013603874707387.json` names this worktree and reports zero translation axioms.

After the FIN changes, the allocation counts were still flat between one and two million operations. The release driver reported 1,351.3 instructions and 38.11 ns for a 1,200-byte send, and 2,258.5 instructions and 69.80 ns for its send-and-receive pair with null protection. Recording 32 packets took 924 instructions and 41.41 ns. The sixteen-range ACK workload, including its record and second ACK, took 5,537 instructions and 184.46 ns. Raw samples are in `../engine-quic-scratch/packet-fin-perf.log`.

The measured sizes on x86-64 are 17,752 bytes for `Connection<Mask>`, 5,216 for each `PacketSpace`, 1,048 for the spike stream table, 528 for the peer CID inventory, 80 for the timer table and 48 for each key record. The packet benchmark uses a single STREAM frame. Mixed packets take the full draft path, and the ACK benchmark calls the decoded ACK handler directly.

The timer bridge proof is still open. The draft is in `../engine-quic-scratch/timer-proof.patch` after direct Lean retries encountered missing or incompatible shared build artifacts. The packet tests check the timer rows, and the implementation uses core `TimerTable` with capacity equal to the number of rows.

## Owned writes and receive credit

The write-room spec and its fitted invariant have landed. The Rust constructor now rejects invalid send limits and initial receive credit that exceeds the configured stream or connection windows. MAX_DATA authorizes precisely a legal value within released offsets plus the connection window. The control boundary takes the release total from the row owner. When the receive rows are integrated, maintain that total incrementally and prove its equality to the reference sum. The per-stream MAX_STREAM_DATA cap and receive window store still need implementation.

`stream::send::SendBuffer` reserves the configured number of descriptors and their ACK bitmaps in its constructor. Writes move a core `Piece<B>` into a vacant stable slot or return it unchanged. A compact order vector lists write offsets in insertion order and reuses free slots after out-of-order ACKs. ACKs free an owner after its last byte is acknowledged, and reset releases all retained owners. The write and ACK paths allocate no descriptors or bitmaps after construction. The design uses a runtime-configured fixed slot count, which matches the spec configuration. Integrate by reserving storage before admitting a row. The ACK bitmap and abandon paths have Rust tests and a translation. Their protocol-step proofs are open.

| Theorem | Statement |
| --- | --- |
| `QuicStreamControl.starts` | The translated constructor validates the two parameter sets, positive blocked interval, the four initial receive caps and the send limits. A successful call builds the exact spec initial control state. |
| `QuicStreamControl.transmit_max_data_step` | Given the related release total, a taken call emits the exact credit frame and current maximum. A refusal preserves the control and excludes every spec transition for that input. |
| `QuicStreamControl.max_data_cap_spec` | Computes the minimum of 2^62 − 1 and released offsets plus the connection window. |
| `QuicStreamSend.write_storage_spec` | A refusal preserves the store and returns the same owner. Success appends precisely the offered owner in slot order, updates the offset and charges, and preserves the slot-layout invariant. |
| `QuicStreamWrite.row_room` | Room is exactly a writable row with a descriptor and visible-byte reserve for the largest configured segment. |
| `QuicStreamWrite.write_step` | Given a related materialized row in a reachable live machine, a taken write yields the exact spec replacement and keeps the write-side relation. Refusal preserves the Rust row and the offered Piece and excludes every matching spec step using the upstream `write_enabled_iff`. The view relates contents, ordered offsets and footprints, the history cursor, limits, charges and writable state. Whole-machine lookup, the closed gate, and the ACK bitmap relation still need integration. |
| `QuicStreamWrite.finish_step` | A first finish seals the related row at the write cursor without releasing owners. Refusal preserves the entire row and excludes every reference Finish transition for that input. |
| `QuicStreamSpec.write_absent` | An absent row has no reference write transition. |
| `QuicStreamNamesWitness.seventeen_peer_rows` | A configured client advertising 17 peer bidi streams, with zero data credit, must materialize the 17 peer names implied by STREAM_DATA_BLOCKED for ID 65. Every allowed choice for that spec receive transition creates the same seventeen rows. |

`QuicStreamControlWitness.connection_window_run` checks the translated cap at 65,536 and a preserved state and absent transition at 65,537. `QuicStreamSendWitness.one_slot_run` runs the translated constructor and both sides of the write operation. `QuicStreamWriteWitness.write_slot_run` uses the two-sided step theorem with a reachable opened reference row, instantiates flow control at zero peer credit, accepts a four-byte owned write and refuses a second when the one descriptor is full. There are eight configured visible bytes, so the refusal is due to the slot. `QuicStreamWriteWitness.finish_after_write_run` then seals the outstanding four-byte write at final size four, preserves the owner and refuses repeated Finish in the same state. The earlier wire witness still uses the translated varint codec. Translated ACK, retransmission, encrypted packet and receive delivery runs remain open.

### Current performance measurements

Each row ran five times per iteration count, pinned to CPU 10. The tables were populated with 128 stream names or 16 live 1,200-byte send owners. Instructions are the difference of mean user-mode instruction counts over the two iteration counts. Nanoseconds are the median at the larger count and include the driver. Control runs used 20 and 40 million iterations. Send runs used one and two million iterations. The interposer saw 32 allocation calls over each entire process at both one and two million iterations, including startup and reservation.

| Workload | User instructions/op | ns/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Name driver | 7 | 0.45 | 0 |
| Existing name through Control | 39 | 1.70 | 0 |
| Open and drain eight peer names | 77 | 3.26 | 0 |
| Send driver | 15 | 0.90 | 0 |
| Full ACK and replacement write | 781 | 33.00 | 0 |
| Two reordered partial ACKs and replacement write | 2,384 | 107.74 | 0 |

`Control` is 328 bytes, `Receive` is 24, `SendBuffer<&[u8]>` is 112 inline and `Piece<&[u8]>` is 32. The send store also reserves heap storage for the order indices, descriptors and bitmaps. The driver is `engines/quic-shape/benches/stream_names.rs`. Raw data is in `../engine-quic-scratch/finish-perf.log` and `finish-allocations.log`.

## Stream control

`stream::control::Control` now owns the four name lanes, independent ACK and accept limits, open demand, the transport parameters, global flow-control values, clock, flight count and closed state. It distinguishes peer and local credit in both roles. A received STREAM_DATA_BLOCKED that opens implicitly advances one lane and returns an owned range of names, whose ordered IDs the caller drains before the next engine input. The scalar control operations use fixed storage. The Rust table that holds mutable per-stream records and their payload owners is still open.

The `QuicStreamControl.view` translation models all scalar state, including the distinction between concrete stream types and the spec's periodic updates at out-of-range keys. It takes the stream directory as a parameter. Control steps preserve that directory or, for successful opens, relate the result to the exact initial records from `openThrough`. The caller still has to supply and maintain a concrete stream directory. These are theorems against actual `MachineStep` constructors, over the control component.

| Translated theorem | Statement |
| --- | --- |
| `starts` and `initial_limits_spec` | Validation rejects precisely invalid transport parameters or zero blocked interval. Success gives the exact spec initial machine. Stream initial send and receive limits and the receive-window target agree in both roles and directions. |
| `open_step` | `Opened` gives the named spec transition, including directory extension and cleared demand. `Blocked` takes the spec step for reporting the current limit and setting demand. `Closed` leaves the Rust control unchanged and proves that no Open transition exists. |
| `cancel_open_step`, `accept_step` | Cancel clears demand even after closure. Accept raises the peer type's cumulative application limit and is refused only after closure, leaving the control unchanged. |
| `closed_step`, `tick_step` | Closing notifies only on the first transition. Tick advances the translated clock and stores the exact supplied flight count when the trusted elapsed value and clock fit in u64 milliseconds. |
| `transmit_max_data_step`, `transmit_max_streams_step`, `transmit_streams_blocked_step` | Taken gives the spec wire effect and exact credit state. Refusal preserves the control and proves the corresponding spec transition disabled. |
| `receive_max_data_step`, `receive_max_streams_step`, `receive_data_blocked_step`, `receive_streams_blocked_step`, `receive_stream_data_blocked_step` | Each decoded receive is consumed. Closed connections absorb the input. Legal credit advances by max. Blocked frames grant no credit. STREAM_DATA_BLOCKED opens exactly the implicit range or produces the exact protocol close. Invalid numeric fields generate FRAME_ENCODING_ERROR. |
| `acknowledge_max_data_step`, `acknowledge_max_streams_step` | These always consume the acknowledgement. Live connections raise the corresponding known credit, and closed connections absorb it. |

`QuicStreamControlWitness.started` checks the translated constructor with unequal client and server credit. `wire_peer_open_run` decodes the ID and limit from STREAM_DATA_BLOCKED bytes through the translated varint codec and applies the receive theorem. `wire_peer_open_drain` drains the returned batch through translated Source, yielding 1, 5, 9 and then empty. `blocked_and_cancel_run` runs translated Open at zero local credit, transmits STREAMS_BLOCKED, cancels the application request, and exercises the refusal theorem for the same transmit after cancellation. `clock_run` proves the trusted clock premise for 250 elapsed milliseconds and two packets in flight and consumes the translated tick. Packet authentication, owned payload delivery and recovery witnesses remain open.

## Done so far

- Rust `stream::Input<B>` matches all 22 `QuicStreamSpec.Action` constructors. Its nine frame forms carry decoded fields. STREAM and service payloads use core `Piece<B>`. Aeneas translates the input type along with the executable stream-name paths.
- `Names` stores a cumulative mark and a credit limit for one stream type. Peer preparation validates the ID and direction before computing a potential update. Commit checks that the plan still starts at the current mark and fits the credit. `Openings` holds the pending ordered IDs in 16 bytes and supports the core `Source` and `Holds` traits directly. The caller is responsible for selecting the correct type using the ID or direction and committing before consuming a prepared batch.
- Rust tests cover new and existing peer names, the largest legal stream ID, stale commit, local-open block and recovery on increased credit, local close and bad direction or credit. The crate still runs the inherited spike packet tests.

## Translated theorems and witnesses

| Theorem | Statement |
| --- | --- |
| `new_spec` | The constructor rejects precisely credit greater than 2^60. Accepted credit initializes a legal mark at zero. |
| `extend_spec` | Legal MAX_STREAMS leaves the mark unchanged and raises credit by max. An out-of-range update is refused with the name state unchanged. |
| `peer_name_spec` | Across all translated input constructors, the five stream-specific receive frames map to the exact ID and half specified by their frame form. |
| `prepare_spec` | For a related name state, each of Existing, New, Encoding, StreamState and StreamLimit agrees with `QuicStreamSpec.prepare`. New carries the exact ordered list of implicit opens. |
| `commit_spec` and `commit_prepared` | Commit accepts exactly a current, fitting batch and preserves the name state on refusal. A successful spec-prepared batch always commits to the mark in `openThrough`. |
| `holds_spec` and `pull_spec` | Holds is equivalent to pending IDs. Each translated pull returns the head and leaves precisely the tail, with the last ID fixed. |
| `open_spec` and `open_step` | The two successful name outcomes give the precise allowed or flow-blocked `MachineStep.open` batch and a related mark for the affected type. The closed result leaves that mark unchanged and proves no spec Open step is enabled. This relation is over the affected name state. |

`peer_open_run` starts a client with bidi credit of four, classifies decoded STREAM_DATA_BLOCKED for ID 9, prepares and commits the translated name state, and drains 1, 5, 9, then empty. It instantiates the preparation and commit proofs and gives an actual `MachineStep.receive` for the spec. `local_open_run` takes translated Open on a live client and instantiates `open_step` with local bidi ID 0. These runs use the decoded stream interface. Packet codec and payload delivery witnesses are pending.

## Measured stream-name paths

x86-64 release profile, Rust 1.99, pinned to CPU 10. Each workload ran five times at 20 and 40 million iterations. Instructions are the difference of the two mean `perf stat -e instructions:u` counts divided by 20 million. Time is the median reported at 40 million iterations, including the loop. The allocator interposer counted 14 calls over the entire process at both 10 and 20 million iterations for each mode.

| Workload | User instructions/op | ns/op | Steady-state allocation calls/op |
| --- | ---: | ---: | ---: |
| Driver ID loop | 7 | 0.32 | 0 |
| Existing name, 128 names already opened | 37 | 1.30 | 0 |
| Prepare and commit eight peer names, then drain all eight | 68 | 2.95 | 0 |

The existing-name workload measures 30 instructions per operation above its driver. `Names` and `Openings` are 16 bytes each, `PeerAdmission` is 24, and `Input<Arc<[u8]>>` is 72. These figures cover only the name paths. The reproducible driver is `engines/quic-shape/benches/stream_names.rs`. Raw measurements are in `../engine-quic-scratch/perf.log` and `allocations.log`.

## Current checks

- This run's engine changes passed 34 Rust tests, engine-only Clippy with warnings denied, rustfmt, rustdoc and Aeneas regeneration and freshness. Dependency-inclusive Clippy still reports 34 lints in `fictionet-core`.
- The post-merge engine `lake build --wfail` passed 8,001 jobs. The engine gate passed with the Room changes before the final upstream merges. Record `1795013962220833286.json` names this worktree and has no translation axioms. The later merges changed upstream specs and trace checks.
- Post-merge gate runs hit missing shared Lean artifacts. The combined run `1795014050255524168.json` encountered missing Mathlib Translate and Group Hom modules. The engine-only runs `1795014832461604411.json` and `1795014904902733090.json` encountered missing Mathlib Init and Batteries Lint modules. Those records all name this worktree. Restore a consistent pinned Lean build cache before rerunning the post-merge gate.

## Earlier stream checks

- Cargo test passed all 25 tests, including refusal identity, out-of-order bitmap ACKs and slot reuse. Formatting, engine-only Clippy with warnings denied, and rustdoc passed. Dependency-inclusive Clippy encountered 34 existing lints in core.
- Aeneas regeneration and freshness checks passed. The engine translation declares zero axioms.
- `lake build --wfail` passed 7,957 jobs. Printed engine theorem dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`.
- Main’s `cargo xtask verify engine-quic-shape` passed. The record `../engine-quic-target/verify-runs/1795011031064871023.json` names this worktree and has an empty translation-axiom report.

## Previous checks

- Cargo test passed all 22 tests. Clippy passed for the engine and its targets with `--no-deps -- -D warnings`. The dependency-inclusive invocation failed on 34 existing core lints. Formatting and rustdoc passed.
- `cargo xtask aeneas engine-quic-shape` regenerated the translation and `--check` found it current. The generated groups contain zero axioms.
- The full engine verification package passed `lake build --wfail` with 7,919 jobs. Printed translated theorem and witness dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`.
- `cargo xtask verify engine-quic-shape` passed. Record `1795007886671052220.json` in `../engine-quic-target/verify-runs` names this worktree and records the verified engine changes before commit. The gate's translation-axiom report is empty.

## Stream Room and remaining spec changes

1. **Reserve terminal offset space in scheduler Room.** Commit `36a16fb976` adds `next + segment < 2^62` to the Rust room check. `QuicStreamSend.room_spec` computes this exact condition alongside the writable state, slots and byte cap. `QuicStreamWrite.row_room` relates it to the reference cursor and owners, and `row_room_admits` derives an actual reference Write transition for any fitting range on a related live row. `QuicStreamSendWitness.offset_room_run` executes the translated store at the one-byte, zero-byte and four-byte boundaries with free descriptors and byte budget. It shows two owner-preserving refusals and two accepted writes. These are store states at specified offsets. Upstream `7f38c84f99` added the scheduler-side reserve and its `room_admits_step` theorem. The producer signal at the terminal cursor remains open. [RFC 9000 §§2.4 and 19.8](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.8)
2. **Reserve live stream rows when advertising credit.** `Parameters.Valid` admits local initial counts up to 2^60. `MachineStep.maxStreams` can advertise any count up to that bound without checking `acceptLimit` or live rows. An authenticated peer can open every credited bidi name and give each an independent send limit through MAX_STREAM_DATA while sending no stream bytes. Require a configured per-type live capacity. The current `row_for_receive` can produce STREAM_LIMIT_ERROR inside advertised credit when its sixteen slots are full. The translated control keeps name admission independent of this table. For each peer type enforce `live + (advertised - nextName) ≤ capacity` initially and after raising credit. An implied open moves one reservation to a live row. Retirement frees a live row and never lowers cumulative credit or `nextName`. For local types, account for live rows in local Open admission independently of the peer's advertised limit. A frame within advertised credit must still be processed. The compact range in this unit preserves all notifications, including sparse jumps. Live rows remain a separate resource. [RFC 9000 §§3.2, 4.6, 19.10 and 21.8](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.6)
3. **Use aggregate retired accounting and a bounded receive window.** `MachineStep.retire` only sets a flag and retains every per-stream record in `Machine.streams`. The diagnostic lemma `retired_priority_enabled` shows that `MachineStep.stream` still enables a per-row priority update after retirement. Before reclaiming rows, specify what each local command and late peer frame does on a retired name. At retirement add the final receive, emitted and claimed amounts to cumulative counters, and preserve the monotone name marks. Include the optional late FINAL_SIZE_ERROR rule under §4.5 so retired names stay closed with no new credit charge. The upstream receive-cap rules now use the released offsets and the read prefix. A future retirement rule needs to preserve these totals when reclaiming a row. The `retired_priority_enabled` lemma continues to demonstrate that a retired stream cannot be represented by these counters alone. [RFC 9000 §§4.1, 4.2, 4.4, 4.5, 4.6 and 19.9](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.5)
4. **Preserve stream recovery across congestion epochs.** `QuicConnSpec.Step.acked` permits the first acknowledgement after loss, but `Step.acked` and `Step.lost` emit no feedback when the record's epoch differs from the current path epoch. `acknowledge` and `loseFrame` do not send STREAM verdicts by a separate effect. Add stream ACK/loss effects driven by the sent STREAM ranges and FIN, independent of congestion feedback. Preserve a reachable late-ACK witness across a path change. [RFC 9000 §§9.4 and 13.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-13.3)
5. **Specify sender-side retirement for settled records.** `recordSend` inserts records, and `Step.acked` and `Step.lost` mark them without deleting them. `SentHeld` counts only outstanding rows, so `sentLimit` does not bound the retained records. `Step.forget` changes only `receiveFloor`; Retry and key discard clear entire spaces. Add an explicit bounded lifetime for settled sent records and define first ACK handling on both sides of that retirement. A forgotten lost row may still represent bytes or FIN the peer needs. The retirement proof must keep that repair obligation eligible unless a retained transmission settles it. Show that repeated loss and repair can keep sending when there is congestion room. This is a proposed implementation policy. The RFC allows detecting spurious loss and leaves the retention policy open. [RFC 9002 §6.1 and Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.1), [RFC 9000 §13.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-13.3)

## Open in order

The next milestone is a bounded stream directory that can take every within-credit peer action. The live-row reservation and retirement rules must land upstream before using a full-directory refusal or deleting a retired row in the engine proof. The QUIC stream top theorem, full-state Starts, machine-level two-sided steps and scheduled Holds, Room and Wake remain open. No connection or endpoint input has a full-state refinement theorem.

1. Materialize stream records and implement the owned service boundary. Missing stream actions are `priority`, `notifyReadable`, `notifyWriteBlocked`, `deliveryMode`, `reset`, `stop`, `deliver`, `deliverAt`, `endRead`, `readReset`, `lost`, and `retire`. Remaining `receive` frames are STREAM, RESET_STREAM, STOP_SENDING and MAX_STREAM_DATA. Remaining `transmit` frames are STREAM, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, DATA_BLOCKED and STREAM_DATA_BLOCKED. Remaining `acknowledge` frames are STREAM, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, DATA_BLOCKED, STREAM_DATA_BLOCKED and STREAMS_BLOCKED. `write` and `finish` have exact proofs for a related row on a live connection. The concrete row directory, whole-machine dispatch and its absent and closed refusal paths are open. Name admission alone is available for all peer stream-specific frames.
2. Prove full-state Starts, two-sided steps, Holds, Room, Wake, and `QuicStreamSpec.Correct` over an actual scheduled machine. Add translated witnesses for payload delivery, retransmission and application notifications.
3. Implement the connection. All `QuicConnSpec.Event` constructors lack end-to-end coverage against the spec, including `clock`, `datagram`, `packet`, `reset`, `versionNegotiation`, `convert`, `incompatible`, `readSecret`, `writeSecret`, `parameters`, `complete`, `read`, `write`, `deliver`, `send`, `flush`, `sealFailure`, `close`, `alert`, `recovery`, `acked`, `lost`, `probe`, `retry`, `forget`, `keyUpdate`, `dropOldKeys`, `issue`, `retire`, `newToken`, `abandon`, `forgetAddress`, `buffer`, `preferred`, `mtu`, `routeMtu`, `minimumMtuFailed`, `discoverMtu`, `serverRetry`, `configure`, `streamReady`, `streamProcessed`, `replayClose` and `socketClosed`. The inherited spike uses core timers and a combined AEAD/header-protection contract for a subset of packet paths.
4. Implement the endpoint. All `QuicEndpointSpec.Action` constructors are still missing runtime or end-to-end proof coverage: `datagram`, `open`, `accept`, `reject`, `processed`, `peerParameters`, `close`, `applicationClose`, `peerClose`, `send`, `closingPacket`, `issueId`, `retireId`, `peerId`, `retirePeerId`, `retirementAck`, `idleExpired`, `discardClosingKeys`, `path`, `validatePath`, `recentAddresses`, `receiveToken`, `discardToken`, `issueToken`, `retryPull`, `negotiationPull`, `refusalPacket`, `resetPull`, `noticePull`, `bufferedPull`, `discardBuffered`, `networkPull`, `resetOutputPull`, `updatePto`, `advanceSource`, `advertiseReset`, `issuePreferred`, `compatibleVersion`, `rebind`, `tick` and `socketClosed`.
