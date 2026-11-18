# Rust QUIC wave handoff

Branch `rebuild/engine-quic` in this worktree, started from main `46552cffa1`. The latest incorporated main is `9be173b9e7` and the latest incorporated `rebuild/quic-complete` tip is `9c5578e773`. Previous merges retained the new connection `QuicTlsFitReceive` target. This implementation extends `engines/quic-shape`. All codec, spec, workspace manifest and lockfile changes on this branch came from the upstream merges.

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

The new benchmark modes in `engines/quic-shape/benches/stream_names.rs` measure decoded STREAM_DATA_BLOCKED with 128 existing names. Five trials at 20 and 40 million iterations ran pinned to CPU 10. Instructions per operation subtract the two mean `perf stat -e instructions:u` counts and divide by 20 million. Time is the median of the 40-million trials, including the driver loop.

| Workload | User instructions/op | ns/op | Steady-state allocations/op |
| --- | ---: | ---: | ---: |
| Driver | 7 | 0.43 | 0 |
| Existing name through Control | 39 | 1.45 | 0 |
| Open eight names through Control and drain all eight | 77 | 3.54 | 0 |

`Control` is 288 bytes and `Receive` is 24. The interposer observed 14 calls over each entire process at both 10 and 20 million iterations. Raw results are in `../engine-quic-scratch/control-perf.log` and `control-allocations.log`. The measured paths use decoded control frames and open notifications.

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

`write_enabled_without_storage` is a spec-only lemma. It establishes that a live send half with no FIN and a write ending below 2^62 has an enabled `MachineStep.write` under the existing flow invariant, independent of storage reservations. It applies at exhausted peer credit and is the exact reason a bounded local write refusal needs a spec rule.

## Measured stream-name paths

x86-64 release profile, Rust 1.99, pinned to CPU 10. Each workload ran five times at 20 and 40 million iterations. Instructions are the difference of the two mean `perf stat -e instructions:u` counts divided by 20 million. Time is the median reported at 40 million iterations, including the loop. The allocator interposer counted 14 calls over the entire process at both 10 and 20 million iterations for each mode.

| Workload | User instructions/op | ns/op | Steady-state allocation calls/op |
| --- | ---: | ---: | ---: |
| Driver ID loop | 7 | 0.32 | 0 |
| Existing name, 128 names already opened | 37 | 1.30 | 0 |
| Prepare and commit eight peer names, then drain all eight | 68 | 2.95 | 0 |

The existing-name workload measures 30 instructions per operation above its driver. `Names` and `Openings` are 16 bytes each, `PeerAdmission` is 24, and `Input<Arc<[u8]>>` is 72. These figures cover only the name paths. The reproducible driver is `engines/quic-shape/benches/stream_names.rs`. Raw measurements are in `../engine-quic-scratch/perf.log` and `allocations.log`.

## Checks

- Cargo test passed all 22 tests. Clippy passed for the engine and its targets with `--no-deps -- -D warnings`. The dependency-inclusive invocation failed on 34 existing core lints. Formatting and rustdoc passed.
- `cargo xtask aeneas engine-quic-shape` regenerated the translation and `--check` found it current. The generated groups contain zero axioms.
- The full engine verification package passed `lake build --wfail` with 7,919 jobs. Printed translated theorem and witness dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`.
- `cargo xtask verify engine-quic-shape` passed. Record `1795007886671052220.json` in `../engine-quic-target/verify-runs` names this worktree and records the verified engine changes before commit. The gate's translation-axiom report is empty.

## Spec changes needed for bounded streams

1. **Make service write admission an engine transition.** `StreamStep.write` only tests send phase, FIN and the RFC offset bound. It appends to the reference history even when the peer cannot accept a byte. `QuicStreamsStorage.Storage.write` already models descriptor, backing and visible byte admission, but `MachineStep.stream` never consults it. Use a product engine state with owned write storage, and require storage admission before taking `Action.write`. Define refusal when no slot or byte reserve fits, with the input owner and the entire state unchanged. At the RFC offset ceiling, align the storage and protocol actions explicitly. The existing logical rule has no accepted write, whereas storage currently admits the owner and records an exhausted state. If retaining that behavior, add an explicit terminal write outcome and schedule the specified reset. A proof against the current relation cannot reject a full queue for an otherwise enabled write. The peer window remains a transmit guard. [RFC 9000 §§2.4, 4.1 and 19.8](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.1)
2. **Reserve live stream rows when advertising credit.** `Parameters.Valid` admits local initial counts up to 2^60. `MachineStep.maxStreams` can advertise any count up to that bound without checking `acceptLimit` or live rows. An authenticated peer can open every credited bidi name and give each an independent send limit through MAX_STREAM_DATA while sending no stream bytes. Require a configured per-type live capacity. For each peer type enforce `live + (advertised - nextName) ≤ capacity` initially and after raising credit. An implied open moves one reservation to a live row. Retirement frees a live row and never lowers cumulative credit or `nextName`. For local types, account for live rows in local Open admission independently of the peer's advertised limit. A frame within advertised credit must still be processed. The compact range in this unit preserves all notifications, including sparse jumps. Live rows remain a separate resource. [RFC 9000 §§3.2, 4.6, 19.10 and 21.8](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.6)
3. **Use aggregate retired accounting and a bounded receive window.** `MachineStep.retire` only sets a flag and retains every per-stream record in `Machine.streams`. The diagnostic lemma `retired_priority_enabled` shows that `MachineStep.stream` still enables a per-row priority update after retirement. Before reclaiming rows, specify what each local command and late peer frame does on a retired name. At retirement add the final receive, emitted and claimed amounts to cumulative counters, and preserve the monotone name marks. Include the optional late FINAL_SIZE_ERROR rule under §4.5 so retired names stay closed with no new credit charge. Then constrain initial MAX_DATA and every receive-credit advance by actual reserved buffer space, using consumed offsets/counts (including reset releases and unordered deliveries) before increasing the absolute credit. `MachineStep.maxData` and `StreamStep.advertiseStreamData` currently allow any legal absolute maximum, so the existing `Bounded` record is a logical offset invariant and cannot establish a configured live storage bound. [RFC 9000 §§4.1, 4.2, 4.4, 4.5, 4.6 and 19.9](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.5)

## Open in order

1. Materialize stream records and implement the owned service boundary. Missing stream actions are `priority`, `notifyReadable`, `notifyWriteBlocked`, `deliveryMode`, `write`, `finish`, `reset`, `stop`, `deliver`, `deliverAt`, `endRead`, `readReset`, `lost`, and `retire`. Remaining `receive` frames are STREAM, RESET_STREAM, STOP_SENDING and MAX_STREAM_DATA. Remaining `transmit` frames are STREAM, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, DATA_BLOCKED and STREAM_DATA_BLOCKED. Remaining `acknowledge` frames are STREAM, RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, DATA_BLOCKED, STREAM_DATA_BLOCKED and STREAMS_BLOCKED. `write` is blocked on storage admission in the spec. Name admission alone is available for all peer stream-specific frames.
2. Prove full-state Starts, two-sided steps, Holds, Room, Wake, and `QuicStreamSpec.Correct` over an actual scheduled machine. Add translated witnesses for payload delivery, retransmission and application notifications.
3. Implement the connection. All `QuicConnSpec.Event` constructors lack end-to-end coverage against the spec, including `clock`, `datagram`, `packet`, `reset`, `versionNegotiation`, `convert`, `incompatible`, `readSecret`, `writeSecret`, `parameters`, `complete`, `read`, `write`, `deliver`, `send`, `flush`, `sealFailure`, `close`, `alert`, `recovery`, `acked`, `lost`, `probe`, `retry`, `forget`, `keyUpdate`, `dropOldKeys`, `issue`, `retire`, `newToken`, `abandon`, `forgetAddress`, `buffer`, `preferred`, `mtu`, `routeMtu`, `minimumMtuFailed`, `discoverMtu`, `serverRetry`, `configure`, `streamReady`, `streamProcessed`, `replayClose` and `socketClosed`. The inherited spike uses core timers and a combined AEAD/header-protection contract for a subset of packet paths.
4. Implement the endpoint. All `QuicEndpointSpec.Action` constructors are still missing runtime or end-to-end proof coverage: `datagram`, `open`, `accept`, `reject`, `processed`, `peerParameters`, `close`, `applicationClose`, `peerClose`, `send`, `closingPacket`, `issueId`, `retireId`, `peerId`, `retirePeerId`, `retirementAck`, `idleExpired`, `discardClosingKeys`, `path`, `validatePath`, `recentAddresses`, `receiveToken`, `discardToken`, `issueToken`, `retryPull`, `negotiationPull`, `refusalPacket`, `resetPull`, `noticePull`, `bufferedPull`, `discardBuffered`, `networkPull`, `resetOutputPull`, `updatePto`, `advanceSource`, `advertiseReset`, `issuePreferred`, `compatibleVersion`, `rebind`, `tick` and `socketClosed`.
