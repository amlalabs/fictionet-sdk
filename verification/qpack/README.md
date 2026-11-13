# QPACK synchronization and storage

`cargo xtask explore qpack` explores the production encoder, decoder,
dynamic table, and blocked-section store. `cargo xtask verify qpack`
runs those explorations and the allocator and compression replay in
`tests/qpack_dynamic.rs`. `cargo xtask qpack-verify replay` runs only the
replay; `all` runs both. These commands need neither TLC nor Kani.

Run Cargo under the workspace's memory scope, with the assigned target
directory, `CARGO_BUILD_JOBS=8`, and the assigned temporary directory.
The explorer prints state and transition counts, elapsed time, and the
path to each expected violation. Reaching a search ceiling is a failure
to obtain a verdict, never a pass.

## Checks on production code

[`qpack_sync.rs`](../../explore/src/qpack_sync.rs) explores a real
`Encoder` and decoder `Table`. The environment permits four inserts,
two resident entries, two streams, and three outstanding sections.
It offers invalid increments as well as valid ones. It checks the
following properties after every call:

| Former property | Rust check |
| --- | --- |
| `KnownBound` | The encoder's known count agrees with independent instruction accounting and never exceeds its insert count. |
| `NoBlocking` | Every encoded section requires no more than the acknowledged count, and the real decoder returns the original fields and the appropriate acknowledgment. |
| `ReferencesRetained` | Every outstanding reference still resolves in the encoder's table. |
| `UnreceivedRetained` | The first retained index never exceeds the known received count. |
| `AcknowledgmentsOrdered` | Acknowledging a stream removes its oldest outstanding section and leaves the complete remaining sequence unchanged. |
| `CancellationPreservesCount` | Cancellation removes that stream's sections without changing the known received count. |

The two real tables must also agree on their resident entries and absolute
insert indices. Rejected calls must preserve the complete encoder state.

The feedback exploration in the same file drives `decode_section` and
`take_increment` on a real decoder. Its caller queues two instructions.
Public `FieldSection` values describe a peer that may reference received
but unacknowledged entries, which the SDK's conservative encoder never
does. A fold over the queue interprets acknowledgment maxima and additive
increments; it is an accounting invariant, not another QPACK codec.

| Former property | Rust check |
| --- | --- |
| `FeedbackAccounts` | Applying pending feedback to the peer count yields exactly the decoder's reported count. |
| `KnownBound` | The peer count does not exceed the decoder's insert count. |
| `PendingBound` | No more than two feedback values are admitted. |

[`qpack_table.rs`](../../explore/src/qpack_table.rs) explores up to six
successful inserts and any ordering of capacity changes and rejected calls. The advertised
maximum is 192 bytes, payloads are zero, 32, or 64 bytes, and capacities
include every multiple of 32 from zero through 224, plus 193.
Six inserts reach the deque's growth from four to eight slots and every
resident entry count; capacity reductions remain possible afterwards.

| Former property | Rust check |
| --- | --- |
| `TablePaid` | Each measured allocation peak fits the caller's lifetime reservation plus its input scratch. |
| `TableTracked` | Measured retained allocations equal `Table::held()`. |
| `HeldBound` | `held()` never exceeds `most_held()`. |
| `WireBound` | Entry lengths independently reproduce the cached wire size and fit the current capacity, which fits the advertised maximum. |

[`qpack_storage.rs`](../../explore/src/qpack_storage.rs) drives the real
`BlockedSections`, decoder, `Budget`, and `Charge` through a caller that
owns the blocked bodies and feedback. This replaces the generic caller
storage contract; it does not claim to explore the private HTTP/3 server.
Fixtures reach the production byte and section limits using ordinary
decoding and admission. Two further calls explore cancellation and
admission at each boundary. Three calls from empty storage exercise
two allowed streams, refusal of a third, and the feedback queue limit.

| Former property | Rust check |
| --- | --- |
| `StoragePaid` | The allocation peak fits the charge before each allocation phase; retained memory still fits after scratch or body charges are released. |
| `StorageTracked` | Measured retained allocations equal body, descriptor, and output capacities; the budget equals its live charges. |
| `BodiesBounded` | Retained body bytes fit `MAX_BLOCKED_BYTES`. |
| `SectionsBounded` | Retained descriptors fit `MAX_BLOCKED_SECTIONS`. |
| `StreamsBounded` | At most the two negotiated streams retain blocked sections. |
| `FeedbackBounded` | At most two feedback values remain queued. |
| `StorageBounded` | Persistent reservations fit the sum of descriptor, body, and output allowances. |

The shared allocation observer is reused from
[`resources/alloc.rs`](../resources/alloc.rs). These explorations select
its conservative moving-reallocation mode, counting old and new storage
together. Snapshots and exploration bookkeeping are outside measurements.
Allocator owner tags distinguish measured storage from fixtures and are
renamed between replays; they have no protocol meaning.

Keys contain all production logical fields, ordered values, and retained
allocation capacities, together with the caller's accounting and faults.
Deque addresses and offsets have no protocol meaning and are omitted.
There are no QPACK timers. The environment allows time to pass between
calls; these are safety checks, not claims about QUIC scheduling or
liveness. The synchronization and feedback graphs close under their
finite data bounds, as does the table graph with its insertion bound.
Storage explorations have the finite call horizons stated above; none
of these checks is a proof for arbitrary histories or input sizes.

## Controls

Each executable control uses the same public API and must fail for the
named property. Tests also replay the failing path and check that verdict.

| Former control | Wrong caller and expected verdict |
| --- | --- |
| Feedback `without_preserveack` | Discard a returned acknowledgment on cancellation: `Accounting` (`FeedbackAccounts`). |
| Feedback `without_order` | Send the newest feedback first: `Accounting` (`FeedbackAccounts`). |
| Feedback `without_queuebound` | Admit a third feedback value: `PendingBound`. |
| Storage `without_reservation` | Allocate descriptors before charging: `StoragePaid`. |
| Storage `without_slotcharge` | Omit descriptor payment: `StoragePaid`. |
| Storage `without_copycharge` | Release scratch without paying for the retained copy: `StoragePaid`. |
| Storage `without_bytebound` | Retain a body the production store refuses at its byte limit: `BodiesBounded`. |
| Storage `without_sectionbound` | Retain a descriptor refused at the section limit: `SectionsBounded`. |
| Storage `without_streambound` | Retain a section refused for a third stream: `StreamsBounded`. |
| Storage `without_outputbound` | Queue a third feedback value: `FeedbackBounded`. |
| Table `without_reservation` | Use the table without its reservation: `TablePaid`. |
| Table `without_slotterm` | Reserve only wire capacity, omitting slot storage: `TablePaid`. |

The six synchronization controls (`without_acknowledged`,
`without_references`, `without_received`, `without_incrementbound`,
`without_ackorder`, and `without_cancelcount`) cannot be expressed through
the public `Encoder` API. Neither can table `without_evictfirst`,
`without_sizecheck`, or `without_capacitycheck`. These modify private
implementation guards, so there are no Rust controls for them. The
production guards remain exercised; no bypass was added for verification.

## Scope

The replacement removed the four QPACK TLA+ modules and their 25 configs,
including 21 controls, after the Rust checks and expressible controls passed.
No trace emitter belonged to these models. The model-only `models` and
`resources` command selections are removed. `verify qpack rust` selects
the production checks explicitly.

The existing allocator replay also covers large capacities, slot growth,
capacity reduction with retained slots, literal fallback at the encoder's
outstanding-section limit, and synthetic compression workloads. Malformed
wire encodings and Huffman coding remain covered by codec tests.

No Kani harness or real peer run is part of this replacement. Existing
quiche and ngtcp2 interoperability remain complementary evidence; the
historical runs are not claimed as results of this lane.

## Completed run

The registered explorations completed on 13 November 2026. Times below
measure exploration, excluding compilation. No case reached its ceiling.

| Case | Verdict | States | Transitions | Time |
| --- | --- | ---: | ---: | ---: |
| Encoder and decoder | Holds | 381 | 3058 | 178.77 ms |
| Ordered feedback | Holds | 130 | 275 | 6.10 ms |
| Table storage | Holds | 1499 | 16620 | 726.83 ms |
| Empty blocked storage | Holds | 884 | 1610 | 4.65 s |
| Byte boundary | Holds | 39 | 98 | 720.18 ms |
| Section boundary | Holds | 19 | 56 | 1.72 s |
| Discard acknowledgment | Accounting | 33 | 65 | 1.61 ms |
| Reverse feedback | Accounting | 41 | 69 | 764.29 us |
| Unbounded feedback queue | PendingBound | 6 | 6 | 63.83 us |
| No table reservation | TablePaid | 7 | 37 | 122.68 us |
| Omit table slots | TablePaid | 136 | 1107 | 26.01 ms |
| Late descriptor reservation | StoragePaid | 0 | 0 | 39.16 us |
| Unpaid descriptors | StoragePaid | 0 | 0 | 1.76 us |
| Unpaid retained copy | StoragePaid | 3 | 3 | 937.31 us |
| Retain byte refusal | BodiesBounded | 2 | 2 | 30.80 ms |
| Retain section refusal | SectionsBounded | 1 | 1 | 38.48 ms |
| Retain third stream | StreamsBounded | 57 | 71 | 185.44 ms |
| Unbounded output | FeedbackBounded | 883 | 1593 | 3.13 s |

The two zero-state controls fail while constructing the initial state,
before the explorer admits a graph node. They perform an actual unpaid
descriptor allocation, and their replay checks that initial violation.

All eight exploration tests, eight allocator replay tests, 33 QPACK-filtered
library tests, and four verification-runner tests passed. Formatting and
clippy with warnings denied passed for the changed crates and all targets.
Documentation generation completed with three existing warnings in
`network/packet.rs` and `explore/src/world_core.rs`; none is in this lane's
code. No Kani or real-peer result is claimed.
