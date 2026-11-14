# QPACK synchronization and storage

`cargo xtask explore qpack` runs the production encoder, decoder, dynamic
table and blocked-section store and all standing controls below. Every
control must find a state that breaks its named property; the unit tests
in `explore/src/qpack_*.rs` also replay each control's path and check the
replayed state fails the same way. A search ceiling is incomplete, never
a pass.

`cargo xtask qpack-verify replay` runs the allocator and compression tests;
`cargo xtask verify qpack` runs both. Neither needs TLC or Kani.

## Properties

[`explore/src/qpack.rs`](../../explore/src/qpack.rs) states each property
once, in one function per part, behind one `check`. Exploration and
replay call it; a fuzz driver can call it without restating the
properties. Properties about a call rather than a state (acknowledgment
order, cancellation, references to unacknowledged entries, and that a
refused call changes nothing) are recorded in the state by the call that
breaks them, as the old models recorded them in history variables. A
fuzz driver must make its calls through the same `Model::apply`.

| Deleted model | Old property | Rust check |
| --- | --- | --- |
| QpackSync | KnownBound | Encoder count equals independent instruction accounting and does not exceed inserts. |
| QpackSync | NoBlocking | Encoded sections require only acknowledged inserts; decoding returns the original fields and acknowledgment. |
| QpackSync | ReferencesRetained | Every outstanding reference resolves in the table. |
| QpackSync | UnreceivedRetained | First retained index does not exceed the known received count. |
| QpackSync | AcknowledgmentsOrdered | Acknowledgment removes the oldest section of its stream and preserves the rest in order. |
| QpackSync | CancellationPreservesCount | Cancellation removes the stream's sections without changing the known count. |
| QpackFeedback | FeedbackAccounts | The waiting instruction, delivered to an independent peer, brings its count to the decoder's reported count. |
| QpackFeedback | KnownBound | Peer count does not exceed received inserts. |
| QpackFeedback | PendingBound | The server never makes a second decoder instruction while one waits. |
| QpackTable | TablePaid | Every allocation peak fits the lifetime reservation plus input scratch. |
| QpackTable | TableTracked | Measured retained allocations equal production held storage. |
| QpackTable | HeldBound | Retained storage fits the published lifetime bound. |
| QpackTable | WireBound | Independent entry lengths reproduce wire size; entries fit capacity and capacity fits the maximum. |
| QpackStorage | StoragePaid | Allocation peaks fit prior charges, including source/copy overlap and scratch release. |
| QpackStorage | StorageTracked | Retained allocations equal descriptor, body and output capacities; cached bytes and charges match their owners. |
| QpackStorage | BodiesBounded | Body bytes fit the configured limit. |
| QpackStorage | SectionsBounded | Descriptors fit the configured limit. |
| QpackStorage | StreamsBounded | At most two distinct streams retain sections. |
| QpackStorage | FeedbackBounded | At most two feedback values remain queued. |
| QpackStorage | StorageBounded | Persistent charges fit descriptor, body and output allowances. |

Additional checks cover equality of the real encoder and decoder tables,
full outstanding records, call results and rejected-call atomicity.
Allocation measurement counts old and new storage together during moving
reallocation. Snapshots and search bookkeeping are outside measurements.

## Standing controls

The config suffixes below name the deleted controls. Where the rule is in
`src/stdlib/protocols/qpack.rs`, the control disables it there, through
`SyncMutation`, `TableMutation` or `BlockedAdmission`. Where the rule is
in the HTTP/3 server (`src/stdlib/web/httpd/http3.rs`), the control
disables it there: `TableMutation::Unreserved` makes the server's
`reserve_table` charge nothing, and `FeedbackMutation` opens the gates of
the server's decoder feedback slot. All of these exist only with the
`explore` Cargo feature and are off in every normal build.

The server holds one decoder instruction at a time where the old model
had a caller queue of two, and the server's design changes two of the
old feedback controls. A server that makes a second instruction while one
waits would stop on the slot's assertion, so both slot controls fail with
`PendingBound`, recorded at the call that would make it. The order
control has no production rule left to break: a slot of one cannot send
out of order.

`BlockedSections` has no caller in the SDK; it is the store the library
offers its users. The storage model's caller rules (charging for
descriptors before allocating them, charging for the retained copy
before scratch is released, and bounding the feedback queue) are rules
for that user, so those four controls remain a wrong user written in the
exploration.

| Model | Config suffix | Rule broken | Required verdict |
| --- | --- | --- | --- |
| Sync | without_acknowledged | Encoder references an unacknowledged entry. | Blocking |
| Sync | without_references | Encoder evicts an outstanding reference. | Reference |
| Sync | without_received | Encoder evicts an unreceived insert. | Unreceived |
| Sync | without_incrementbound | Encoder accepts an increment beyond inserts. | Count |
| Sync | without_ackorder | Encoder acknowledges the newest section first. | AcknowledgmentsOrdered |
| Sync | without_cancelcount | Encoder advances count on cancellation. | CancellationPreservesCount |
| Feedback | without_preserveack | Server sends a reset stream's cancellation while an acknowledgment waits. | PendingBound |
| Feedback | without_order | None: the server's slot holds one instruction, so order cannot be broken. | None |
| Feedback | without_queuebound | Server keeps reading streams while an instruction waits. | PendingBound |
| Table | without_reservation | Server's `reserve_table` charges nothing. | TablePaid |
| Table | without_slotterm | Production lifetime bound omits slot storage. | TablePaid |
| Table | without_evictfirst | Production insertion omits eviction. | WireBound |
| Table | without_sizecheck | Production insertion accepts an oversized entry. | WireBound |
| Table | without_capacitycheck | Production setter accepts excessive capacity. | WireBound |
| Storage | without_reservation | Caller allocates descriptors before charging. | StoragePaid |
| Storage | without_slotcharge | Caller never charges descriptors. | StoragePaid |
| Storage | without_copycharge | Caller releases scratch without paying for the retained copy. | StoragePaid |
| Storage | without_bytebound | Production store bypasses byte admission. | BodiesBounded |
| Storage | without_sectionbound | Production store bypasses section admission. | SectionsBounded |
| Storage | without_streambound | Production store bypasses stream admission. | StreamsBounded |
| Storage | without_outputbound | Caller queues a third feedback value. | FeedbackBounded |

## Bounds and keys

All four deleted modules and every config were read from deletion history.
They remain deleted: Rust replaces their properties and controls. None
was an independent RFC specification or asserted liveness; all configs
disabled deadlock checking. These checks make no QUIC scheduling claim.

| Model | TLC domain and states | Rust domain and states |
| --- | --- | --- |
| QpackSync | Four inserts, two resident entries, two streams, three outstanding sections; 320 states. | Same limits, every ordering, plus invalid increments and real codec and table state; 381 states, 3058 transitions. |
| QpackFeedback | Three inserts, two pending values; 130 states. | Three inserts, two request streams with up to two sections and one reset each, the server's one-instruction slot, every ordering through the real decoder; 307 states, 462 transitions. |
| QpackTable | Six capacity units, payloads zero through two units, capacities zero through seven units, at most eight resident entries; 392 states. | Units are 32 bytes; same domain plus capacity 193; 611 states, 7332 transitions. |
| QpackStorage | Three section slots, four body units, bodies zero through two, streams zero, four and eight with two admitted, two output units; 3328 states. | Same domain through the production store; 2296 states, 32144 transitions. |

The README of the deleted models records no TLC depths. Both sides are
closed graphs, not paths stopped at a chosen depth: each exploration ran
to the end with no state or depth ceiling reached. Counts differ because
the keys differ. The Rust keys hold real allocation capacities and codec
state; TLC's storage states also held the `Resources` ledger and the
states before the one descriptor allocation, which the Rust exploration
makes in `start` (the allocation controls check its peak there). The
storage domain has fewer Rust states than TLC states, so
`storage_reaches_every_state_of_the_old_domain` checks that the
exploration reaches every allocated state of the old model: each sequence
of sections and each count of queued feedback.

Keys read retained state and accounting, never the choice path. Sync and
feedback retain absolute indices. The table-only key omits insertion and
reported counters: capacity and insertion calls never look up absolute
indices, and integer counter exhaustion was outside the old storage
model. It retains ordered entry contents, slot capacity, wire size,
capacity and accounting. Storage retains section contents and capacities,
feedback and charges. Allocator owner tags and advancing environment
clocks have no protocol meaning and are omitted.

Storage describes the generic caller contract, not the private HTTP/3
server. Actual allocation sizes replace abstract storage units; descriptor
and output capacity may remain after cancellation or draining. Production
limits remain the defaults outside exploration. Malformed encodings,
Huffman coding and counter exhaustion are outside these finite domains;
codec tests and allocator replays provide additional coverage. No new
Kani harness or real-peer result is claimed.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| QPACK server feedback | 307 | 462 | 156 | 2.96ms | Holds, key audited | 9fd7baa1f with these changes |
