# Passive protocol verification

The Rust explorations in `explore/src/dissector` drive production
`Conversation`, `Pair`, `Observed`, `Http1`, `PartialTable` and endpoint HPACK
`Table` code. `cargo xtask explore dissector` runs positive schedules and
production mutations. A state ceiling is unfinished, never a
passing verdict. `cargo test -p fictionet-explore --lib dissector` also runs
boundary regressions. Concrete capture regressions run with
`cargo test -p fictionet --lib dissect`.

State keys contain actual decoder state, buffer contents and cursors, placement
spans, selection prefixes and flags, shared method queues, both HPACK tables,
and environment counters used by subsequent choices and assertions. Fixed
factories and immutable model parameters are shared by every state of a run.
The stream key excludes its fixed empty key log. No key is a replay history or
a formatted debug string.

## Stream selection, gaps, ends and placement

`stream::Stream` explores three packets, one missing token, delivery in chunks
of one or two tokens, selection from either direction, selection after an
end, and FIN, reset, truncated and finalized ends. Stop and head readers receive
three two-token messages; the close reader receives one two-token message
without gaps. The readers implement the public `Decode` and `Present`
contracts, as the old model's token readers did. Framing, buffering, selection,
placement and end drivers are production code. Concrete DNS, HTTP/1, HTTP/2
and TLS grammar and reset behavior remain covered by Rust regressions and
Kani harnesses rather than by the token reader.

Predicates check message boundaries, no joining across missing bytes, stopping
after missing bytes, provenance of packet-backed output, finishing held bytes
at FIN, and discarding them on other ends. The close reader must produce the
complete input even when FIN preceded selection. Partial framed messages at
FIN must report a malformed message. The production capture-end operation
also marks held bytes incomplete on other ends; the exploration uses that
same operation and requires the annotation.

In particular, `a_capture_ending_mid_message_is_incomplete` checks that
annotation; `reassembly_gap_resets_the_http2_header_table` and
`reassembly_gap_before_the_first_bytes_also_stops_http2` exercise the concrete
HTTP/2 reader. DNS's `a_reset_stops_tcp_only` harness checks its actual reset.

| Former switch | Production mutation | Required violation |
| --- | --- | --- |
| StopOnReset | Observed omits the stop reader's reset dispatch. | ItemsAreMessages |
| HeadOnly | Observed omits the head reader's reset dispatch. | ItemsAreMessages |
| DropBuffer | Observed resets its decoder but retains buffered input. | NoJoinAcrossGap |
| TellEarly | Conversation omits a gap before selection. | StopsAfterGap |
| ShownPacket | Packet placement uses the last packet after capture end. | PointsOnlyIntoItsPacket |
| ClearAtEnd | Pair ends Observed without clearing placement. | PointsOnlyIntoItsPacket |
| FinFinishes | Pair discards held bytes at FIN. | FinFinishesHeld |
| EndAfterChoice | Conversation drops a FIN before selection. | FinFinishesHeld |
| OthersDiscard | Pair finishes a reset as FIN. | OthersDiscardHeld |

The same check runs on positive schedules and controls. It names every
property a state has broken, and broken properties stay broken. A control
runs under `Watch`, which keeps exploring past states that break other
properties and stops only at one that breaks the named property, as each
deleted configuration listed only its one invariant. So a control passes
only by breaking its own property, never by breaking another first.
Every mutation
is selected inside production code behind the explore feature. The token
readers retain their ordinary stop, head-search and close behavior. Shared
packet-placement and capture-end operations are used by both the production
dissector and the exploration. Snapshots retain the selected mutation.
Stop and head schedules have at most six data or gap actions, one selection,
two packet advances, capture finish and end: eleven transitions. Close
schedules have at most seven. Depth sixteen therefore closes both graphs
when the state ceiling is not reached. The deleted configurations asserted
safety invariants only, with no fairness or temporal property.

## HTTP request and response pairing

The production HTTP readers receive every GET/HEAD assignment for four requests,
body-bearing and bodiless responses, and up to two gaps skipping any remaining
range in either direction. Queue capacities one and two are selected through
an exploration-only constructor; capacity 64 and a 63-request prefix also run.
This includes the former three-request, capacity-two, one-gap graph and the
four-request, capacity-one, two-gap graph. Every action advances a request or
response cursor, so eight actions close the four-request graph; the test depth
is ten. The former TLC depths seven and nine included the initial state.

The shared production queue records its actual last consumed method under the
explore feature, so bodiless responses receive the same check as body-bearing
responses. The state key includes that observation and the full production
reader snapshots. Both drivers call the single public pairing check.

| Former property | Rust check |
| --- | --- |
| FramedByItsRequest | Every consumed known method matches the corresponding request. |
| PairedWithoutLoss | Without gaps or overflow every consumed method is known and matches. |

| Former switch | Production mutation | Required violation |
| --- | --- | --- |
| MarkRequestGap | The request gap does not append Lost. | FramedByItsRequest |
| ForgetOnResponseGap | The response gap does not forget the queue. | FramedByItsRequest |
| NoHeadForgets | An unknown role is treated as requests on a gap. | FramedByItsRequest |
| MarkFull | A full queue drops its oldest method and appends the newest. | FramedByItsRequest |
| Sticky | An unknown queue no longer returns Lost before consulting its entries. | FramedByItsRequest |
| PopEach | A known method remains at the front after a response. | PairedWithoutLoss |

All six switches act inside production Http1 and Methods behind the explore
feature. Gap delivery itself is unchanged by the controls. The check names
every broken property, and each control runs under `Watch` for its named
property, as the stream controls do: with three requests and a queue of
two, `PopEach` mispairs a response with the queue already full, which
breaks `FramedByItsRequest` first, and the search goes on to the order
that breaks `PairedWithoutLoss`.
The deleted pairing configurations asserted these two safety invariants, with
deadlock checking disabled and no fairness or temporal property. The finite
request and response cursors close the graph without a liveness claim.

## Passive HPACK evidence

Two real endpoint decoders and two production passive tables receive three and
four blocks per direction. All direction interleavings, literal inserts, names
indexed by either of the two newest entries, size updates, unread blocks and
gaps are explored. Each action advances one direction's sent counter, so six
and eight actions close the graphs. Test depth eight reaches the former TLC
depths seven and nine, which included the initial state.

The former size unit maps to sixteen bytes: entry sizes are 32 and 48, table
start is 96, storage cap is 112, and updates select 0, 32, 64, 80 or 128.
The explore-only constructor changes the production eviction budget; endpoint
and passive decoders still parse real HPACK bytes. Empty names allow minimum
sized entries. Equal empty entries have equal observable headers; larger entries
carry the sender's serial in their values. Keys contain both production tables,
all uncertainty and capacity state, sent counters and stopped flags.
Unlike the former model's fresh abstract identities, empty entries are equal:
their bytes, eviction cost and later indexed-name results cannot distinguish
them. Larger entries have distinct values within each direction. Directions
never reference each other's entries, so per-direction identities preserve
every comparison and future transition.

Both drivers call the single public HPACK check. Full-size production boundary
regressions retain coverage of the normal 64 KiB storage budget.

| Former property | Rust check |
| --- | --- |
| InStep | Common retained indices decode to equal headers; a sure passive table retains every endpoint entry. |
| NeverFails | Every valid observed block decodes successfully. |

| Former switch | Production mutation | Required violation |
| --- | --- | --- |
| StrictSure | The minimum-entry certainty comparison uses greater-than-or-equal. | InStep |
| ForgetUnsure | Forgetting clears entries and capacity without marking uncertainty. | InStep |
| CapUnsure | Storage eviction does not mark uncertainty. | InStep |
| UnknownNameForgets | An indexed literal with an unavailable name keeps stale entries. | InStep |
| GapStops | The production capture-gap operation neither forgets nor stops. | InStep |

The gap operation is shared with Capture::reset. Every other switch changes
PartialTable's actual production transition under the explore feature.
The deleted HPACK configurations asserted only InStep and NeverFails, with
deadlock checking disabled and no fairness or temporal property. Completion
means all bounded block schedules were checked, not endpoint liveness.

## TLS records

`cargo xtask explore dissector-tls` feeds independently sealed AES-GCM records
through the public production `TlsSession`. Both directions send handshake and
application records, with one injected copy of any prior record in either
direction. FIN may arrive at any record boundary or inside the next record.
The first case includes early data without its key, one KeyUpdate per direction,
application data under a handshake key, and another refused content type.
The second case has no early data and two KeyUpdates per direction.

The inner protocol records public data, gap and end calls. Its complete state
is included alongside TLS secrets and sequence numbers, handshake buffers,
framing and placement state, pending key-log entries and live-session counters,
inner selection state, offsets and end flags. Debug output redacts secrets.
The AEAD object is determined by the stored suite and secret and has no
additional mutable inter-record state. These readers have no clocks.

| Former property | Rust check |
| --- | --- |
| `OpenedInOrder` | Authenticated records belong to the receiving direction and their sender indexes increase strictly. |
| `NoSilentHole` | Missing application bytes before delivered data require a gap after all earlier data. |
| `InnerEndClean` | A clean inner end has no cut record and no unmarked missing application bytes. |
| `KeysInStep` | After every delivery, every whole genuine record except unavailable early data authenticated, through successive updates. This strengthens the former end-only assertion. |
| `InnerOnlyAppData` | Inner bytes come only from application data under an application key. |

An additional delivery check requires every genuine application record to
reach the inner protocol exactly once. It prevents a reader that emits nothing
from satisfying the safety predicates vacuously.

| Former switch | Production mutation and required violation |
| --- | --- |
| `MarkUnopened` | The session omits the unopened-record flag; `NoSilentHole`. |
| `WholeEnd` | The session treats every FIN as a whole-record end; `InnerEndClean`. |
| `CheckSeq` | The key retries previously used nonces after authentication fails; `OpenedInOrder`. |
| `KeepSeq` | A failed authentication advances the current key's sequence; `KeysInStep`. |
| `AppAtZero` | The session omits application-key adoption during the handshake; `KeysInStep`. |
| `UpdateOwn` | KeyUpdate changes the other direction's key; `KeysInStep`. |
| `ResetSeq` | KeyUpdate retains the previous sequence number; `KeysInStep`. |
| `AppDataOnly` | The session forwards opened content other than handshake and alert, including refused records; `InnerOnlyAppData`. |

All eight mutations live beside the production operations under the `explore`
feature. The recorder always retains the callbacks it receives. The same
`check` evaluates every property for positive runs and every mutation, without
selecting a weaker subset for a control. The mutation is part of the actual
session snapshot, including the mutation stored with each adopted key.

The deleted TLS configurations had five safety invariants and no temporal
property or fairness assumption. Their deadlock checks were disabled. The
finite environment always has a FIN available for each open direction and
ends after both FINs. The first configuration has at most sixteen transitions
(TLC's depth seventeen includes its initial state); the second has fifteen
(TLC depth sixteen). Both retain exactly the old early-data, refused-record,
KeyUpdate and injection bounds. The test depth of thirty-two and the command's
depth ceiling of one hundred thousand both reach the full graphs. Completed
graphs establish bounded safety only, not TLS
endpoint liveness or correctness for arbitrary record counts.

## Completed command run

`cargo xtask explore dissector dissector-tls` completed every case below on
2026-11-13, in the test profile, with assertions and overflow checks enabled.
Times exclude compilation and were taken on a loaded workstation. These
counts describe the run; no test asserts them.

| Positive case | States | Transitions | Time | TLC, distinct states |
| --- | ---: | ---: | ---: | ---: |
| HPACK, three blocks each way | 97,969 | 1,675,176 | 40.70 s | 301,512, depth 7 |
| HPACK, four blocks each way | 499,849 | 12,356,946 | 269.00 s | 3,145,857, depth 9 |
| Pairing, sixteen method orders, a queue of one | 227 to 237 each | 614 to 627 each | about 2 ms each | |
| Pairing, sixteen method orders, a queue of two | 232 to 239 each | 613 to 621 each | about 2 ms each | |
| Pairing, sixteen method orders, a queue of 64 | 163 to 169 each | 473 to 481 each | about 1.5 ms each | |
| Pairing, sixteen method orders, 63 requests first | 175 to 181 each | 490 to 498 each | about 31 ms each | |
| Stream stop reader | 210,590 | 332,669 | 3.14 s | 274,488, depth 12 |
| Stream head reader | 201,492 | 310,467 | 2.15 s | 297,104, depth 12 |
| Stream close reader | 739 | 972 | 4.49 ms | 870, depth 8 |
| TLS with early and refused data | 14,219 | 27,742 | 5.15 s | 1,921, depth 17 |
| TLS through two updates | 10,274 | 19,864 | 3.05 s | 2,142, depth 16 |

Each positive graph closed: the search ended with no ceiling reached. The
Rust counts differ from TLC's because the Rust state is the real reader's,
with byte buffers, cursors and the HPACK tables' bytes, where the model kept
abstract sizes. HPACK merges equal empty entries that the model gave fresh
identities, so its graph is smaller than TLC's while it covers the same
block schedules.

| Control | States | Transitions | Verdict |
| --- | ---: | ---: | --- |
| HPACK `StrictSure` | 28 | 59 | `InStep` |
| HPACK `ForgetUnsure` | 5 | 5 | `InStep` |
| HPACK `CapUnsure` | 207 | 1,411 | `InStep` |
| HPACK `UnknownNameForgets` | 126 | 692 | `InStep` |
| HPACK `GapStops` | 8 | 9 | `InStep` |
| Pairing `MarkRequestGap` | 21 | 27 | `FramedByItsRequest` |
| Pairing `ForgetOnResponseGap` | 14 | 16 | `FramedByItsRequest` |
| Pairing `NoHeadForgets` | 14 | 16 | `FramedByItsRequest` |
| Pairing `MarkFull` | 6 | 6 | `FramedByItsRequest` |
| Pairing `Sticky` | 6 | 6 | `FramedByItsRequest` |
| Pairing `PopEach` | 23 | 33 | `PairedWithoutLoss` |
| Stream close `DiscardFin` | 9 | 9 | `FinFinishesHeld` |
| Stream close `FinishReset` | 7 | 7 | `OthersDiscardHeld` |
| Stream head `FinishReset` | 71 | 91 | `OthersDiscardHeld` |
| Stream stop `OmitGap` | 39,169 | 57,582 | `StopsAfterGap` |
| Stream stop `KeepReading` | 1,316 | 1,774 | `ItemsAreMessages` |
| Stream head `KeepAlignment` | 1,316 | 1,774 | `ItemsAreMessages` |
| Stream head `KeepBuffer` | 479 | 572 | `NoJoinAcrossGap` |
| Stream close `KeepPlacement` | 86 | 90 | `PointsOnlyIntoItsPacket` |
| Stream head `LastPacket` | 320 | 400 | `PointsOnlyIntoItsPacket` |
| Stream close `OmitEarlyEnd` | 260 | 322 | `FinFinishesHeld` |
| TLS `CheckSeq` | 17 | 17 | `OpenedInOrder` |
| TLS `KeepSeq` | 22 | 22 | `KeysInStep` |
| TLS `AppAtZero` | 5 | 5 | `KeysInStep` |
| TLS `UpdateOwn` | 9 | 9 | `KeysInStep` |
| TLS `ResetSeq` | 9 | 9 | `KeysInStep` |
| TLS `MarkUnopened` | 214 | 241 | `NoSilentHole` |
| TLS `WholeEnd` | 19 | 19 | `InnerEndClean` |
| TLS `AppDataOnly` | 5 | 5 | `InnerOnlyAppData` |

Every one of the 28 deleted `_without_` configurations has its control
above: five HPACK, six pairing, nine stream (`FinishReset` runs on both the
close and the head reader) and eight TLS.

## Bounded parser proofs and remaining scope

Files under `kani` remain compiled into production parser modules under
`cfg(kani)`: `records.rs` checks TLS record consumption, `frames.rs` checks
HTTP/2 framing and padding, `dns.rs` checks TCP length framing and reset,
`find.rs` checks HTTP delimiter searches, and `place.rs` checks placement.
Run one harness at a time through
`cargo xtask kani --memory-gib 4 --timeout-secs 60 fictionet lib <harness>`,
which allows four GiB and sixty seconds including compilation. The one-shot
attempts for `a_reset_stops_tcp_only` and `padding_comes_off_exactly` both
exhausted that time during compilation, before verification. Neither has a
new verdict from this change. The remaining existing harnesses were not rerun
after the common compilation exceeded the budget. No proof process was left
running, and no harness or unwinding bound was weakened.

These bounded Rust checks do not compare against tshark or another external
dissector. Real-peer comparisons are outside this change. No finite search
claims correctness for arbitrary stream lengths or arbitrary peer behavior.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| HTTP pairing methods 0000, a queue of 64, prefill 0 | 163 | 473 | 311 | 4.75ms | Holds, key audited | 9fd7baa1f with these changes |
| TLS records through two key updates | 10,274 | 19,864 | 9,591 | 1.62s | Holds, key audited | 9fd7baa1f with these changes |
