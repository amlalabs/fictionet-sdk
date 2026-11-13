# Passive protocol verification

The Rust explorations in `explore/src/dissector` drive production
`Conversation`, `Pair`, `Observed`, `Http1`, `PartialTable` and endpoint HPACK
`Table` code. `cargo xtask explore dissector` runs positive schedules and
deliberately wrong public adapters. A state ceiling is unfinished, never a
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
FIN must report a malformed message. The production dissector's separate
packet-level incomplete annotation remains covered by capture regressions;
the `Pair` driver itself does not add that annotation.

In particular, `a_capture_ending_mid_message_is_incomplete` checks that
annotation; `reassembly_gap_resets_the_http2_header_table` and
`reassembly_gap_before_the_first_bytes_also_stops_http2` exercise the concrete
HTTP/2 reader. DNS's `a_reset_stops_tcp_only` harness checks its actual reset.

| Former switch | Public wrong part | Required violation |
| --- | --- | --- |
| StopOnReset | Reader continues after reset | ItemsAreMessages |
| HeadOnly | Reader resumes without searching for a head | ItemsAreMessages |
| DropBuffer | Protocol resets its decoder but retains its `Observed` input | NoJoinAcrossGap |
| TellEarly | Caller omits a gap before selection | StopsAfterGap |
| ShownPacket | Caller uses the last packet after capture end | PointsOnlyIntoItsPacket |
| ClearAtEnd | Protocol ends `Observed` without clearing placement | PointsOnlyIntoItsPacket |
| FinFinishes | Protocol discards held bytes at FIN | FinFinishesHeld |
| EndAfterChoice | Caller drops a FIN before selection | FinFinishesHeld |
| OthersDiscard | Protocol finishes a reset as FIN | OthersDiscardHeld |

The same predicates check positive schedules and controls. As in the old
negative configurations, a control selects its named predicate. The production
pair remains the positive implementation; only the buffer and placement
controls supply a deliberately wrong `Protocol` around `Observed`.

## HTTP request and response pairing

`pairing::Pairing` drives real HTTP heads and bodies. All sixteen GET/HEAD
assignments for four requests are explored, with up to two gaps that can skip
any remaining range, in both directions. A second family first feeds 63 HEAD
requests, exercising the actual queue limit of 64 without changing production
capacity. Responses consume that prefix before the four varied requests.
Both body-bearing successes and bodiless responses are possible.

For a body-bearing response the selected boundary must agree with its request
method or explicitly be unknown. With no loss or overflow it must agree.
Bodiless responses exercise queue consumption and continued parsing; their
method is not distinguishable from the public framing boundary, so their
effect is checked by subsequent body-bearing responses. This is an
observational check, not access to the private `answer` result.

Request-gap and response-gap controls omit the public reset notification and
must fail `FramedByItsRequest`. The old MarkFull, NoHeadForgets, Sticky and
PopEach mutations are internal queue operations, not swappable public parts:
`Http1` owns the queue and role inference. No Rust control claims those exact
mutations. Positive schedules cover overflow, initially unknown roles,
repeated responses after loss, and method consumption. Read-only snapshots
expose state without exposing mutation.

## Passive HPACK evidence

`hpack::Hpack` explores three and four blocks in each of two independent
directions. Blocks insert new names, insert names indexed by either of the
two newest dynamic entries, or update capacity. Capture delivery reads a block,
fails to read it, or loses framing. The real endpoint decoder receives every
block. Every retained common index must resolve to the same name and value;
a sure capture must retain every endpoint entry, and valid observed blocks
must not fail.

The endpoint decoder's public settings limit is capped at 64 KiB. The graph
uses capacities from zero through 4096, including capacities exactly at and
beside minimum-entry boundaries. Separate production regressions drive the
passive decoder at 64 KiB, 64 KiB plus one, and 64 KiB plus two. They check
oversized-entry eviction, retaining the newest entry while evicting an older
one across the storage cap, and resulting uncertainty. Another regression
checks that an empty uncertain table remains uncertain when one minimum-sized
entry would fit exactly. These are finite boundary checks, not a model with
a configurable production storage cap.

Omitting unread-block or gap notifications is expressible through the public
adapter API; both controls must fail `InStep`. The gap control corresponds to
GapStops. The unread control is broader than ForgetUnsure: it omits `forget`
entirely. StrictSure, ForgetUnsure, CapUnsure and UnknownNameForgets mutate
private `PartialTable` internals and cannot be supplied as wrong parts of its
public API. No control claims those private mutations. Their boundary behavior
is checked on production tables; missing indexed names occur in the schedules.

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
| `KeysInStep` | At end, every whole genuine record except unavailable early data authenticated, through successive updates. |
| `InnerOnlyAppData` | Inner bytes come only from application data under an application key. |

An additional delivery check requires every genuine application record to
reach the inner protocol exactly once. It prevents a reader that emits nothing
from satisfying the safety predicates vacuously.

| Former switch | Public control or API limitation |
| --- | --- |
| `MarkUnopened` | An inner `Protocol` drops gap callbacks; the same predicate must fail `NoSilentHole`. |
| `WholeEnd` | An inner `Protocol` treats truncated ends as clean; it must fail `InnerEndClean`. |
| `CheckSeq` | Authentication and nonce selection are owned by `TlsSession`; no replaceable decrypter is exposed. |
| `KeepSeq` | A failed authentication cannot mutate the private sequence number through the public API. |
| `AppAtZero` | Trial of a newly adopted application key is private. |
| `UpdateOwn` | Direction key ownership cannot be redirected through the public API. |
| `ResetSeq` | KeyUpdate sequence reset is private. |
| `AppDataOnly` | The session owns decrypted forwarding; its public API cannot forward a refused plaintext record to the inner protocol. |

The two public controls lose evidence at the receiving protocol, rather than
mutating private TLS fields. The other six private mutations have no controls.
Positive cases completed at 14,219 states and 27,742 transitions in
0.58 seconds, and 10,274 states and 19,864 transitions in 0.40 seconds.

## Completed command run

`cargo xtask explore dissector dissector-tls` completed every case below.
The command uses the test profile, with assertions and overflow checks enabled.
Times exclude compilation. These measured counts are not test assertions.

| Positive case | States | Transitions | Time |
| --- | ---: | ---: | ---: |
| HPACK, three blocks each way | 160,000 | 2,851,200 | 15.48 s |
| HPACK, four blocks each way | 1,267,876 | 27,753,648 | 132.16 s |
| Pairing, all sixteen methods without prefill | 151 each | 447 each | 0.77–0.95 ms each |
| Pairing, all sixteen methods with prefill | 163 each | 464 each | 16.07–26.91 ms each |
| Stream stop reader | 210,590 | 332,669 | 1.02 s |
| Stream head reader | 201,492 | 310,467 | 1.08 s |
| Stream close reader | 739 | 972 | 3.58 ms |
| TLS with early and refused data | 14,219 | 27,742 | 0.58 s |
| TLS through two updates | 10,274 | 19,864 | 0.40 s |

| Control | States | Transitions | Time | Verdict |
| --- | ---: | ---: | ---: | --- |
| HPACK omit unread notification | 4 | 4 | 0.11 ms | InStep |
| HPACK omit gap notification | 5 | 5 | 0.02 ms | InStep |
| Pairing omit request gap | 18 | 26 | 0.07 ms | FramedByItsRequest |
| Pairing omit response gap | 9 | 12 | 0.03 ms | FramedByItsRequest |
| Stream discard FIN | 9 | 9 | 0.04 ms | FinFinishesHeld |
| Stream finish reset | 7 | 7 | 0.02 ms | OthersDiscardHeld |
| Stream omit early gap | 39,075 | 57,581 | 288.20 ms | StopsAfterGap |
| Stream keep reading after reset | 1,316 | 1,774 | 8.72 ms | ItemsAreMessages |
| Stream keep alignment after reset | 1,316 | 1,774 | 8.35 ms | ItemsAreMessages |
| Stream keep buffered bytes | 479 | 572 | 2.85 ms | NoJoinAcrossGap |
| Stream keep placement at end | 86 | 90 | 0.35 ms | PointsOnlyIntoItsPacket |
| Stream use last packet after capture end | 320 | 400 | 1.78 ms | PointsOnlyIntoItsPacket |
| Stream omit early FIN | 260 | 322 | 1.16 ms | FinFinishesHeld |
| TLS inner protocol drops gaps | 614 | 707 | 16.33 ms | NoSilentHole |
| TLS inner protocol makes every end clean | 19 | 19 | 0.35 ms | InnerEndClean |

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
