# HTTP/2 as a layer

The HTTP/2 server is a layer: `Http2` (`src/stdlib/web/httpd/http2.rs`)
has a byte stream below and one `HttpExchange` child per stream above,
which `Children` (`src/stdlib/layer/children.rs`) runs; `Respond`
(`http2/respond.rs`) answers a stream with a handler, and `Grpc`
(`http2/grpc.rs`) carries gRPC calls on one. HTTP/2 starts either from the
client's preface, which `Detect` (`detect.rs`) tells from HTTP/1, or from an
HTTP/1 `Upgrade: h2c` that `Http1` (`native.rs`) answers with 101 and hands
on through `Switch`. The sans-I/O `Session` (`src/stdlib/protocols/http2.rs`)
reads one direction of a connection for the dissector and for clients.

This directory checked that code with TLA+ models. The models are being
replaced, area by area, by explorations of the production code in
`fictionet-explore`, each with a Rust statement of the RFC rules it judges
and standing controls: each control breaks one production rule under the
`explore` feature (`Http2Control`, `SessionControl`, `HeaderBlocksControl`,
`FrameReaderControl`, `ChildrenControl`, `DetectControl`, `Http1Control`,
`SwitchControl`), and must then find the property that rule keeps. Every
build without the feature runs the rules as they are.

Where the explorations stand:

| Exploration | Replaces | Run |
| --- | --- | --- |
| the switch to HTTP/2 | `H2cSwitch.tla` (deleted) | `cargo xtask explore http2-switch` |
| RFC 9113's stream rules on `Http2` and `Session` | `StreamRules.tla`, `H2Streams.tla`, `SessionStreams.tla` (deleted) | `cargo xtask explore http2-streams` |
| RFC 9113's flow control and SETTINGS on `Http2` and `Session` | `Settings.tla`, `SessionRfc.tla`, `Http2Rfc.tla`, `RfcFlow.tla` (deleted) | `cargo xtask explore http2-flow-rules` |
| `Http2` under `Children`: flow control, lifecycle, refusals | `Flow.tla`, `Lifecycle.tla`, `Http2Refusal.tla`, `RfcGoaway.tla` (deleted) | `cargo xtask explore http2-composition` |
| the frame reader under every byte partition | (the first round's) | `cargo xtask explore http2-layer` |

No TLA+ model is left in this directory. "What the deleted RFC models
found" at the end keeps their results.

The last full runs on main, each a run of the whole exploration:

| Exploration | Commit | Result |
| --- | --- | --- |
| `http2-flow-rules` | 5fb4aaf9a | 41 cases as registered; `Http2Rfc_base` at five client frames on the small alphabet holds (449 pieces, 31,471,227 states); `SessionRfc_base` holds (1,267 pieces, 31,736,083 states) |
| `http2-streams` | 8a12494ae | 42 cases as registered; the four base configurations hold (4,163,719, 7,772,687, 8,205,856 and 10,362,093 states over their pieces) |
| `http2-switch` | 8a12494ae | 20 cases as registered |
| `http2-layer` | 8a12494ae | 3 cases as registered |
| `http2-composition` | 8c8a531ef | every case as registered; refusals 6,708,254 states over 10 pieces, lifecycle 12,229,257 over 1,263 |

The explorations run in the shared build slice, each exploration process
under 6 GiB:

```sh
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=6G env \
  CARGO_INCREMENTAL=0 cargo xtask explore http2-switch http2-streams http2-flow-rules \
  http2-composition http2-layer
```

## The bytes across the switch to HTTP/2

`H2cSwitch.tla` is gone. `cargo xtask explore http2-switch` runs its
replacement, `explore/src/http2_switch.rs`, on the production composition:
`Switch<Detect, Versions>`, with `Http1` and `Http2Server` behind it, and
after `Upgrade: h2c`, `Switch<Http1, Upgraded>` handing on to the
`Http2Server` the request became. Nothing in it is a stand-in: the handler
answers every request with an empty `200`, and the key is the whole
composition (`Detect`, both switches, `Http1`, `Http2`, its `Children` and
every `Respond`) in one storage graph, read with `http2_server_key`, plus
the client, the transport and what HTTP/1 and HTTP/2 took so far.

The client's message is a few pieces of real bytes, as the model's tokens
were: with prior knowledge, the preface cut in two (after `PRI `), a
SETTINGS frame and a frame of an unknown type with 160 bytes of payload
(RFC 9113 section 4.1 says to ignore it); after `h2c`, a real `GET` with
`Upgrade: h2c` and `HTTP2-Settings` first and a PING last; with HTTP/1,
`PRI ` and then `/ HTTP/1.1` and its head, which leaves the preface at its
fifth byte. The client sends one or two pieces at a time, then its end. The
transport offers each delivery again until it is taken, takes what the
server writes and completes it; the runner advances the server. HTTP/1's
decoder holds 130 bytes in the `SMALL` explorations (the request and a few
bytes, less than what follows it) and 512 in the `ROOMY` one (all of it, so
the client's end can come before the `101` is written). These are the four
base configurations' settings. The `h2c` message has one piece more than
the model's because HTTP/1 stages four deliveries for its successor where
the model staged one.

`Http1::exploration_received` and `Http2::exploration_received` (explore
feature only) record the bytes each layer took from below. They are
history, not state: the layers' own keys leave them out, and this
exploration keys them itself.

| Old property | Its check now |
| --- | --- |
| `H2GetsTheRest` | safety: what `Http2` took is a prefix of what it should take (every byte with prior knowledge, those after the request after `h2c`) |
| `H2EndLast` | safety: once `Http2` has the client's end, it took every byte it should |
| `H1GetsTheInput` | safety, with HTTP/1 chosen: what `Http1` took is a prefix of the input |
| `H2GetsAll` (liveness) | a state is settled only once `Http2` took every byte and the end; any run that stops short is a deadlock, any that goes round a livelock |
| `H1GetsAll` (liveness) | the same, with HTTP/1 chosen and every byte taken by `Http1` |

| Exploration (old config) | Verdict | States, transitions, time |
| --- | --- | --- |
| prior knowledge (`H2cSwitch_pk_base`) | holds | 416, 1,077, 0.04 s |
| `h2c`, more than HTTP/1 holds (`H2cSwitch_h2c_base`) | holds | 11,212, 32,749, 2.2 s |
| `h2c`, all within HTTP/1's room (`H2cSwitch_h2c_roomy_base`) | holds | 9,876, 28,948, 1.5 s |
| HTTP/1 (`H2cSwitch_h1_base`) | holds | 148, 320, 0.004 s |

Each control breaks the production rule, under the `explore` feature:

| Old control | Standing control | Verdict |
| --- | --- | --- |
| `_without_takedeciding` | `DetectControl::LeaveDecidingByte`, prior knowledge | breaks `H2GetsTheRest` (11 states) |
| `_without_takedeciding_h1` | `DetectControl::LeaveDecidingByte`, HTTP/1 | breaks `H1GetsTheInput` (9 states) |
| `_without_handfirst` | `DetectControl::DropFirstBytes` | breaks `H2GetsTheRest` (8 states) |
| `_without_leftoversfirst` | `SwitchControl::NewerFirst` | breaks `H2GetsTheRest` (8 states) |
| `_without_keepunread` | `Http1Control::DropUnread`, `SMALL` | breaks `H2GetsTheRest` (32 states) |
| `_without_endafterdata` | `Http1Control::EndBeforeBytes`, `ROOMY` | breaks `H2EndLast` (29 states) |
| `_without_blockwhenfull` | `Http1Control::DropWhenStagingFull` | holds, on the same 11,212 states as the base: no input can reach the staging (below) |
| (new, for `H2GetsAll`) | `Http1Control::DropEnd`: `hand_on` leaves out the client's end | a deadlock waiting on `H2GetsAll` (10,022 states) |

`_without_blockwhenfull` has no control that can fail, because the rule
cannot be reached through the switch. The model took the `101`'s end,
`hand_on` and the handover as separate steps, with input arriving between
them. In the code, `Http1::advance` writes the end of the `101` and calls
`hand_on`, and `Switch::advance` hands over in the same call, so `Http1`
never sees input while it switches. The exploration with that rule broken
shows it: it holds on exactly the base's states. The liveness check is shown
to fail by `DropEnd` instead.

The first round's byte-level detector explorations stay
(`explore/src/http2_detect.rs`): `Detect` alone under every partition of its
first bytes, for the preface, an HTTP/1 prefix and a cut preface. Their
wrong adapters are now the same production controls,
`DetectControl::DropFirstBytes` and `LeaveDecidingByte`, which must break
`ConservesInput`. The interrupted run's wrong-transport cases are gone.

### A bug the exploration found

`Http2::read` returned "nothing moved" when it read a whole delivery that
finished no frame, such as the first piece of the preface, although the
connection could then take the next delivery. A driver that offers refused
input again only after something moved stopped there: the `h2c` base
explorations ended in a deadlock with HTTP/2 holding four bytes. `read` now
says it moved. Test: `reading_a_delivery_that_finishes_no_frame_is_a_change`
in `http2.rs` (it failed before the fix).

`kani/detect.rs` is unchanged.

## RFC 9113's stream rules, in Rust, and both state machines judged by them

`StreamRules.tla`, `H2Streams.tla` and `SessionStreams.tla`, with their
configurations, are replaced by three files in `explore/src`, run by
`cargo xtask explore http2-streams`.

`http2_stream_rules.rs` is RFC 9113's stream rules written in Rust from the
RFC, as `StreamRules.tla` read it, apart from the code: nothing in it asks
an implementation what is allowed. It keeps each stream's state (idle,
open, half closed local or remote, closed) and how a closed stream closed
(the server reset it, the client reset it, both ends sent END_STREAM, or
the client skipped it), the header block in progress, the last stream of
the last GOAWAY sent, and the streams processed. A frame is its type,
stream, END_STREAM, END_HEADERS and what is wrong with it, if anything (a
priority on its own stream, a PRIORITY of the wrong length, a header list
over the server's limit, a block HPACK cannot decode). A reaction is one
of: taken, waiting for CONTINUATION, discarded, a stream error with its
code, a connection error with its code, a 431 with or without a reset
after it, or a drain. `Streams::allowed` is the set of reactions the RFC
allows to a frame now, and the effect of a frame and its reaction moves
the streams on, both as the TLA+ module has them, with its two choices
that are stricter than the RFC (a reset stream ignores its frames for good;
ENHANCE_YOUR_CALM only on CONTINUATION and an oversized header list).
`Streams::receive` is the one judge: it takes a frame, the reaction the
implementation gave, whether a block the frame completed was decoded, and
the last stream of any GOAWAY sent with it, and returns every rule the
step broke. The server's own steps (`finish`, `reset`, `goaway`, `end`)
are judged as the steps a server may take, and `maps` checks that the
streams an implementation has open, and whether each one's client half
ended, are the ones the RFC's state has open and half closed (remote).
Each rule is its own `Rule`, so a control names the one rule it breaks.
Three unit tests in the file check readings of the RFC that do not depend
on any implementation.

`http2_layer_streams.rs` judges the production server connection `Http2`.
The client sends any frame of the configuration's alphabet, the same as
`H2Streams`' `Gen`: DATA, HEADERS, CONTINUATION, PRIORITY, RST_STREAM,
WINDOW_UPDATE, PUSH_PROMISE, an unknown type, the acknowledgment of the
server's PING and GOAWAY, on streams 1 and 3 and the even stream 2, with
END_STREAM and END_HEADERS on or off and each of the flaws (85 frames in
the base configuration). Each is encoded on the wire, with real HPACK
blocks (a request's fields for a stream the client opens, trailers on one
it opened; every block adds an entry to the dynamic table), and delivered
through `Layer::on_event`. The harness reads what `Http2` writes (frames,
RST_STREAM, GOAWAY, a 431 response decoded with HPACK) and what it hands
its children (streams opened, data, ends, closes), and names the reaction
from those alone. Whether a block was decoded is whether `Http2`'s HPACK
table is then the table of a decoder that decoded every block the RFC
says completed. The environment's moves are choices too, as in the model:
a child answers with a response that ends at once (`written`, with the
NO_ERROR reset when the request is still open), the child on stream 3
resets it, the children refuse a new stream 1 (`Closing::Prohibited`),
graceful shutdown begins, and time moves to the connection's next
deadline when it has one. The drained connection closes as the code does,
inside the step that drains it.

`http2_session_streams.rs` (rewritten) judges the sans-I/O `Session`
reading the client's direction. The client sends the alphabet of
`SessionStreams`' `Gen`, through `Session::push`; the caller's moves are
the server's reset of a stream (`peer_reset`), the server's END_STREAM and
`retire` on a closed stream. A stream error comes out of `Session` as an
event, and the harness acts on it as `Http2` does: a reset on an open or
closed stream (told to the direction with `peer_reset`), nothing on one it
reset, a connection error on an idle one. It is judged by the same
`Streams::receive`, on the rules a direction owns (`Rule::DIRECTION`):
`Session`'s documentation leaves idle streams, stream identifiers, the
stream limit and GOAWAY to its caller, as `SessionStreams.tla` did.

Keys are state. The server's key is `Http2::exploration_key` (the whole
connection, with the storage graph its chunks share), the budget, the
RFC's state, each child's id and whether its request ended, the server's
bytes not yet a whole frame, both HPACK tables the harness decodes with,
the client's header block in progress, the frames left to send, the
opaque of the server's PING, whether shutdown began, and what broke. The
direction's key is `Session::exploration_key`, the RFC's state, the
reference table and block, the frames left and the streams retired. No
key holds the path. A rule is judged inside the step that makes it, and
what broke is part of the state the step reaches, so every transition is
judged, including one into a state reached before.

### Bounds

| Exploration | Bound | Against TLC |
| --- | --- | --- |
| `Http2`, Base | streams 1, 3 and 2, `Limits::streams` 1, four client frames of the 85, shutdown, refusal of 1, child reset of 3 | `H2Streams_base`: the same constants. TLC: 339,994 distinct states, depth 9 |
| `Http2`, H2c | as Base, after `Http2::upgraded`: stream 1 half closed (remote) | `H2Streams_h2c_base`. TLC: 258,069 |
| `Http2`, Two | streams 1, 3 and 5, two at once, four frames, no even stream, push, unknown frame or undecodable block | `H2Streams_two_base`. TLC: 470,241 |
| `Http2`, Cont | five frames of DATA, HEADERS, CONTINUATION, PRIORITY and RST_STREAM, no shutdown | `H2Streams_cont_base`. TLC: 217,727 |
| `Http2`, Run | seven frames of HEADERS and CONTINUATION on stream 1, with and without END_STREAM and END_HEADERS | the CONTINUATION limit that `ContMax` 1 and 2 reached in `H2Streams_base` and `H2Streams_cont_base` |
| `Session` | streams 1 and 3, PRIORITY also on 2, four client frames, `Limits::streams` 1 | `SessionStreams_base`. TLC: 57,214 |

The constants that are the code's own differ from the model's stand-ins
in two places. The reset list holds 50 streams in the code (`RMax` was 2
and 3 so the bound was never reached; four frames never fill 50 either,
and `ResetListOfOne` shows the bound reached). A run of CONTINUATION
frames ends the connection with ENHANCE_YOUR_CALM after five in the code
(`ContMax` was 1 and 2). The base configurations' four and five frames
never make a run of six, so the Run exploration has seven: HEADERS
without END_HEADERS and six CONTINUATION frames reach the count, and the
frame after it. Beside every stream rule, it checks the server's own
promise there (`Found::ContinuationRun`): the CONTINUATION after five in
a row ends the connection with ENHANCE_YOUR_CALM. That is not a rule of
RFC 9113, which allows any number of CONTINUATION frames (section 6.10).
It is a departure kept: section 10.5 lets an endpoint treat such use as
ENHANCE_YOUR_CALM, and the count (the header limit in whole frames plus a
quarter, and at least five) bounds the work a block of tiny frames costs;
the block's bytes have their own limit.

A whole Base exploration holds more states than fit in the 6 GiB a run may
take (about 15 KiB a state, for the connection's whole key). So each base
configuration is explored in pieces (`H2Streams::explore_in_pieces`):
from the start with a ceiling of 300,000 states, and every piece that
reaches the ceiling is explored again from after each move its prefix
allows next, one move longer. The pieces together cover the whole
configuration, and each finishes with a verdict.

The results, from the `http2-streams` run on main at 8a12494ae
(2026-11-14; states and transitions are added up over the pieces; a state
two pieces both reach counts twice; the pieces also check 2, 3, 6 and 7
states on the way to their starts). Base and Two have the counts of the
run of 2026-11-13; H2c and Cont have 288 and 1,716 more states. The key
splits more, and no state became newly reachable: 037b5619f added to the
harness's key the client's count of CONTINUATION frames in a row (`run`),
for the run's promise. `Http2`'s own count does not restart on a frame the
reader refuses, a malformed PRIORITY, where the client's does, so paths
that meet in one connection state with the two counts apart, once merged,
are now two. In these four setups no run is long enough for that count to
decide anything, so the extra states are the key holding more than these
setups need, and the verdicts are unchanged. A run of H2c at 8a12494ae with
`run` taken out of the key confirmed it: 290 pieces, 7,772,399 states and
16,896,779 transitions, the counts of 2026-11-13. TLC's counts include the last frame and reaction in the
state, which these keys leave out; ours hold the code's whole state.

| Exploration | Verdict | Pieces | States | Transitions | Time |
| --- | --- | --- | --- | --- | --- |
| `Http2`, Base | holds | 192, prefixes of up to 2 moves | 4,163,719 | 8,825,594 | 325 s |
| `Http2`, H2c | holds | 290, up to 2 moves | 7,772,687 | 16,896,480 | 694 s |
| `Http2`, Two | holds | 426, up to 2 moves | 8,205,856 | 19,448,559 | 759 s |
| `Http2`, Cont | holds | 600, up to 2 moves | 10,362,093 | 20,959,403 | 746 s |
| `Http2`, Run | holds, key audited | 1 | 3,191 | 4,219 | 0.2 s |
| `Session` | holds | 1 | 605,995 | 1,067,510 | 11 s |

### Properties

| `StreamRules` property | Rust check |
| --- | --- |
| `IdleFrames`, `EvenHeaders`, `LowerIdHeaders`, `HalfClosedRemote`, `ServerResetDiscarded`, `ClosedAfterEnd`, `ClosedData`, `Concurrency`, `NoRstForRst_`, `GoawayRefuses`, `GoawayNeverGrows`, `GoawayCovers`, `Interleave`, `ContWithoutBlock`, `Compression`, `BlocksDecoded`, `HeaderListSize`, `PriorityAnyState`, `PriorityMalformed`, `SelfDependentHeaders`, `PushRefused_`, `TrailersEnd_` | The `Rule` of the same name, judged by `Streams::receive` (the GOAWAY rules also by `Streams::goaway`) on every step of every `Http2` exploration |
| `Refines` | `Rule::Refines`: every reaction in `Streams::allowed`, a completed block decoded unless the connection ends, a GOAWAY only with a connection error or drain and never growing, every server step one the RFC allows, and after every step `Streams::maps` |
| (the code's own promise, no model property) | `Found::ContinuationRun`: in the Run exploration, the CONTINUATION after `CONTINUATION_RUN` (five) in a row gets ENHANCE_YOUR_CALM |
| `TypeOK` | The Rust types |
| `SessionStreams`' eleven properties | The same `Rule`s, `Rule::DIRECTION`, on every step of the `Session` exploration |

### Controls

Every control breaks the production rule itself, behind the `explore`
feature: a variant of `Http2Control` (`src/stdlib/web/httpd/http2/control.rs`),
of `SessionControl`, or of `HeaderBlocksControl` beside `HeaderBlocks` in
`src/stdlib/protocols/http2.rs`, which `Http2` and `Session` both read
with and select through `Http2Control::HeaderBlocks` and
`SessionControl::HeaderBlocks`. Each is registered with `breaks`, so it
reruns with every `cargo xtask explore http2-streams`. As in the TLA+
controls, which listed every property but `Refines`, a control's
exploration leaves `Rule::Refines` out, so the rule it finds is the one it
breaks. The `Http2` controls explore the base configuration with three
client frames, a space small enough to explore whole that holds every
counterexample, except where the table says otherwise.

| TLA+ control | Standing control | Verdict |
| --- | --- | --- |
| `H2Streams_without_keepresets` (the code before) | `ForgetsResetsAfterASecond`: each reset is forgotten a second after it, by `on_timer`, with its deadline, as before | breaks `ServerResetDiscarded`, 978 states, 0.04 s |
| `H2Streams_kept_resetbound` | `ResetListOfOne`: the list of 50 holds one | breaks `ServerResetDiscarded`, 9,033 states, 0.4 s |
| `H2Streams_without_listonlynew` (the code before) | `RemembersClosedResets`: `reset_closed` puts the stream in the list | breaks `LowerIdHeaders`, 60,515 states, 3.6 s |
| `H2Streams_without_end431` (the code before) | `ResetsAfterEvery431` | breaks `HeaderListSize`, 699 states |
| `H2Streams_without_ignorelist` | `JudgesResetStreams`: `ignored` is false | breaks `ServerResetDiscarded`, 661 states |
| `H2Streams_without_evencheck` | `OpensEvenStreams` in `headers_on` | breaks `EvenHeaders`, 572 states |
| `H2Streams_without_belowlast` | `OpensBelowLastStream` in `headers_on` | breaks `LowerIdHeaders`, 60,308 states, 3.3 s |
| `H2Streams_without_recordlast`, and `Lifecycle_without_recordlast` | `LeavesLastStream` in `on_block` | breaks `GoawayCovers`, 423 states |
| `H2Streams_without_closedcheck` | `TakesAfterRemoteEnd` in `data` and `on_trailers` | breaks `HalfClosedRemote`, 3,293 states |
| `H2Streams_without_idlecheck` | `TakesIdleFrames` in `Http2::idle` (DATA, WINDOW_UPDATE, RST_STREAM) | breaks `IdleFrames`, 1 state |
| `H2Streams_without_wuclosedignore` | `FailsUpdatesOnClosedStreams` | breaks `ClosedAfterEnd`, 3,587 states |
| `H2Streams_without_closeddatarefused` | `UncountsDataOnClosedStreams` in `data`: DATA refused on a closed stream gives back what it took from the connection's receive window. Registered in `http2-flow-rules`, on `Http2Rfc_base`'s alphabet with three client frames: DATA taken and DATA discarded on a closed stream look the same on the wire and to the children, but both must count against the connection window (RFC 9113 sections 6.9 and 5.1) | breaks the flow rules' `DataDebits` (client to server), 1,796 states |
| (the CONTINUATION limit, which `ContMax` reached) | `TakesEveryContinuation` in `begin`: the count never ends the connection. On the Run exploration | breaks `Found::ContinuationRun`, 31 states, after HEADERS and six CONTINUATION frames |
| `H2Streams_without_limit` | `AdmitsPastTheLimit` in `on_block` | breaks `Concurrency`, 515 states |
| `H2Streams_without_refusedraining`, and `Lifecycle_without_refusewhendraining` | `AdmitsWhileDraining` in `on_block`, explored in the Two configuration with three frames: with one stream at a time the connection closes as it drains, so a stream must stay open across the drain | breaks `GoawayRefuses`, 15,583 states, 0.7 s |
| `H2Streams_without_mingoaway`, and `Lifecycle_without_mingoaway` | `GoawayGrows` in `goaway`, explored with the base configuration's four frames in pieces: a growing GOAWAY takes a stream, a drain, a refused stream that raises `last_stream`, and a second drain | breaks `GoawayNeverGrows`, 189,498 states, 9.9 s |
| `H2Streams_without_interleavecheck` | `HeaderBlocks(TakesInterleaved)` in `HeaderBlocks::begin`, `read_fragment` and `Http2::begin` | breaks `Interleave`, 14 states |
| `H2Streams_without_contcheck` | `HeaderBlocks(StartsBlockOnContinuation)` in `HeaderBlocks::begin` | breaks `ContWithoutBlock`, 599 states |
| `H2Streams_without_compressioncheck` | `HeaderBlocks(TakesUndecodable)` in `HeaderBlocks::decode` | breaks `Compression`, 128 states |
| `H2Streams_without_decodefirst` | `HeaderBlocks(SkipsDiscardedBlocks)` in `HeaderBlocks::decode`, told by `complete_block` which blocks are on a reset stream; no undecodable blocks, as in the config | breaks `BlocksDecoded`, 405 states |
| `H2Streams_without_priorityscope` | `IgnoresMalformedPriority` in `refused` | breaks `PriorityMalformed`, 616 states |
| `H2Streams_without_priorityidleok` | `FailsPriorityOnIdleStreams` in `on_control` | breaks `PriorityAnyState`, 620 states |
| `H2Streams_without_selfdep` | `TakesSelfDependentHeaders` where `begin` reads the priority | breaks `SelfDependentHeaders`, 479 states |
| `H2Streams_without_pushrefused` | `IgnoresPushPromise` in `begin` | breaks `PushRefused`, 645 states |
| `H2Streams_without_trailersend` | `TakesTrailersWithoutEnd` in `on_trailers` | breaks `TrailersEnd`, 447 states |
| `H2Streams_without_norstforrst` | `AnswersResetWithReset` in the RST_STREAM arm | breaks `NoRstForRst`, 634 states |
| `SessionStreams_without_pushfirst` (the code before) | `JudgesPushAtBlockEnd`: refused only once its block ends, after the reset check | breaks `PushRefused`, 222 states |
| `SessionStreams_without_resetdrops` | `JudgesResetStreams` in `Session::dropped` | breaks `ServerResetDiscarded`, 303 states |
| `SessionStreams_without_closedcheck` | `TakesAfterEnd` in `step` | breaks `HalfClosedRemote`, 1,667 states |
| `SessionStreams_without_interleavecheck` | `HeaderBlocks(TakesInterleaved)` | breaks `Interleave`, 4 states |
| `SessionStreams_without_decodefirst` | `HeaderBlocks(SkipsDiscardedBlocks)`, told by `step` which blocks are on a stream the caller reset | breaks `BlocksDecoded`, 199 states |
| `SessionStreams_without_trailersend` | `TakesTrailersWithoutEnd` | breaks `TrailersEnd`, 186 states |
| `SessionStreams_without_selfdep` | `TakesSelfDependentHeaders` | breaks `SelfDependentHeaders`, 219 states |
| `SessionStreams_without_contcheck` | `HeaderBlocks(StartsBlockOnContinuation)` | breaks `ContWithoutBlock`, 220 states |
| `SessionStreams_without_compressioncheck` | `HeaderBlocks(TakesUndecodable)` | breaks `Compression`, 66 states |
| `SessionStreams_without_priorityscope` | `IgnoresMalformedPriority` | breaks `PriorityMalformed`, 286 states |
| `SessionStreams_without_priorityidleok` | `FailsPriorityOnIdleStreams`: PRIORITY on a stream the direction has never seen | breaks `PriorityAnyState`, 290 states |

Every control's time not shown is under 0.1 s.

### Kept unchanged

The frame refusals in the frame decoder stay in Kani,
`frame_refusals_have_the_rfcs_code_and_scope` in
`verification/http2-layer/kani/frames.rs`, which calls `Inputs::decode`.
The header-block sequencing stays a plain Rust test,
`header_blocks_take_only_their_own_continuation` in
`src/stdlib/protocols/http2.rs`, which calls `HeaderBlocks::read` with each
of the 256 frame types inside and outside a block. Neither changed; the
explorations above read frames through the same decoder.

### Open

- `verification/http2-layer/kani/frames.rs` names the deleted models in
  its module comment (line 2). Kani files are left as they are in this
  lane; the comment wants rewording when that file is next touched.

### Deleted

`StreamRules.tla`, `H2Streams.tla`, `SessionStreams.tla`, the five
`H2Streams` base and kept configurations, its 24 `_without_`
configurations, `SessionStreams_base.cfg` and its eleven `_without_`
configurations: 44 files. The interrupted run's `Streams` witnesses,
`Schedules` and their three wrong callers (`OmitReset`, `OmitRemoteEnd`,
`SkipDiscardedBlock`) are gone with the old `http2_session_streams.rs`:
each was a wrong caller, and the production mutations above break the
same rules.

## RFC 9113 flow control and SETTINGS, in Rust

`cargo xtask explore http2-flow-rules` runs this part. It replaces
`Settings.tla`, `SessionRfc.tla` and `Http2Rfc.tla`, and states the rules
of `RfcFlow.tla` once, in Rust, for both `Http2` and `Session`. All four
are deleted: `Http2`'s exploration holds at `Http2Rfc_base`'s five client
frames (see "Five client frames").

### The rules: `explore/src/http2_flow_rules.rs`

The rules of RFC 9113 sections 3.4, 5.1, 5.4.1, 6.5, 6.9, 6.9.1 and 6.9.2
for one direction of DATA, read from the RFC as `RfcFlow.tla` reads it. They
call no production code. `Flow` holds the rules' state for one direction:
the connection window, each stream's window as the sender keeps it and its
bound as the receiver judges it, which streams may still send and which have
left idle, the initial window the sender took last, the initial windows
announced and not yet acknowledged, the one acknowledged last, the frame
size, and whether the peer's first SETTINGS was read. `Flow::check` is the
one entry point. It takes the frames an implementation read or wrote in one
step, each with what it did about it (taken, a stream error with its code,
or a connection error with its code, with the ACK and GOAWAY it wrote), and
the implementation's state after them as a `View`. Each frame is judged
against the state before it. Where a rule says what a value becomes, the
rules compute it and compare it with the implementation's; where none does,
the implementation's value is taken. A value set by a rule that the
implementation does not hold breaks the first rule that set it. Every
property is a `Rule` of its own, so a control names the one rule it breaks,
and a control checks only its rule, as a control config listed only its
property. Values are at full scale: 2^31 - 1, 65,535 and 16,384.

### `Http2`: `explore/src/http2_layer_flow.rs`

The production `Http2`, judged twice per step: client to server (the
server's receive windows, the credit it returns, the client's ACK of the
server's SETTINGS) and server to client (the client's windows, the server's
DATA, the client's WINDOW_UPDATE and SETTINGS). The client sends any frame
of an alphabet, encoded on the wire and delivered with `Layer::on_event`.
Above the connection, one child per stream takes the events that come up,
grants a whole window when it opens (as `Children` does for `Respond`),
returns credit for what it read, and answers with a head, a body piece (of
16,384 bytes at full scale, 2 in the small alphabet) and its end.

The server is stepped as the production driver steps it, and no finer.
`Driver::run` (`src/stdlib/layer/driver.rs`, `run_in`) fires due timers and
calls `advance` until nothing moves before it returns; input, commands and
write completions come between runs. `Chain::advance`
(`src/stdlib/layer/chain.rs`) hands each event the lower layer has up to
the upper one in the same run, so `Children` takes `Http2`'s events, and
grants a new child its window, before the run ends. The harness does the
same: after every choice it runs the connection until nothing moves, the
children take every event, and it runs again until nothing moves. The
orders this rules out are a client frame read while the events of the one
before still wait for the children, and an `advance` stopped part way. The
choices are only what the environment chooses: a client frame, a child
reading, answering or ending, a completion, and time.

The window-edge exploration keeps the children's taking of events as a
choice. It stands for an order the driver does produce: the transport may
deliver several client frames in one piece, which one run reads with no
credit returned between them. Its children never answer, so frames
delivered apart while the events wait reach the states frames delivered
together reach.

Completions. The transport takes every frame at once and completes every
write at once but one that ends a stream (DATA with END_STREAM), whose
completion is a choice, as `Http2Rfc`'s `Written` was. Any other order of
completions the transport can produce, later, in parts, between any two
inputs, reaches the states this covers, because `Http2::written` changes
only what the connection keeps of its output (`sent`, `taken`,
`unwritten_bytes`), the bytes it counts as written per stream and the
`Written` events it tells the children, and of those the connection reads
again only `unwritten_bytes`, against `OUT_LIMIT`: at that backlog it stops
reading input (`read`), refuses deliveries (`on_event`), framing (`send`)
and response heads (`on_command`). The harness checks on every run that the
output not yet written stays below that backlog (`output_backlogged` in
`Http2::exploration_flow`); were it reached, the run stops with a message
and completion times would have to become choices. A stream's end comes
only with the completion of its END_STREAM frame, which stays a choice, and
a partial completion of that 9-byte frame is the same as its completion
coming later. The budget is unlimited, so `over_budget`, which also reads
`sent` and `taken`, never runs.

Time moves to the next deadline as a choice where an exploration asks for
it.

The verdict of a client frame is what the connection did while reading it,
before the children or transport acted: a connection error it reported,
RST_STREAM on the frame's stream, or neither. The view of the connection
comes from `Http2::exploration_flow` (windows, initial window, frame size,
last stream, SETTINGS received and awaiting their ACK, each open stream's
windows, whether its request and its response ended, events waiting). The
key is `Http2::exploration_key` with its storage graph and budget, the
children's state (stream, unread bytes, response credit, answered, ended),
the client frames left, whether the transport got the end, both `Flow`s and
the violation; times are relative to now.

The SETTINGS properties of `Settings.tla` are checked beside the rules, on
the same steps: every SETTINGS taken gets exactly one ACK (`AckEach`); a
SETTINGS that fails gets none (`AckOnlyApplied`); an ACK when none is
awaited fails the connection with PROTOCOL_ERROR (`UnexpectedAckFails`);
SETTINGS_TIMEOUT only while the ACK is awaited (`NoTimeoutAfterAck`). A
client that never acknowledges must lose the connection
(`UnackedTimesOut`) is liveness: a state is settled only once the ACK came
or the connection is closing, so a dead end or cycle that leaves the ACK
owed fails.

### `Session`: `explore/src/http2_session.rs`

The production `Session`, one direction from a sender A to a receiver B, at
`SessionRfc_base`'s constants. A's HEADERS, DATA, SETTINGS ACK and
WINDOW_UPDATE with no credit are encoded and pushed with `Session::push`;
B's SETTINGS and WINDOW_UPDATE are routed with `peer_settings` and
`peer_window_update`, and B's openings with `peer_open`. The view comes from
`Session::exploration_flow`: A's window counts from the initial window
announced last, the window here (the most A may send) is the receiver's
bound, the SETTINGS awaiting A's ACK are pending, and the one acknowledged
last is the rules' own. The key is `Session::exploration_key`, the steps
left, the `Flow` and the violation.

### Explorations and bounds

| Exploration | Replaces | Bound | States, transitions, time |
| --- | --- | --- | --- |
| `Http2` flow and SETTINGS rules, small values, five client frames | `Http2Rfc_base` | streams 1 and 3; the base config's frames and as many of each, with the values the peer chooses as small as the model had them (see "Five client frames"): nine SETTINGS frames, three malformed SETTINGS, ACK, HEADERS opening 1 or 3 with or without END_STREAM, DATA of 0, 1 or 2 bytes unpadded or padded with 0 or 1 byte, with or without END_STREAM, on 1 or 3, WINDOW_UPDATE of 0, 1, 2 and 2^31 - 1 on 0, 1 or 3; responses of 2 bytes; children and transport free; **five** client frames, as TLC ran; explored once from each path of its first two choices, under the large bound | holds: 449 explorations, 31,471,227 states and 78,390,843 transitions in all (a state reached from two prefixes counts in each), 3,584 s (TLC: 6,368,221 distinct, 5 min 49 s) |
| `Http2` flow and SETTINGS rules, full scale, four client frames | `Http2Rfc_base`, at full scale | the same frames with full-scale values: eight SETTINGS frames (initial window 2^31 - 2; 0; 1 then 2^31 - 1; 2^31; frame size 2^24 - 1 with identifier 9; frame size 0; ENABLE_PUSH 2; empty), DATA of 0, 1 or 16,382 bytes, WINDOW_UPDATE of 0, 1, 2^31 - 65,536 and 2^31 - 1 (64 frames); **four** client frames, explored once from each first frame | holds: 64 explorations, 596,208 states and 1,135,120 transitions in all, 91 s |
| `Http2` receive windows at their edges | the window edges `Http2Rfc_base` reached with `Default` 2 | SETTINGS, HEADERS on 1, DATA of 16,383 and 16,384 bytes on 1; six client frames, so four full DATA frames pass a window of 65,535 and three and one of 16,383 fill it exactly; children free not to take their events, so credit can wait | 972 states, 1,813 transitions, 51 ms |
| `Http2` SETTINGS and their deadline, prior knowledge | `Settings_base` | seven client frames of SETTINGS with an initial window of 0, 1 or 2^31 - 1, ACK, PING, HEADERS opening the next stream while none is open, WINDOW_UPDATE of 1 on the stream opened last; time moves to the deadline | 1,455 states, 3,585 transitions, 80 ms (TLC: 377 distinct) |
| `Http2` SETTINGS and their deadline, after `Upgrade: h2c` | `Settings_h2c_base` | the same, from `Http2::upgraded` with HTTP2-Settings of an initial window of 1, stream 1 open | 1,820 states, 4,371 transitions, 134 ms (TLC: 449 distinct) |
| `Session` flow and SETTINGS rules, six steps | `SessionRfc_base` | streams 1 and 3; six steps of: B opens a stream; A's HEADERS with or without END_STREAM; A's DATA of 0, 1 or 16,383 bytes, unpadded or with the pad length byte alone, with or without END_STREAM; B's SETTINGS (2^31 - 2; 1; 0; 2^31 - 1 then 1; 2^31; ENABLE_PUSH 2; empty); A's ACK; B's WINDOW_UPDATE of 1, 2^31 - 65,536, 2^31 - 2 and 2^31 - 1 on 0, 1 or 3; A's WINDOW_UPDATE of 0 on 0, 1 or 3. Explored once from each path of its first two steps, which together cover it | 1,267 explorations, 31,736,083 states and 65,945,531 transitions in all (a state reached from two prefixes counts in each), 1,123 s (TLC: 917,670 distinct, 1 min 3 s) |

The `Settings` explorations reach their configs' constants (seven frames of
the same values; PING is added). `SessionRfc_base`'s and `Http2Rfc_base`'s
constants are reached.

The rows and the controls below are from the `http2-flow-rules` run on
main at 5fb4aaf9a (2026-11-14): every case as registered, 41 in all. The
`Session` row's counts are that run's and match the run before it: 1,267
pieces, 31,736,083 states, 65,945,531 transitions, 1,123 s, with 18 states
on the way to the pieces' starts checked as well.

### Five client frames

`Http2Rfc_base` ran five client frames with every value small: `Max` 4,
initial windows of 2, increments 0, 1, 2 and 4, DATA of 0 to 2 bytes and
responses of 2 units. The rules only compare windows with the most and add
or subtract, so small values meant the same as large ones in the model.
The production `Http2` has fixed values of its own, so here the values
the client chooses are small and the code's are real. Initial windows of 2
and 4 stand for the model's `Default` and `Max`, taken as values the client
announces rather than limits; 0 and 1 then 2^31 - 1 take a fresh stream to
exactly the most and one with credit one past it, and 2^31 - 1 + 1 is past
it; increments 0, 1, 2 and 2^31 - 1 are the model's 0, 1, 2 and 4, so a
window of 0 reaches the most exactly and any other passes it; DATA of 0,
1 and 2 bytes and responses of 2 bytes are the model's. The server's own
window of 65,535 and its frame size stay real, so the window edges, which
small values cannot reach against them, are their own exploration above.

At five client frames the small alphabet holds: 449 explorations, one from
each path of the first two choices, 31,471,227 states in all, 3,584 s on main at 5fb4aaf9a (4,354 s in the first run, with the same counts).
Each exploration fits in memory under the large bound. The four-frame run
at full scale holds as well.

### Every property and its check

| Old property | Model | Check now |
| --- | --- | --- |
| `DataDebits`, `ConnExcess`, `NoFalseFlowError`, `StreamExcessRefused`, `GrantWithinMax`, `AckHandling`, `FirstFrameData` (`In!`) | `Http2Rfc` | `Rule::DataDebits`, `ConnExcess`, `NoFalseFlowError`, `StreamExcessRefused`, `GrantWithinMax`, `AckHandling`, `FirstFrameSettings`, client to server |
| `FirstFrameUpdate`, `SendWithinWindows`, `WindowUpdateZero`, `WindowUpdateIdle`, `ConnWindowUpdate`, `StreamWindowUpdate`, `SettingsApplied`, `SettingsAcked`, `SettingsFrame` (`Out!`) | `Http2Rfc` | the rule of the same name, server to client |
| `ConnErrorGoaway` | `Http2Rfc` | `Rule::ConnErrorGoaway`, both directions |
| `BoundCovers`, `DataDebits`, `ConnExcess`, `NoFalseFlowError`, `WindowUpdateZero`, `ConnWindowUpdate`, `StreamWindowUpdate`, `SettingsApplied`, `AckHandling` | `SessionRfc` | the rule of the same name on `Session` (`session::RULES`) |
| `AckEach`, `AckOnlyApplied`, `UnexpectedAckFails`, `NoTimeoutAfterAck` | `Settings` | `SettingsRule` of the same name |
| `FirstFrameSettings` | `Settings` | `Rule::FirstFrameSettings`, both directions, PING included |
| `UnackedTimesOut` (liveness) | `Settings` | `settled`: a state awaiting the ACK on an open connection is not settled |

`Http2` runs every rule, `BoundCovers` included (its bound is its window).

### Every control

Each is a variant of the production control enum, selected by the
exploration, breaking the rule at its site; builds without the `explore`
feature run the rule as before. Each is registered with `breaks` (or
`stalls`) and checks only the property its config named. The `Http2` controls run on the small alphabet of "Five client frames", with as many client frames as their shortest break takes; those on the window edges, on that exploration.

| Old control | Standing control | Verdict |
| --- | --- | --- |
| `Http2Rfc_without_skipended` | `Http2Control::MovesEndedResponses` (`peer_setting`), four client frames | breaks `SettingsApplied`, server to client: 49,116 states, 2.6 s |
| `Http2Rfc_without_shiftstreams` | `KeepsWindowsOnInitialChange` (`peer_setting`), three | breaks `SettingsApplied`: 515 states |
| `Http2Rfc_without_countpadding` | `CountsPayloadOnly` (`data`), three | breaks `DataDebits`, client to server: 761 states |
| `H2Streams_without_closeddatarefused` (its successor) | `UncountsDataOnClosedStreams` (`data`), three: DATA refused on a closed stream gives back what it took from the connection window | breaks `DataDebits`, client to server: 1,796 states |
| `Http2Rfc_without_checkconn` | `TakesPastConnectionWindow` (`data`), window edges | breaks `ConnExcess`: 764 states |
| `Http2Rfc_without_checkstream` | `TakesPastStreamWindow` (`data`), window edges | breaks `StreamExcessRefused`: 774 states |
| `Http2Rfc_without_recvown` | `JudgesDataBySendWindow` (`data`), three | breaks `NoFalseFlowError`: 825 states |
| `Http2Rfc_without_takeack` | `RefusesAwaitedAck` (`begin`, SETTINGS ACK), two | breaks `AckHandling`: 14 states |
| `Http2Rfc_without_checkfirst` | `ActsBeforeSettings` (`begin`), one | breaks `FirstFrameSettings`, client to server: 13 states |
| `Http2Rfc_without_checkfirst_update` | the same variant, server to client only | breaks `FirstFrameSettings`, server to client: 75 states |
| `Http2Rfc_without_framecap` | Kani: `a_frame_fits_both_windows_and_the_frame_size` (`kani/flow.rs`) proves `sendable`, which `send_one` frames with, never exceeds the frame size (`n <= frame`) for every input | proved on main at b6ea7f2de (Kani 0.68.0, CBMC 0.4 s); with `sendable` without its `.min(frame)`, the deleted config's edit, it fails: "assertion failed: n <= len && n <= frame && n <= conn_room && n <= stream_room", and passes again once the term is back |
| `Http2Rfc_without_sendcheck` | `SendsPastStreamWindow` (`send_one`, `sendable`'s stream window, `has_frame`), three | breaks `SendWithinWindows`: 181 states |
| `Http2Rfc_without_positivecredit` | Kani: `credit_back_tops_the_window_up_to_the_room` (`kani/flow.rs`) proves the credit `release` writes is positive (`back > 0`) for every window and room | proved on main at b6ea7f2de (Kani 0.68.0, CBMC 0.3 s); with `credit_back` without its `back > 0`, the deleted config's edit, it fails: "assertion failed: back > 0", and passes again once the check is back |
| `Http2Rfc_without_zeroreset` | `IgnoresZeroIncrement` (`refused`'s stream arm, one line), three | breaks `WindowUpdateZero`: 937 states |
| `Http2Rfc_without_checkidle` | `TakesIdleFrames`, the stream-rules part's variant, which breaks the same idle check in `idle()` | breaks `WindowUpdateIdle`: 80 states |
| `Http2Rfc_without_checkconnoverflow` | `TakesConnectionCreditPastMaximum` (WINDOW_UPDATE arm), two | breaks `ConnWindowUpdate`: 78 states |
| `Http2Rfc_without_checkoverflow` | `TakesStreamCreditPastMaximum` (WINDOW_UPDATE arm), three | breaks `StreamWindowUpdate`: 950 states |
| `Http2Rfc_without_ackafterapply`, `Settings_without_ackafterapply` | `AcksBeforeApplying` (ACK written at the SETTINGS `begin`, none at its `end`) | breaks `SettingsAcked` (5 states) and `AckOnlyApplied` (163 states) |
| `Http2Rfc_without_refusebadsettings` | `TakesMalformedSettings`, which selects `FrameReaderControl::TakesMalformedSettings` in `FrameReader::begin` | breaks `SettingsFrame`: 10 states |
| `Http2Rfc_without_sendgoaway` | `FailsWithoutGoaway` (`fail`) | breaks `ConnErrorGoaway`: 5 states |
| `Settings_without_checkfirst` | `ActsBeforeSettings` | breaks `FirstFrameSettings`: 1,451 states |
| `Settings_without_checkawaiting` | `IgnoresUnexpectedAck` | breaks `UnexpectedAckFails`: 37 states |
| `Settings_without_cleardeadline` | `KeepsDeadlineAfterAck` | breaks `NoTimeoutAfterAck`: 14 states |
| `Settings_without_armdeadline` | `SetsNoDeadline` (`open`) | deadlock waiting on `UnackedTimesOut`: 1,038 states |
| `Settings_without_ackevery` | `AcksFirstSettingsOnly { acknowledged }` (`end`) | breaks `AckEach`: 2 states |
| `SessionRfc_without_ackfront` | `SessionControl::AckSettlesNewest` (`acknowledge_settings`), three steps | breaks `AckHandling`: 3,670 states |
| `SessionRfc_without_checkconn` | `TakesPastConnectionWindow` (`step`'s DATA arm), six | breaks `ConnExcess`: 58,232 states |
| `SessionRfc_without_checkconncredit` | `TakesConnectionCreditPastMaximum` (`peer_window_update`), one | breaks `ConnWindowUpdate`: 41 states |
| `SessionRfc_without_countpadding` | `CountsPayloadOnly` (`step`'s DATA arm), two | breaks `DataDebits`: 53 states |
| `SessionRfc_without_dataenvelope` | `JudgesDataByLatestWindow` (`step`'s DATA arm), three | breaks `NoFalseFlowError`: 1,304 states |
| `SessionRfc_without_envelope` | `CountsFromLatestInitial` (`apply_peer`), two | breaks `BoundCovers`: 32 states |
| `SessionRfc_without_latestcredit` (the code before) | `JudgesCreditByLargestWindow` (`peer_window_update`), three | breaks `StreamWindowUpdate`: 308 states |
| `SessionRfc_without_latestinitial` (the code before) | `JudgesInitialByLargestWindow` (`apply_peer`), four | breaks `SettingsApplied`: 4,027 states |
| `SessionRfc_without_skipclosed` (the code before) | `MovesEndedStreams` (`apply_peer`, `set_initial_window`), four | breaks `SettingsApplied`: 6,368 states |
| `SessionRfc_without_streamerrors` (the code before) | `StopsOnStreamErrors` (`step`'s stream-scope arm, one line) | breaks `WindowUpdateZero`: 46 states |
| `SessionRfc_without_streamoverflow` (the code before) | `StopsOnStreamOverflow` (`peer_window_update`) | breaks `StreamWindowUpdate`: 45 states |

A control runs with as many client frames or steps as its shortest break
takes, and checks only its rule: a depth-first search with more frames
would first walk subtrees that cannot break it.

### Deleted

`Settings.tla` and its eight configs; `SessionRfc.tla` and its twelve
configs; `Http2Rfc.tla`, its base config and its nineteen `_without_`
configs, and `RfcFlow.tla`, which only `Http2Rfc.tla` still instanced
(`http2_flow_rules.rs` states its rules). `explore/src/http2_layer_settings.rs`
(wrong adapters, no standing controls) and the first round's
`http2_session::Flow`, `AfterFirst` and wrong routings (`OmitSettings`,
`OmitAcknowledgment`, `OmitCredit`, `RemovePadding`), which the production
mutations above replace. `http2_flow::Frames` stays in `http2-layer`.
`kani/session.rs` and `kani/flow.rs` stay as they are; their harnesses call
`credited`, `initial_fits`, `credit_back`, `sendable`, `grown` and `shifted`,
whose signatures are unchanged.

### Left open

- **`Http2Rfc_without_framecap` has no exploration control; the Kani harness in its row checks the rule.** Why no exploration can: `send_one` caps a DATA
  frame at the client's frame size, but a child's queued piece is at most
  `SEND_CREDIT`, 16,384 bytes, the least frame size any client may set:
  with the cap removed no frame can pass it, so a mutation of the cap
  cannot be found by any exploration. The variant was written, found
  unobservable by this reasoning, and removed.
- **`Http2Rfc_without_positivecredit` has no exploration control; the Kani harness in its row checks the rule.** Why no exploration can: `release` returns
  credit only where `credit_back` finds it positive and at least half the
  window. On the connection the room is 65,535 less the bytes held for
  children that have no credit, and children grant a whole window when they
  open, before `release` runs (it waits for every new child's first credit),
  so the room minus the window is never 0 for a window of 1 or less; on a
  stream the room is the child's credit, a whole window, less what it
  holds. A credit of 0 needs a child that grants less than a window, which
  `Respond` never does. The variant was removed with the reason recorded
  here.

## The connection and its children: flow control, the streams' lives, and refusals

`Flow.tla`, `Lifecycle.tla`, `Http2Refusal.tla`, `RfcGoaway.tla` and all
their configurations are gone. `cargo xtask explore http2-composition`
runs their replacements on the production code:

- `explore/src/http2_goaway_rules.rs`: RFC 9113's rules for an endpoint
  that ends a connection (sections 4.1, 5.4.1, 6.8 and 7), written from the
  RFC, apart from the code. One judge, `Rule::holds` (and `check`, every
  rule in order), reads what an endpoint emitted as frames by section 4.1
  alone, why the connection ends, the streams it acted on, the stream of a
  header block it never read whole and the streams still open. Each rule
  is its own `Rule`, so a control names the one it breaks.
- `explore/src/http2_refusal.rs`: `Http2Refusal` on the production `Http2`,
  judged by that spec.
- `explore/src/http2_layer_children.rs`: one harness of the composed
  layer, the production `Http2` under the production `Children`
  (`Chain<Http2, Children<Kid, Top, Opening>>`), on which two explorations
  run: `Flow` (Flow.tla) and `Lifecycle` (Lifecycle.tla).

### The composed harness

The client sends real frames, encoded on the wire and delivered through
`Layer::on_event`, and reads what the connection writes as frames. The
children are scripted layers that stand for the application on each stream
the way `Respond` does: a child reads its request as it comes, or only when
the explorer lets it (`Read`), or never; it answers once the request has
ended, through work that the runtime finishes with either outcome, or at
its body deadline, which it arms through the environment in its first
call; its answer is a head, a body in pieces and an end. A scripted child
stands in for `Respond` because what these explorations vary is the
child's own pace (a child that reads late or never, which `Respond` never
is) and the outcome of its work, which `Respond` takes from a handler's
future, and because `Respond`'s key refuses a pending answer and a
streamed body (a future and a body stream cannot be read). The rules the
models checked are the connection's and `Children`'s. `Respond` runs whole
in `http2_switch`. After each move the composition runs until nothing
moves, as its runner runs it; the runtime takes the work it hands over and
drops work whose child closed; time moves to the timetable's next timer.

The key is the composition's whole state, read in one
`fictionet_buf::Exploration` storage graph by `http2_layers_key` (the
connection, the router with every child's place, inbox, credit, armed
timers and work lifetime, and what waits between them), the timetable
(timers in firing order, times relative to now), the scripts the children
share with the explorer, the work the runtime holds, what the client
knows, and what the transport did. For this the production keys were
extended (explore feature only): `Children`'s key holds each child's work
lifetime with the count of its work still out (`WorkOwner::exploration_lifetime`)
and whether a task or a waker was made for a child; the connection's
`exploration_flow` reads each stream's body credit, queued response bytes,
held and outside bytes and child credit, and the connection's held bytes
and draining; `fictionet_buf`'s key shares the bytes of equal backings
between keys (`Bytes::of`), which keeps a state's key from holding its own
copy of every body.

### Flow

The units of Flow.tla are bytes here. A unit the client sends is half a
window, 32,767 bytes, sent as two DATA frames (the frame size limit is
16,384) once both windows take it whole, as in the model. Children have
the whole window (`Http2::WINDOW`, as `Responder` composes them) or, in
`Reset`, one unit. A unit of response is `SEND_CREDIT` over the config's
send credit, the child's body pieces are one unit each, and the client's
initial window is one unit. The h2c stream starts from
`Http2::upgraded` with the body of its units. The client gives a response
that waits credit of one unit when a window it gave is at or below 0, as
the model's fairness does; beyond that it may send two more frames
(`extra`): WINDOW_UPDATE of a unit, of exactly what takes a window to
2^31 - 1, or of one past it, on the connection or any stream, or SETTINGS
moving the initial window to one of the config's values. This replaces the
model's increments of one up to `MaxWindow` and its initial window that
settles; 2^31 - 1 is the real one.

| Exploration | Configuration it replaces | Result |
| --- | --- | --- |
| `Flow` `Base` | `Flow_base` (h2c stream 1, 3 units over a child credit of a window; stream 3, 5 units) | holds: 41,257 states, 93,583 transitions, 8 s |
| `Flow` `Stalled` | `Flow_stalled_base` | holds: 2,871 states, 5,138 transitions, 0.7 s |
| `Flow` `Sibling` | `Flow_sibling_base` | holds: 16,194 states, 38,249 transitions, 4.7 s |
| `Flow` `Reset` | `Flow_reset_base` | holds: 101,884 states, 262,140 transitions, 22 s |

| Old property | Its check now |
| --- | --- |
| `ReleasedOnlyFreed` | safety: what the client may still send plus what the connection holds within the windows is at most a window, on the connection and on each stream; a stream's held and outside bytes are what its queue holds, and the connection's held count is the sum of its streams' |
| `NothingHeld` | safety: with the children's credit a whole window, no stream holds a request byte |
| `SendWindowsBounded` | safety: credit the client gives past 2^31 - 1 on a window the server may still send in is refused, the connection or the stream ending with FLOW_CONTROL_ERROR |
| `ServerSpendsWithinWindows` | safety: every DATA frame the client reads fits both windows it gave |
| `ChildWithinGrant` | safety: a stream's body credit and its unframed bytes are at most `SEND_CREDIT` |
| `CreditAgrees` | safety: `Children`'s command credit for each child equals the connection's body credit for its stream, and no child hears its stream reset with INTERNAL_ERROR (these children send nothing wrong) |
| `BodyReachesChild` (liveness) | a state is settled only once every child that reads got its whole body, its stream reset, or the connection failed |
| `RequestsEnd` (liveness) | settled only once the client sent every body whose child reads |
| `ResponsesEnd` (liveness) | settled only once the client read every response whole |

The explorer's liveness: a state with nothing owed is settled; a dead end
that owes is a deadlock and a cycle among states that owe is a livelock.
Fairness is what the explorer may choose: a child that reads may be let
read, the client may give credit to a response that waits, a resettable
stream may be reset. A stalled child is never offered a read.

| Control | Production mutation (`Http2Control`) | Verdict |
| --- | --- | --- |
| `Flow_without_splittocredit` | `MovesWholeEvents` (`forward`) | `Base`: deadlock owing `BodyReachesChild` |
| `Flow_without_heldonlywindowed` | `HoldsUpgradeBody` (`open_upgraded`'s body counted as held) | `Stalled`: deadlock owing `RequestsEnd` |
| `Flow_without_followchild` | `ReleasesUnreadCredit` (`release`) | `Sibling`: deadlock owing `RequestsEnd` |
| `Flow_without_followchild_held` | `ReleasesUnreadCredit` | `Base`: breaks `NothingHeld` |
| `Flow_without_releaseoncredit` | `NoReleaseOnGrant` (the Credit arm) | `Base`: deadlock owing `RequestsEnd` |
| `Flow_without_releaseonend` | `NoReleaseOnEnd` (`end_stream`) | `Reset`: deadlock owing `RequestsEnd` |
| `Flow_without_countheld` | `ReleasesHeldCredit` (`release`) | `Reset`: breaks `ReleasedOnlyFreed` |
| `Flow_without_checkoverflow` | `TakesConnectionCreditPastMaximum` (the flow-rules part's, the same rule) | `Base`: breaks `SendWindowsBounded` |
| `Flow_without_spendwithinwindows` | `SendsPastStreamWindow` (the flow-rules part's) | `Base`: breaks `ServerSpendsWithinWindows` |
| `Flow_without_countoutbytes` | `GrantsPastQueued` (`grant`) | `Base`: breaks `ChildWithinGrant` |
| `Flow_without_recordgrant` | `GrantsUnrecorded` (`grant`) | `Base`: breaks `CreditAgrees` |

Each control checks its configuration's one property, as each `_without_`
configuration did.

### Lifecycle

`Lifecycle_base`'s constants: streams 1, 3 and 5, two at once
(`Limits::streams` 2, and `Children`'s limit 2), four client frames, and
`Children` may close stream 1's child (the child fails). The client's
frames: HEADERS on any of the three streams with END_STREAM or not, an
empty DATA with END_STREAM, RST_STREAM, GOAWAY, and the answer to the
server's shutdown PING once it read it. The other moves: graceful
shutdown, stream 1's child failing, the runtime finishing a child's work
with its answer made or a reset, time moving to the next timer (the
children's body deadlines, the connection's), and the transport taking and
completing what was written and the end. Each child's body deadline is
`Limits::body_timeout` after its opening, armed only while its request is
open, as `Respond` arms it.

The exploration is split by its first three moves into 1,263 explorations
that together cover it, each within the default bound of 2,000,000 states
(the largest part keeps under 300,000). Moves that break a property leave
it broken in the state, so the states the first moves pass are judged
too. Together: 12,229,257 states (a state two parts both reach counts
twice), all hold, in 14 minutes (TLC: 4,011,621 distinct).

| Old property | Its check now |
| --- | --- |
| `LegalTransitions` (action) | each stream's state by RFC 9113 section 5.1, read from the connection's streams (open, half closed either way, gone, or below `last_stream`), moves only along section 5.1's edges |
| `NoStreamPastGoaway` | no stream opens (its child is made) above the last stream of a GOAWAY the server emitted before the move |
| `GoawayNeverGrows` | each GOAWAY's last stream, written or queued, is at most the one before |
| `NoFrameAfterReset` | nothing but RST_STREAM follows, written or queued, a reset of either side on its stream (frames queued before a client's reset come before it) |
| `ChildRetiresWithStream` | every child open in `Children` is a stream open in the connection |
| `NoWorkAfterRetire` | work the runtime holds and that is not cancelled is an open child's |
| `NoTimerAfterRetire` | every child timer in the timetable is an open child's |
| `SlotsMatchStreams` | the connection's slots hold exactly its open streams |
| `InFlightFinish` | no child hears its stream gone (`Ending::Gone`) while the connection has not failed |
| `StreamsEnd` (liveness) | settled only once the connection has no open stream or is closing |
| `DrainingCloses` (liveness) | settled only once a draining connection's end was taken |

| Control | Production mutation | Verdict |
| --- | --- | --- |
| `Lifecycle_without_recordlast` | `LeavesLastStream` (the streams part's, the same rule) | breaks `LegalTransitions` |
| `Lifecycle_without_refusewhendraining` | `AdmitsWhileDraining` (the streams part's) | breaks `NoStreamPastGoaway` |
| `Lifecycle_without_mingoaway` | `GoawayGrows` (the streams part's) | from stream 1 open, shutdown begun and its PING written: breaks `GoawayNeverGrows` |
| `Lifecycle_without_waitforstreams` | `ClosesDrainingAtOnce` (`advance`) | breaks `InFlightFinish` |
| `Lifecycle_without_endonclientreset` | `KeepsClientResetStreams` (the RST_STREAM arm) | breaks `NoFrameAfterReset` |
| `Lifecycle_without_removeslot` | `KeepsEndedStreamsSlot` (`end_stream`) | breaks `SlotsMatchStreams` |
| `Lifecycle_without_childrenretire` | `ChildrenControl::HandsClosedOn` (`Children`'s terminal event) | breaks `ChildRetiresWithStream` |
| `Lifecycle_without_cancelwork` | `ChildrenControl::KeepsWorkOfClosed` (`Children` retiring a closed child) | breaks `NoWorkAfterRetire` |
| `Lifecycle_without_endonwritten` | `KeepsWrittenStreams` (`written`) | from stream 1's request (ended with its head) answered by its work and written: deadlock owing `StreamsEnd`, 413,843 states, 31 s |

### Refusals

`Http2Refusal_base`'s constants: streams 1 and 3, six moves, and a budget
of four units. The connection runs on a budget of its own, which it fills
as it opens; four squeezes of 32 bytes (one of its small blocks, the most
any one frame takes from it) are left, and something else on the budget
may take them, a squeeze per move. The client's frames: HEADERS whole or
begun, its CONTINUATION, PING, GOAWAY, WINDOW_UPDATE of 0 on the
connection (a protocol error) and six CONTINUATION frames in a row, which
break the connection's limit on them in the middle of a header block. The
children answer with a head and DATA of the largest frame (a header piece
and a payload piece), or their end, which once written resets a stream
whose request is open. The server may begin graceful shutdown. The
transport takes and completes writes one at a time, at any time; those
moves are not counted. A client never sends a frame inside its own header
block. The model's `Elsewhere` (an allocation that finds the budget spent)
is what these moves do with the budget squeezed: a DATA frame's header or
a frame for a child that does not fit.

The base exploration is split by its first move into ten explorations
that together cover it, run under the explorer's large bound (`LARGE`,
40,000,000 states): the largest, from a whole HEADERS on stream 1, keeps
2,496,552 states. With the explorer's fingerprints a state costs about 420
bytes (1.0 GB at that part's peak), within the 6 GiB a run may take.
Together: 6,708,254 states, all hold, in about 11 minutes (TLC: 278,264
distinct). The production connection writes three pieces for a
response's first DATA frame (its head, the frame's header and its
payload) where the model wrote one unit, and the transport may take and
complete each piece at any time, so the graph is larger than the
model's. The connection's own promise,
`GoawayFits`, is checked as the queue for the transport having a place
free while the connection is open.

| Old property | Its check now |
| --- | --- |
| `TerminalLast` | `Rule::TerminalLast` |
| `RefusalSaysGoaway` | `Rule::RefusalSaysGoaway` |
| `WholeFrames` | `Rule::WholeFrames`: everything emitted reads as whole frames |
| `LastNeverGrows` | `Rule::LastNeverGrows` |
| `LastCoversActed` | `Rule::LastCoversActed` |
| `NoStreamCarriedOn` | `Rule::NoStreamCarriedOn` |
| `NothingAfterEnd` (action) | `Rule::NothingAfterEnd`, judged on each step |
| `GoawayFits` | `Violation::GoawayFits` |

| Control | Production mutation | Verdict (each from one first move, checking its one property) |
| --- | --- | --- |
| `Http2Refusal_without_guard` | `QueuesWhileClosing` (`push_piece`) | breaks `TerminalLast` |
| `Http2Refusal_without_reserve` | `KeepsNoPlaceForGoaway` (`push_piece`) | breaks `GoawayFits` |
| `Http2Refusal_without_keeppayload` | `DropsTakenFramesPayload` (`over_budget`) | breaks `WholeFrames` |
| `Http2Refusal_without_minlast` | `EndingGoawayGrows` (`finish`) | breaks `LastNeverGrows` |
| `Http2Refusal_without_lastwords` | `PaysNoLastWords` (`open`) | breaks `RefusalSaysGoaway` |
| `Http2Refusal_without_lastonread` | `RecordsLastAtBegin` (`finish`: a begun block's stream counts as the last) | breaks `LastCoversActed` |
| `Http2Refusal_without_endall` | `LeavesStreamsOnClose` (`close`) | breaks `NoStreamCarriedOn` |
| `Http2Refusal_without_stopreading` | `ReadsWhileClosing` (`close`, `read`, `on_event`) | breaks `NothingAfterEnd` |

### The bugs, fixed, and their standing controls

Each bug of "The bugs, fixed" that named a model now names its standing
control: 1 (`Flow_without_splittocredit`): `MovesWholeEvents`; 2
(`Flow_without_heldonlywindowed`): `HoldsUpgradeBody`; 3
(`Flow_without_releaseoncredit`): `NoReleaseOnGrant`; 4
(`Flow_without_releaseonend`): `NoReleaseOnEnd`; 5
(`Flow_without_followchild`): `ReleasesUnreadCredit`; 7
(`Http2Refusal_without_guard`): `QueuesWhileClosing`. 6 and 8 to 12 are
the flow-rules part's.

### Left open

Nothing of these four models is left unmapped, and every property and
control has its check and standing control above, registered and passing.

The departures from the models' reach: the client's units and windows are
real bytes (a unit is half a window), so the model's windows of two units
become the real window of 65,535; the client's free WINDOW_UPDATE and
SETTINGS frames are bounded to two per run, where TLC bounded them by
`MaxWindow` and the settling of SETTINGS; and the scripted children stand
in for `Respond`, for the reasons given above. Each control checks only
its configuration's property, as the `_without_` configurations did; a
control explored from a few first moves names them, and the base
exploration covers every path from the start.

## What the deleted RFC models found

The models below are deleted; the explorations above replace them. These
sections are the models' own, kept for what they found and what was kept
on purpose. Their configs and the TLC runs they name are in the history.

### RFC 9113: flow control, SETTINGS and the end of a connection

The models above follow the code. These follow the RFC: two spec modules
written from the text of RFC 9113, and three models of the code that
INSTANCE them and check that the code refines them. `RfcFlow.tla` holds
the rules of flow control and SETTINGS for one direction of DATA (sections
3.4, 5.1, 5.4.1, 6.5, 6.9, 6.9.1 and 6.9.2); `RfcGoaway.tla` the rules for
an endpoint that ends a connection (sections 4.1, 5.4.1, 6.8 and 7). Each
rule is a property of its own, so a control names the one rule it breaks.

The code models are `Http2Rfc.tla` (the server layer `Http2`, both
directions: the client's DATA against the server's receive windows and the
credit it returns, and the server's DATA within the client's windows),
`SessionRfc.tla` (the sans-I/O `Session` in `protocols/http2.rs`, which had
no model), and `Http2Refusal.tla` (how `Http2` ends a connection it
refuses). Every step of a code model carries the frame it read or wrote
and what it did about it, and maps its state onto the spec's: the windows,
which streams may still send, the initial window in force, the SETTINGS
awaiting an ACK, and the frames queued. Each header names the source lines
it follows, at the commit that adds this section on `comp/fv-h2-flow`.

`Max` stands for 2^31 - 1 and every window, value and increment is a small
integer near it: `Max` 4, initial windows of 2, increments that land on
`Max` exactly and one past it, SETTINGS values that move a window below
zero, to `Max`, and past it. The rules only compare windows with `Max`
and add or subtract, so they mean the same at full scale; the Kani proofs
(here and in `kani/flow.rs`) show the Rust arithmetic is exact over the
whole range.

`Session` reads one direction, from a sender A to a receiver B, and is
given B's SETTINGS and WINDOW_UPDATE from the other direction. A applies a
SETTINGS frame as it reads it, but DATA A sent before then may still use
the larger window of an earlier value. So `Session` keeps two windows in
one: the most A may send, which counts from the largest initial window A
has not acknowledged away (`BoundCovers`), and A's own, which counts from
the one announced last and is what an overflow is judged on.

| Property | RFC 9113 | Rule |
| --- | --- | --- |
| `DataDebits` | 6.9, 6.9.1 | every DATA frame, padding and pad length byte included, counts against the connection window unless it ends the connection; one accepted counts against its stream too |
| `ConnExcess` | 6.9.1 | DATA past the connection window is a connection FLOW_CONTROL_ERROR |
| `NoFalseFlowError` | 6.9.1 | DATA within both windows is never refused for flow control |
| `StreamExcessRefused` | 6.9.1 | DATA past a stream's window is refused (a MAY; `Http2` does it with RST_STREAM) |
| `GrantWithinMax` | 6.9, 6.9.1 | credit written is never 0 and never takes a window past 2^31 - 1 |
| `BoundCovers` | 6.5.3, 6.9.2 | the window DATA is judged by covers every window the sender may still hold |
| `SendWithinWindows` | 4.2, 6.9.1 | DATA goes out within both windows and the frame size, on a stream that may send, and only while its window is positive |
| `WindowUpdateZero` | 6.9 | an increment of 0 is a connection error on stream 0, a stream error on a stream |
| `WindowUpdateIdle` | 5.1 | WINDOW_UPDATE on an idle stream is a connection error |
| `ConnWindowUpdate` | 6.9.1 | the connection window grows by the increment; past 2^31 - 1 the connection fails |
| `StreamWindowUpdate` | 6.9, 6.9.1 | a stream's window grows by the increment; past 2^31 - 1 the stream, not the connection, ends with RST_STREAM FLOW_CONTROL_ERROR; on a stream that can send no more it is no error |
| `SettingsApplied` | 6.5.2, 6.5.3, 6.9.2 | values apply in order; a value no endpoint may announce, or an initial window that takes a stream that may still send past 2^31 - 1, fails the connection; otherwise every such stream moves by the change, below zero included, the connection window does not move, and unknown identifiers change nothing |
| `SettingsAcked` | 6.5.3 | the ACK goes out once every value is applied, and only then |
| `SettingsFrame` | 6.5 | SETTINGS on a stream is a PROTOCOL_ERROR; a length not a multiple of 6, or an ACK with a payload, a FRAME_SIZE_ERROR |
| `AckHandling` | 6.5.3 | an awaited ACK settles the oldest SETTINGS; an unexpected one may be ignored or fail the connection |
| `FirstFrameData`, `FirstFrameUpdate` | 3.4 | nothing before the client's first SETTINGS is acted on |
| `ConnErrorGoaway` | 5.4.1 | a connection error is answered with GOAWAY carrying its code |
| `TerminalLast` | 5.4.1 | no frame follows the GOAWAY that ends a connection for an error |
| `RefusalSaysGoaway` | 5.4.1, 7 | a connection that ends for an error sends GOAWAY; load refused is ENHANCE_YOUR_CALM |
| `WholeFrames` | 4.1 | frames go out whole: GOAWAY never lands inside a DATA frame queued as header and payload |
| `LastNeverGrows` | 6.8 | each GOAWAY's last stream is at most the one before |
| `LastCoversActed` | 6.8 | the last stream of the final GOAWAY covers every stream acted on, and not one whose header block was never read whole |
| `NoStreamCarriedOn`, `NothingAfterEnd` | 6.8 | a connection that ends leaves no stream open in it and acts on no stream after |
| `GoawayFits` | (the code's promise) | the GOAWAY of a refusal always has the place and the bytes kept for it |

TLC reports the properties under their instance: `In!` (client to server)
and `Out!` (server to client) in `Http2Rfc`, `R!` in the other two.

| Config | Result |
| --- | --- |
| `Http2Rfc_base` (streams 1 and 3; up to five client frames; DATA of 0 to 2 bytes, unpadded or padded with 0 or 1 byte; increments 0, 1, 2 and 4; nine SETTINGS frames; a 2-unit response) | passes: 36,726,903 states generated, 6,368,221 distinct, depth 20, 5 min 49 s; every action taken |
| `SessionRfc_base` (streams 1 and 3; six steps of A's frames and B's routed ones; seven SETTINGS frames, one of 4 then 1) | passes: 5,574,033 generated, 917,670 distinct, depth 7, 1 min 3 s |
| `Http2Refusal_base` (streams 1 and 3; a budget of 4 units, `sent` keeping 2 places; six steps) | passes: 467,169 generated, 278,264 distinct, depth 27, 9 s |
| `Http2Rfc_without_skipended` (the code before this branch) | violates `SettingsApplied` (7 states): stream 1's END_STREAM framed with its window at 3, SETTINGS [1, 4] takes it to 5 and fails the connection |
| `Http2Rfc_without_shiftstreams` | violates `SettingsApplied` (4 states) |
| `Http2Rfc_without_countpadding` | violates `DataDebits` (4 states): a DATA frame of its pad length byte alone costs nothing |
| `Http2Rfc_without_checkconn` | violates `ConnExcess` (3 states) |
| `Http2Rfc_without_checkstream` | violates `StreamExcessRefused` (6 states) |
| `Http2Rfc_without_recvown` (DATA judged by the stream's send window) | violates `NoFalseFlowError` (5 states): after SETTINGS of 0, a byte within the receive window resets the stream |
| `Http2Rfc_without_positivecredit` (`credit_back` without its `back > 0`) | violates `GrantWithinMax` (5 states): WINDOW_UPDATE with an increment of 0 |
| `Http2Rfc_without_takeack` | violates `AckHandling` (3 states) |
| `Http2Rfc_without_checkfirst` | violates `FirstFrameData` (2 states) |
| `Http2Rfc_without_checkfirst_update` | violates `FirstFrameUpdate` (2 states) |
| `Http2Rfc_without_framecap` | violates `SendWithinWindows` (5 states): 2 bytes in a frame of 1 |
| `Http2Rfc_without_sendcheck` | violates `SendWithinWindows` (6 states): DATA on a window of 0 after SETTINGS of 0, which leaves it at -1 |
| `Http2Rfc_without_zeroreset` | violates `WindowUpdateZero` (4 states) |
| `Http2Rfc_without_checkidle` | violates `WindowUpdateIdle` (3 states) |
| `Http2Rfc_without_checkconnoverflow` | violates `ConnWindowUpdate` (3 states) |
| `Http2Rfc_without_checkoverflow` | violates `StreamWindowUpdate` (4 states): 2 + 4 taken as 6 |
| `Http2Rfc_without_ackafterapply` (the code before 733f6c2c2) | violates `SettingsAcked` (5 states) |
| `Http2Rfc_without_refusebadsettings` | violates `SettingsFrame` (3 states) |
| `Http2Rfc_without_sendgoaway` | violates `ConnErrorGoaway` (2 states) |
| `SessionRfc_without_streamoverflow` (the code before this branch) | violates `StreamWindowUpdate` (3 states): stream credit past 2^31 - 1 stops the direction |
| `SessionRfc_without_latestcredit` (the code before this branch) | violates `StreamWindowUpdate` (4 states): after B announces 0, unacknowledged, credit of 3 is refused though A's window goes from 0 to 3 |
| `SessionRfc_without_latestinitial` (the code before this branch) | violates `SettingsApplied` (5 states): after that credit, an empty SETTINGS stops the direction |
| `SessionRfc_without_skipclosed` (the code before this branch) | violates `SettingsApplied` (5 states): stream 1, ended at 3, fails SETTINGS [4, 1] |
| `SessionRfc_without_streamerrors` (the code before this branch) | violates `WindowUpdateZero` (3 states) |
| `SessionRfc_without_envelope` | violates `BoundCovers` (3 states) |
| `SessionRfc_without_dataenvelope` | violates `NoFalseFlowError` (4 states): after B announces 0, unacknowledged, a byte A may still send stops the direction |
| `SessionRfc_without_countpadding` | violates `DataDebits` (3 states) |
| `SessionRfc_without_checkconn` | violates `ConnExcess` (3 states) |
| `SessionRfc_without_checkconncredit` | violates `ConnWindowUpdate` (2 states) |
| `SessionRfc_without_ackfront` | violates `AckHandling` (5 states) |
| `Http2Refusal_without_guard` (the code before this branch) | violates `TerminalLast` (4 states): the shutdown's GOAWAY runs past the budget, `over_budget` queues GOAWAY ENHANCE_YOUR_CALM, and the shutdown's PING follows it |
| `Http2Refusal_without_reserve` | violates `GoawayFits` (3 states) |
| `Http2Refusal_without_keeppayload` | violates `WholeFrames` (5 states): GOAWAY between a DATA header the transport took and its payload |
| `Http2Refusal_without_minlast` | violates `LastNeverGrows` (4 states): a stream refused while draining raises `last_stream` past the GOAWAY before |
| `Http2Refusal_without_lastwords` | violates `RefusalSaysGoaway` (3 states) |
| `Http2Refusal_without_lastonread` | violates `LastCoversActed` (3 states): a header block cut off before its CONTINUATION is reported as maybe processed |
| `Http2Refusal_without_endall` | violates `NoStreamCarriedOn` (3 states) |
| `Http2Refusal_without_stopreading` | violates `NothingAfterEnd` (4 states) |

The state counts in parentheses are trace lengths in the runs of
2026-11-10, the initial state included. Each trace was read: each fails
for the reason in its config's first line.

#### Kani: `Session`'s window arithmetic

`kani/session.rs` is compiled into `protocols/http2.rs` under `cfg(kani)`
and calls `credited` and `initial_fits`, the functions `Session` judges
credit and initial windows with. The inputs are a credit (granted less
sent), the largest unacknowledged initial window and the last announced,
over their whole ranges.

| Harness | Proves | Time |
| --- | --- | --- |
| `credit_counts_from_the_initial_window_announced_last` | credit of 1 to 2^31 - 1 is granted exactly when A's window stays within 2^31 - 1, and then the window grows by exactly the increment; covers A at exactly 2^31 - 1, one past it, and credit granted while the larger window passes 2^31 - 1 | 0.26 s |
| `initial_windows_fail_exactly_past_the_maximum` | a SETTINGS frame whose initial windows reach at most `most` fails exactly when `most` plus the credit passes 2^31 - 1, whatever window it counts from | 0.10 s |

Each reports `VERIFICATION:- SUCCESSFUL`, and each failed when its
function was put back to the arithmetic before this branch (judging on the
larger window). At 3db7a847e, `cargo kani -p fictionet` does not compile:
`verification/tls/kani/LayerProof.rs` and `verification/layer/kani/mod.rs`
no longer match the code (58 errors). These harnesses were run with those
two `cfg(kani)` modules switched off locally; that change is not
committed.

#### The departures, fixed

Each has a test that failed before its fix and passes after.

7. **The shutdown's PING followed the GOAWAY that ended the connection.**
   When graceful shutdown's first GOAWAY ran past the budget,
   `over_budget` queued GOAWAY ENHANCE_YOUR_CALM and closed, and `advance`
   then queued the PING behind it. `push_piece` now queues nothing once
   the connection is closing. Test:
   `a_refusal_during_graceful_shutdown_writes_nothing_after_its_goaway`
   (before: the output ended with the PING). Standing control:
   `Http2Control::QueuesWhileClosing` (was `Http2Refusal_without_guard`).
8. **An ended response failed the connection on an initial window
   change.** `peer_setting` moved every stream it knew, including one
   whose END_STREAM was framed but not yet written; with its window at
   2^31 - 1, a larger initial window failed the whole connection with
   FLOW_CONTROL_ERROR. Section 6.9.2 moves only streams that may still
   send. Test: `an_initial_window_change_leaves_ended_responses_alone`
   (before: GOAWAY FLOW_CONTROL_ERROR, no ACK). Model:
   `Http2Rfc_without_skipended`.
9. **`Session` stopped on stream errors.** Its `step` returned every
   decoder refusal as its error, so WINDOW_UPDATE with an increment of 0
   on a stream stopped the direction. A stream-scope refusal is now
   `Event::StreamError`. Test: `a_zero_increment_on_a_stream_is_a_stream_error`.
   Model: `SessionRfc_without_streamerrors`.
10. **`Session` answered stream credit past 2^31 - 1 as a connection
    error.** Section 6.9.1 ends the stream. `peer_window_update` now
    returns `Credit`, and `Credit::StreamOverflow` leaves the window as it
    was. Test: `a_stream_window_overflow_ends_only_the_stream`. Model:
    `SessionRfc_without_streamoverflow`.
11. **`Session` judged overflow on the wrong window.** It judged credit and
    initial windows on the most A may send, not A's own window: with a
    smaller initial window announced and not acknowledged, credit that
    keeps A within 2^31 - 1 was refused, and after such credit even an
    empty SETTINGS stopped the direction. Test:
    `overflow_counts_from_the_initial_window_announced_last`. Models:
    `SessionRfc_without_latestcredit`, `SessionRfc_without_latestinitial`.
12. **`Session` moved ended streams on an initial window change.** One at
    2^31 - 1 stopped the direction. Test:
    `an_initial_window_change_leaves_ended_streams_alone`. Model:
    `SessionRfc_without_skipclosed`.

The tests are in `httpd::http2::tests` and `protocols::http2::tests`.

#### Kept on purpose

- `Http2` ends without GOAWAY when the connection's storage does not fit
  its budget at open: nothing is queued and the GOAWAY cannot be paid
  for. Section 5.4.1 says SHOULD.
- `Http2` treats an unexpected SETTINGS ACK as a connection
  PROTOCOL_ERROR. RFC 9113 does not define it.
- A SETTINGS value no endpoint may announce is refused by the decoder,
  before the values ahead of it are applied. The connection fails either
  way and nothing is acknowledged.
- `Http2` resets a stream for DATA past its window; `Session` stops the
  direction with FLOW_CONTROL_ERROR. Section 6.9.1 allows both.
- `Session`'s window for DATA counts from the largest initial window in an
  unacknowledged SETTINGS frame, values in the middle of a frame included,
  so it can take DATA past any window A held. Refusing that DATA is a MAY.
- `Http2` enforces its own SETTINGS_MAX_CONCURRENT_STREAMS before the
  client acknowledges it, with RST_STREAM REFUSED_STREAM, which the client
  may retry (section 5.1.2).
- `Http2` ignores a zero increment on a stream that is closed, and resets
  with FLOW_CONTROL_ERROR a stream whose END_STREAM is framed when credit
  takes its window past 2^31 - 1. Neither is a connection error.

#### What these models leave out

- `Http2Rfc` and `SessionRfc` model SETTINGS_INITIAL_WINDOW_SIZE,
  SETTINGS_MAX_FRAME_SIZE (in `Http2Rfc`), ENABLE_PUSH and unknown
  identifiers; HEADER_TABLE_SIZE is `hpack-grpc`. SETTINGS_TIMEOUT and the
  h2c HTTP2-Settings are `Settings.tla`.
- Stream states (RST_STREAM, reset streams' late frames, the reset list's
  expiry, even streams, PRIORITY, CONTINUATION order) are `Lifecycle.tla`
  and the sibling stream models. `Session` streams are never retired or
  reset by the peer here, and A sends nothing on a stream it ended.
- The children and their credit are `Flow.tla`: here each child reads all
  it holds at once and its credit is a whole window.
- Frames in flight between the endpoints: each model's peer acts on the
  latest state, which `Session`'s two windows cover for DATA.
- `Http2Refusal` counts the budget in units, a DATA payload costs none,
  and every other allocation is `Squeeze` and `Elsewhere`; the order of
  frames of different streams is not modeled.

#### After `comp/buf-h2` merges

That branch reworks framing and HPACK. The spec modules follow the RFC and
stay as they are. Check again:

- every source line range in the headers of `Http2Rfc.tla`,
  `SessionRfc.tla` and `Http2Refusal.tla`;
- the decoder's `setting_valid`, the zero increment refusal and the
  scopes `Inputs::decode` gives them, which the models take as given;
- how `Http2` queues output: `push_piece`'s check of the phase, the two
  places it reserves, `LAST_WORDS`, `finish`'s push into the kept place,
  and `over_budget` keeping the payload of a DATA header the transport
  took; `Http2Refusal`'s pieces assume a largest DATA frame is a header
  piece and a payload piece;
- `on_data`'s count of a padded frame (`data.len() + padding.len() + 1`);
- `peer_setting`'s skip of streams whose reply is `Reply::Ended`;
- `Session::step`'s stream-scope refusal arm and its `blocks.pending`
  check, and `kani/session.rs`'s `#[path]` from `protocols/http2.rs`;
- then rerun the three base configs, every control, both Kani harnesses,
  and the six tests above.

## Kani

`kani/flow.rs` proves the functions `release`, `send_one`, the WINDOW_UPDATE
arm, `peer_setting` and `grant` call, over their whole input types unless a
harness says otherwise, with Kani's overflow checks on every operation.
`kani/detect.rs` proves `scan`, the loop `Detect::on_event` reads the first
bytes with.

| Harness | Proves | Time |
| --- | --- | --- |
| `credit_back_tops_the_window_up_to_the_room` | for a window from 0 to 65,535 and any room up to a window, the credit tops the window up to exactly the room once that adds at least half of what the client has left, else none; never past the room or 65,535 | 0.12 s |
| `a_frame_fits_both_windows_and_the_frame_size` | a frame is the least of the piece, both windows (negative as none) and the frame size, and leaves neither window below zero | 0.15 s |
| `window_updates_add_exactly_or_refuse_past_the_maximum` | a WINDOW_UPDATE adds exactly its increment or is refused exactly past 2^31 - 1; an increment the parser never passes (2^31 or more) is refused, not wrapped | 0.04 s |
| `initial_window_changes_move_windows_exactly` | an initial window change moves a stream's window by exactly the change and is refused only past 2^31 - 1, never for going low, for any window at least `old - (2^31 - 1)` (the server spends a window only while it is positive) | 0.09 s |
| `body_credit_tops_up_to_send_credit` | a child's body credit tops granted plus queued bytes up to exactly `SEND_CREDIT` | 0.03 s |
| `scan_takes_each_byte_once_and_chooses_at_the_first_difference` | from each of the 24 points inside the preface and for any chunk of up to four bytes: a prefix is taken, each byte once and in order; no choice means all taken and still a proper prefix; HTTP/2 exactly at the whole preface; HTTP/1 exactly at the first differing byte, which is taken; the covers reach all three | 419 s |

Each reports `VERIFICATION:- SUCCESSFUL`. Each was also run once against a
broken copy of its function (`kani/` at the commit above, every harness in
one run), and each failed for that break:

| Broken function | Harness | Failed check |
| --- | --- | --- |
| `credit_back` returns up to a whole window, ignoring the room (a stream's credit before c21694faf) | `credit_back_tops_the_window_up_to_the_room` | `i64::from(back) == short` |
| `sendable` drops the stream window | `a_frame_fits_both_windows_and_the_frame_size` | `n <= ... stream_room` |
| `grown` casts the increment `as i32` (the code before 733f6c2c2) | `window_updates_add_exactly_or_refuse_past_the_maximum` | `increment <= MAX` |
| `shifted` adds the new window, then takes off the old | `initial_window_changes_move_windows_exactly` | `moved > MAX` (a spurious refusal) |
| `more_credit` ignores queued bytes | `body_credit_tops_up_to_send_credit` | `sum + more == SEND_CREDIT` |
| `scan` reads the differing byte into `first` but does not count it | `scan_takes_each_byte_once_and_chooses_at_the_first_difference` | `first.len() == read + taken` |

With a symbolic count of preface bytes already read, the `scan` harness ran
out of 12 GiB; it runs each of the 24 counts in turn instead.


## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| HTTP/2 stream rules on Http2, a run of CONTINUATION | 3,191 | 4,219 | 1,029 | 187.46ms | Holds, key audited | 3353fe6f3 |
| HTTP/2 fragmented frame envelopes | 344 | 4,146 | 3,803 | 51.29ms | Holds, key audited | 3353fe6f3 |
| Http2 receive windows at their edges | 972 | 1,813 | 842 | 116.32ms | Holds, key audited | 3353fe6f3 |
| Http2 flow across children Stalled | 2,871 | 5,138 | 2,268 | 1.05s | Holds, key audited | 3353fe6f3 |
| the switch to HTTP/1 | 142 | 303 | 162 | 9.26ms | Holds, key audited | 3353fe6f3 |
