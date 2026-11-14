# WebSocket verification

`cargo xtask explore websocket` explores the production `Messages` decoder,
measures its allocations, and polls the actual asynchronous echo loops shared
by the HTTP transport tests. Each case must finish with its expected verdict.
Reaching the search ceiling is not a pass. The existing Kani harnesses in
`kani/frames.rs` and `kani/resources.rs` remain on the production code.

The wire rules are from [RFC 6455](https://www.rfc-editor.org/rfc/rfc6455.html).
The codec buffer and HTTP handoff checks remain in
[`codec`](../codec/README.md) and [`http`](../http/README.md).

## Receive rules

`explore/src/websocket_messages.rs` feeds up to four complete frames to
`Messages::decode`, for both receiver roles. Choices cover text, binary,
continuation, Ping, Pong and Close, both FIN values, and payload lengths
0, 1, 2, 125 and 126. The message limit is two bytes. Client input is masked
and server input is unmasked. Errors end the stream; calls after Close remain
available so stopping is checked rather than assumed.

The key copies every decoder field: receiver, both limits, close state,
partial opcode, bytes, capacity and UTF-8 validation position. It also keeps
the caller's count, failure, delivered closes and violation. There are no
timers. Allocation capacity is part of equality even when payloads match.

| Former property | Check on Rust |
| --- | --- |
| `ContinuationOrder`, `RfcFragmentOrder`, `FragmentOrder` | An accepted continuation has a partial message; an accepted new data frame does not. |
| `ControlAtomic`, `RfcControlFrames`, `ControlFrames` | Accepted controls are final and no longer than 125 bytes. |
| `ChargedBeforeGrowth` | Accepted data plus previous partial length fits the application limit. The allocation exploration checks refusal before copying. |
| `ControlPreservesPartial`, `RfcControlInsideMessage`, `ControlInsideMessage` | Ping and Pong preserve the complete partial snapshot. |
| `ReceiveEndsAtClose`, `RfcDiscardAfterClose`, `DiscardAfterClose` | Every call after Close returns End with the decoder unchanged. |
| `OneReceivedClose` | At most one Close is delivered. |
| `RfcCloseBody`, `CloseBody` | A one-byte Close body is refused. |
| `RfcValidControlAccepted`, `ValidControlAccepted` | Valid controls are accepted independently of the data limit. |
| Receive-side `RfcSafety` | The checks above, complete consumption, unchanged state on rejection, the close transition, and retained or emitted payloads matching the admitted frames. |

The independent unit test `decoder_follows_rfc_on_every_short_stream` also
covers reserved opcodes, invalid text, UTF-8 split across fragments and invalid
close codes. Those inputs are outside the exploration's ASCII payload family.

## Assembly allocations

`explore/src/websocket_assembly.rs` explores three binary frames, each carrying
zero through three bytes, with either FIN value and a five-byte message limit.
The existing counter in `verification/resources/alloc.rs` observes actual
decoder allocations. Inputs, snapshots and the graph are outside measurement.
One allocation owner spans a decoder's calls. Completed output is checked
against input and then dropped inside measurement.

| Former property | Check on Rust |
| --- | --- |
| `RetainedPaid`, `RetainedWithinLimit` | Measured live decoder storage stays within the message limit. |
| `HeldTracks`, `RetainedTracks` | Measured live storage equals `Decode::held()`, which reports retained allocation capacity. |
| `StepPaid` | A refused header makes no allocation. |
| `StepWithinLimit` | Peak live storage is at most prior held storage plus payload length plus the limit; requested bytes are at most payload length plus the limit. |
| `StepTracks` | After output is dropped, measured live storage belongs to retained decoder state; no frame scratch remains. |
| `Shape` | Admission, consumption and final concatenated payload match the supplied fragments. |

The counter records the full new size of every reallocation, not just its
growth. Therefore prior held storage plus all requested bytes bounds the
peak even if old and new blocks coexist: the request bound above implies
`peak <= prior held + payload + limit`, conservatively ignoring frees.
Allocator metadata and rounding are excluded, as they were in the model.
The existing Kani resource harnesses also cover `Partial::append`.
The `websocket_costs::` integration test covers complete decoding for every
split into up to four fragments from its larger size family.

## Echo and close

`tests/support/websocket_echo.rs` contains the actual asynchronous loops used
by both `EchoSocket` and the HTTP continuation test. The exploration includes
that same source and drives its `Connection` interface. It observes writes,
reads, completion and connection drop. Successful transport progress is
assumed for close liveness, as it was in the models.

Each path has at most four receive choices: text, Ping, Pong, Close,
malformed input, Close followed by text, or Close followed by another Close.
Each response is written whole or as one byte followed by the remainder.
The key retains the complete choice history and observable connection state;
different schedules are never merged despite the future's opaque storage.
There are no timers. This checks completion along finite fair write schedules,
not arbitrary scheduler starvation or an unbounded fairness theorem.

| Former property | Check on Rust |
| --- | --- |
| `OneCloseEachWay`, `RfcOneClose`, `OneClose` | Independently scan outgoing frames and count at most one Close. |
| `NoDataAfterClose`, `RfcNoDataAfterClose` | No outgoing data follows Close. |
| `CloseIsAnswered`, `RfcCloseAnswered`, `CloseAnswered` | A received Close is answered before completion; pending replies remain obligations. |
| `RfcTcpClosedAfterHandshake`, `TcpClosedAfterHandshake` | The handler closes after exchanging Close or failing input. |
| `RfcServerClosesTcp`, `ServerClosesTcp` | After the close reply the handler returns and drops the connection. |
| `RfcDiscardAfterClose` | No later connection read or response is observed; the decoder exploration separately checks that all calls after Close end unchanged. |
| Send-side `RfcSafety` | Outgoing framing and the receive, write and return obligations above. |
| `FailCloses` | Malformed input terminates the handler and drops the connection. |
| `StateOrder` | Completion and connection drop agree; completed handlers cannot resume. |

`Rfc6455Check` checked the abstract specification against itself. Its receive
rules now run on `Messages`; its send, failure and state-order rules run on the
actual handlers. No separate endpoint specification is maintained.

## Controls

Wrong callers, decoders and handlers live in the exploration test crate and
use the same public interfaces. Their expected verdicts are registered beside
passing cases. Tests replay their counterexamples.

| Former config | Wrong part and expected property |
| --- | --- |
| `Messages_without_charge` | A caller configures an excessive limit; `ChargedBeforeGrowth`. |
| `Messages_without_stop`, `MessagesRfc_without_stop` | A caller replaces its decoder after Close; `DiscardAfterClose`. |
| `Messages_without_close_once` | A caller replaces its decoder for another Close; `OneReceivedClose`. |
| `Messages_without_preserve`, `MessagesRfc_without_preserve` | Reconfiguration after a control drops partial state; `ControlPreservesPartial`. |
| `MessagesRfc_with_control_charge` | A caller applies the data limit to controls; `ValidControlAccepted`. |
| `Messages_without_order`, `MessagesRfc_without_order` | A wrong `Decode` adapter repairs the opcode after an ordering error; `FragmentOrder`. |
| `Messages_without_control`, `MessagesRfc_without_control` | A wrong `Decode` adapter accepts fragmented or oversized controls by interpreting their payload through a data decoder; `ControlAtomic`. |
| `MessagesRfc_without_close_body` | A wrong `Decode` adapter interprets a one-byte Close as Ping; `CloseBody`. |
| `Assembly_without_checkfirst` | A decoder copies through `Frames` before aggregate admission; `StepPaid`. |
| `Assembly_without_clamp` | An assembler uses unrestricted vector growth; `RetainedPaid`. |
| `Assembly_without_heldiscapacity` | A decoder reports length instead of capacity; `HeldTracks`. |
| `Echo_without_stop`, `EchoRfc_without_stop` | A handler keeps processing frames after Close; `NoDataAfterClose`. |
| `Echo_without_close_once`, `EchoRfc_without_close_once` | The same wrong handler processes a repeated Close; `OneCloseEachWay`. |
| `Echo_without_reply` | A handler returns without replying; `CloseIsAnswered`. |
| `EchoRfc_without_reply` | The same early return; `RfcTcpClosedAfterHandshake`. |
| `EchoRfc_lazy_reply` | A handler waits forever before replying; `CloseIsAnswered`. |
| `EchoRfc_lazy_return` | A handler waits forever after replying; `RfcServerClosesTcp`. |

The echo controls select the named predicate from the same checks. As in the
old configs, continuing after Close violates several related rules; selecting
one establishes its counterexample without an earlier failure hiding it.

## Kani and limits

Existing parser, writer, masking, fragment-order, UTF-8 and allocation
harnesses remain unchanged. This lane does not claim a fresh Kani run.
The prescribed `cargo xtask kani` launcher creates a separate 12 GiB scope
and lacks the counting harnesses' C FFI and memory-predicate options. It
cannot enforce this lane's 60-second, 4-GiB requirement. No Kani job was
launched for this replacement.

These are bounded explorations, not proofs for every payload size or session
length. Opening handshakes, allocator failure and external peers are outside
this lane. Mask arithmetic and arbitrary UTF-8 remain the existing Kani and
unit-test work. The echo helpers are test servers, not a new production
WebSocket session API.

## Key audit baseline

These baselines ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit column names the merged source
with this audit series applied. Other bounds retain their earlier strength.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| websocket assembly | 77 | 176 | 100 | 448.47µs | Holds, key audited | 9fd7baa1f with these changes |
