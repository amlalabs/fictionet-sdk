import HpackProtoSpec

/-!
# HTTP/2 framing layer: specification from RFC 9113

## MUST and MUST NOT coverage

Names in this table are in `Http2`. Receive errors are selected by
`ReceiveAllowed`, emitted by `ResponseFrames`, and incorporated by `Conn.Step`;
send restrictions are required by `SendValid`. Separate entries distinguish
the sender and receiver obligations even when they use the same predicate.
Connection state and behavior, including the RFC checks, live in the module
`Http2Connection` of this package (`rfc/http2/Http2Connection.lean`). Field
blocks are decoded and encoded by the HPACK rules of `rfc/hpack` (RFC 7541:
`Hpack.DecoderAllowed`, `Hpack.EncoderAllowed`, `Hpack.Ctx`). The rules for
the parts around the framing layer
(TLS, extensions, the HPACK coder, translation, push, CONNECT, compression)
in `Http2Layers`. The HTTP message rules of §8 (message framing, malformed
messages, field validity, pseudo-header fields, Cookie, server push, CONNECT,
Upgrade), §6.8 graceful shutdown, §9.1.1 connection reuse and §10.4 are in
`Http2Messages`.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| §3.4 | Client magic is followed by SETTINGS. | `clientMagic`, `sendViolations`, `Conn.Step.magicValid` |
| §3.4 | The server's first frame is SETTINGS. | `sendViolations`, `prefaceViolations` |
| §3.4 | Acknowledge the peer's preface SETTINGS after sending one's own preface. | `Conn.afterRecv`, `Conn.afterSend`, `Conn.Run.RepliesSent` |
| §3.4 | Invalid connection prefaces cause connection PROTOCOL_ERROR. | `prefaceViolations`, `Conn.Step.magicInvalid` |
| §4.1 | Do not send payloads larger than 16384 without a larger peer setting. | `sendViolations` |
| §4.1 | Ignore and discard unknown frame types. | `decodeBody`, `Conn.applyAccepted`, `ReceiveAllowed` |
| §4.1 | Ignore unused flags on receipt. | `decodeBody`, `FrameHeader.endStream`, `FrameHeader.endHeaders`, `FrameHeader.ack` |
| §4.1 | Send unused flags as zero. | `Frame.flagBits`, `encode` |
| §4.1 | Send the reserved bit unset. | `encodeHeader`, `encode` |
| §4.1 | Ignore the reserved bit on receipt. | `parseHeader`, `decodeBody` |
| §4.2 | Accept and minimally process frames through 16384 octets. | `Settings.initial`, `Conn.localMaxFrameSize`, `sizeLimitViolations` |
| §4.2 | Report FRAME_SIZE_ERROR for oversize, undersize or invalid per-type lengths. | `structuralViolations`, `sizeLimitViolations`, `sizeViolation` |
| §4.2 | Frame size errors affecting connection state are connection errors. | `sizeScope`, `sizeViolation` |
| §4.3 | Transmit field blocks contiguously without other frames or streams. | `fieldBlockViolations`, `sendViolations` |
| §4.3 | Decompression of an undecodable block terminates the connection with COMPRESSION_ERROR. | `fieldSectionViolations`, `compressionViolations`, `Conn.afterRecv` |
| §4.3 | Treat any field block decoding error as connection COMPRESSION_ERROR. | `fieldSectionViolations`, `Hpack.DecoderAllowed` |
| §4.3.1 | A SETTINGS_HEADER_TABLE_SIZE change takes effect when acknowledged. | `acknowledgeTableSizes`, `Conn.applyAccepted`, `Conn.afterSend` |
| §4.3.1 | After acknowledging a capacity reduction, the encoder starts the next block with a conforming size update. | `SendCompressionValid`, `Hpack.EncoderAllowed`, `Hpack.PendingMet` |
| §4.3.1 | Reject omission of that update after an acknowledged reduction below the dynamic table's size with connection COMPRESSION_ERROR. | `reductionDue`, `fieldSectionViolations`, `StartsWithSizeUpdateAtMost`, `compressionViolations` |
| §5.1 idle | Reject frames other than HEADERS or PRIORITY with connection PROTOCOL_ERROR; reject a promise referring to a non-idle stream. | `stateViolations`, `pushViolations` |
| §5.1 idle | Reject HEADERS on an idle server-initiated stream with connection PROTOCOL_ERROR. | `stateViolations` (the `idleHeaders` branch) |
| §5.1 reserved local | Send only HEADERS, RST_STREAM or PRIORITY. | `stateAllowsSend`, `sendViolations` |
| §5.1 reserved local | Reject frames other than RST_STREAM, PRIORITY or WINDOW_UPDATE with connection PROTOCOL_ERROR. | `stateViolations` |
| §5.1 reserved remote | Send only RST_STREAM, WINDOW_UPDATE or PRIORITY. | `stateAllowsSend`, `sendViolations` |
| §5.1 reserved remote | Reject frames other than HEADERS, RST_STREAM or PRIORITY with connection PROTOCOL_ERROR. | `stateViolations` |
| §5.1 half closed remote | Respond to disallowed frames with stream STREAM_CLOSED. | `stateViolations` |
| §5.1 closed | Send no frame other than PRIORITY, subject to the RFC's reset and WINDOW_UPDATE exceptions. | `stateAllowsSend`, `sendViolations` |
| §5.1 closed | Process racing frames that affect compression or flow control after sending RST_STREAM. | `Conn.recvCommon`, `Conn.afterRecv`, `compressionViolations` |
| §5.1.1 | Client stream identifiers are odd; server identifiers are even. | `initiatorOf`, `stateViolations`, `pushViolations`, `sendViolations` |
| §5.1.1 | New stream identifiers strictly increase. | `Streams.maxOf`, `Streams.state`, `Streams.bump`, `sendViolations` |
| §5.1.1 | Unexpected stream identifiers cause connection PROTOCOL_ERROR. | `stateViolations`, `pushViolations` |
| §5.1.2 | Do not exceed the peer's concurrent-stream limit. | `Streams.activeCount`, `sendViolations` |
| §5.1.2 | Excess HEADERS cause stream PROTOCOL_ERROR or REFUSED_STREAM. | `stateViolations`, `ReceiveAllowedAt` |
| §5.2.1 | Senders respect receiver flow-control limits. | `fitsWindows`, `sendViolations`, `dataFlowViolations` |
| §5.4 | Report an applicable connection error when one is detected. | `ReceiveAllowedAt`, `ResponseFrames` |
| §5.4.1 | Close TCP after GOAWAY for an error condition. | `Conn.afterSend`, `Conn.afterRecv`, `Conn.Step` |
| §5.4.2 | A sender of RST_STREAM remains prepared for racing frames. | `afterStreamReported`, `Conn.recvCommon`, `Conn.afterRecv` |
| §5.4.2 | Never answer RST_STREAM with RST_STREAM. | `CanReportStream`, `ResponseFrames` |
| §5.5 | Ignore unknown or unsupported extensible values and discard unknown frame types. | `FrameType.ofNat`, `Settings.apply`, `decodeBody` |
| §5.5 | Extension frames within a field block cause connection PROTOCOL_ERROR. | `fieldBlockViolations` |
| §6.1 | Send zero DATA padding. | `padSendViolations` |
| §6.1 | DATA has a nonzero stream identifier; reject zero with connection PROTOCOL_ERROR. | `streamIdViolations`, `sendViolations` |
| §6.1 | DATA outside open or half-closed local causes stream STREAM_CLOSED. | `stateViolations` |
| §6.1 | Padding consuming the payload or more causes connection PROTOCOL_ERROR. | `padViolations` |
| §6.2 | Send zero HEADERS padding. | `padSendViolations` |
| §6.2 | HEADERS without END_HEADERS is followed by same-stream CONTINUATION; reject any interruption with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §6.2 | HEADERS has a nonzero stream identifier; reject zero with connection PROTOCOL_ERROR. | `streamIdViolations`, `sendViolations` |
| §6.2 | Excess HEADERS padding causes connection PROTOCOL_ERROR. | `padViolations` |
| §6.3 | PRIORITY on stream zero causes connection PROTOCOL_ERROR. | `streamIdViolations` |
| §6.3 | PRIORITY length other than five causes stream FRAME_SIZE_ERROR. | `structuralViolations`, `sizeViolation` |
| §6.4 | Do not send additional stream frames after receiving RST_STREAM. | `Streams.onRecv`, `stateAllowsSend`, `sendViolations` |
| §6.4 | Process frames racing with a sent RST_STREAM. | `afterStreamReported`, `Conn.recvCommon`, `Conn.afterRecv` |
| §6.4 | RST_STREAM has a nonzero identifier; reject zero with connection PROTOCOL_ERROR. | `streamIdViolations`, `sendViolations` |
| §6.4 | Do not send RST_STREAM on idle streams; reject receipt with connection PROTOCOL_ERROR. | `stateAllowsSend`, `stateViolations` |
| §6.4 | RST_STREAM length other than four causes connection FRAME_SIZE_ERROR. | `structuralViolations` |
| §6.5 | Both endpoints send initial SETTINGS and support the defined settings. | `Conn.init`, `sendViolations`, `Settings.apply` |
| §6.5 | SETTINGS ACK has empty payload; reject nonempty ACK with connection FRAME_SIZE_ERROR. | `structuralViolations`, `sendViolations` |
| §6.5 | SETTINGS uses stream zero; reject a nonzero identifier with connection PROTOCOL_ERROR. | `streamIdViolations`, `encode` |
| §6.5 | Incomplete SETTINGS at termination causes connection PROTOCOL_ERROR. | `incompleteSettings`, `Conn.Step.eofSettings` |
| §6.5 | SETTINGS payload length not divisible by six causes connection FRAME_SIZE_ERROR. | `structuralViolations` |
| §6.5.2 | Do not push when the peer disables push; reject push after one's disabling setting is acknowledged. | `pushViolations`, `Conn.pushDisabled`, `sendViolations` |
| §6.5.2 | Reject ENABLE_PUSH outside zero and one with connection PROTOCOL_ERROR. | `settingValueViolations` |
| §6.5.2 | Servers never set ENABLE_PUSH to one; clients reject that value from servers. | `settingSendViolations`, `settingValueViolations` |
| §6.5.2 | Reject INITIAL_WINDOW_SIZE above the maximum with connection FLOW_CONTROL_ERROR. | `settingValueViolations` |
| §6.5.2 | MAX_FRAME_SIZE is within 16384 through 16777215; reject out-of-range values with connection PROTOCOL_ERROR. | `settingSendViolations`, `settingValueViolations` |
| §6.5.2 | Ignore unknown setting identifiers. | `Settings.apply` |
| §6.5.3 | Apply non-ACK settings promptly and in wire order; ignore unknown settings. | `Settings.applyAll`, `Conn.applyAccepted` |
| §6.5.3 | Immediately emit SETTINGS ACK once all entries have been processed. | `sendViolations`, `Conn.Run.RepliesSent` |
| §6.6 | A promised identifier is a valid next idle stream. | `pushViolations`, `sendViolations` |
| §6.6 | Send zero PUSH_PROMISE padding. | `padSendViolations` |
| §6.6 | Without END_HEADERS, continue on the same stream; reject interruptions with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §6.6 | Send PUSH_PROMISE only on a peer-initiated open or half-closed remote stream. | `sendViolations` |
| §6.6 | Reject PUSH_PROMISE on stream zero with connection PROTOCOL_ERROR. | `streamIdViolations` |
| §6.6 | Do not send push after ENABLE_PUSH zero; acknowledged disabling makes received push a connection PROTOCOL_ERROR. | `pushViolations`, `sendViolations` |
| §6.6 | Reject a promise on a stream other than open or half-closed local with connection PROTOCOL_ERROR, retaining the reset-race exception. | `stateViolations`, `afterStreamReported` |
| §6.6 | Process PUSH_PROMISE received after resetting its associated stream to preserve compression state. | `compressionViolations`, `Conn.recvCommon`, `Conn.afterRecv` |
| §6.6 | Reject an illegal promised identifier with connection PROTOCOL_ERROR. | `pushViolations` |
| §6.6 | Excess PUSH_PROMISE padding causes connection PROTOCOL_ERROR. | `padViolations` |
| §6.7 | PING contains eight opaque octets. | `structuralViolations`, `sendViolations` |
| §6.7 | Reply to non-ACK PING with identical payload and ACK set. | `Conn.afterRecv`, `Conn.afterSend`, `Conn.Run.RepliesSent` |
| §6.7 | Do not reply to ACK PING. | `Conn.afterRecv`, `sendViolations` |
| §6.7 | Reject PING on a nonzero stream with connection PROTOCOL_ERROR. | `streamIdViolations` |
| §6.7 | Reject a PING length other than eight with connection FRAME_SIZE_ERROR. | `structuralViolations` |
| §6.8 | Do not open new streams after receiving GOAWAY. | `sendViolations` |
| §6.8 | Reject GOAWAY with a nonzero stream identifier with connection PROTOCOL_ERROR. | `streamIdViolations` |
| §6.8 | Never increase the last stream identifier across sent GOAWAY frames. | `goawayLastViolations`, `sendViolations` |
| §6.8 | Even discarded HEADERS, PUSH_PROMISE and CONTINUATION update compression state; discarded DATA consumes connection credit. | `Conn.recvCommon`, `Conn.afterRecv`, `Conn.applyAccepted` |
| §6.9 | Accept flow-control-exempt frames unless resources cannot be assigned. | `resourceViolations`, `ReceiveAllowedAt` |
| §6.9 | Zero WINDOW_UPDATE increments cause stream PROTOCOL_ERROR, or connection PROTOCOL_ERROR on stream zero. | `windowUpdateViolations` |
| §6.9 | Do not reject WINDOW_UPDATE merely because a stream is half closed remote or closed. | `stateViolations`, `Conn.applyAccepted` |
| §6.9 | Account every flow-controlled frame against connection credit even on errored streams. | `Conn.recvCommon`, `Conn.afterRecv` |
| §6.9 | WINDOW_UPDATE length other than four causes connection FRAME_SIZE_ERROR. | `structuralViolations` |
| §6.9.1 | Do not send more DATA than either available window permits. | `fitsWindows`, `sendViolations` |
| §6.9.1 | Never let a send window exceed 2147483647; an overflowing update terminates the stream or connection with FLOW_CONTROL_ERROR. | `windowUpdateViolations`, `Conn.applyAccepted` |
| §6.9.2 | Adjust all maintained stream windows by an initial-window setting delta. | `initialWindowViolations`, `Conn.applyAccepted`, `Conn.afterRecv` |
| §6.9.2 | Track negative windows and send no new flow-controlled data until positive. | `Conn.sendStreamDelta`, `Conn.sendStreamBlocked`, `Conn.blockNegativeWindows`, `Conn.unblockPositiveWindow`, `fitsWindows` |
| §6.9.2 | An initial-window change overflowing any window causes connection FLOW_CONTROL_ERROR. | `initialWindowViolations` |
| §6.9.3 | Be prepared for DATA already in flight after reducing a receive window. | `Conn.localViews`, `receiveViolationsAt`, `Conn.localInitialWindowMax` |
| §6.10 | Without END_HEADERS, CONTINUATION must continue on the same stream; reject other frames with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §6.10 | CONTINUATION requires a nonzero identifier; reject zero with connection PROTOCOL_ERROR. | `streamIdViolations`, `sendViolations` |
| §6.10 | CONTINUATION requires an unfinished HEADERS, PUSH_PROMISE or CONTINUATION; reject violations with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §7 | Unknown error codes cause no special behavior. | `ErrorCode.ofNat`, `substitutes`, `Conn.afterRecv` |
| §8.4 | Servers reject any PUSH_PROMISE with connection PROTOCOL_ERROR. | `pushViolations` |

Three MUSTs constrain parts outside the framing layer. §5.2.2 is stated over
the connection's runs in `Http2Connection`; the other two in `Http2Layers` of
this package:

| RFC section | Requirement | Definition |
| --- | --- | --- |
| §5.2.2 | Read and process frames from the TCP receive buffer as soon as data is available. | `Http2.Conn.Run.Buffer`, `Http2.Conn.Run.Buffer.Available`, `Http2.Conn.Run.ReadsPromptly` |
| §5.5 | Negotiate an extension that changes existing elements or state before use; a negotiating setting's initial value leaves it disabled. | `Http2.Layers.ExtensionUsable`, `Http2.Layers.ExtensionDefined` |
| §6.8 | Safeguard persistently stored GOAWAY debug data from unauthorized access. | `Http2.Layers.DebugDataProtected` |

This file states the HTTP/2 framing rules of RFC 9113 in Lean. It is written
from the RFC text alone and imports no translation of any implementation, so
an implementation can be judged against it.

## Scope

Covered, each definition citing its section:

* §3.4  the connection preface (client magic, then SETTINGS; server SETTINGS
  first; an invalid preface is a connection error of type PROTOCOL_ERROR).
* §4.1  the 9-octet frame header: Length, Type, Flags, Reserved, Stream
  Identifier; reserved bit and unused flags (send 0, ignore on receipt);
  unknown frame types are ignored and discarded.
* §4.2  frame size: the SETTINGS_MAX_FRAME_SIZE limit, the per-type limits,
  frames too small for their mandatory fields, and which frame size errors
  are connection errors.
* §4.3, §4.3.1  field blocks: contiguity of HEADERS/PUSH_PROMISE and
  CONTINUATION, reassembly by concatenation, COMPRESSION_ERROR for a block
  that fails to decode, and the Dynamic Table Size Update that must open the
  first field block after an acknowledged reduction of
  SETTINGS_HEADER_TABLE_SIZE. The field blocks themselves are RFC 7541's,
  decoded and encoded by the rules of `rfc/hpack`.
* §5.4  error handling: connection errors and stream errors, which error must
  be reported when a frame breaks several rules, substitution of the generic
  codes PROTOCOL_ERROR and INTERNAL_ERROR, escalation of a stream error to a
  connection error, the frames emitted for each kind of error, and the ban on
  answering RST_STREAM with RST_STREAM.
* §5.5  unknown extension values are ignored; an extension frame inside a
  field block is a connection error of type PROTOCOL_ERROR.
* §6.1 to §6.10  every frame type: its exact payload layout, its flags, its
  stream identifier rule, its length rules, its padding rules, and its
  receive and send rules, including SETTINGS values (§6.5.2), SETTINGS
  processing and acknowledgement (§6.5.3), PING replies (§6.7), GOAWAY
  last-stream-identifier rules (§6.8), and flow-control window arithmetic and
  overflow (§6.9.1, §6.9.2, §6.9.3).
* §7  every error code, and the handling of unknown error codes.

Several §6 rules are stated in terms of stream states (for example "DATA on a
stream that is not open or half-closed (local)" in §6.1, "RST_STREAM on an
idle stream" in §6.4, "PUSH_PROMISE on a stream that is neither open nor
half-closed (local)" in §6.6). Every stack keeps stream states, so this file
also states:

* §5.1, §5.1.1  the stream states and the transition each sent or received
  frame causes (`Streams.onSend`, `Streams.onRecv`), the identifier rules
  (parity, identifiers only increase, the implicit closing of skipped idle
  streams, "an unexpected stream identifier" is a connection error of type
  PROTOCOL_ERROR), and the receive and send rules of each state.
* §5.1.2  the concurrency limit, and §8.4: a server treats any PUSH_PROMISE
  as a connection error.

## The connection as a state machine

The receive and send rules read one endpoint's connection state (`Conn`),
which starts at `Conn.init` (§3.4, §4.3.1, §5.1, §6.5.2, §6.9.2: idle streams,
initial settings, 4,096-octet dynamic tables, 65,535-octet windows) and
changes only by the steps of `Conn.Step`: the client magic arriving (§3.4), a
received frame with the response allowed by `ReceiveAllowed` and the error
frames allowed by `ResponseFrames`, a frame sent under `SendValid`, a signal
that the peer saw a stream close (§5.1), application delivery (§6.8), end of
input (§5.4.3, §6.5), and closing the connection (§5.4.1).
`Conn.Reachable` is the set of states reachable from the start. So:

* §3.4  the server reads the client magic before any frame; each endpoint's
  first received frame must be the peer's preface SETTINGS; each endpoint's
  first sent frame is its own.
* §4.3, §4.3.1  every completed field block, also on a stream that is reset,
  refused or discarded, is decompressed in the decoding context
  (`Conn.decoder`); a block that does not decode, or that does not open
  with the Dynamic Table Size Update due after an acknowledged reduction of
  SETTINGS_HEADER_TABLE_SIZE, is a connection error of type COMPRESSION_ERROR.
* §5.4.1  after a connection error, or after sending GOAWAY for an error
  condition, the connection is closed and nothing more is sent or received.
* §6.5.3, §6.7  the acknowledgement each received SETTINGS frame owes (after
  the preface, and immediately) and the PING replies, recorded on receipt and
  discharged when sent; this endpoint's own settings take effect for the
  peer as the peer may have processed them (acknowledged, or any prefix of
  the unacknowledged frames).
* §3.4, §4.3, §6.5.3, §6.7  over whole runs (`Conn.Run.Conforms`): every
  owed SETTINGS acknowledgement and PING reply is sent, PINGs counted per
  payload, and every field block finishes. The acknowledgement precedes any
  other frame once this endpoint's ongoing field block finishes.
* §6.8  the Last-Stream-ID rules, and the frames an endpoint may discard after
  sending GOAWAY.
* §6.9.1, §6.9.2  every window: the connection windows, and per stream the
  peer's (or this endpoint's) SETTINGS_INITIAL_WINDOW_SIZE plus the
  WINDOW_UPDATE increments minus the DATA octets, so a received WINDOW_UPDATE
  enlarges the window, a change of the initial size adjusts every stream
  window by the difference, and a new stream starts at the initial size.

## Left out, with reasons

* HTTP semantics of §8 (pseudo-header fields, malformed messages, field
  validity, CONNECT, server push request rules) except the §8.4 rule above.
  Reason: §8 is the HTTP mapping above the framing layer, outside the
  assigned sections.
* Persisting GOAWAY diagnostic data (§6.8). This wire model has no logging or
  persistent storage operation. An implementation that stores the opaque
  debug data must additionally safeguard it against unauthorized access;
  that requirement does not change which GOAWAY octets can be exchanged.
* Priority scheduling (§5.3 and RFC 7540 §5.3). Reason: RFC 9113 §5.3.2
  deprecates it; the PRIORITY frame and the HEADERS priority fields are fully
  specified here as wire fields, and RFC 9113 states no further rule about
  their values.
* SHOULD-level advice that has no observable wire rule (send GOAWAY before
  closing, give PING replies priority, avoid tiny WINDOW_UPDATE increments,
  use timers sparingly). Reason: these are recommendations, not MUST or MUST
  NOT rules. Where a SHOULD changes what a receiver may legally emit (for
  example GOAWAY "SHOULD" be sent before closing after a connection error),
  the allowed set states both choices.
* The clock behind two timing rules: SETTINGS_TIMEOUT after "a reasonable
  amount of time" (§6.5.3) and "more than a round-trip time" for extra
  RST_STREAM frames (§5.4.2). Reason: the framing layer has no clock. The
  rules themselves are stated: `Env.settingsAckOverdue` enables the allowed
  SETTINGS_TIMEOUT connection error, and `Env.rttSinceReset` enables the
  allowed further RST_STREAM on a stream already reset.
* Whether the receiver can assign resources to a frame (§6.9). Reason: it
  depends on the implementation's resources. It enters as
  `Env.resourcesExhausted`, which enables the allowed FLOW_CONTROL_ERROR.
* Which signals show that the peer has processed the frame that closed a
  stream (§5.1: "Endpoints MAY use other signals"; the RFC gives examples,
  not a list). Reason: the RFC leaves the set open. The endpoint's
  conclusion enters as the step `Event.peerSaw`, and the PROTOCOL_ERROR it
  then allows is stated.

## Readings where the RFC text is not explicit

* Reserved bits inside payloads (PUSH_PROMISE Promised Stream ID, GOAWAY
  Last-Stream-ID, WINDOW_UPDATE increment): RFC 9113 labels them "Reserved
  (1)" and states the reserved-bit rule only for the frame header (§4.1:
  unset when sending, ignored when receiving). This file applies the same
  rule to them: the decoder ignores them, the encoder writes 0.
* A frame size error on a DATA frame (Pad Length field missing) is a stream
  error: §4.2 lists the frames whose size errors are connection errors
  (field-block frames, SETTINGS, stream 0) and DATA on a nonzero stream is
  not among them.
* §5.4: "The first stream error reported for a given stream prevents any
  other errors on that stream from being reported", and §5.4.2: "A
  RST_STREAM is the last frame that an endpoint can send on a stream." So
  once this endpoint has sent RST_STREAM on a stream, no stream error may be
  reported on it, including the STREAM_CLOSED error §6.1 requires for DATA,
  unless more than a round-trip time has passed (§5.4.2: it "MAY send
  additional RST_STREAM frames if it receives frames on a closed stream after
  more than a round-trip time"); then the stream error is allowed, not
  required.
* §5.1.1 calls "an unexpected stream identifier" a connection error of type
  PROTOCOL_ERROR in the paragraph on opening streams with HEADERS and
  reserving them with PUSH_PROMISE. This file applies it to a HEADERS frame
  on a stream that was skipped (never opened, and below an identifier its
  initiator has used) and to a Promised Stream ID that is not idle.
* A stream the peer reset is known to the peer to be closed: the RST_STREAM
  is the peer's own frame and the last it may send on the stream (§5.4.2),
  so the §5.1 PROTOCOL_ERROR for later frames applies at once.
* §6.5.3 "the recipient MUST immediately emit a SETTINGS frame with the ACK
  flag set": once its preface is sent and no field block of its own is in
  progress (§4.3 requires those frames to be contiguous), an endpoint that
  owes a SETTINGS acknowledgement sends nothing else first.
* §4.2 limits every frame by SETTINGS_MAX_FRAME_SIZE, including frames of
  unknown type.
* §6.4: "RST_STREAM frames MUST NOT be sent for a stream in the "idle"
  state." A stream error on a stream that is still idle after the frame (a
  PRIORITY frame whose length is not 5, which §6.3 makes a stream error; a
  frame of unknown type longer than SETTINGS_MAX_FRAME_SIZE; a PRIORITY frame
  the receiver cannot assign resources to) therefore cannot be sent as
  RST_STREAM. The error must still be reported, and §5.4.1 lets "an endpoint
  ... treat a stream error as a connection error", so the allowed response is
  a connection error with that code.
* §6.8: "After sending a GOAWAY frame, the sender can discard frames for
  streams initiated by the receiver with identifiers higher than the
  identified last stream." The stream is the frame's stream identifier. A
  discarded frame does not open an active stream and its stream-state rules
  do not apply. Identifier allocation and promise reservations are retained.
  The connection-level rules still apply, since "any frames that
  alter connection state cannot be completely ignored": frame size, field
  block contiguity, stream identifier, payload layout, preface, and field
  compression (its block is decompressed), and a discarded DATA frame counts
  against the connection window.
* §5.4.1: "After sending the GOAWAY frame for an error condition, the
  endpoint MUST close the TCP connection." A GOAWAY whose error code is not
  NO_ERROR is sent for an error condition, so it closes the connection.
* §6.8 distinguishes framing reception from passing data to a higher layer.
  `Event.process` records that delivery, and is possible only for a stream
  with accepted DATA, a complete field block, or an actually decoded field
  prefix (RFC 7541 §3.1). Sending response HEADERS or
  DATA also records action on the peer's stream. PRIORITY, unknown frames,
  and compression-only processing do not count as application processing.
* §4.3.1 "reduces the maximum below the current size of the dynamic table":
  the current size is the size the encoder last declared with a Dynamic
  Table Size Update (4,096 at the start), in the sense of §4.3.1 "The HPACK
  encoder at that endpoint can set the dynamic table to any size up to the
  maximum value set by the decoder".
* §6.5.3: while SETTINGS frames this endpoint sent are unacknowledged, the
  peer may hold the settings after a prefix of them. Each accepted frame
  must satisfy one entire snapshot, and later frames cannot return to a
  prefix that prior observations ruled out. Error reports must be justified
  across the possible snapshots, respecting in-flight data (§6.9.3).
  The DATA sender checks overflow against its own send windows. The receiver
  cannot infer those windows from received DATA because more DATA can be in
  flight (§6.9.1).
* §6.9.1, §6.9.2: an endpoint keeps a send window on a stream in open,
  half-closed (remote) or reserved (local) (the states it may send DATA in,
  now or after opening it); a WINDOW_UPDATE or SETTINGS change that takes
  such a window above 2^31-1 is an error. A stream in half-closed (local) or
  closed has no send window to overflow.
* §6.9.2: a window that a SETTINGS_INITIAL_WINDOW_SIZE change made negative
  stays blocked "until it receives WINDOW_UPDATE frames that cause the
  flow-control window to become positive". An increase in
  SETTINGS_INITIAL_WINDOW_SIZE adjusts the same window but does not end the
  block: the text names WINDOW_UPDATE frames. Empty END_STREAM remains
  allowed (§6.9.1).
* The frames that report an error (RST_STREAM, GOAWAY) obey the ordering
  rules of the other frames: they go out after the preface (§3.4), outside a
  field block of this endpoint (§4.3), and after any owed SETTINGS
  acknowledgement (§6.5.3, "immediately"). When those are outstanding, the
  endpoint sends them first, in the same response, so the error is still
  reported as the RFC requires (RST_STREAM for a stream error, §5.4.2; GOAWAY
  for a connection window overflow, §6.9.1).
* §6.4 "After receiving a RST_STREAM on a stream, the receiver MUST NOT send
  additional frames for that stream, except for PRIORITY" overrides the stream
  errors other rules require on that stream (for example §6.1 STREAM_CLOSED
  for DATA): they cannot be sent, so they are allowed, not required, and §5.4.1
  still lets the endpoint treat them as connection errors.
-/

namespace Http2

/-! ## Octets and integers (§2.2: network byte order, unsigned) -/

/-- An octet string. -/
abbrev Bytes := List UInt8

/- RFC 9113 §2.2, verbatim:

   All numeric values are in network byte order.  Values are unsigned
   unless otherwise indicated.  Literal values are provided in decimal
   or hexadecimal as appropriate.  Hexadecimal literals are prefixed
   with "0x" to distinguish them from decimal literals.
-/

/-- §2.2: the unsigned value of an octet string in network byte order (most
significant octet first). -/
def beNat (bs : Bytes) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- §2.2: the `k`-octet network byte order encoding of `n` modulo `256 ^ k`
(only meaningful when `n < 256 ^ k`). -/
def beBytes (n : Nat) : Nat → Bytes
  | 0 => []
  | k + 1 => UInt8.ofNat (n / 256 ^ k) :: beBytes n k

/-- Bit `i` (0 = least significant) of `n`. -/
def bit (n i : Nat) : Bool := (n / 2 ^ i) % 2 == 1

/-! ## Limits -/

/- RFC 9113 §5.1.1, verbatim:

   Streams are identified by an unsigned 31-bit integer.  Streams
   initiated by a client MUST use odd-numbered stream identifiers; those
   initiated by the server MUST use even-numbered stream identifiers.  A
   stream identifier of zero (0x00) is used for connection control
   messages; the stream identifier of zero cannot be used to establish a
   new stream.
-/

/-- §5.1.1: stream identifiers are unsigned 31-bit integers. -/
def maxStreamId : Nat := 2 ^ 31 - 1

/- RFC 9113 §6.9.1, verbatim:

   A sender MUST NOT allow a flow-control window to exceed 2^31-1
   octets.  If a sender receives a WINDOW_UPDATE that causes a flow-
   control window to exceed this maximum, it MUST terminate either the
   stream or the connection, as appropriate.  For streams, the sender
   sends a RST_STREAM with an error code of FLOW_CONTROL_ERROR; for the
   connection, a GOAWAY frame with an error code of FLOW_CONTROL_ERROR
   is sent.
-/

/-- §6.9.1: a flow-control window may not exceed 2^31-1 octets; also the
largest WINDOW_UPDATE increment (§6.9) and SETTINGS_INITIAL_WINDOW_SIZE value
(§6.5.2). -/
def maxWindow : Nat := 2 ^ 31 - 1

/- RFC 9113 §4.2, verbatim:

   The size of a frame payload is limited by the maximum size that a
   receiver advertises in the SETTINGS_MAX_FRAME_SIZE setting.  This
   setting can have any value between 2^14 (16,384) and 2^24-1
   (16,777,215) octets, inclusive.
-/

/-- §4.2, §6.5.2: the initial and smallest value of SETTINGS_MAX_FRAME_SIZE. -/
def minMaxFrameSize : Nat := 2 ^ 14

/- RFC 9113 §6.5.2, verbatim:

      The initial value is 2^14 (16,384) octets.  The value advertised
      by an endpoint MUST be between this initial value and the maximum
      allowed frame size (2^24-1 or 16,777,215 octets), inclusive.
      Values outside this range MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §4.2, §6.5.2: the largest value of SETTINGS_MAX_FRAME_SIZE. -/
def maxMaxFrameSize : Nat := 2 ^ 24 - 1

/- RFC 9113 §6.9.2, verbatim:

   When an HTTP/2 connection is first established, new streams are
   created with an initial flow-control window size of 65,535 octets.
   The connection flow-control window is also 65,535 octets.  Both
   endpoints can adjust the initial window size for new streams by
   including a value for SETTINGS_INITIAL_WINDOW_SIZE in the SETTINGS
   frame.  The connection flow-control window can only be changed using
   WINDOW_UPDATE frames.
-/

/-- §6.9.2, §6.5.2: initial stream and connection window, 65,535 octets. -/
def defaultWindow : Nat := 65535

/- RFC 9113 §4.3.1, verbatim:

   The dynamic table has a maximum size that is set by an HPACK decoder.
   An endpoint communicates the size chosen by its HPACK decoder context
   using the SETTINGS_HEADER_TABLE_SIZE setting; see Section 6.5.2.
   When a connection is established, the dynamic table size for the
   HPACK decoder and encoder at both endpoints starts at 4,096 bytes,
   the initial value of the SETTINGS_HEADER_TABLE_SIZE setting.
-/
/- RFC 9113 §6.5.2, verbatim:

   SETTINGS_HEADER_TABLE_SIZE (0x01):  This setting allows the sender to
      inform the remote endpoint of the maximum size of the compression
      table used to decode field blocks, in units of octets.  The
      encoder can select any size equal to or less than this value by
      using signaling specific to the compression format inside a field
      block (see [COMPRESSION]).  The initial value is 4,096 octets.
-/

/-- §4.3.1, §6.5.2: initial SETTINGS_HEADER_TABLE_SIZE, 4,096 octets. -/
def defaultHeaderTableSize : Nat := 4096

/-! ## Endpoints and stream identifiers -/

/- RFC 9113 §2.2, verbatim:

   client:  The endpoint that initiates an HTTP/2 connection.  Clients
      send HTTP requests and receive HTTP responses.

   server:  The endpoint that accepts an HTTP/2 connection.  Servers
      receive HTTP requests and send HTTP responses.
-/

/-- §2.2: the client initiates the connection; the server accepts it. -/
inductive Role where
  | client
  | server
  deriving DecidableEq, Repr

/-- The other endpoint. -/
def Role.peer : Role → Role
  | .client => .server
  | .server => .client

/- RFC 9113 §5.1.1, verbatim:

   Streams are identified by an unsigned 31-bit integer.  Streams
   initiated by a client MUST use odd-numbered stream identifiers; those
   initiated by the server MUST use even-numbered stream identifiers.  A
   stream identifier of zero (0x00) is used for connection control
   messages; the stream identifier of zero cannot be used to establish a
   new stream.
-/

/-- §5.1.1: streams initiated by a client use odd identifiers, streams
initiated by a server even identifiers; identifier 0 is never a stream. -/
def Role.initiates (r : Role) (id : Nat) : Bool :=
  id != 0 && id ≤ maxStreamId &&
    (match r with
     | .client => id % 2 == 1
     | .server => id % 2 == 0)

/-! ## Error codes (§7) -/

/- RFC 9113 §7, verbatim:

   Error codes are 32-bit fields that are used in RST_STREAM and GOAWAY
   frames to convey the reasons for the stream or connection error.
-/

/-- §7: the error codes, which share one 32-bit code space. `unknown` holds a
code that this document does not define (its value is outside 0x00..0x0d). -/
inductive ErrorCode where
  /-- 0x00: not the result of an error, for example graceful shutdown. -/
  | noError
  /-- 0x01: unspecific protocol error. -/
  | protocolError
  /-- 0x02: unexpected internal error. -/
  | internalError
  /-- 0x03: the peer violated the flow-control protocol. -/
  | flowControlError
  /-- 0x04: a SETTINGS frame was not acknowledged in time (§6.5.3). -/
  | settingsTimeout
  /-- 0x05: a frame was received after a stream was half-closed. -/
  | streamClosed
  /-- 0x06: a frame had an invalid size. -/
  | frameSizeError
  /-- 0x07: the stream was refused before any application processing. -/
  | refusedStream
  /-- 0x08: the stream is no longer needed. -/
  | cancel
  /-- 0x09: the field section compression context cannot be maintained. -/
  | compressionError
  /-- 0x0a: the connection for a CONNECT request was reset or closed. -/
  | connectError
  /-- 0x0b: the peer may be generating excessive load. -/
  | enhanceYourCalm
  /-- 0x0c: the transport does not meet minimum security requirements. -/
  | inadequateSecurity
  /-- 0x0d: HTTP/1.1 must be used instead of HTTP/2. -/
  | http11Required
  /-- Any other 32-bit value. -/
  | unknown (code : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 §7, verbatim:

   The following error codes are defined:

   NO_ERROR (0x00):  The associated condition is not a result of an
      error.  For example, a GOAWAY might include this code to indicate
      graceful shutdown of a connection.

   PROTOCOL_ERROR (0x01):  The endpoint detected an unspecific protocol
      error.  This error is for use when a more specific error code is
      not available.

   INTERNAL_ERROR (0x02):  The endpoint encountered an unexpected
      internal error.

   FLOW_CONTROL_ERROR (0x03):  The endpoint detected that its peer
      violated the flow-control protocol.

   SETTINGS_TIMEOUT (0x04):  The endpoint sent a SETTINGS frame but did
      not receive a response in a timely manner.  See Section 6.5.3
      ("Settings Synchronization").

   STREAM_CLOSED (0x05):  The endpoint received a frame after a stream
      was half-closed.

   FRAME_SIZE_ERROR (0x06):  The endpoint received a frame with an
      invalid size.

   REFUSED_STREAM (0x07):  The endpoint refused the stream prior to
      performing any application processing (see Section 8.7 for
      details).

   CANCEL (0x08):  The endpoint uses this error code to indicate that
      the stream is no longer needed.

   COMPRESSION_ERROR (0x09):  The endpoint is unable to maintain the
      field section compression context for the connection.

   CONNECT_ERROR (0x0a):  The connection established in response to a
      CONNECT request (Section 8.5) was reset or abnormally closed.

   ENHANCE_YOUR_CALM (0x0b):  The endpoint detected that its peer is
      exhibiting a behavior that might be generating excessive load.

   INADEQUATE_SECURITY (0x0c):  The underlying transport has properties
      that do not meet minimum security requirements (see Section 9.2).

   HTTP_1_1_REQUIRED (0x0d):  The endpoint requires that HTTP/1.1 be
      used instead of HTTP/2.
-/

/-- §7: the 32-bit wire value of each error code. -/
def ErrorCode.toNat : ErrorCode → Nat
  | .noError => 0x00
  | .protocolError => 0x01
  | .internalError => 0x02
  | .flowControlError => 0x03
  | .settingsTimeout => 0x04
  | .streamClosed => 0x05
  | .frameSizeError => 0x06
  | .refusedStream => 0x07
  | .cancel => 0x08
  | .compressionError => 0x09
  | .connectError => 0x0a
  | .enhanceYourCalm => 0x0b
  | .inadequateSecurity => 0x0c
  | .http11Required => 0x0d
  | .unknown c => c

/-- §7: the meaning of a 32-bit wire value. -/
def ErrorCode.ofNat : Nat → ErrorCode
  | 0x00 => .noError
  | 0x01 => .protocolError
  | 0x02 => .internalError
  | 0x03 => .flowControlError
  | 0x04 => .settingsTimeout
  | 0x05 => .streamClosed
  | 0x06 => .frameSizeError
  | 0x07 => .refusedStream
  | 0x08 => .cancel
  | 0x09 => .compressionError
  | 0x0a => .connectError
  | 0x0b => .enhanceYourCalm
  | 0x0c => .inadequateSecurity
  | 0x0d => .http11Required
  | c => .unknown c

/-- An error code that can be sent: a 32-bit field (§7), and `unknown` only
for values this document does not define. -/
def ErrorCode.valid : ErrorCode → Bool
  | .unknown c => 0x0d < c && c < 2 ^ 32
  | _ => true

/- RFC 9113 §7, verbatim:

   Unknown or unsupported error codes MUST NOT trigger any special
   behavior.  These MAY be treated by an implementation as being
   equivalent to INTERNAL_ERROR.
-/

/-- §7: "Unknown or unsupported error codes MUST NOT trigger any special
behavior. These MAY be treated by an implementation as being equivalent to
INTERNAL_ERROR." `TreatedAs received meaning` holds for each meaning a
receiver may give a received code. -/
def ErrorCode.TreatedAs (received meaning : ErrorCode) : Prop :=
  meaning = received ∨
    (∃ c, received = .unknown c) ∧ meaning = .internalError

/-! ## Frame types and flags (§4.1, §6) -/

/- RFC 9113 §6, verbatim:

   This specification defines a number of frame types, each identified
   by a unique 8-bit type code.  Each frame type serves a distinct
   purpose in the establishment and management of either the connection
   as a whole or individual streams.
-/

/-- §6: the frame types this document defines, by their 8-bit type code;
`unknown` is any other type code (§4.1, §5.5). -/
inductive FrameType where
  | data
  | headers
  | priority
  | rstStream
  | settings
  | pushPromise
  | ping
  | goaway
  | windowUpdate
  | continuation
  | unknown (code : Nat)
  deriving DecidableEq, Repr

/-- §6.1 to §6.10: type codes 0x00 to 0x09. -/
def FrameType.toNat : FrameType → Nat
  | .data => 0x00
  | .headers => 0x01
  | .priority => 0x02
  | .rstStream => 0x03
  | .settings => 0x04
  | .pushPromise => 0x05
  | .ping => 0x06
  | .goaway => 0x07
  | .windowUpdate => 0x08
  | .continuation => 0x09
  | .unknown c => c

/- RFC 9113 §4.1, verbatim:

   Type:  The 8-bit type of the frame.  The frame type determines the
      format and semantics of the frame.  Frames defined in this
      document are listed in Section 6.  Implementations MUST ignore and
      discard frames of unknown types.
-/

/-- The type named by an 8-bit type code. -/
def FrameType.ofNat : Nat → FrameType
  | 0x00 => .data
  | 0x01 => .headers
  | 0x02 => .priority
  | 0x03 => .rstStream
  | 0x04 => .settings
  | 0x05 => .pushPromise
  | 0x06 => .ping
  | 0x07 => .goaway
  | 0x08 => .windowUpdate
  | 0x09 => .continuation
  | c => .unknown c

/-- §6.1, §6.2: END_STREAM (0x01), bit 0. -/
def flagEndStream : Nat := 0x01
/-- §6.5, §6.7: ACK (0x01), bit 0. -/
def flagAck : Nat := 0x01
/-- §6.2, §6.6, §6.10: END_HEADERS (0x04), bit 2. -/
def flagEndHeaders : Nat := 0x04
/-- §6.1, §6.2, §6.6: PADDED (0x08), bit 3. -/
def flagPadded : Nat := 0x08
/-- §6.2: PRIORITY (0x20), bit 5. -/
def flagPriority : Nat := 0x20

/- RFC 9113 §4.1, verbatim:

      Flags are assigned semantics specific to the indicated frame type.
      Unused flags are those that have no defined semantics for a
      particular frame type.  Unused flags MUST be ignored on receipt
      and MUST be left unset (0x00) when sending.
-/

/-- §4.1, §6: the flags each defined frame type gives meaning to. Every other
flag bit is unused for that type. `none` for unknown types, whose flags have
semantics this document does not know. -/
def FrameType.definedFlags : FrameType → Option Nat
  | .data => some (flagPadded + flagEndStream)
  | .headers => some (flagPriority + flagPadded + flagEndHeaders + flagEndStream)
  | .priority => some 0
  | .rstStream => some 0
  | .settings => some flagAck
  | .pushPromise => some (flagPadded + flagEndHeaders)
  | .ping => some flagAck
  | .goaway => some 0
  | .windowUpdate => some 0
  | .continuation => some flagEndHeaders
  | .unknown _ => none

/-! ## Frame header (§4.1) -/

/- RFC 9113 §4.1, verbatim:

   All frames begin with a fixed 9-octet header followed by a variable-
   length frame payload.
-/

/-- §4.1: the fixed 9-octet frame header, field by field. -/
structure FrameHeader where
  /-- Payload length, unsigned 24-bit, not counting the 9 header octets. -/
  length : Nat
  /-- 8-bit frame type. -/
  type : Nat
  /-- 8-bit flags. -/
  flags : Nat
  /-- The reserved bit. -/
  reserved : Bool
  /-- Unsigned 31-bit stream identifier. -/
  streamId : Nat
  deriving DecidableEq, Repr

/-- §4.1: field widths. -/
def FrameHeader.inRange (h : FrameHeader) : Bool :=
  h.length < 2 ^ 24 && h.type < 256 && h.flags < 256 && h.streamId ≤ maxStreamId

/- RFC 9113 §4.1, verbatim:

   Length:  The length of the frame payload expressed as an unsigned
      24-bit integer in units of octets.  Values greater than 2^14
      (16,384) MUST NOT be sent unless the receiver has set a larger
      value for SETTINGS_MAX_FRAME_SIZE.

   Type:  The 8-bit type of the frame.  The frame type determines the
      format and semantics of the frame.  Frames defined in this
      document are listed in Section 6.  Implementations MUST ignore and
      discard frames of unknown types.

   Flags:  An 8-bit field reserved for boolean flags specific to the
      frame type.

   Reserved:  A reserved 1-bit field.  The semantics of this bit are
      undefined, and the bit MUST remain unset (0x00) when sending and
      MUST be ignored when receiving.

   Stream Identifier:  A stream identifier (see Section 5.1.1) expressed
      as an unsigned 31-bit integer.  The value 0x00 is reserved for
      frames that are associated with the connection as a whole as
      opposed to an individual stream.
-/

/-- §4.1: read the 9-octet header. Every 9-octet string is a header; the
reserved bit is the top bit of the stream identifier octets. `none` means
fewer than 9 octets are available. -/
def parseHeader : Bytes → Option (FrameHeader × Bytes)
  | l0 :: l1 :: l2 :: t :: f :: s0 :: s1 :: s2 :: s3 :: rest =>
    some ({ length := beNat [l0, l1, l2]
            type := t.toNat
            flags := f.toNat
            reserved := s0.toNat ≥ 128
            streamId := beNat [s0, s1, s2, s3] % 2 ^ 31 }, rest)
  | _ => none

/-- §4.1: write the 9-octet header. -/
def encodeHeader (h : FrameHeader) : Bytes :=
  beBytes h.length 3 ++ [UInt8.ofNat h.type, UInt8.ofNat h.flags] ++
    beBytes ((if h.reserved then 2 ^ 31 else 0) + h.streamId) 4

/-- §4.1: split one frame off the front of the octet stream: its header, its
payload of exactly `length` octets, and the remaining octets. `none` means
the frame is not complete yet (this is not an error). -/
def splitFrame (bs : Bytes) : Option (FrameHeader × Bytes × Bytes) :=
  match parseHeader bs with
  | none => none
  | some (h, rest) =>
    if h.length ≤ rest.length then some (h, rest.take h.length, rest.drop h.length)
    else none

/- RFC 9113 §4.1, verbatim:

   Length:  The length of the frame payload expressed as an unsigned
      24-bit integer in units of octets.  Values greater than 2^14
      (16,384) MUST NOT be sent unless the receiver has set a larger
      value for SETTINGS_MAX_FRAME_SIZE.
-/

/-- §4.1: a header as a sender may write it: field widths respected, the
reserved bit unset, and, for a defined frame type, every unused flag unset.
`peerMaxFrameSize` is the receiver's SETTINGS_MAX_FRAME_SIZE (§4.1: "Values
greater than 2^14 (16,384) MUST NOT be sent unless the receiver has set a
larger value for SETTINGS_MAX_FRAME_SIZE"). -/
def FrameHeader.sendValid (peerMaxFrameSize : Nat) (h : FrameHeader) : Bool :=
  h.inRange && !h.reserved && h.length ≤ peerMaxFrameSize &&
    (match (FrameType.ofNat h.type).definedFlags with
     | some defined => Nat.land h.flags (255 - defined) == 0
     | none => true)

/-! ## Frame payloads (§6) -/

/- RFC 9113 §6.3, verbatim:

   Exclusive:  A single-bit flag.

   Stream Dependency:  A 31-bit stream identifier.

   Weight:  An unsigned 8-bit integer.
-/

/-- §6.2, §6.3: the (deprecated) priority fields: Exclusive (1 bit), Stream
Dependency (31 bits), Weight (unsigned 8 bits). RFC 9113 states no rule on
their values beyond their widths (§5.3.2). -/
structure Priority where
  exclusive : Bool
  dependency : Nat
  weight : Nat
  deriving DecidableEq, Repr

/- RFC 9113 §6.5.1, verbatim:

   The frame payload of a SETTINGS frame consists of zero or more
   settings, each consisting of an unsigned 16-bit setting identifier
   and an unsigned 32-bit value.
-/

/-- §6.5.1: one setting: a 16-bit identifier and a 32-bit value. -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

/- RFC 9113 §6.5.2, verbatim:

   The following settings are defined:

   SETTINGS_HEADER_TABLE_SIZE (0x01):  This setting allows the sender to
      inform the remote endpoint of the maximum size of the compression
      table used to decode field blocks, in units of octets.  The
      encoder can select any size equal to or less than this value by
      using signaling specific to the compression format inside a field
      block (see [COMPRESSION]).  The initial value is 4,096 octets.

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.

   SETTINGS_MAX_CONCURRENT_STREAMS (0x03):  This setting indicates the
      maximum number of concurrent streams that the sender will allow.
      This limit is directional: it applies to the number of streams
      that the sender permits the receiver to create.  Initially, there
      is no limit to this value.  It is recommended that this value be
      no smaller than 100, so as to not unnecessarily limit parallelism.

   SETTINGS_INITIAL_WINDOW_SIZE (0x04):  This setting indicates the
      sender's initial window size (in units of octets) for stream-level
      flow control.  The initial value is 2^16-1 (65,535) octets.

   SETTINGS_MAX_FRAME_SIZE (0x05):  This setting indicates the size of
      the largest frame payload that the sender is willing to receive,
      in units of octets.

   SETTINGS_MAX_HEADER_LIST_SIZE (0x06):  This advisory setting informs
      a peer of the maximum field section size that the sender is
      prepared to accept, in units of octets.  The value is based on the
      uncompressed size of field lines, including the length of the name
      and value in units of octets plus an overhead of 32 octets for
      each field line.

   An endpoint that receives a SETTINGS frame with any unknown or
   unsupported identifier MUST ignore that setting.
-/

/-- §6.5.2: the defined setting identifiers; `unknown` for any other. -/
inductive SettingId where
  | headerTableSize
  | enablePush
  | maxConcurrentStreams
  | initialWindowSize
  | maxFrameSize
  | maxHeaderListSize
  | unknown (id : Nat)
  deriving DecidableEq, Repr

/-- §6.5.2: identifier codes 0x01 to 0x06. -/
def SettingId.ofNat : Nat → SettingId
  | 0x01 => .headerTableSize
  | 0x02 => .enablePush
  | 0x03 => .maxConcurrentStreams
  | 0x04 => .initialWindowSize
  | 0x05 => .maxFrameSize
  | 0x06 => .maxHeaderListSize
  | n => .unknown n

/-- The meaning of a frame. This is what a receiver decodes and what a sender
encodes. Padding is kept as the list of padding octets: `some p` exactly when
the PADDED flag is set, with Pad Length = `p.length`. The reserved bits and
unused flags are not part of the meaning (§4.1: ignored on receipt). -/
inductive Frame where
  /-- §6.1 DATA (type 0x00). -/
  | data (streamId : Nat) (endStream : Bool) (padding : Option Bytes) (data : Bytes)
  /-- §6.2 HEADERS (type 0x01). `priority` is present exactly when the
  PRIORITY flag is set. -/
  | headers (streamId : Nat) (endStream endHeaders : Bool) (padding : Option Bytes)
      (priority : Option Priority) (fragment : Bytes)
  /-- §6.3 PRIORITY (type 0x02). -/
  | priority (streamId : Nat) (spec : Priority)
  /-- §6.4 RST_STREAM (type 0x03). -/
  | rstStream (streamId : Nat) (code : ErrorCode)
  /-- §6.5 SETTINGS (type 0x04), always on stream 0. -/
  | settings (ack : Bool) (params : List Setting)
  /-- §6.6 PUSH_PROMISE (type 0x05). -/
  | pushPromise (streamId : Nat) (endHeaders : Bool) (padding : Option Bytes)
      (promisedId : Nat) (fragment : Bytes)
  /-- §6.7 PING (type 0x06), always on stream 0. -/
  | ping (ack : Bool) (opaqueData : Bytes)
  /-- §6.8 GOAWAY (type 0x07), always on stream 0. -/
  | goaway (lastStreamId : Nat) (code : ErrorCode) (debugData : Bytes)
  /-- §6.9 WINDOW_UPDATE (type 0x08); stream 0 means the connection. -/
  | windowUpdate (streamId : Nat) (increment : Nat)
  /-- §6.10 CONTINUATION (type 0x09). -/
  | continuation (streamId : Nat) (endHeaders : Bool) (fragment : Bytes)
  /-- §4.1, §5.5: a frame of a type this document does not define. It is
  ignored and discarded on receipt. -/
  | unknown (type : Nat) (flags : Nat) (streamId : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-- The frame type of a frame. -/
def Frame.frameType : Frame → FrameType
  | .data .. => .data
  | .headers .. => .headers
  | .priority .. => .priority
  | .rstStream .. => .rstStream
  | .settings .. => .settings
  | .pushPromise .. => .pushPromise
  | .ping .. => .ping
  | .goaway .. => .goaway
  | .windowUpdate .. => .windowUpdate
  | .continuation .. => .continuation
  | .unknown t .. => .unknown t

/-- The stream identifier in the frame header. SETTINGS (§6.5), PING (§6.7)
and GOAWAY (§6.8) always carry 0. -/
def Frame.streamId : Frame → Nat
  | .data s .. => s
  | .headers s .. => s
  | .priority s .. => s
  | .rstStream s .. => s
  | .settings .. => 0
  | .pushPromise s .. => s
  | .ping .. => 0
  | .goaway .. => 0
  | .windowUpdate s .. => s
  | .continuation s .. => s
  | .unknown _ _ s _ => s

/-! ### Encoding (§6) -/

/-- §6.1, §6.2, §6.6: the Pad Length field, present when PADDED is set. -/
def padPrefix : Option Bytes → Bytes
  | none => []
  | some p => [UInt8.ofNat p.length]

/-- §6.1, §6.2, §6.6: the Padding octets. -/
def padSuffix : Option Bytes → Bytes
  | none => []
  | some p => p

/-- §6.2, §6.3: Exclusive bit, 31-bit Stream Dependency, 8-bit Weight. -/
def encodePriority (p : Priority) : Bytes :=
  beBytes ((if p.exclusive then 2 ^ 31 else 0) + p.dependency) 4 ++ [UInt8.ofNat p.weight]

/-- A flag value when `b` holds. -/
def flagIf (b : Bool) (f : Nat) : Nat := if b then f else 0

/-- The flags field a sender writes: the frame's defined flags, all unused
flags unset (§4.1). -/
def Frame.flagBits : Frame → Nat
  | .data _ es pad _ => flagIf pad.isSome flagPadded + flagIf es flagEndStream
  | .headers _ es eh pad pri _ =>
    flagIf pri.isSome flagPriority + flagIf pad.isSome flagPadded +
      flagIf eh flagEndHeaders + flagIf es flagEndStream
  | .priority .. => 0
  | .rstStream .. => 0
  | .settings ack _ => flagIf ack flagAck
  | .pushPromise _ eh pad _ _ => flagIf pad.isSome flagPadded + flagIf eh flagEndHeaders
  | .ping ack _ => flagIf ack flagAck
  | .goaway .. => 0
  | .windowUpdate .. => 0
  | .continuation _ eh _ => flagIf eh flagEndHeaders
  | .unknown _ f _ _ => f

/- RFC 9113 §6.1, verbatim:

   Pad Length:  An 8-bit field containing the length of the frame
      padding in units of octets.  This field is conditional and is only
      present if the PADDED flag is set.

   Data:  Application data.  The amount of data is the remainder of the
      frame payload after subtracting the length of the other fields
      that are present.

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §6.1 to §6.10: the payload layout of each frame type (Figures 3 to 12).
Reserved bits in the payload are written as 0. -/
def Frame.payload : Frame → Bytes
  | .data _ _ pad d => padPrefix pad ++ d ++ padSuffix pad
  | .headers _ _ _ pad pri frag =>
    padPrefix pad ++ (match pri with | some p => encodePriority p | none => []) ++ frag ++
      padSuffix pad
  | .priority _ p => encodePriority p
  | .rstStream _ c => beBytes c.toNat 4
  | .settings _ ps => ps.flatMap (fun p => beBytes p.id 2 ++ beBytes p.value 4)
  | .pushPromise _ _ pad promised frag =>
    padPrefix pad ++ beBytes promised 4 ++ frag ++ padSuffix pad
  | .ping _ d => d
  | .goaway last c dbg => beBytes last 4 ++ beBytes c.toNat 4 ++ dbg
  | .windowUpdate _ inc => beBytes inc 4
  | .continuation _ _ frag => frag
  | .unknown _ _ _ p => p

/-- §4.1: the header a sender writes for a frame. -/
def Frame.header (f : Frame) : FrameHeader :=
  { length := f.payload.length
    type := f.frameType.toNat
    flags := f.flagBits
    reserved := false
    streamId := f.streamId }

/- RFC 9113 §4.1, verbatim:

   The structure and content of the frame payload are dependent entirely
   on the frame type.
-/

/-- §4.1, §6: the octets of a frame on the wire. The choices a sender has
(whether and how much to pad, whether to include priority fields, how to
split a field block, the PING data, the GOAWAY debug data) are all fields of
`Frame`. A frame an endpoint sends on its own is `encode f` for some `f`
with `SendValid` (see `Emits`); the RST_STREAM or GOAWAY that reports an
error in a received frame is given by `ResponseFrames`. -/
def encode (f : Frame) : Bytes := encodeHeader f.header ++ f.payload

/-! ## Errors and rules (§5.4) -/

/- RFC 9113 §5.4, verbatim:

   HTTP/2 framing permits two classes of errors:
-/

/-- §5.4: a connection error affects the whole connection; a stream error
affects one stream. -/
inductive Scope where
  | connection
  | stream (id : Nat)
  deriving DecidableEq, Repr

/-- The receive rules, one constructor per rule, with its section. -/
inductive Rule where
  /-- §4.2: the frame exceeds the receiver's SETTINGS_MAX_FRAME_SIZE. -/
  | exceedsMaxFrameSize
/- RFC 9113 §4.2, verbatim:

   An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any
   limit defined for the frame type, or is too small to contain
   mandatory frame data.  A frame size error in a frame that could alter
   the state of the entire connection MUST be treated as a connection
   error (Section 5.4.1); this includes any frame carrying a field block
   (Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a
   SETTINGS frame, and any frame with a stream identifier of 0.
-/

  /-- §4.2, §6.1, §6.2, §6.6: PADDED is set but the payload has no room for
  the Pad Length field. -/
  | padLengthMissing
/- RFC 9113 §6.1, verbatim:

   The total number of padding octets is determined by the value of the
   Pad Length field.  If the length of the padding is the length of the
   frame payload or greater, the recipient MUST treat this as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.2, verbatim:

   The total number of padding octets is determined by the value of the
   Pad Length field.  If the length of the padding is the length of the
   frame payload or greater, the recipient MUST treat this as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.6, verbatim:

   The total number of padding octets is determined by the value of the
   Pad Length field.  If the length of the padding is the length of the
   frame payload or greater, the recipient MUST treat this as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.1, §6.2, §6.6: "If the length of the padding is the length of the
  frame payload or greater, the recipient MUST treat this as a connection
  error of type PROTOCOL_ERROR." -/
  | padTooLong
  /-- §4.2: the frame "is too small to contain mandatory frame data" (the
  HEADERS priority fields, the PUSH_PROMISE Promised Stream ID, the GOAWAY
  fixed fields). -/
  | tooSmall
/- RFC 9113 §6.1, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.2, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.6, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.1, §6.2, §6.6: "A receiver is not obligated to verify padding but
  MAY treat non-zero padding as a connection error of type PROTOCOL_ERROR." -/
  | nonZeroPadding
/- RFC 9113 §6.3, verbatim:

   A PRIORITY frame with a length other than 5 octets MUST be treated as
   a stream error (Section 5.4.2) of type FRAME_SIZE_ERROR.
-/

  /-- §6.3: "A PRIORITY frame with a length other than 5 octets MUST be
  treated as a stream error of type FRAME_SIZE_ERROR." -/
  | priorityLength
/- RFC 9113 §6.4, verbatim:

   A RST_STREAM frame with a length other than 4 octets MUST be treated
   as a connection error (Section 5.4.1) of type FRAME_SIZE_ERROR.
-/

  /-- §6.4: RST_STREAM length other than 4: connection FRAME_SIZE_ERROR. -/
  | rstStreamLength
/- RFC 9113 §6.5, verbatim:

   ACK (0x01):  When set, the ACK flag indicates that this frame
      acknowledges receipt and application of the peer's SETTINGS frame.
      When this bit is set, the frame payload of the SETTINGS frame MUST
      be empty.  Receipt of a SETTINGS frame with the ACK flag set and a
      length field value other than 0 MUST be treated as a connection
      error (Section 5.4.1) of type FRAME_SIZE_ERROR.  For more
      information, see Section 6.5.3 ("Settings Synchronization").
-/

  /-- §6.5: SETTINGS with ACK and nonzero length: connection
  FRAME_SIZE_ERROR. -/
  | settingsAckLength
/- RFC 9113 §6.5, verbatim:

   A SETTINGS frame with a length other than a multiple of 6 octets MUST
   be treated as a connection error (Section 5.4.1) of type
   FRAME_SIZE_ERROR.
-/

  /-- §6.5: SETTINGS length not a multiple of 6: connection
  FRAME_SIZE_ERROR. -/
  | settingsLength
/- RFC 9113 §6.7, verbatim:

   Receipt of a PING frame with a length field value other than 8 MUST
   be treated as a connection error (Section 5.4.1) of type
   FRAME_SIZE_ERROR.
-/

  /-- §6.7: PING length other than 8: connection FRAME_SIZE_ERROR. -/
  | pingLength
/- RFC 9113 §6.9, verbatim:

   A WINDOW_UPDATE frame with a length other than 4 octets MUST be
   treated as a connection error (Section 5.4.1) of type
   FRAME_SIZE_ERROR.
-/

  /-- §6.9: WINDOW_UPDATE length other than 4: connection
  FRAME_SIZE_ERROR. -/
  | windowUpdateLength
  /-- §6.1, §6.2, §6.3, §6.4, §6.6, §6.10: the frame must be associated with a
  stream but carries stream identifier 0. -/
  | streamIdZero
/- RFC 9113 §6.5, verbatim:

   SETTINGS frames always apply to a connection, never a single stream.
   The stream identifier for a SETTINGS frame MUST be zero (0x00).  If
   an endpoint receives a SETTINGS frame whose Stream Identifier field
   is anything other than 0x00, the endpoint MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.7, verbatim:

   PING frames are not associated with any individual stream.  If a PING
   frame is received with a Stream Identifier field value other than
   0x00, the recipient MUST respond with a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.8, verbatim:

   The GOAWAY frame applies to the connection, not a specific stream.
   An endpoint MUST treat a GOAWAY frame with a stream identifier other
   than 0x00 as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/

  /-- §6.5, §6.7, §6.8: the frame applies to the connection but carries a
  nonzero stream identifier. -/
  | streamIdNonZero
  /-- §4.3, §5.5, §6.2, §6.6, §6.10: inside a field block, a frame other than
  CONTINUATION on the same stream arrived. -/
  | fieldBlockInterrupted
/- RFC 9113 §6.10, verbatim:

   A CONTINUATION frame MUST be preceded by a HEADERS, PUSH_PROMISE or
   CONTINUATION frame without the END_HEADERS flag set.  A recipient
   that observes violation of this rule MUST respond with a connection
   error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.10: CONTINUATION not preceded by HEADERS, PUSH_PROMISE or
  CONTINUATION without END_HEADERS. -/
  | unexpectedContinuation
/- RFC 9113 §5.1, verbatim:

      Receiving any frame other than HEADERS or PRIORITY on a stream in
      this state MUST be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.  If this stream is initiated by the
      server, as described in Section 5.1.1, then receiving a HEADERS
      frame MUST also be treated as a connection error (Section 5.4.1)
      of type PROTOCOL_ERROR.
-/

  /-- §5.1: on an idle stream, a frame other than HEADERS or PRIORITY. -/
  | idleFrame
  /-- §5.1, §5.1.1: HEADERS on an idle stream the peer may not open (a
  server-initiated stream, or any idle stream when the receiver is the
  client). -/
  | idleHeaders
/- RFC 9113 §6.4, verbatim:

   RST_STREAM frames MUST NOT be sent for a stream in the "idle" state.
   If a RST_STREAM frame identifying an idle stream is received, the
   recipient MUST treat this as a connection error (Section 5.4.1) of
   type PROTOCOL_ERROR.
-/

  /-- §6.4: RST_STREAM on an idle stream. -/
  | rstStreamIdle
/- RFC 9113 §5.1, verbatim:

      An endpoint MUST NOT send any type of frame other than HEADERS,
      RST_STREAM, or PRIORITY in this state.
-/

  /-- §5.1: on a reserved (local) stream, a frame other than RST_STREAM,
  PRIORITY or WINDOW_UPDATE. -/
  | reservedLocalFrame
/- RFC 9113 §5.1, verbatim:

      An endpoint MUST NOT send any type of frame other than RST_STREAM,
      WINDOW_UPDATE, or PRIORITY in this state.
-/

  /-- §5.1: on a reserved (remote) stream, a frame other than HEADERS,
  RST_STREAM or PRIORITY. -/
  | reservedRemoteFrame
/- RFC 9113 §5.1, verbatim:

      If an endpoint receives additional frames, other than
      WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a stream that is in
      this state, it MUST respond with a stream error (Section 5.4.2) of
      type STREAM_CLOSED.
-/

  /-- §5.1: on a half-closed (remote) stream, a frame other than
  WINDOW_UPDATE, PRIORITY or RST_STREAM: stream error STREAM_CLOSED. -/
  | halfClosedRemoteFrame
/- RFC 9113 §5.1, verbatim:

      An endpoint MUST NOT send frames other than PRIORITY on a closed
      stream.  An endpoint MAY treat receipt of any other type of frame
      on a closed stream as a connection error (Section 5.4.1) of type
      STREAM_CLOSED, except as noted below.
-/

  /-- §5.1: on a closed stream, a frame other than PRIORITY: MAY be a
  connection error of type STREAM_CLOSED (with the §5.1 exceptions). -/
  | closedFrame
/- RFC 9113 §5.1, verbatim:

   In the absence of more specific rules, implementations SHOULD treat
   the receipt of a frame that is not expressly permitted in the
   description of a state as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.  Note that PRIORITY can be sent and received in any
   stream state.
-/

  /-- §5.1: on a closed stream whose closing the peer is known to have
  processed, a frame other than PRIORITY: MAY be a connection error of type
  PROTOCOL_ERROR. -/
  | closedAfterPeerSaw
/- RFC 9113 §6.1, verbatim:

   DATA frames are subject to flow control and can only be sent when a
   stream is in the "open" or "half-closed (remote)" state.  The entire
   DATA frame payload is included in flow control, including the Pad
   Length and Padding fields if present.  If a DATA frame is received
   whose stream is not in the "open" or "half-closed (local)" state, the
   recipient MUST respond with a stream error (Section 5.4.2) of type
   STREAM_CLOSED.
-/

  /-- §6.1: DATA on a stream that is not open or half-closed (local): stream
  error STREAM_CLOSED. -/
  | dataNotOpen
/- RFC 9113 §5.1.2, verbatim:

   Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
   that receives a HEADERS frame that causes its advertised concurrent
   stream limit to be exceeded MUST treat this as a stream error
   (Section 5.4.2) of type PROTOCOL_ERROR or REFUSED_STREAM.  The choice
   of error code determines whether the endpoint wishes to enable
   automatic retry (see Section 8.7 for details).
-/

  /-- §5.1.2: a HEADERS frame that makes the receiver's advertised
  concurrent stream limit be exceeded: stream error PROTOCOL_ERROR or
  REFUSED_STREAM. -/
  | concurrencyExceeded
/- RFC 9113 §8.4.1, verbatim:

   PUSH_PROMISE frames MUST NOT be sent by the client.
-/

  /-- §8.4: a server receiving PUSH_PROMISE. -/
  | pushToServer
/- RFC 9113 §6.5.2, verbatim:

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.5.2, §6.6: PUSH_PROMISE after this endpoint set ENABLE_PUSH to 0
  and received the acknowledgement. -/
  | pushDisabled
/- RFC 9113 §6.6, verbatim:

   Since PUSH_PROMISE reserves a stream, ignoring a PUSH_PROMISE frame
   causes the stream state to become indeterminate.  A receiver MUST
   treat the receipt of a PUSH_PROMISE on a stream that is neither
   "open" nor "half-closed (local)" as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.  However, an endpoint that
   has sent RST_STREAM on the associated stream MUST handle PUSH_PROMISE
   frames that might have been created before the RST_STREAM frame is
   received and processed.
-/

  /-- §6.6: PUSH_PROMISE on a stream that is neither open nor half-closed
  (local). -/
  | pushOnBadStream
/- RFC 9113 §6.6, verbatim:

   A receiver MUST treat the receipt of a PUSH_PROMISE that promises an
   illegal stream identifier (Section 5.1.1) as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.  Note that an illegal stream
   identifier is an identifier for a stream that is not currently in the
   "idle" state.
-/

  /-- §6.6, §5.1.1: PUSH_PROMISE promising an illegal stream identifier. -/
  | pushIllegalPromisedId
/- RFC 9113 §6.5.2, verbatim:

      The initial value of SETTINGS_ENABLE_PUSH is 1.  For a client,
      this value indicates that it is willing to receive PUSH_PROMISE
      frames.  For a server, this initial value has no effect, and is
      equivalent to the value 0.  Any value other than 0 or 1 MUST be
      treated as a connection error (Section 5.4.1) of type
      PROTOCOL_ERROR.
-/

  /-- §6.5.2: ENABLE_PUSH value other than 0 or 1. -/
  | enablePushValue
  /-- §6.5.2: a client receiving ENABLE_PUSH set to 1. -/
  | enablePushFromServer
/- RFC 9113 §6.5.2, verbatim:

      Values above the maximum flow-control window size of 2^31-1 MUST
      be treated as a connection error (Section 5.4.1) of type
      FLOW_CONTROL_ERROR.
-/

  /-- §6.5.2: INITIAL_WINDOW_SIZE above 2^31-1: connection
  FLOW_CONTROL_ERROR. -/
  | initialWindowSizeValue
/- RFC 9113 §6.5.2, verbatim:

      The initial value is 2^14 (16,384) octets.  The value advertised
      by an endpoint MUST be between this initial value and the maximum
      allowed frame size (2^24-1 or 16,777,215 octets), inclusive.
      Values outside this range MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.5.2: MAX_FRAME_SIZE outside 2^14 .. 2^24-1: connection
  PROTOCOL_ERROR. -/
  | maxFrameSizeValue
/- RFC 9113 §6.9.2, verbatim:

   An endpoint MUST treat a change to SETTINGS_INITIAL_WINDOW_SIZE that
   causes any flow-control window to exceed the maximum size as a
   connection error (Section 5.4.1) of type FLOW_CONTROL_ERROR.
-/

  /-- §6.9.2: an INITIAL_WINDOW_SIZE change makes a flow-control window
  exceed 2^31-1: connection FLOW_CONTROL_ERROR. -/
  | initialWindowOverflow
/- RFC 9113 §6.9, verbatim:

   A receiver MUST treat the receipt of a WINDOW_UPDATE frame with a
   flow-control window increment of 0 as a stream error (Section 5.4.2)
   of type PROTOCOL_ERROR; errors on the connection flow-control window
   MUST be treated as a connection error (Section 5.4.1).
-/

  /-- §6.9: WINDOW_UPDATE increment of 0: stream PROTOCOL_ERROR, or
  connection error on stream 0. -/
  | zeroIncrement
/- RFC 9113 §6.9.1, verbatim:

   A sender MUST NOT allow a flow-control window to exceed 2^31-1
   octets.  If a sender receives a WINDOW_UPDATE that causes a flow-
   control window to exceed this maximum, it MUST terminate either the
   stream or the connection, as appropriate.  For streams, the sender
   sends a RST_STREAM with an error code of FLOW_CONTROL_ERROR; for the
   connection, a GOAWAY frame with an error code of FLOW_CONTROL_ERROR
   is sent.
-/

  /-- §6.9.1: WINDOW_UPDATE makes a window exceed 2^31-1:
  FLOW_CONTROL_ERROR, stream or connection as appropriate. -/
  | windowOverflow
/- RFC 9113 §5.2.1, verbatim:

   3.  Flow control is directional with overall control provided by the
       receiver.  A receiver MAY choose to set any window size that it
       desires for each stream and for the entire connection.  A sender
       MUST respect flow-control limits imposed by a receiver.  Clients,
       servers, and intermediaries all independently advertise their
       flow-control window as a receiver and abide by the flow-control
       limits set by their peer when sending.
-/
/- RFC 9113 §7, verbatim:

   FLOW_CONTROL_ERROR (0x03):  The endpoint detected that its peer
      violated the flow-control protocol.
-/

  /-- §5.2.1, §7: DATA exceeding the window the receiver advertised; the
  FLOW_CONTROL_ERROR code applies ("the endpoint detected that its peer
  violated the flow-control protocol"); §5.4: an endpoint "MAY use any
  applicable error code". -/
  | flowControlExceeded
/- RFC 9113 §6.9, verbatim:

   Flow control only applies to frames that are identified as being
   subject to flow control.  Of the frame types defined in this
   document, this includes only DATA frames.  Frames that are exempt
   from flow control MUST be accepted and processed, unless the receiver
   is unable to assign resources to handling the frame.  A receiver MAY
   respond with a stream error (Section 5.4.2) or connection error
   (Section 5.4.1) of type FLOW_CONTROL_ERROR if it is unable to accept
   a frame.
-/

  /-- §6.9: "A receiver MAY respond with a stream error or connection error
  of type FLOW_CONTROL_ERROR if it is unable to accept a frame" exempt from
  flow control, when it cannot assign resources to it. -/
  | cannotAssignResources
/- RFC 9113 §4.3, verbatim:

   Field block fragments can only be sent as the frame payload of
   HEADERS, PUSH_PROMISE, or CONTINUATION frames because these frames
   carry data that can modify the compression context maintained by a
   receiver.  An endpoint receiving HEADERS, PUSH_PROMISE, or
   CONTINUATION frames needs to reassemble field blocks and perform
   decompression even if the frames are to be discarded.  A receiver
   MUST terminate the connection with a connection error (Section 5.4.1)
   of type COMPRESSION_ERROR if it does not decompress a field block.
-/

  /-- §4.3: the field block does not decompress: connection
  COMPRESSION_ERROR. -/
  | fieldBlockDecode
/- RFC 9113 §4.3.1, verbatim:

   Once an endpoint acknowledges a change to SETTINGS_HEADER_TABLE_SIZE
   that reduces the maximum below the current size of the dynamic table,
   its HPACK encoder MUST start the next field block with a Dynamic
   Table Size Update instruction that sets the dynamic table to a size
   that is less than or equal to the reduced maximum; see Section 4.2 of
   [COMPRESSION].  An endpoint MUST treat a field block that follows an
   acknowledgment of the reduction to the maximum dynamic table size as
   a connection error (Section 5.4.1) of type COMPRESSION_ERROR if it
   does not start with a conformant Dynamic Table Size Update
   instruction.
-/

  /-- §4.3.1: the first field block after an acknowledged reduction of
  SETTINGS_HEADER_TABLE_SIZE does not start with a conformant Dynamic Table
  Size Update: connection COMPRESSION_ERROR. -/
  | missingTableSizeUpdate
/- RFC 9113 §3.4, verbatim:

   Clients and servers MUST treat an invalid connection preface as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.  A GOAWAY
   frame (Section 6.8) MAY be omitted in this case, since an invalid
   preface indicates that the peer is not using HTTP/2.
-/

  /-- §3.4: invalid connection preface: connection PROTOCOL_ERROR. -/
  | invalidPreface
/- RFC 9113 §5.1.1, verbatim:

   The identifier of a newly established stream MUST be numerically
   greater than all streams that the initiating endpoint has opened or
   reserved.  This governs streams that are opened using a HEADERS frame
   and streams that are reserved using PUSH_PROMISE.  An endpoint that
   receives an unexpected stream identifier MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §5.1.1: "An endpoint that receives an unexpected stream identifier MUST
  respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR":
  HEADERS on a skipped stream, whose identifier is below one its initiator
  has already used. -/
  | unexpectedStreamId
/- RFC 9113 §6.5.3, verbatim:

   If the sender of a SETTINGS frame does not receive an acknowledgment
   within a reasonable amount of time, it MAY issue a connection error
   (Section 5.4.1) of type SETTINGS_TIMEOUT.  In setting a timeout, some
   allowance needs to be made for processing delays at the peer; a
   timeout that is solely based on the round-trip time between endpoints
   might result in spurious errors.
-/

  /-- §6.5.3: "If the sender of a SETTINGS frame does not receive an
  acknowledgment within a reasonable amount of time, it MAY issue a
  connection error (Section 5.4.1) of type SETTINGS_TIMEOUT." -/
  | settingsTimeout
/- RFC 9113 §6.5, verbatim:

   The SETTINGS frame affects connection state.  A badly formed or
   incomplete SETTINGS frame MUST be treated as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.5: an incomplete SETTINGS frame when the input ends. -/
  | incompleteSettings
  deriving DecidableEq, Repr

/- RFC 9113 §5.4, verbatim:

   If an endpoint detects multiple different errors, it MAY choose to
   report any one of those errors.  If a frame causes a connection
   error, that error MUST be reported.  Additionally, an endpoint MAY
   use any applicable error code when it detects an error condition; a
   generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can
   always be used in place of more specific error codes.
-/

/-- A broken rule: which rule, the error's scope and code, and whether the
RFC requires the error (MUST) or only allows it (MAY). -/
structure Violation where
  rule : Rule
  scope : Scope
  code : ErrorCode
  mandatory : Bool
  deriving DecidableEq, Repr

/-- A required connection error. -/
def Violation.conn (r : Rule) (c : ErrorCode) : Violation := ⟨r, .connection, c, true⟩
/-- A required stream error. -/
def Violation.strm (r : Rule) (s : Nat) (c : ErrorCode) : Violation := ⟨r, .stream s, c, true⟩
/-- An allowed connection error. -/
def Violation.mayConn (r : Rule) (c : ErrorCode) : Violation := ⟨r, .connection, c, false⟩
/-- An allowed stream error. -/
def Violation.mayStrm (r : Rule) (s : Nat) (c : ErrorCode) : Violation := ⟨r, .stream s, c, false⟩

open Violation

/-! ## Field blocks and field compression (§4.3, §4.3.1) -/

/- RFC 9113 §4.3, verbatim:

   Each field block carries all of the compressed field lines of a
   single field section.  Header sections also include control data
   associated with the message in the form of pseudo-header fields
   (Section 8.3) that use the same format as a field line.
-/

/-- The field block fragment a frame carries. -/
def Frame.fragment : Frame → Option Bytes
  | .headers _ _ _ _ _ f => some f
  | .pushPromise _ _ _ _ f => some f
  | .continuation _ _ f => some f
  | _ => none

/-- END_HEADERS of a field-block frame. -/
def Frame.endsBlock : Frame → Bool
  | .headers _ _ eh _ _ _ => eh
  | .pushPromise _ eh _ _ _ => eh
  | .continuation _ eh _ => eh
  | _ => false

/-! ## The connection preface (§3.4) -/

/- RFC 9113 §3.4, verbatim:

   That is, the connection preface starts with the string "PRI *
   HTTP/2.0\r\n\r\nSM\r\n\r\n".  This sequence MUST be followed by a
   SETTINGS frame (Section 6.5), which MAY be empty.  The client sends
   the client connection preface as the first application data octets of
   a connection.
-/

/-- §3.4: the 24 octets "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n". -/
def clientMagic : Bytes :=
  [0x50, 0x52, 0x49, 0x20, 0x2a, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x32,
   0x2e, 0x30, 0x0d, 0x0a, 0x0d, 0x0a, 0x53, 0x4d, 0x0d, 0x0a, 0x0d, 0x0a]


/- RFC 9113 §4.2, verbatim:

   An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any
   limit defined for the frame type, or is too small to contain
   mandatory frame data.  A frame size error in a frame that could alter
   the state of the entire connection MUST be treated as a connection
   error (Section 5.4.1); this includes any frame carrying a field block
   (Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a
   SETTINGS frame, and any frame with a stream identifier of 0.
-/

/-- §4.2: "A frame size error in a frame that could alter the state of the
entire connection MUST be treated as a connection error; this includes any
frame carrying a field block (HEADERS, PUSH_PROMISE, and CONTINUATION), a
SETTINGS frame, and any frame with a stream identifier of 0." GOAWAY is a
connection frame as well. -/
def sizeScope (t : FrameType) (streamId : Nat) : Scope :=
  match t with
  | .headers | .pushPromise | .continuation | .settings | .goaway => .connection
  | _ => if streamId == 0 then .connection else .stream streamId

/-- A required FRAME_SIZE_ERROR with the §4.2 scope. -/
def sizeViolation (r : Rule) (t : FrameType) (s : Nat) : Violation :=
  ⟨r, sizeScope t s, .frameSizeError, true⟩

/-- PADDED flag. -/
def FrameHeader.padded (h : FrameHeader) : Bool := bit h.flags 3
/-- PRIORITY flag. -/
def FrameHeader.priorityFlag (h : FrameHeader) : Bool := bit h.flags 5
/-- END_STREAM flag. -/
def FrameHeader.endStream (h : FrameHeader) : Bool := bit h.flags 0
/-- END_HEADERS flag. -/
def FrameHeader.endHeaders (h : FrameHeader) : Bool := bit h.flags 2
/-- ACK flag. -/
def FrameHeader.ack (h : FrameHeader) : Bool := bit h.flags 0

/-- Pad Length value (meaningful only when PADDED is set and the payload is
not empty). -/
def padLengthOf (p : Bytes) : Nat := (p.headD 0).toNat

/- RFC 9113 §6.1, verbatim:

   Pad Length:  An 8-bit field containing the length of the frame
      padding in units of octets.  This field is conditional and is only
      present if the PADDED flag is set.

   The total number of padding octets is determined by the value of the
   Pad Length field.  If the length of the padding is the length of the
   frame payload or greater, the recipient MUST treat this as a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §6.1, §6.2, §6.6: the padding checks for a padded frame with `fixed`
octets of mandatory fields after the Pad Length field. -/
def padViolations (t : FrameType) (s : Nat) (padded : Bool) (fixed : Nat) (p : Bytes) :
    List Violation :=
  let l := p.length
  if padded then
    if l == 0 then [sizeViolation .padLengthMissing t s]
    else
      let padLen := padLengthOf p
      if padLen ≥ l then [conn .padTooLong .protocolError]
      else if l < 1 + fixed + padLen then [sizeViolation .tooSmall t s]
      else if (p.drop (l - padLen)).all (· == 0) then []
      else [mayConn .nonZeroPadding .protocolError]
  else if l < fixed then [sizeViolation .tooSmall t s]
  else []

/- RFC 9113 §4.2, verbatim:

   An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any
   limit defined for the frame type, or is too small to contain
   mandatory frame data.  A frame size error in a frame that could alter
   the state of the entire connection MUST be treated as a connection
   error (Section 5.4.1); this includes any frame carrying a field block
   (Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a
   SETTINGS frame, and any frame with a stream identifier of 0.
-/

/-- §4.2, §6: the violations that depend only on the payload's size and
layout. -/
def structuralViolations (h : FrameHeader) (p : Bytes) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let l := p.length
  match t with
  | .data => padViolations t s h.padded 0 p
  | .headers => padViolations t s h.padded (if h.priorityFlag then 5 else 0) p
  | .priority => if l != 5 then [sizeViolation .priorityLength t s] else []
  | .rstStream => if l != 4 then [conn .rstStreamLength .frameSizeError] else []
  | .settings =>
    (if h.ack && l != 0 then [conn .settingsAckLength .frameSizeError] else []) ++
      (if l % 6 != 0 then [conn .settingsLength .frameSizeError] else [])
  | .pushPromise => padViolations t s h.padded 4 p
  | .ping => if l != 8 then [conn .pingLength .frameSizeError] else []
  | .goaway => if l < 8 then [sizeViolation .tooSmall t s] else []
  | .windowUpdate => if l != 4 then [conn .windowUpdateLength .frameSizeError] else []
  | .continuation => []
  | .unknown _ => []

/-- No required structural violation: the payload has the layout of its
type, so the decoder below gives its meaning. -/
def structurallyValid (h : FrameHeader) (p : Bytes) : Bool :=
  (structuralViolations h p).all (fun v => !v.mandatory)

/-- §6.1, §6.2, §6.6: strip the Pad Length field and the padding. -/
def splitPadded (padded : Bool) (p : Bytes) : Bytes × Option Bytes :=
  if padded then
    let padLen := padLengthOf p
    let body := p.drop 1
    (body.take (body.length - padLen), some (body.drop (body.length - padLen)))
  else (p, none)

/- RFC 9113 §6.3, verbatim:

   Exclusive:  A single-bit flag.

   Weight:  An unsigned 8-bit integer.
-/

/-- §6.2, §6.3: decode the 5 priority octets. -/
def decodePriority (bs : Bytes) : Priority :=
  let v := beNat (bs.take 4)
  { exclusive := v ≥ 2 ^ 31, dependency := v % 2 ^ 31, weight := beNat ((bs.drop 4).take 1) }

/-- §6.5.1: the list of 6-octet settings. -/
def decodeSettings : Bytes → List Setting
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest =>
    ⟨beNat [i0, i1], beNat [v0, v1, v2, v3]⟩ :: decodeSettings rest
  | _ => []

/- RFC 9113 §4.1, verbatim:

      Flags are assigned semantics specific to the indicated frame type.
      Unused flags are those that have no defined semantics for a
      particular frame type.  Unused flags MUST be ignored on receipt
      and MUST be left unset (0x00) when sending.

   Reserved:  A reserved 1-bit field.  The semantics of this bit are
      undefined, and the bit MUST remain unset (0x00) when sending and
      MUST be ignored when receiving.
-/

/-- §6: the meaning of a frame whose payload has the layout of its type.
Reserved bits and unused flags are ignored (§4.1). -/
def decodeBody (h : FrameHeader) (p : Bytes) : Frame :=
  let s := h.streamId
  match FrameType.ofNat h.type with
  | .data =>
    let (d, pad) := splitPadded h.padded p
    .data s h.endStream pad d
  | .headers =>
    let (c, pad) := splitPadded h.padded p
    if h.priorityFlag then
      .headers s h.endStream h.endHeaders pad (some (decodePriority (c.take 5))) (c.drop 5)
    else .headers s h.endStream h.endHeaders pad none c
  | .priority => .priority s (decodePriority p)
  | .rstStream => .rstStream s (ErrorCode.ofNat (beNat p))
  | .settings => .settings h.ack (decodeSettings p)
  | .pushPromise =>
    let (c, pad) := splitPadded h.padded p
    .pushPromise s h.endHeaders pad (beNat (c.take 4) % 2 ^ 31) (c.drop 4)
  | .ping => .ping h.ack p
  | .goaway =>
    .goaway (beNat (p.take 4) % 2 ^ 31) (ErrorCode.ofNat (beNat ((p.drop 4).take 4))) (p.drop 8)
  | .windowUpdate => .windowUpdate s (beNat p % 2 ^ 31)
  | .continuation => .continuation s h.endHeaders p
  | .unknown t => .unknown t h.flags s p

/-- The decoded meaning, defined exactly when the payload is structurally
valid. -/
def decodeFrame (h : FrameHeader) (p : Bytes) : Option Frame :=
  if structurallyValid h p then some (decodeBody h p) else none

/- RFC 9113 §6.1, verbatim:

   DATA frames MUST be associated with a stream.  If a DATA frame is
   received whose Stream Identifier field is 0x00, the recipient MUST
   respond with a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/
/- RFC 9113 §6.2, verbatim:

   HEADERS frames MUST be associated with a stream.  If a HEADERS frame
   is received whose Stream Identifier field is 0x00, the recipient MUST
   respond with a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/
/- RFC 9113 §6.3, verbatim:

   The PRIORITY frame always identifies a stream.  If a PRIORITY frame
   is received with a stream identifier of 0x00, the recipient MUST
   respond with a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/
/- RFC 9113 §6.4, verbatim:

   RST_STREAM frames MUST be associated with a stream.  If a RST_STREAM
   frame is received with a stream identifier of 0x00, the recipient
   MUST treat this as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/
/- RFC 9113 §6.6, verbatim:

   PUSH_PROMISE frames MUST only be sent on a peer-initiated stream that
   is in either the "open" or "half-closed (remote)" state.  The stream
   identifier of a PUSH_PROMISE frame indicates the stream it is
   associated with.  If the Stream Identifier field specifies the value
   0x00, a recipient MUST respond with a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.10, verbatim:

   CONTINUATION frames MUST be associated with a stream.  If a
   CONTINUATION frame is received with a Stream Identifier field of
   0x00, the recipient MUST respond with a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §6.1 to §6.10: the stream identifier rules. -/
def streamIdViolations (h : FrameHeader) : List Violation :=
  match FrameType.ofNat h.type with
  | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
    if h.streamId == 0 then [conn .streamIdZero .protocolError] else []
  | .settings | .ping | .goaway =>
    if h.streamId != 0 then [conn .streamIdNonZero .protocolError] else []
  | .windowUpdate | .unknown _ => []
/- RFC 9113 §6.5.2, verbatim:

   SETTINGS_ENABLE_PUSH (0x02):  This setting can be used to enable or
      disable server push.  A server MUST NOT send a PUSH_PROMISE frame
      if it receives this parameter set to a value of 0; see
      Section 8.4.  A client that has both set this parameter to 0 and
      had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame
      as a connection error (Section 5.4.1) of type PROTOCOL_ERROR.

      A server MUST NOT explicitly set this value to 1.  A server MAY
      choose to omit this setting when it sends a SETTINGS frame, but if
      a server does include a value, it MUST be 0.  A client MUST treat
      receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1 as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.

      Values above the maximum flow-control window size of 2^31-1 MUST
      be treated as a connection error (Section 5.4.1) of type
      FLOW_CONTROL_ERROR.

      The initial value is 2^14 (16,384) octets.  The value advertised
      by an endpoint MUST be between this initial value and the maximum
      allowed frame size (2^24-1 or 16,777,215 octets), inclusive.
      Values outside this range MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §6.5.2: the value rules of each setting received by an endpoint with
role `role`. -/
def settingValueViolations (role : Role) (p : Setting) : List Violation :=
  match SettingId.ofNat p.id with
  | .enablePush =>
    (if p.value > 1 then [conn .enablePushValue .protocolError] else []) ++
      (if role == .client && p.value == 1 then [conn .enablePushFromServer .protocolError]
       else [])
  | .initialWindowSize =>
    if p.value > maxWindow then [conn .initialWindowSizeValue .flowControlError] else []
  | .maxFrameSize =>
    if p.value < minMaxFrameSize || p.value > maxMaxFrameSize then
      [conn .maxFrameSizeValue .protocolError]
    else []
  | _ => []

/-! ## Sending a frame -/

/-- The send rules, one constructor per rule. -/
inductive SendRule where
/- RFC 9113 §5.4.1, verbatim:

   An endpoint that encounters a connection error SHOULD first send a
   GOAWAY frame (Section 6.8) with the stream identifier of the last
   stream that it successfully received from its peer.  The GOAWAY frame
   includes an error code (Section 7) that indicates why the connection
   is terminating.  After sending the GOAWAY frame for an error
   condition, the endpoint MUST close the TCP connection.
-/

  /-- §5.4.1: the connection is closed. -/
  | connectionClosed
/- RFC 9113 §4.1, verbatim:

   Length:  The length of the frame payload expressed as an unsigned
      24-bit integer in units of octets.  Values greater than 2^14
      (16,384) MUST NOT be sent unless the receiver has set a larger
      value for SETTINGS_MAX_FRAME_SIZE.
-/

  /-- §4.1, §4.2: payload larger than the peer's SETTINGS_MAX_FRAME_SIZE (or
  than 24 bits). -/
  | frameTooLarge
  /-- §5.1.1, §6.2, §6.3, §6.6, §6.8: a stream identifier field wider than 31
  bits. -/
  | streamIdRange
/- RFC 9113 §6.1, verbatim:

   Pad Length:  An 8-bit field containing the length of the frame
      padding in units of octets.  This field is conditional and is only
      present if the PADDED flag is set.
-/

  /-- §6.1, §6.2, §6.6: Pad Length is 8 bits: at most 255 padding octets. -/
  | padLengthRange
/- RFC 9113 §6.1, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.2, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/
/- RFC 9113 §6.6, verbatim:

   Padding:  Padding octets that contain no application semantic value.
      Padding octets MUST be set to zero when sending.  A receiver is
      not obligated to verify padding but MAY treat non-zero padding as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.1, §6.2, §6.6: "Padding octets MUST be set to zero when sending." -/
  | paddingNotZero
  /-- §6.2, §6.3: Weight is an unsigned 8-bit integer. -/
  | weightRange
  /-- Stream identifier 0 on a frame that must be associated with a stream
  (§6.1, §6.2, §6.3, §6.4, §6.6, §6.10). -/
  | streamIdZero
/- RFC 9113 §4.3, verbatim:

   Each field block is processed as a discrete unit.  Field blocks MUST
   be transmitted as a contiguous sequence of frames, with no
   interleaved frames of any other type or from any other stream.  The
   last frame in a sequence of HEADERS or CONTINUATION frames has the
   END_HEADERS flag set.  The last frame in a sequence of PUSH_PROMISE
   or CONTINUATION frames has the END_HEADERS flag set.  This allows a
   field block to be logically equivalent to a single frame.
-/

  /-- §4.3: a frame other than CONTINUATION on the same stream inside a
  field block, or CONTINUATION outside one. -/
  | fieldBlockOrder
/- RFC 9113 §5.1, verbatim:

      An endpoint MUST NOT send frames other than PRIORITY on a closed
      stream.  An endpoint MAY treat receipt of any other type of frame
      on a closed stream as a connection error (Section 5.4.1) of type
      STREAM_CLOSED, except as noted below.
-/

  /-- §5.1: a frame type the stream's state does not allow sending. -/
  | stateForbids
/- RFC 9113 §5.1.1, verbatim:

   The identifier of a newly established stream MUST be numerically
   greater than all streams that the initiating endpoint has opened or
   reserved.  This governs streams that are opened using a HEADERS frame
   and streams that are reserved using PUSH_PROMISE.  An endpoint that
   receives an unexpected stream identifier MUST respond with a
   connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §5.1, §5.1.1: HEADERS on an idle stream other than a new client stream
  sent by the client (odd identifier, §5.1.1). -/
  | badNewStream
/- RFC 9113 §6.8, verbatim:

   Once the GOAWAY is sent, the sender will ignore frames sent on
   streams initiated by the receiver if the stream has an identifier
   higher than the included last stream identifier.  Receivers of a
   GOAWAY frame MUST NOT open additional streams on the connection,
   although a new connection can be established for new streams.
-/

  /-- §6.8: opening a stream after receiving GOAWAY. -/
  | afterGoaway
/- RFC 9113 §5.1.2, verbatim:

   Endpoints MUST NOT exceed the limit set by their peer.  An endpoint
   that receives a HEADERS frame that causes its advertised concurrent
   stream limit to be exceeded MUST treat this as a stream error
   (Section 5.4.2) of type PROTOCOL_ERROR or REFUSED_STREAM.  The choice
   of error code determines whether the endpoint wishes to enable
   automatic retry (see Section 8.7 for details).
-/

  /-- §5.1.2: "Endpoints MUST NOT exceed the limit set by their peer." -/
  | concurrencyLimit
/- RFC 9113 §6.9.1, verbatim:

   Two flow-control windows are applicable: the stream flow-control
   window and the connection flow-control window.  The sender MUST NOT
   send a flow-controlled frame with a length that exceeds the space
   available in either of the flow-control windows advertised by the
   receiver.  Frames with zero length with the END_STREAM flag set (that
   is, an empty DATA frame) MAY be sent if there is no available space
   in either flow-control window.
-/

  /-- §6.9.1: a flow-controlled frame longer than the space in either send
  window (except an empty DATA frame with END_STREAM). -/
  | flowControl
/- RFC 9113 §8.4.1, verbatim:

   PUSH_PROMISE frames MUST NOT be sent by the client.
-/

  /-- §6.6, §8.4: PUSH_PROMISE from a client. -/
  | pushFromClient
/- RFC 9113 §6.6, verbatim:

   PUSH_PROMISE MUST NOT be sent if the SETTINGS_ENABLE_PUSH setting of
   the peer endpoint is set to 0.  An endpoint that has set this setting
   and has received acknowledgment MUST treat the receipt of a
   PUSH_PROMISE frame as a connection error (Section 5.4.1) of type
   PROTOCOL_ERROR.
-/

  /-- §6.5.2, §6.6: PUSH_PROMISE when the peer set ENABLE_PUSH to 0. -/
  | pushDisabled
/- RFC 9113 §6.6, verbatim:

   PUSH_PROMISE frames MUST only be sent on a peer-initiated stream that
   is in either the "open" or "half-closed (remote)" state.  The stream
   identifier of a PUSH_PROMISE frame indicates the stream it is
   associated with.  If the Stream Identifier field specifies the value
   0x00, a recipient MUST respond with a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.6: PUSH_PROMISE on a stream that is not a peer-initiated stream in
  open or half-closed (remote). -/
  | pushBadStream
/- RFC 9113 §6.6, verbatim:

   Promised Stream ID:  An unsigned 31-bit integer that identifies the
      stream that is reserved by the PUSH_PROMISE.  The promised stream
      identifier MUST be a valid choice for the next stream sent by the
      sender (see "new stream identifier" in Section 5.1.1).
-/

  /-- §6.6, §5.1.1: the Promised Stream ID is not an idle server stream. -/
  | pushBadPromisedId
/- RFC 9113 §6.5, verbatim:

   ACK (0x01):  When set, the ACK flag indicates that this frame
      acknowledges receipt and application of the peer's SETTINGS frame.
      When this bit is set, the frame payload of the SETTINGS frame MUST
      be empty.  Receipt of a SETTINGS frame with the ACK flag set and a
      length field value other than 0 MUST be treated as a connection
      error (Section 5.4.1) of type FRAME_SIZE_ERROR.  For more
      information, see Section 6.5.3 ("Settings Synchronization").
-/

  /-- §6.5: SETTINGS with ACK and a nonempty payload, or an ACK with no
  SETTINGS frame to acknowledge. -/
  | settingsAck
  /-- §6.5.1: a setting identifier wider than 16 bits or value wider than 32
  bits. -/
  | settingRange
  /-- §6.5.2: a setting value the receiver must reject (ENABLE_PUSH not 0 or
  1, INITIAL_WINDOW_SIZE above 2^31-1, MAX_FRAME_SIZE out of range). -/
  | settingValue
/- RFC 9113 §6.5.2, verbatim:

      A server MUST NOT explicitly set this value to 1.  A server MAY
      choose to omit this setting when it sends a SETTINGS frame, but if
      a server does include a value, it MUST be 0.  A client MUST treat
      receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1 as
      a connection error (Section 5.4.1) of type PROTOCOL_ERROR.
-/

  /-- §6.5.2: "A server MUST NOT explicitly set this value to 1." -/
  | serverEnablePush
  /-- §6.7: PING payload other than 8 octets. -/
  | pingLength
/- RFC 9113 §6.7, verbatim:

   Receivers of a PING frame that does not include an ACK flag MUST send
   a PING frame with the ACK flag set in response, with an identical
   frame payload.  PING responses SHOULD be given higher priority than
   any other frame.
-/

  /-- §6.7: a PING with ACK that does not answer a received PING with the
  identical payload. -/
  | pingAck
/- RFC 9113 §6.8, verbatim:

   An endpoint MAY send multiple GOAWAY frames if circumstances change.
   For instance, an endpoint that sends GOAWAY with NO_ERROR during
   graceful shutdown could subsequently encounter a condition that
   requires immediate termination of the connection.  The last stream
   identifier from the last GOAWAY frame received indicates which
   streams could have been acted upon.  Endpoints MUST NOT increase the
   value they send in the last stream identifier, since the peers might
   already have retried unprocessed requests on another connection.
-/

  /-- §6.8: "Endpoints MUST NOT increase the value they send in the last
  stream identifier." -/
  | goawayIncrease
  /-- §7: an error code wider than 32 bits. -/
  | errorCodeRange
/- RFC 9113 §6.9, verbatim:

   The Length, Type, Unused Flag(s), Reserved, and Stream Identifier
   fields are described in Section 4.  The frame payload of a
   WINDOW_UPDATE frame is one reserved bit plus an unsigned 31-bit
   integer indicating the number of octets that the sender can transmit
   in addition to the existing flow-control window.  The legal range for
   the increment to the flow-control window is 1 to 2^31-1
   (2,147,483,647) octets.
-/

  /-- §6.9: increment outside 1 .. 2^31-1. -/
  | incrementRange
  /-- §4.1, §5.5: a frame of unknown type whose type code is a defined one,
  or whose fields are wider than 8 bits. -/
  | unknownRange
/- RFC 9113 §3.4, verbatim:

   The server connection preface consists of a potentially empty
   SETTINGS frame (Section 6.5) that MUST be the first frame the server
   sends in the HTTP/2 connection.
-/
/- RFC 9113 §6.5, verbatim:

   A SETTINGS frame MUST be sent by both endpoints at the start of a
   connection and MAY be sent at any other time by either endpoint over
   the lifetime of the connection.  Implementations MUST support all of
   the settings defined by this specification.
-/

  /-- §3.4, §6.5: the first frame an endpoint sends is not a SETTINGS frame
  without ACK ("This sequence MUST be followed by a SETTINGS frame"; the
  server's SETTINGS "MUST be the first frame the server sends"; "A SETTINGS
  frame MUST be sent by both endpoints at the start of a connection"). -/
  | prefaceFirst
/- RFC 9113 §6.5.3, verbatim:

   The values in the SETTINGS frame MUST be processed in the order they
   appear, with no other frame processing between values.  Unsupported
   settings MUST be ignored.  Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag
   set.  Upon receiving a SETTINGS frame with the ACK flag set, the
   sender of the altered settings can rely on the values from the oldest
   unacknowledged SETTINGS frame having been applied.
-/

  /-- §6.5.3: "Once all values have been processed, the recipient MUST
  immediately emit a SETTINGS frame with the ACK flag set": another frame
  while an acknowledgement is owed. -/
  | settingsAckNotImmediate
/- RFC 9113 §6.8, verbatim:

   There is an inherent race condition between an endpoint starting new
   streams and the remote peer sending a GOAWAY frame.  To deal with
   this case, the GOAWAY contains the stream identifier of the last
   peer-initiated stream that was or might be processed on the sending
   endpoint in this connection.  For instance, if the server sends a
   GOAWAY frame, the identified stream is the highest-numbered stream
   initiated by the client.
-/

  /-- §6.8: "The last stream identifier in the GOAWAY frame contains the
  highest-numbered stream identifier for which the sender of the GOAWAY frame
  might have taken some action on": a value below a peer stream this
  endpoint has actually processed at the application layer. -/
  | goawayBelowProcessed
/- RFC 9113 §8.7, verbatim:

   A server MUST NOT indicate that a stream has not been processed
   unless it can guarantee that fact.  If frames that are on a stream
   are passed to the application layer for any stream, then
   REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame
   MUST include a stream identifier that is greater than or equal to the
   given stream identifier.
-/

  /-- §7: REFUSED_STREAM means no application processing has occurred. -/
  | refusedAfterProcessing
  deriving DecidableEq, Repr

/-- §6.1, §6.2, §6.6: padding rules on a frame to send. -/
def padSendViolations : Option Bytes → List SendRule
  | none => []
  | some p =>
    (if p.length > 255 then [.padLengthRange] else []) ++
      (if p.all (· == 0) then [] else [.paddingNotZero])

/-- §6.2, §6.3: priority field widths. -/
def prioritySendViolations (p : Priority) : List SendRule :=
  (if p.dependency > maxStreamId then [.streamIdRange] else []) ++
    (if p.weight > 255 then [.weightRange] else [])


/-- §6.5.1, §6.5.2: rules on a setting a `role` endpoint sends. -/
def settingSendViolations (role : Role) (p : Setting) : List SendRule :=
  (if p.id ≥ 2 ^ 16 || p.value ≥ 2 ^ 32 then [.settingRange] else []) ++
  (match SettingId.ofNat p.id with
   | .enablePush =>
     (if p.value > 1 then [.settingValue] else []) ++
       (if role == .server && p.value != 0 then [.serverEnablePush] else [])
   | .initialWindowSize => if p.value > maxWindow then [.settingValue] else []
   | .maxFrameSize =>
     if p.value < minMaxFrameSize || p.value > maxMaxFrameSize then [.settingValue] else []
   | _ => [])


/- RFC 9113 §6.5, verbatim:

   The SETTINGS frame affects connection state.  A badly formed or
   incomplete SETTINGS frame MUST be treated as a connection error
   (Section 5.4.1) of type PROTOCOL_ERROR.
-/

/-- §4.1, §6.5: a partial frame is not an error while more input can arrive.
At end of input, a frame identifiable as SETTINGS must not be incomplete.
Four octets suffice to identify its type even if its header is truncated. -/
def incompleteSettings (trailing : Bytes) : Bool :=
  (splitFrame trailing).isNone && trailing.length ≥ 4 && trailing[3]? == some 4

/- RFC 9113 §6.7, verbatim:

   Receivers of a PING frame that does not include an ACK flag MUST send
   a PING frame with the ACK flag set in response, with an identical
   frame payload.  PING responses SHOULD be given higher priority than
   any other frame.
-/

/-- §6.7: a PING without ACK, which owes a reply. -/
def Frame.owesPingReply : Frame → Bool
  | .ping false _ => true
  | _ => false

/-- §6.7: a PING with ACK. -/
def Frame.isPingReply : Frame → Bool
  | .ping true _ => true
  | _ => false

/- RFC 9113 §6.5.3, verbatim:

   The values in the SETTINGS frame MUST be processed in the order they
   appear, with no other frame processing between values.  Unsupported
   settings MUST be ignored.  Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag
   set.  Upon receiving a SETTINGS frame with the ACK flag set, the
   sender of the altered settings can rely on the values from the oldest
   unacknowledged SETTINGS frame having been applied.
-/

/-- §6.5.3: a SETTINGS frame without ACK, which owes an acknowledgement. -/
def Frame.owesSettingsAck : Frame → Bool
  | .settings false _ => true
  | _ => false

/-- §6.5.3: a SETTINGS frame with ACK. -/
def Frame.isSettingsAck : Frame → Bool
  | .settings true _ => true
  | _ => false

/-! ## Receiving frames (§4.1, §4.2, §5.4, §6)

What a receiver may report for the octets at the front of what it has received
on the connection: a need for more octets, one complete frame with its meaning
or a violation, or a frame rejected from its 9-octet header alone. The rules
that depend on the connection state (stream states, field block contiguity,
windows, SETTINGS values) are in `Http2Connection`. -/

/-- The violations a reader may report for the complete frame with header `h`
and payload `p` when the receiver's SETTINGS_MAX_FRAME_SIZE is `m`: a frame
larger than `m` (§4.2), and the size and layout rules of §4.2 and §6 that
depend only on the frame (`structuralViolations`). -/
def frameViolations (m : Nat) (h : FrameHeader) (p : Bytes) : List Violation :=
  (if m < h.length then [sizeViolation .exceedsMaxFrameSize (FrameType.ofNat h.type) h.streamId]
   else []) ++ structuralViolations h p

/- RFC 9113 §4.2, verbatim:

   An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any
   limit defined for the frame type, or is too small to contain
   mandatory frame data.  A frame size error in a frame that could alter
   the state of the entire connection MUST be treated as a connection
   error (Section 5.4.1); this includes any frame carrying a field block
   (Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a
   SETTINGS frame, and any frame with a stream identifier of 0.
-/

/-- §4.2, §5.4, §6: what a reader may report for a complete frame. Its meaning
(`decodeFrame`), when the frame is within `m` and has the layout of its type.
Otherwise one of its violations: a required one, or an allowed one (non-zero
padding, §6.1). A stream error only when no connection error is required:
reporting a stream error where §4.2 or §6 requires a connection error would
narrow the error's scope. -/
def DecodeAllowed (m : Nat) (h : FrameHeader) (p : Bytes) : Except Violation Frame → Prop
  | .ok f => h.length ≤ m ∧ decodeFrame h p = some f
  | .error v => v ∈ frameViolations m h p ∧
      (v.scope ≠ .connection →
        ∀ w ∈ frameViolations m h p, w.mandatory = true → w.scope ≠ .connection)

/-- §4.2, §6.1, §6.2, §6.6: the padding rules a header alone decides: PADDED
set on an empty payload, or, without PADDED, a payload shorter than its fixed
fields. -/
def padHeaderViolations (t : FrameType) (s : Nat) (padded : Bool) (fixed l : Nat) :
    List Violation :=
  if padded then (if l == 0 then [sizeViolation .padLengthMissing t s] else [])
  else if l < fixed then [sizeViolation .tooSmall t s]
  else []

/-- §4.2, §6: the violations the 9-octet header alone shows, whatever its
payload: a length over the receiver's SETTINGS_MAX_FRAME_SIZE `m` (§4.2), a
length other than the fixed one of PRIORITY (§6.3), RST_STREAM (§6.4), PING
(§6.7) and WINDOW_UPDATE (§6.9), a SETTINGS ACK that is not empty or a SETTINGS
length that is not a multiple of 6 (§6.5), a GOAWAY shorter than its fixed
fields (§6.8), and the padding rules `padHeaderViolations` decides. Each is a
violation of the whole frame (`headerViolations_sub`). -/
def headerViolations (m : Nat) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let l := h.length
  (if m < l then [sizeViolation .exceedsMaxFrameSize t s] else []) ++
  match t with
  | .data => padHeaderViolations t s h.padded 0 l
  | .headers => padHeaderViolations t s h.padded (if h.priorityFlag then 5 else 0) l
  | .priority => if l != 5 then [sizeViolation .priorityLength t s] else []
  | .rstStream => if l != 4 then [conn .rstStreamLength .frameSizeError] else []
  | .settings =>
    (if h.ack && l != 0 then [conn .settingsAckLength .frameSizeError] else []) ++
      (if l % 6 != 0 then [conn .settingsLength .frameSizeError] else [])
  | .pushPromise => padHeaderViolations t s h.padded 4 l
  | .ping => if l != 8 then [conn .pingLength .frameSizeError] else []
  | .goaway => if l < 8 then [sizeViolation .tooSmall t s] else []
  | .windowUpdate => if l != 4 then [conn .windowUpdateLength .frameSizeError] else []
  | .continuation => []
  | .unknown _ => []

theorem padHeaderViolations_sub (t : FrameType) (s : Nat) (padded : Bool) (fixed : Nat)
    (p : Bytes) (v : Violation) (hv : v ∈ padHeaderViolations t s padded fixed p.length) :
    v ∈ padViolations t s padded fixed p := by
  unfold padHeaderViolations at hv
  unfold padViolations
  cases padded <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · split at hv
    · simp only [*, ↓reduceIte]
    · cases hv
  · split at hv
    · simp only [*, ↓reduceIte]
    · cases hv

/-- A violation the header shows is a violation of the frame, for every
payload of the length the header declares. -/
theorem headerViolations_sub (m : Nat) (h : FrameHeader) (p : Bytes) (v : Violation)
    (hl : p.length = h.length) (hv : v ∈ headerViolations m h) :
    v ∈ frameViolations m h p := by
  unfold headerViolations at hv
  unfold frameViolations structuralViolations
  rw [← hl] at hv
  simp only [List.mem_append] at hv ⊢
  rcases hv with hv | hv
  · exact Or.inl (by rw [← hl]; exact hv)
  · refine Or.inr ?_
    generalize FrameType.ofNat h.type = t at hv ⊢
    cases t <;> first
      | exact padHeaderViolations_sub _ _ _ _ _ _ hv
      | exact hv

/-- What the reader reports for the received octets: a need for more octets,
one complete frame (its header, payload and meaning or violation) and the
octets after it, or a frame rejected from its header alone (its header and
violation; its payload is the `h.length` octets after the 9-octet header,
received or not). -/
inductive ReadResult where
  | more
  | frame (h : FrameHeader) (p : Bytes) (decoded : Except Violation Frame) (rest : Bytes)
  | early (h : FrameHeader) (v : Violation)

/- RFC 9113 §5.2.2, verbatim:

   Even with full awareness of the current bandwidth * delay product,
   implementation of flow control can be difficult.  Endpoints MUST read
   and process HTTP/2 frames from the TCP receive buffer as soon as data
   is available.  Failure to read promptly could lead to a deadlock when
   critical frames, such as WINDOW_UPDATE, are not read and acted upon.
   Reading frames promptly does not expose endpoints to resource
   exhaustion attacks, as HTTP/2 flow control limits resource
   commitments.
-/

/-- §4.1, §4.2: the reader may wait while no complete frame starts the octets
(`splitFrame`), and must not once one does; a complete frame is split off and
decoded as `DecodeAllowed` permits. Once the 9-octet header is read, a frame
whose header alone shows a violation (`headerViolations`) may be rejected
without reading its payload, with the same scope rule as `DecodeAllowed`
(a stream error only when the header shows no required connection error). -/
def ReadAllowed (m : Nat) (bs : Bytes) : ReadResult → Prop
  | .more => splitFrame bs = none
  | .frame h p d rest => splitFrame bs = some (h, p, rest) ∧ DecodeAllowed m h p d
  | .early h v => (∃ rest, parseHeader bs = some (h, rest)) ∧ v ∈ headerViolations m h ∧
      (v.scope ≠ .connection →
        ∀ w ∈ headerViolations m h, w.mandatory = true → w.scope ≠ .connection)

/-- §6.3: a PRIORITY frame of four octets on stream 3 has exactly one violation,
the stream error FRAME_SIZE_ERROR. -/
example : frameViolations minMaxFrameSize ⟨4, 2, 0, false, 3⟩ [0, 0, 0, 0] =
    [⟨.priorityLength, .stream 3, .frameSizeError, true⟩] := by decide +kernel

/-- §4.1, §6.5: an empty SETTINGS frame is a complete frame, so the only
report allowed on its octets is that frame, with nothing left. -/
example (r : ReadResult) (h : ReadAllowed minMaxFrameSize (encode (.settings false [])) r) :
    r = .frame ⟨0, 4, 0, false, 0⟩ [] (.ok (.settings false [])) [] := by
  have hs : splitFrame (encode (.settings false [])) = some (⟨0, 4, 0, false, 0⟩, [], []) := by
    decide +kernel
  have hd : decodeFrame ⟨0, 4, 0, false, 0⟩ [] = some (.settings false []) := by decide +kernel
  have hv : frameViolations minMaxFrameSize ⟨0, 4, 0, false, 0⟩ [] = [] := by decide +kernel
  cases r with
  | more => simp [ReadAllowed, hs] at h
  | frame h' p d rest =>
    obtain ⟨hsplit, hdec⟩ := h
    rw [hs] at hsplit
    simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    cases d with
    | ok f =>
      obtain ⟨-, hf⟩ := hdec
      rw [hd] at hf
      cases hf
      rfl
    | error v =>
      obtain ⟨hmem, -⟩ := hdec
      rw [hv] at hmem
      cases hmem
  | early h' v =>
    obtain ⟨⟨rest, hp⟩, hmem, -⟩ := h
    have hh : parseHeader (encode (.settings false [])) = some (⟨0, 4, 0, false, 0⟩, []) := by
      decide +kernel
    have he : headerViolations minMaxFrameSize ⟨0, 4, 0, false, 0⟩ = [] := by decide +kernel
    rw [hh] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    rw [he] at hmem
    cases hmem

/-- §4.2, §6.3: the 9-octet header of a PRIORITY frame on stream 3 declaring
four octets may be rejected with the stream FRAME_SIZE_ERROR before any of its
payload arrives. -/
example : ReadAllowed minMaxFrameSize (encodeHeader ⟨4, 2, 0, false, 3⟩)
    (.early ⟨4, 2, 0, false, 3⟩ ⟨.priorityLength, .stream 3, .frameSizeError, true⟩) :=
  ⟨⟨[], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- §4.2: the header of a HEADERS frame on stream 1 declaring 2^14 + 1 octets,
over the default SETTINGS_MAX_FRAME_SIZE, may be rejected with the connection
FRAME_SIZE_ERROR before any of its payload arrives. -/
example : ReadAllowed minMaxFrameSize (encodeHeader ⟨2 ^ 14 + 1, 1, 0, false, 1⟩)
    (.early ⟨2 ^ 14 + 1, 1, 0, false, 1⟩
      ⟨.exceedsMaxFrameSize, .connection, .frameSizeError, true⟩) :=
  ⟨⟨[], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

end Http2
