/-!
# HTTP/2 framing layer: specification from RFC 9113

## MUST and MUST NOT coverage

Names in this table are in `Http2`. Receive errors are selected by
`ReceiveAllowed`, emitted by `ResponseFrames`, and incorporated by `Conn.Step`;
send restrictions are required by `SendValid`. Separate entries distinguish
the sender and receiver obligations even when they use the same predicate.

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
| §4.3 | Treat any field block decoding error as connection COMPRESSION_ERROR. | `fieldSectionViolations`, `rfcHpackDecoder` |
| §4.3.1 | After acknowledging a capacity reduction, the encoder starts the next block with a conforming size update. | `reducedBound`, `SendCompressionValid`, `sizeUpdatePrefixOk` |
| §4.3.1 | Reject omission of that update after an acknowledged reduction with connection COMPRESSION_ERROR. | `fieldSectionViolations`, `compressionViolations` |
| §5.1 idle | Reject frames other than HEADERS or PRIORITY with connection PROTOCOL_ERROR; reject a promise referring to a non-idle stream. | `stateViolations`, `pushViolations` |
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
| §6.9.2 | Track negative windows and send no new flow-controlled data until positive. | `Conn.sendStreamDelta`, `Conn.sendStreamBlocked`, `fitsWindows` |
| §6.9.2 | An initial-window change overflowing any window causes connection FLOW_CONTROL_ERROR. | `initialWindowViolations` |
| §6.9.3 | Be prepared for DATA already in flight after reducing a receive window. | `Conn.localViews`, `receiveViolationsAt`, `Conn.localInitialWindowMax` |
| §6.10 | Without END_HEADERS, CONTINUATION must continue on the same stream; reject other frames with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §6.10 | CONTINUATION requires a nonzero identifier; reject zero with connection PROTOCOL_ERROR. | `streamIdViolations`, `sendViolations` |
| §6.10 | CONTINUATION requires an unfinished HEADERS, PUSH_PROMISE or CONTINUATION; reject violations with connection PROTOCOL_ERROR. | `fieldBlockViolations`, `sendViolations` |
| §7 | Unknown error codes cause no special behavior. | `ErrorCode.ofNat`, `substitutes`, `Conn.afterRecv` |
| §8.4 | Servers reject any PUSH_PROMISE with connection PROTOCOL_ERROR. | `pushViolations` |

Driver scheduling (§5.2.2), extension negotiation and safe initial values for
new extension settings (§5.5), and protection of persistently stored GOAWAY
debug data (§6.8) require operations outside this base framing model. They
remain external obligations, not claims discharged by a framing predicate.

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
  SETTINGS_HEADER_TABLE_SIZE. The referenced RFC 7541 codec is stated here:
  integers, literals, static and dynamic indexing, Huffman decoding,
  eviction, ordered decoded fields, and never-indexed fields.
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
  refused or discarded, is decompressed into the decoder context
  (`Conn.decoderLog`); a block that does not decode, or that does not open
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
* §6.9.2: a window that became negative remains blocked at zero, until it
  becomes positive. WINDOW_UPDATE normally restores credit; an increase in
  SETTINGS_INITIAL_WINDOW_SIZE can also restore positive credit because it
  adjusts the same window. Empty END_STREAM remains allowed (§6.9.1).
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

/-- Big-endian unsigned value of an octet string (§2.2). -/
def beNat (bs : Bytes) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `k`-octet big-endian encoding of `n` (only meaningful when
`n < 256 ^ k`). -/
def beBytes (n : Nat) : Nat → Bytes
  | 0 => []
  | k + 1 => beBytes (n / 256) k ++ [UInt8.ofNat (n % 256)]

/-- Bit `i` (0 = least significant) of `n`. -/
def bit (n i : Nat) : Bool := (n / 2 ^ i) % 2 == 1

/-! ## Limits -/

/-- §5.1.1: stream identifiers are unsigned 31-bit integers. -/
def maxStreamId : Nat := 2 ^ 31 - 1

/-- §6.9.1: a flow-control window may not exceed 2^31-1 octets; also the
largest WINDOW_UPDATE increment (§6.9) and SETTINGS_INITIAL_WINDOW_SIZE value
(§6.5.2). -/
def maxWindow : Nat := 2 ^ 31 - 1

/-- §4.2, §6.5.2: the initial and smallest value of SETTINGS_MAX_FRAME_SIZE. -/
def minMaxFrameSize : Nat := 2 ^ 14

/-- §4.2, §6.5.2: the largest value of SETTINGS_MAX_FRAME_SIZE. -/
def maxMaxFrameSize : Nat := 2 ^ 24 - 1

/-- §6.9.2, §6.5.2: initial stream and connection window, 65,535 octets. -/
def defaultWindow : Nat := 65535

/-- §4.3.1, §6.5.2: initial SETTINGS_HEADER_TABLE_SIZE, 4,096 octets. -/
def defaultHeaderTableSize : Nat := 4096

/-! ## Endpoints and stream identifiers -/

/-- §2.2: the client initiates the connection; the server accepts it. -/
inductive Role where
  | client
  | server
  deriving DecidableEq, Repr

/-- The other endpoint. -/
def Role.peer : Role → Role
  | .client => .server
  | .server => .client

/-- §5.1.1: streams initiated by a client use odd identifiers, streams
initiated by a server even identifiers; identifier 0 is never a stream. -/
def Role.initiates (r : Role) (id : Nat) : Bool :=
  id != 0 && id ≤ maxStreamId &&
    (match r with
     | .client => id % 2 == 1
     | .server => id % 2 == 0)

/-! ## Error codes (§7) -/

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

/-- §7: "Unknown or unsupported error codes MUST NOT trigger any special
behavior. These MAY be treated by an implementation as being equivalent to
INTERNAL_ERROR." `TreatedAs received meaning` holds for each meaning a
receiver may give a received code. -/
def ErrorCode.TreatedAs (received meaning : ErrorCode) : Prop :=
  meaning = received ∨
    (∃ c, received = .unknown c) ∧ meaning = .internalError

/-! ## Frame types and flags (§4.1, §6) -/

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

/-- §6.2, §6.3: the (deprecated) priority fields: Exclusive (1 bit), Stream
Dependency (31 bits), Weight (unsigned 8 bits). RFC 9113 states no rule on
their values beyond their widths (§5.3.2). -/
structure Priority where
  exclusive : Bool
  dependency : Nat
  weight : Nat
  deriving DecidableEq, Repr

/-- §6.5.1: one setting: a 16-bit identifier and a 32-bit value. -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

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

/-- §4.1, §6: the octets of a frame on the wire. The choices a sender has
(whether and how much to pad, whether to include priority fields, how to
split a field block, the PING data, the GOAWAY debug data) are all fields of
`Frame`. A frame an endpoint sends on its own is `encode f` for some `f`
with `SendValid` (see `Emits`); the RST_STREAM or GOAWAY that reports an
error in a received frame is given by `ResponseFrames`. -/
def encode (f : Frame) : Bytes := encodeHeader f.header ++ f.payload

/-! ## Stream states (§5.1, §5.1.1) -/

/-- §5.1: how a closed stream was closed, as far as the rules for frames
received on it differ. -/
inductive ClosedBy where
  /-- This endpoint sent RST_STREAM. `peerMaySend` holds when the stream was
  open or half-closed (local) at that time. §5.1: the endpoint then "could
  receive any type of frame" sent before the peer processed the RST_STREAM
  and "MUST minimally process and then discard" them; §6.6: it "MUST handle
  PUSH_PROMISE frames that might have been created before the RST_STREAM
  frame is received and processed". From any other state, §5.1: it "might
  receive a WINDOW_UPDATE or RST_STREAM frame from its peer in the time
  before the peer receives and processes the frame that closes the
  stream". -/
  | localReset (peerMaySend : Bool)
  /-- This endpoint's END_STREAM closed the stream (sent on a half-closed
  (remote) stream). §5.1: it "might receive a WINDOW_UPDATE or RST_STREAM
  frame" sent before the peer processed it. -/
  | localEndStream
  /-- The peer's frame closed the stream: its END_STREAM on a half-closed
  (local) stream, its END_STREAM on HEADERS that opened a reserved (remote)
  stream, or its RST_STREAM. `localEndStreamSent` holds when this endpoint
  had sent END_STREAM on the stream (it was half-closed (local)). §5.1: "An
  endpoint that sends a frame with the END_STREAM flag set ... might receive
  a WINDOW_UPDATE or RST_STREAM frame from its peer in the time before the
  peer receives and processes the frame that closes the stream": the peer
  may have sent its END_STREAM from its own open state and then, from
  half-closed (local), a RST_STREAM, before it processed this endpoint's
  END_STREAM. -/
  | peerClosed (localEndStreamSent : Bool)
  /-- §5.1.1: the stream never left the idle state and was closed when a
  stream with a higher identifier of the same initiator was opened or
  reserved: "an endpoint may skip a stream identifier, with the effect being
  that the skipped stream is immediately closed". -/
  | skipped
  deriving DecidableEq, Repr

/-- §5.1: the states of a stream in one endpoint's view. `closed` records
how it closed, whether this endpoint has sent RST_STREAM on it (§5.4: "The
first stream error reported for a given stream prevents any other errors on
that stream from being reported"; §5.4.2: "A RST_STREAM is the last frame
that an endpoint can send on a stream"), and whether this endpoint knows the
peer processed the frame that closed it (§5.1: "Endpoints MAY use other
signals to detect that a peer has received the frames that caused the stream
to enter the closed state"). -/
inductive StreamState where
  | idle
  | reservedLocal
  | reservedRemote
  | «open»
  | halfClosedLocal
  | halfClosedRemote
  | closed (by_ : ClosedBy) (resetSent : Bool) (peerSawClose : Bool)
  deriving DecidableEq, Repr

/-- §5.1.1: the endpoint that initiates stream `s`: odd identifiers are the
client's, even identifiers the server's. -/
def initiatorOf (s : Nat) : Role := if s % 2 == 1 then .client else .server

/-- One endpoint's view of all streams of a connection. A stream that has
never left the idle state through its own transition has `used = none`; its
state follows from §5.1.1 (`Streams.state`). -/
structure Streams where
  /-- §5.1.1: the highest identifier the client has opened (0: none). -/
  maxClient : Nat
  /-- §5.1.1: the highest identifier the server has opened or reserved
  (0: none). -/
  maxServer : Nat
  /-- The state of each stream that has left the idle state. -/
  used : Nat → Option StreamState
  /-- §6.4: this endpoint has received a RST_STREAM on the stream ("After
  receiving a RST_STREAM on a stream, the receiver MUST NOT send additional
  frames for that stream, except for PRIORITY"). -/
  resetReceived : Nat → Bool

/-- §5.1: "All streams start in the idle state." -/
def Streams.init : Streams := ⟨0, 0, fun _ => none, fun _ => false⟩

/-- The highest identifier initiator `r` has used. -/
def Streams.maxOf (ss : Streams) : Role → Nat
  | .client => ss.maxClient
  | .server => ss.maxServer

/-- §5.1, §5.1.1: the state of stream `s`. A stream that never left the idle
state is idle while its identifier is above every identifier its initiator
has used, and closed otherwise: "When a stream transitions out of the idle
state, all streams in the idle state that might have been opened by the peer
with a lower-valued stream identifier immediately transition to closed", and
"Stream identifiers cannot be reused." -/
def Streams.state (ss : Streams) (s : Nat) : StreamState :=
  match ss.used s with
  | some st => st
  | none =>
    if s == 0 || s > ss.maxOf (initiatorOf s) then .idle else .closed .skipped false false

/-- Set the state of stream `s`. -/
def Streams.set (ss : Streams) (s : Nat) (st : StreamState) : Streams :=
  { ss with used := fun i => if i == s then some st else ss.used i }

/-- §5.1.1: record that stream `s` was opened or reserved by its initiator. -/
def Streams.bump (ss : Streams) (s : Nat) : Streams :=
  match initiatorOf s with
  | .client => { ss with maxClient := max ss.maxClient s }
  | .server => { ss with maxServer := max ss.maxServer s }

/-- §5.1: the state after this endpoint sends RST_STREAM ("Either endpoint
can send a RST_STREAM frame ... causing it to transition immediately to
closed"). -/
def StreamState.afterLocalReset : StreamState → StreamState
  | .closed by_ _ saw => .closed by_ true saw
  | .open | .halfClosedLocal => .closed (.localReset true) true false
  | _ => .closed (.localReset false) true false

/-- §5.1: the transition caused by sending frame `f`. HEADERS opens an idle
stream (half-closed (local) at once with END_STREAM) and opens a reserved
(local) stream "in a half-closed (remote) state"; END_STREAM moves open to
half-closed (local) and half-closed (remote) to closed; PUSH_PROMISE
reserves the promised stream as reserved (local); RST_STREAM closes the
stream. CONTINUATION causes no transition ("they are effectively part of the
HEADERS or PUSH_PROMISE that they follow"). -/
def Streams.onSend (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedLocal else .open)
    | .reservedLocal =>
      ss.set s (if es then .closed .localEndStream false false else .halfClosedRemote)
    | .open => if es then ss.set s .halfClosedLocal else ss
    | .halfClosedRemote => if es then ss.set s (.closed .localEndStream false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedLocal
      | .halfClosedRemote => ss.set s (.closed .localEndStream false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedLocal
  | .rstStream s _ => ss.set s (ss.state s).afterLocalReset
  | _ => ss

/-- §5.1: the transition caused by receiving and accepting frame `f`.
HEADERS opens an idle stream (half-closed (remote) at once with END_STREAM)
and moves reserved (remote) to half-closed (local); END_STREAM moves open to
half-closed (remote) and half-closed (local) to closed; PUSH_PROMISE
reserves the promised stream as reserved (remote), "even when the
PUSH_PROMISE frame is received on a closed stream"; RST_STREAM closes the
stream. -/
def Streams.onRecv (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedRemote else .open)
    | .reservedRemote =>
      ss.set s (if es then .closed (.peerClosed false) false false else .halfClosedLocal)
    | .open => if es then ss.set s .halfClosedRemote else ss
    | .halfClosedLocal =>
      if es then ss.set s (.closed (.peerClosed true) false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedRemote
      | .halfClosedLocal => ss.set s (.closed (.peerClosed true) false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedRemote
  | .rstStream s _ =>
    let ss' : Streams :=
      { ss with resetReceived := fun i => if i == s then true else ss.resetReceived i }
    match ss.state s with
    | .closed .. => ss'
    | _ => ss'.set s (.closed (.peerClosed false) false true)
  | _ => ss

/-- §5.1: this endpoint has a signal that the peer processed the frames that
closed stream `s`. -/
def Streams.markPeerSaw (ss : Streams) (s : Nat) : Streams :=
  match ss.state s with
  | .closed by_ r _ => ss.set s (.closed by_ r true)
  | _ => ss

/-! ## Settings (§6.5) -/

/-- §6.5.2: the value of each defined setting; `none` means unlimited. The
default values are the initial values of §6.5.2. -/
structure Settings where
  headerTableSize : Nat := defaultHeaderTableSize
  enablePush : Nat := 1
  maxConcurrentStreams : Option Nat := none
  initialWindowSize : Nat := defaultWindow
  maxFrameSize : Nat := minMaxFrameSize
  maxHeaderListSize : Option Nat := none
  deriving DecidableEq, Repr

/-- §6.5.2: the initial values. For a server, §6.5.2 says the initial
ENABLE_PUSH value "has no effect, and is equivalent to the value 0". -/
def Settings.initial : Settings := {}

/-- §6.5: "Each parameter in a SETTINGS frame replaces any existing value for
that parameter"; unknown identifiers are ignored (§6.5.2). -/
def Settings.apply (s : Settings) (p : Setting) : Settings :=
  match SettingId.ofNat p.id with
  | .headerTableSize => { s with headerTableSize := p.value }
  | .enablePush => { s with enablePush := p.value }
  | .maxConcurrentStreams => { s with maxConcurrentStreams := some p.value }
  | .initialWindowSize => { s with initialWindowSize := p.value }
  | .maxFrameSize => { s with maxFrameSize := p.value }
  | .maxHeaderListSize => { s with maxHeaderListSize := some p.value }
  | .unknown _ => s

/-- §6.5, §6.5.3: settings are processed in the order they appear; the value
of each setting is the last one seen. -/
def Settings.applyAll (s : Settings) (ps : List Setting) : Settings :=
  ps.foldl Settings.apply s

/-! ## Errors and rules (§5.4) -/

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
  /-- §4.2, §6.1, §6.2, §6.6: PADDED is set but the payload has no room for
  the Pad Length field. -/
  | padLengthMissing
  /-- §6.1, §6.2, §6.6: "If the length of the padding is the length of the
  frame payload or greater, the recipient MUST treat this as a connection
  error of type PROTOCOL_ERROR." -/
  | padTooLong
  /-- §4.2: the frame "is too small to contain mandatory frame data" (the
  HEADERS priority fields, the PUSH_PROMISE Promised Stream ID, the GOAWAY
  fixed fields). -/
  | tooSmall
  /-- §6.1, §6.2, §6.6: "A receiver is not obligated to verify padding but
  MAY treat non-zero padding as a connection error of type PROTOCOL_ERROR." -/
  | nonZeroPadding
  /-- §6.3: "A PRIORITY frame with a length other than 5 octets MUST be
  treated as a stream error of type FRAME_SIZE_ERROR." -/
  | priorityLength
  /-- §6.4: RST_STREAM length other than 4: connection FRAME_SIZE_ERROR. -/
  | rstStreamLength
  /-- §6.5: SETTINGS with ACK and nonzero length: connection
  FRAME_SIZE_ERROR. -/
  | settingsAckLength
  /-- §6.5: SETTINGS length not a multiple of 6: connection
  FRAME_SIZE_ERROR. -/
  | settingsLength
  /-- §6.7: PING length other than 8: connection FRAME_SIZE_ERROR. -/
  | pingLength
  /-- §6.9: WINDOW_UPDATE length other than 4: connection
  FRAME_SIZE_ERROR. -/
  | windowUpdateLength
  /-- §6.1, §6.2, §6.3, §6.4, §6.6, §6.10: the frame must be associated with a
  stream but carries stream identifier 0. -/
  | streamIdZero
  /-- §6.5, §6.7, §6.8: the frame applies to the connection but carries a
  nonzero stream identifier. -/
  | streamIdNonZero
  /-- §4.3, §5.5, §6.2, §6.6, §6.10: inside a field block, a frame other than
  CONTINUATION on the same stream arrived. -/
  | fieldBlockInterrupted
  /-- §6.10: CONTINUATION not preceded by HEADERS, PUSH_PROMISE or
  CONTINUATION without END_HEADERS. -/
  | unexpectedContinuation
  /-- §5.1: on an idle stream, a frame other than HEADERS or PRIORITY. -/
  | idleFrame
  /-- §5.1, §5.1.1: HEADERS on an idle stream the peer may not open (a
  server-initiated stream, or any idle stream when the receiver is the
  client). -/
  | idleHeaders
  /-- §6.4: RST_STREAM on an idle stream. -/
  | rstStreamIdle
  /-- §5.1: on a reserved (local) stream, a frame other than RST_STREAM,
  PRIORITY or WINDOW_UPDATE. -/
  | reservedLocalFrame
  /-- §5.1: on a reserved (remote) stream, a frame other than HEADERS,
  RST_STREAM or PRIORITY. -/
  | reservedRemoteFrame
  /-- §5.1: on a half-closed (remote) stream, a frame other than
  WINDOW_UPDATE, PRIORITY or RST_STREAM: stream error STREAM_CLOSED. -/
  | halfClosedRemoteFrame
  /-- §5.1: on a closed stream, a frame other than PRIORITY: MAY be a
  connection error of type STREAM_CLOSED (with the §5.1 exceptions). -/
  | closedFrame
  /-- §5.1: on a closed stream whose closing the peer is known to have
  processed, a frame other than PRIORITY: MAY be a connection error of type
  PROTOCOL_ERROR. -/
  | closedAfterPeerSaw
  /-- §6.1: DATA on a stream that is not open or half-closed (local): stream
  error STREAM_CLOSED. -/
  | dataNotOpen
  /-- §5.1.2: a HEADERS frame that makes the receiver's advertised
  concurrent stream limit be exceeded: stream error PROTOCOL_ERROR or
  REFUSED_STREAM. -/
  | concurrencyExceeded
  /-- §8.4: a server receiving PUSH_PROMISE. -/
  | pushToServer
  /-- §6.5.2, §6.6: PUSH_PROMISE after this endpoint set ENABLE_PUSH to 0
  and received the acknowledgement. -/
  | pushDisabled
  /-- §6.6: PUSH_PROMISE on a stream that is neither open nor half-closed
  (local). -/
  | pushOnBadStream
  /-- §6.6, §5.1.1: PUSH_PROMISE promising an illegal stream identifier. -/
  | pushIllegalPromisedId
  /-- §6.5.2: ENABLE_PUSH value other than 0 or 1. -/
  | enablePushValue
  /-- §6.5.2: a client receiving ENABLE_PUSH set to 1. -/
  | enablePushFromServer
  /-- §6.5.2: INITIAL_WINDOW_SIZE above 2^31-1: connection
  FLOW_CONTROL_ERROR. -/
  | initialWindowSizeValue
  /-- §6.5.2: MAX_FRAME_SIZE outside 2^14 .. 2^24-1: connection
  PROTOCOL_ERROR. -/
  | maxFrameSizeValue
  /-- §6.9.2: an INITIAL_WINDOW_SIZE change makes a flow-control window
  exceed 2^31-1: connection FLOW_CONTROL_ERROR. -/
  | initialWindowOverflow
  /-- §6.9: WINDOW_UPDATE increment of 0: stream PROTOCOL_ERROR, or
  connection error on stream 0. -/
  | zeroIncrement
  /-- §6.9.1: WINDOW_UPDATE makes a window exceed 2^31-1:
  FLOW_CONTROL_ERROR, stream or connection as appropriate. -/
  | windowOverflow
  /-- §5.2.1, §7: DATA exceeding the window the receiver advertised; the
  FLOW_CONTROL_ERROR code applies ("the endpoint detected that its peer
  violated the flow-control protocol"); §5.4: an endpoint "MAY use any
  applicable error code". -/
  | flowControlExceeded
  /-- §6.9: "A receiver MAY respond with a stream error or connection error
  of type FLOW_CONTROL_ERROR if it is unable to accept a frame" exempt from
  flow control, when it cannot assign resources to it. -/
  | cannotAssignResources
  /-- §4.3: the field block does not decompress: connection
  COMPRESSION_ERROR. -/
  | fieldBlockDecode
  /-- §4.3.1: the first field block after an acknowledged reduction of
  SETTINGS_HEADER_TABLE_SIZE does not start with a conformant Dynamic Table
  Size Update: connection COMPRESSION_ERROR. -/
  | missingTableSizeUpdate
  /-- §3.4: invalid connection preface: connection PROTOCOL_ERROR. -/
  | invalidPreface
  /-- §5.1.1: "An endpoint that receives an unexpected stream identifier MUST
  respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR":
  HEADERS on a skipped stream, whose identifier is below one its initiator
  has already used. -/
  | unexpectedStreamId
  /-- §6.5.3: "If the sender of a SETTINGS frame does not receive an
  acknowledgment within a reasonable amount of time, it MAY issue a
  connection error (Section 5.4.1) of type SETTINGS_TIMEOUT." -/
  | settingsTimeout
  /-- §6.5: an incomplete SETTINGS frame when the input ends. -/
  | incompleteSettings
  deriving DecidableEq, Repr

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

/-- RFC 7541 §5.1 (referenced by §4.3.1): decode an HPACK integer with an
`n`-bit prefix from the low bits of the first octet. -/
def hpackInt (n : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    let m := 2 ^ n - 1
    let i := b.toNat % 2 ^ n
    if i < m then some (i, rest) else hpackIntCont m 0 rest
where
  hpackIntCont (acc shift : Nat) : Bytes → Option (Nat × Bytes)
    | [] => none
    | b :: rest =>
      let acc' := acc + (b.toNat % 128) * 2 ^ shift
      if b.toNat ≥ 128 then hpackIntCont acc' (shift + 7) rest else some (acc', rest)

/-- §4.3.1 (RFC 7541 §6.3): the block starts with a Dynamic Table Size Update
(first three bits 001, a 5-bit prefix integer) that sets the table size to at
most `limit`. -/
def startsWithSizeUpdateAtMost (block : Bytes) (limit : Nat) : Bool :=
  match block with
  | b :: _ =>
    b.toNat / 32 == 1 &&
      (match hpackInt 5 block with
       | some (v, _) => v ≤ limit
       | none => false)
  | [] => false

/-- §4.3.1: the first octets of a field block not yet complete can still
start a conformant Dynamic Table Size Update: no octets yet, or the 001 bit
pattern followed by an integer that is either incomplete or at most
`limit`. -/
def sizeUpdatePrefixOk (block : Bytes) (limit : Nat) : Bool :=
  match block with
  | b :: _ =>
    b.toNat / 32 == 1 &&
      (match hpackInt 5 block with
       | some (v, _) => v ≤ limit
       | none => true)
  | [] => true

/-- §4.3.1 (RFC 7541 §4.2, §6.3): the sizes set by the Dynamic Table Size
Update instructions at the start of a field block, in order. Each instruction
takes at least one octet, so `fuel` = the block length reads them all. -/
def leadingSizeUpdates : Nat → Bytes → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: rest =>
    if b.toNat / 32 == 1 then
      match hpackInt 5 (b :: rest) with
      | some (v, rest') => v :: leadingSizeUpdates fuel rest'
      | none => []
    else []

/-- §4.3.1: the dynamic table size after a field block: "An HPACK encoder
declares the size of the dynamic table with a Dynamic Table Size Update
instruction". The last size the block's leading updates set, else `cur`. -/
def tableSizeAfter (cur : Nat) (block : Bytes) : Nat :=
  (leadingSizeUpdates block.length block).getLastD cur

/-- The SETTINGS_HEADER_TABLE_SIZE values in a SETTINGS frame, in order. -/
def headerTableSizes (ps : List Setting) : List Nat :=
  (ps.filter (fun p => SettingId.ofNat p.id == .headerTableSize)).map (·.value)

/-- The smaller of a pending bound and `m`. -/
def minOpt (o : Option Nat) (m : Nat) : Nat :=
  match o with
  | some k => min k m
  | none => m

/-- §4.3.1: after acknowledging (or receiving the acknowledgement of) a
SETTINGS frame, the bound the next field block must open with: each
SETTINGS_HEADER_TABLE_SIZE value below the current dynamic table size
`cur` ("reduces the maximum below the current size of the dynamic table")
lowers it. RFC 7541 §4.2: when the maximum changes more than once, "the
smallest maximum size that occurs in that interval MUST be signaled". -/
def reducedBound (due : Option Nat) (cur : Nat) (ps : List Setting) : Option Nat :=
  (headerTableSizes ps).foldl (fun acc m => if m < cur then some (minOpt acc m) else acc) due

/-- What the HPACK decoder context of an endpoint has seen, in order (§4.3.1):
a new maximum table size taking effect, or a complete field block. -/
inductive HpackEvent where
  /-- A SETTINGS_HEADER_TABLE_SIZE value this endpoint sent took effect: the
  peer acknowledged it (§4.3.1: "takes effect when the endpoint acknowledges
  settings"). -/
  | maxSize (n : Nat)
  /-- A complete field block was decompressed (§4.3). -/
  | block (b : Bytes)
  deriving DecidableEq, Repr

/-- RFC 7541 decoder signature, retained for callers of the original API.
`ReceiveAllowed` and `Conn.Run.Conforms` require the concrete decoder below;
an arbitrary Boolean function cannot replace the compression rules. -/
abbrev HpackDecoder := List HpackEvent → Bytes → Bool


/-! ### RFC 7541 decoding -/

/-- RFC 7541 Appendix A: ASCII octets used by the fixed HPACK static table. Field names and values
on the wire remain arbitrary octet strings. -/
def hpackText (s : String) : Bytes :=
  s.toList.map (fun ch => UInt8.ofNat ch.toNat)

/-- RFC 7541 Appendix A, in its specified index order. -/
def hpackStaticTable : List (Bytes × Bytes) :=
  ([
    (":authority", ""),
    (":method", "GET"),
    (":method", "POST"),
    (":path", "/"),
    (":path", "/index.html"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "200"),
    (":status", "204"),
    (":status", "206"),
    (":status", "304"),
    (":status", "400"),
    (":status", "404"),
    (":status", "500"),
    ("accept-charset", ""),
    ("accept-encoding", "gzip, deflate"),
    ("accept-language", ""),
    ("accept-ranges", ""),
    ("accept", ""),
    ("access-control-allow-origin", ""),
    ("age", ""),
    ("allow", ""),
    ("authorization", ""),
    ("cache-control", ""),
    ("content-disposition", ""),
    ("content-encoding", ""),
    ("content-language", ""),
    ("content-length", ""),
    ("content-location", ""),
    ("content-range", ""),
    ("content-type", ""),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("expect", ""),
    ("expires", ""),
    ("from", ""),
    ("host", ""),
    ("if-match", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("if-range", ""),
    ("if-unmodified-since", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("max-forwards", ""),
    ("proxy-authenticate", ""),
    ("proxy-authorization", ""),
    ("range", ""),
    ("referer", ""),
    ("refresh", ""),
    ("retry-after", ""),
    ("server", ""),
    ("set-cookie", ""),
    ("strict-transport-security", ""),
    ("transfer-encoding", ""),
    ("user-agent", ""),
    ("vary", ""),
    ("via", ""),
    ("www-authenticate", "")
  ] : List (String × String)).map (fun p => (hpackText p.1, hpackText p.2))

/-- RFC 7541 Appendix B. Entries are the least-significant-bit-aligned code
and its bit length, in symbol order. Symbol 256 is EOS. -/
def hpackHuffmanCodes : List (Nat × Nat) :=
  [
    (0x1ff8, 13), (0x7fffd8, 23), (0xfffffe2, 28), (0xfffffe3, 28), (0xfffffe4, 28), (0xfffffe5, 28),
    (0xfffffe6, 28), (0xfffffe7, 28), (0xfffffe8, 28), (0xffffea, 24), (0x3ffffffc, 30), (0xfffffe9, 28),
    (0xfffffea, 28), (0x3ffffffd, 30), (0xfffffeb, 28), (0xfffffec, 28), (0xfffffed, 28), (0xfffffee, 28),
    (0xfffffef, 28), (0xffffff0, 28), (0xffffff1, 28), (0xffffff2, 28), (0x3ffffffe, 30), (0xffffff3, 28),
    (0xffffff4, 28), (0xffffff5, 28), (0xffffff6, 28), (0xffffff7, 28), (0xffffff8, 28), (0xffffff9, 28),
    (0xffffffa, 28), (0xffffffb, 28), (0x14, 6), (0x3f8, 10), (0x3f9, 10), (0xffa, 12),
    (0x1ff9, 13), (0x15, 6), (0xf8, 8), (0x7fa, 11), (0x3fa, 10), (0x3fb, 10),
    (0xf9, 8), (0x7fb, 11), (0xfa, 8), (0x16, 6), (0x17, 6), (0x18, 6),
    (0x0, 5), (0x1, 5), (0x2, 5), (0x19, 6), (0x1a, 6), (0x1b, 6),
    (0x1c, 6), (0x1d, 6), (0x1e, 6), (0x1f, 6), (0x5c, 7), (0xfb, 8),
    (0x7ffc, 15), (0x20, 6), (0xffb, 12), (0x3fc, 10), (0x1ffa, 13), (0x21, 6),
    (0x5d, 7), (0x5e, 7), (0x5f, 7), (0x60, 7), (0x61, 7), (0x62, 7),
    (0x63, 7), (0x64, 7), (0x65, 7), (0x66, 7), (0x67, 7), (0x68, 7),
    (0x69, 7), (0x6a, 7), (0x6b, 7), (0x6c, 7), (0x6d, 7), (0x6e, 7),
    (0x6f, 7), (0x70, 7), (0x71, 7), (0x72, 7), (0xfc, 8), (0x73, 7),
    (0xfd, 8), (0x1ffb, 13), (0x7fff0, 19), (0x1ffc, 13), (0x3ffc, 14), (0x22, 6),
    (0x7ffd, 15), (0x3, 5), (0x23, 6), (0x4, 5), (0x24, 6), (0x5, 5),
    (0x25, 6), (0x26, 6), (0x27, 6), (0x6, 5), (0x74, 7), (0x75, 7),
    (0x28, 6), (0x29, 6), (0x2a, 6), (0x7, 5), (0x2b, 6), (0x76, 7),
    (0x2c, 6), (0x8, 5), (0x9, 5), (0x2d, 6), (0x77, 7), (0x78, 7),
    (0x79, 7), (0x7a, 7), (0x7b, 7), (0x7ffe, 15), (0x7fc, 11), (0x3ffd, 14),
    (0x1ffd, 13), (0xffffffc, 28), (0xfffe6, 20), (0x3fffd2, 22), (0xfffe7, 20), (0xfffe8, 20),
    (0x3fffd3, 22), (0x3fffd4, 22), (0x3fffd5, 22), (0x7fffd9, 23), (0x3fffd6, 22), (0x7fffda, 23),
    (0x7fffdb, 23), (0x7fffdc, 23), (0x7fffdd, 23), (0x7fffde, 23), (0xffffeb, 24), (0x7fffdf, 23),
    (0xffffec, 24), (0xffffed, 24), (0x3fffd7, 22), (0x7fffe0, 23), (0xffffee, 24), (0x7fffe1, 23),
    (0x7fffe2, 23), (0x7fffe3, 23), (0x7fffe4, 23), (0x1fffdc, 21), (0x3fffd8, 22), (0x7fffe5, 23),
    (0x3fffd9, 22), (0x7fffe6, 23), (0x7fffe7, 23), (0xffffef, 24), (0x3fffda, 22), (0x1fffdd, 21),
    (0xfffe9, 20), (0x3fffdb, 22), (0x3fffdc, 22), (0x7fffe8, 23), (0x7fffe9, 23), (0x1fffde, 21),
    (0x7fffea, 23), (0x3fffdd, 22), (0x3fffde, 22), (0xfffff0, 24), (0x1fffdf, 21), (0x3fffdf, 22),
    (0x7fffeb, 23), (0x7fffec, 23), (0x1fffe0, 21), (0x1fffe1, 21), (0x3fffe0, 22), (0x1fffe2, 21),
    (0x7fffed, 23), (0x3fffe1, 22), (0x7fffee, 23), (0x7fffef, 23), (0xfffea, 20), (0x3fffe2, 22),
    (0x3fffe3, 22), (0x3fffe4, 22), (0x7ffff0, 23), (0x3fffe5, 22), (0x3fffe6, 22), (0x7ffff1, 23),
    (0x3ffffe0, 26), (0x3ffffe1, 26), (0xfffeb, 20), (0x7fff1, 19), (0x3fffe7, 22), (0x7ffff2, 23),
    (0x3fffe8, 22), (0x1ffffec, 25), (0x3ffffe2, 26), (0x3ffffe3, 26), (0x3ffffe4, 26), (0x7ffffde, 27),
    (0x7ffffdf, 27), (0x3ffffe5, 26), (0xfffff1, 24), (0x1ffffed, 25), (0x7fff2, 19), (0x1fffe3, 21),
    (0x3ffffe6, 26), (0x7ffffe0, 27), (0x7ffffe1, 27), (0x3ffffe7, 26), (0x7ffffe2, 27), (0xfffff2, 24),
    (0x1fffe4, 21), (0x1fffe5, 21), (0x3ffffe8, 26), (0x3ffffe9, 26), (0xffffffd, 28), (0x7ffffe3, 27),
    (0x7ffffe4, 27), (0x7ffffe5, 27), (0xfffec, 20), (0xfffff3, 24), (0xfffed, 20), (0x1fffe6, 21),
    (0x3fffe9, 22), (0x1fffe7, 21), (0x1fffe8, 21), (0x7ffff3, 23), (0x3fffea, 22), (0x3fffeb, 22),
    (0x1ffffee, 25), (0x1ffffef, 25), (0xfffff4, 24), (0xfffff5, 24), (0x3ffffea, 26), (0x7ffff4, 23),
    (0x3ffffeb, 26), (0x7ffffe6, 27), (0x3ffffec, 26), (0x3ffffed, 26), (0x7ffffe7, 27), (0x7ffffe8, 27),
    (0x7ffffe9, 27), (0x7ffffea, 27), (0x7ffffeb, 27), (0xffffffe, 28), (0x7ffffec, 27), (0x7ffffed, 27),
    (0x7ffffee, 27), (0x7ffffef, 27), (0x7fffff0, 27), (0x3ffffee, 26), (0x3fffffff, 30)
  ]

/-- RFC 7541 Appendix B: find the symbol whose complete code matches the accumulated
bits. The symbol offset follows the fixed table order. -/
def hpackHuffmanSymbol (code width : Nat) : Nat → List (Nat × Nat) → Option Nat
  | _, [] => none
  | symbol, (value, length) :: rest =>
    if code == value && width == length then some symbol
    else hpackHuffmanSymbol code width (symbol + 1) rest

/-- RFC 7541 Section 5.2: decode bits in transmission order. EOS is forbidden
inside a string. A final incomplete code is valid only when it consists of
at most seven leading EOS bits, which are all one. -/
def hpackHuffmanBits (code width : Nat) (reversed : Bytes) :
    List Bool → Option Bytes
  | [] =>
    if width ≤ 7 && code == 2 ^ width - 1 then some reversed.reverse else none
  | next :: rest =>
    let code' := 2 * code + if next then 1 else 0
    let width' := width + 1
    match hpackHuffmanSymbol code' width' 0 hpackHuffmanCodes with
    | some symbol =>
      if symbol == 256 then none
      else hpackHuffmanBits 0 0 (UInt8.ofNat symbol :: reversed) rest
    | none =>
      if width' < 30 then hpackHuffmanBits code' width' reversed rest else none

/-- RFC 7541 Section 5.2: Huffman string decoding, including padding and EOS
validation against the exact Appendix B code. -/
def hpackHuffmanDecode (encoded : Bytes) : Option Bytes :=
  hpackHuffmanBits 0 0 []
    (encoded.flatMap (fun b => (List.range 8).map (fun i => bit b.toNat (7 - i))))

/-- RFC 7541 Section 5.2: the string length counts encoded octets. The
decoded bytes, rather than the encoded length, determine dynamic table
occupancy. Lengths beyond the available input and truncated integers fail. -/
def hpackString (encoded : Bytes) : Option (Bytes × Bytes) := do
  let first ← encoded.head?
  let (length, rest) ← hpackInt 7 encoded
  if length > rest.length then none else
    let content := rest.take length
    let decoded ← if bit first.toNat 7 then hpackHuffmanDecode content else some content
    pure (decoded, rest.drop length)

/-- A decoded field preserves its octet name and value and the never-indexed
instruction required when an intermediary forwards it (RFC 7541 Section
6.2.3). The decoded list retains representation order and duplicates. -/
structure HpackField where
  name : Bytes
  value : Bytes
  neverIndexed : Bool := false
  deriving DecidableEq, Repr

/-- RFC 7541 Section 4.1: dynamic entry size uses decoded name and value
lengths plus the specified thirty-two octet overhead. -/
def hpackEntrySize (entry : Bytes × Bytes) : Nat :=
  entry.1.length + entry.2.length + 32

/-- RFC 7541 Sections 4.3 and 4.4: retain the newest prefix that fits, thereby
evicting from the oldest end. Once an entry no longer fits, it and every
older entry must be evicted. -/
def hpackRetain (capacity : Nat) : List (Bytes × Bytes) → List (Bytes × Bytes)
  | [] => []
  | entry :: rest =>
    if hpackEntrySize entry ≤ capacity then
      entry :: hpackRetain (capacity - hpackEntrySize entry) rest
    else []

/-- RFC 7541 Sections 2.3 and 4, with RFC 9113 Section 4.3.1's acknowledged
maximum and the smallest reduction that the next block must signal. -/
structure HpackContext where
  entries : List (Bytes × Bytes) := []
  capacity : Nat := defaultHeaderTableSize
  maximum : Nat := defaultHeaderTableSize
  reducedMaximum : Option Nat := none
  deriving DecidableEq, Repr

/-- RFC 7541 Sections 2.3.3 and 6.1: index zero and indices beyond the
combined static and dynamic tables are decoding errors. -/
def HpackContext.lookup (context : HpackContext) (index : Nat) : Option (Bytes × Bytes) :=
  if index == 0 then none
  else if index ≤ hpackStaticTable.length then hpackStaticTable[index - 1]?
  else context.entries[index - hpackStaticTable.length - 1]?

/-- RFC 7541 Section 4.4: insertion occurs at the newest end. An entry larger
than the table capacity empties the table without itself being inserted. -/
def HpackContext.insert (context : HpackContext) (entry : Bytes × Bytes) : HpackContext :=
  { context with
    entries := if hpackEntrySize entry > context.capacity then []
      else entry :: hpackRetain (context.capacity - hpackEntrySize entry) context.entries }

/-- RFC 7541 Section 6.2: the indexed or literal name, followed by a literal
value. Name lookup precedes insertion and eviction, so a new field may name
an entry that its own insertion evicts. -/
def hpackLiteral (context : HpackContext) (prefixBits : Nat) (encoded : Bytes) :
    Option ((Bytes × Bytes) × Bytes) := do
  let (index, rest) ← hpackInt prefixBits encoded
  let (name, afterName) ←
    if index == 0 then hpackString rest
    else do
      let entry ← context.lookup index
      pure (entry.1, rest)
  let (value, afterValue) ← hpackString afterName
  pure ((name, value), afterValue)

/-- RFC 7541 Sections 3 and 6: sequential representation decoding.
Each representation consumes at least one octet; block length plus one
therefore supplies sufficient structural recursion fuel without imposing an
implementation limit. Size updates are permitted only before any field. -/
def hpackFields : Nat → HpackContext → Bool → Bytes →
    Option (HpackContext × List HpackField)
  | _, context, _, [] => some (context, [])
  | 0, _, _, _ :: _ => none
  | fuel + 1, context, leading, encoded@(first :: _) => do
    if first.toNat ≥ 128 then
      let (index, rest) ← hpackInt 7 encoded
      let entry ← context.lookup index
      let (next, fields) ← hpackFields fuel context false rest
      pure (next, ⟨entry.1, entry.2, false⟩ :: fields)
    else if first.toNat ≥ 64 then
      let (entry, rest) ← hpackLiteral context 6 encoded
      let (next, fields) ← hpackFields fuel (context.insert entry) false rest
      pure (next, ⟨entry.1, entry.2, false⟩ :: fields)
    else if first.toNat ≥ 32 then
      if !leading then none else
        let (capacity, rest) ← hpackInt 5 encoded
        if capacity > context.maximum then none else
          hpackFields fuel
            { context with capacity := capacity, entries := hpackRetain capacity context.entries }
            true rest
    else
      let (entry, rest) ← hpackLiteral context 4 encoded
      let (next, fields) ← hpackFields fuel context false rest
      pure (next, ⟨entry.1, entry.2, bit first.toNat 4⟩ :: fields)

/-- RFC 7541 Sections 4.2 and 6.3, RFC 9113 Section 4.3.1: a complete block
must begin with the smallest required reduction before any field can use
the previous table. Every representation and every string must decode. -/
def hpackBlock (context : HpackContext) (block : Bytes) :
    Option (HpackContext × List HpackField) :=
  let reductionSatisfied :=
    match context.reducedMaximum with
    | none => true
    | some maximum => startsWithSizeUpdateAtMost block maximum
  if reductionSatisfied then
    hpackFields (block.length + 1) { context with reducedMaximum := none } true block
  else none

/-- RFC 9113 §4.3.1, RFC 7541 §4.2: replay acknowledged maxima and decoded blocks. A
reduction is remembered until the next block signals it, including when a
later SETTINGS increases the maximum again. Invalid prior blocks make the
whole history invalid. -/
def hpackHistory (context : HpackContext) : List HpackEvent → Option HpackContext
  | [] => some context
  | .maxSize maximum :: rest =>
    if maximum ≥ 2 ^ 32 then none else
      hpackHistory
        { context with
          maximum := maximum
          reducedMaximum :=
            if maximum < context.capacity then some (minOpt context.reducedMaximum maximum)
            else context.reducedMaximum }
        rest
  | .block block :: rest => do
    let (next, _) ← hpackBlock context block
    hpackHistory next rest

/-- The concrete RFC 7541 §§3–6 decoder verdict used by the framing specification.
It validates compression against the complete, connection-specific history;
no caller-supplied decoding verdict can replace these rules. Natural-number
arithmetic does not overflow. Indices are bounded by table contents, string
lengths by available input, and dynamic capacities by acknowledged settings. -/
def rfcHpackDecoder (history : List HpackEvent) (block : Bytes) : Bool :=
  match hpackHistory {} history with
  | none => false
  | some context => (hpackBlock context block).isSome

/-- RFC 7541 Appendix C: the variable-length integer example. -/
example : hpackInt 5 [0x1f, 0x9a, 0x0a] = some (1337, []) := by decide

/- RFC 7541 Appendix C: the first Huffman-coded request preserves its four
decoded fields and inserts the decoded authority in the dynamic table. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
example :
    hpackBlock {} [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5,
      0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
      some ({ entries := [(hpackText ":authority", hpackText "www.example.com")] },
        [⟨hpackText ":method", hpackText "GET", false⟩,
         ⟨hpackText ":scheme", hpackText "http", false⟩,
         ⟨hpackText ":path", hpackText "/", false⟩,
         ⟨hpackText ":authority", hpackText "www.example.com", false⟩]) := by decide

/-- An indexed field cannot use zero or an absent dynamic table entry. -/
example : rfcHpackDecoder [] [0x80] = false ∧
    rfcHpackDecoder [] [0xbe] = false := by decide

/-- A dynamic entry survives into the next block, but an acknowledged
reduction to zero requires a leading update and evicts that entry. -/
example :
    let inserted := [0x40, 0x01, 0x61, 0x01, 0x62]
    rfcHpackDecoder [.block inserted] [0xbe] = true ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0xbe] = false ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0x20, 0xbe] = false ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0x20] = true := by decide

/-- The smallest acknowledged reduction remains due even after a later
increase. Updating above the acknowledged maximum is always invalid. -/
example :
    rfcHpackDecoder [.maxSize 0, .maxSize 4096] [0x82] = false ∧
    rfcHpackDecoder [.maxSize 0, .maxSize 4096]
      [0x20, 0x3f, 0xe1, 0x1f, 0x82] = true ∧
    rfcHpackDecoder [] [0x3f, 0xe2, 0x1f] = false := by decide

/-- An indexed name is resolved before insertion evicts the named entry.
An entry exceeding capacity is decoded but empties the dynamic table. -/
example :
    hpackBlock {} [0x3f, 0x03, 0x40, 0x01, 0x61, 0x01, 0x62, 0x7e, 0x01, 0x63] =
      some ({ entries := [([0x61], [0x63])], capacity := 34 },
        [⟨[0x61], [0x62], false⟩, ⟨[0x61], [0x63], false⟩]) ∧
    rfcHpackDecoder [] [0x20, 0x40, 0x01, 0x61, 0x01, 0x62] = true ∧
    rfcHpackDecoder [] [0x20, 0x40, 0x01, 0x61, 0x01, 0x62, 0xbe] = false := by decide

/- EOS, an entire octet of padding, and padding with zero bits are invalid.
A truncated string or a size update after a field is also invalid. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
example :
    hpackHuffmanDecode [0xff, 0xff, 0xff, 0xff] = none ∧
    hpackHuffmanDecode [0xff] = none ∧
    hpackHuffmanDecode [0x00] = none ∧
    rfcHpackDecoder [] [0x00, 0x02, 0x61] = false ∧
    rfcHpackDecoder [] [0x82, 0x20] = false := by decide


/-- §4.3, §4.3.1: rules on a complete field block. `decodes` is the HPACK
decoding verdict on the block; `reducedMax` is `some m` when this is the first
field block after the acknowledgement of a reduction of this endpoint's
SETTINGS_HEADER_TABLE_SIZE to `m` below the dynamic table size. Both errors
are connection errors of type COMPRESSION_ERROR. -/
def fieldSectionViolations (decodes : Bool) (reducedMax : Option Nat) (block : Bytes) :
    List Violation :=
  (if decodes then [] else [conn .fieldBlockDecode .compressionError]) ++
  (match reducedMax with
   | some m =>
     if startsWithSizeUpdateAtMost block m then []
     else [conn .missingTableSizeUpdate .compressionError]
   | none => [])

/-! ## The connection preface (§3.4) -/

/-- §3.4: the 24 octets "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n". -/
def clientMagic : Bytes :=
  [0x50, 0x52, 0x49, 0x20, 0x2a, 0x20, 0x48, 0x54, 0x54, 0x50, 0x2f, 0x32,
   0x2e, 0x30, 0x0d, 0x0a, 0x0d, 0x0a, 0x53, 0x4d, 0x0d, 0x0a, 0x0d, 0x0a]

/-! ## One endpoint's connection state -/

/-- Add `d` to the value of stream `s`. -/
def bumpAt (g : Nat → Int) (s : Nat) (d : Int) : Nat → Int :=
  fun i => if i == s then g i + d else g i

/-- §5.1.2: "Streams that are in the "open" state or in either of the
"half-closed" states count toward the maximum number of streams". -/
def StreamState.active : StreamState → Bool
  | .open | .halfClosedLocal | .halfClosedRemote => true
  | _ => false

/-- §6.9.1, §6.9.2: the streams on which this endpoint keeps a send window
(it may send DATA there now or, from reserved (local), after opening it):
"streams with active flow-control windows (that is, streams in the "open" or
"half-closed (remote)" state)", and reserved (local). -/
def StreamState.keepsSendWindow : StreamState → Bool
  | .open | .halfClosedRemote | .reservedLocal => true
  | _ => false

/-- The streams on which the peer keeps a send window, in this endpoint's view
(the mirror of `keepsSendWindow`). -/
def StreamState.peerKeepsSendWindow : StreamState → Bool
  | .open | .halfClosedLocal | .reservedRemote => true
  | _ => false

/-- Every stream identifier that has left the idle state or been skipped
(§5.1.1): 1 up to the highest identifier used. -/
def Streams.ids (ss : Streams) : List Nat :=
  (List.range (max ss.maxClient ss.maxServer + 1)).filter (· != 0)

/-- §5.1.2: the number of active streams initiated by `r`. -/
def Streams.activeCount (ss : Streams) (r : Role) : Nat :=
  (ss.ids.filter fun s => initiatorOf s == r && (ss.state s).active).length

/-- One endpoint's state of an HTTP/2 connection: everything the receive and
send rules read. It starts at `Conn.init` and changes only by the steps of
`Conn.Step`, so every fact here is determined by the frames exchanged. -/
structure Conn where
  /-- The endpoint. -/
  role : Role
  /-- §5.4.1: the connection is closed (after a connection error, a GOAWAY
  for an error condition, or the endpoint ending it). -/
  closed : Bool
  /-- §3.4: this endpoint has sent its connection preface. -/
  prefaceSent : Bool
  /-- §3.4: a server has received the 24 octets of the client magic. A client
  starts with `true`. -/
  magicReceived : Bool
  /-- §3.4: the peer's first frame has been received. -/
  peerPrefaceReceived : Bool
  /-- §6.5.3: this endpoint's settings that the peer has acknowledged. -/
  localAcked : Settings
  /-- §6.5.3: the settings of each SETTINGS frame this endpoint sent that is
  not yet acknowledged, oldest first. -/
  localPending : List (List Setting)
  /-- §6.5.3: the least prefix of pending settings consistent with frames
  already accepted. Peer settings can advance, but cannot move backward. -/
  localObserved : Nat
  /-- §6.5: the settings the peer has sent, each applied on receipt. -/
  peerSettings : Settings
  /-- §6.5.3: received SETTINGS frames without ACK not yet acknowledged,
  oldest first. -/
  settingsToAck : List (List Setting)
  /-- §6.7: opaque data of received PINGs without ACK not yet answered. -/
  pendingPingAcks : List Bytes
  /-- §5.1, §5.1.1: this endpoint's view of the streams. -/
  streams : Streams
  /-- §4.3: the field block being received: its stream and its fragments so
  far. -/
  recvBlock : Option (Nat × Bytes)
  /-- §4.3, §6.6, §6.8: the stream whose field section is being received:
  the promised stream for PUSH_PROMISE, otherwise the HEADERS stream. -/
  recvBlockTarget : Option Nat
  /-- §4.3: the field block being sent: its stream and its fragments so far. -/
  sendBlock : Option (Nat × Bytes)
  /-- §4.3.1: what this endpoint's HPACK decoder context has seen. -/
  decoderLog : List HpackEvent
  /-- §4.3.1: the peer's decoder context for blocks this endpoint sends,
  including the table maxima acknowledged by this endpoint. -/
  encoderLog : List HpackEvent
  /-- §4.3.1: the decoder's dynamic table size, as the peer's encoder last
  declared it. -/
  decoderTableSize : Nat
  /-- §4.3.1: `some m` when the next received field block must open with a
  Dynamic Table Size Update to at most `m`. -/
  tableSizeUpdateDue : Option Nat
  /-- §4.3.1: this endpoint's encoder dynamic table size, as it last declared
  it. -/
  encoderTableSize : Nat
  /-- §4.3.1: `some m` when the next field block this endpoint sends must open
  with a Dynamic Table Size Update to at most `m`. -/
  mustSignalTableSize : Option Nat
  /-- §4.3.1: the largest dynamic table size this endpoint's encoder may
  declare: the peer's SETTINGS_HEADER_TABLE_SIZE as of the last SETTINGS
  frame this endpoint acknowledged ("Any change to the maximum value set
  using SETTINGS_HEADER_TABLE_SIZE takes effect when the endpoint
  acknowledges settings"; "The HPACK encoder at that endpoint can set the
  dynamic table to any size up to the maximum value set by the decoder"). -/
  encoderMaxSize : Nat
  /-- §6.8: a GOAWAY was received. -/
  goawayReceived : Bool
  /-- §6.8: the most recent received Last-Stream-ID determines which local
  streams the peer says it might have processed. -/
  lastGoawayReceived : Option Nat
  /-- §6.8: the Last-Stream-ID of the last GOAWAY this endpoint sent. -/
  lastGoawaySent : Option Nat
  /-- §6.8: the highest peer-initiated stream on which this endpoint actually
  acted at the application layer (0 if none). -/
  lastPeerStreamProcessed : Nat
  /-- §6.8, RFC 7541 §3.1: streams with accepted DATA, a complete field
  section, or a decoded field prefix available for upper-layer delivery. -/
  applicationStreams : List Nat
  /-- §6.8, §7: streams actually passed to a higher layer or answered with
  application data; REFUSED_STREAM cannot describe them. -/
  processedStreams : List Nat
  /-- §6.9.1, §6.9.2: the connection send window. -/
  sendConnWindow : Int
  /-- §6.9.1, §6.9.2: per stream, WINDOW_UPDATE increments received minus
  DATA octets sent. The stream's send window is the peer's
  SETTINGS_INITIAL_WINDOW_SIZE plus this, so a change of that setting adjusts
  every stream window "by the difference between the new value and the old
  value", and a new stream starts at the peer's initial value. -/
  sendStreamDelta : Nat → Int
  /-- §6.9.2: a stream whose window became negative remains blocked until
  positive credit is restored, including when the current window is zero. -/
  sendStreamBlocked : Nat → Bool
  /-- §6.9: the connection window this endpoint has advertised: 65,535 plus
  WINDOW_UPDATE increments sent, minus DATA octets received. -/
  recvConnWindow : Int
  /-- §6.9: per stream, WINDOW_UPDATE increments sent minus DATA octets
  received. -/
  recvStreamDelta : Nat → Int

/-- §3.4, §4.3.1, §5.1, §6.5.2, §6.9.2: the state at the start of a
connection. All streams are idle, every setting has its initial value, both
dynamic tables are 4,096 octets, and every window is 65,535 octets. -/
def Conn.init (r : Role) : Conn :=
  { role := r
    closed := false
    prefaceSent := false
    magicReceived := r == .client
    peerPrefaceReceived := false
    localAcked := Settings.initial
    localPending := []
    localObserved := 0
    peerSettings := Settings.initial
    settingsToAck := []
    pendingPingAcks := []
    streams := Streams.init
    recvBlock := none
    recvBlockTarget := none
    sendBlock := none
    decoderLog := []
    encoderLog := []
    decoderTableSize := defaultHeaderTableSize
    tableSizeUpdateDue := none
    encoderTableSize := defaultHeaderTableSize
    mustSignalTableSize := none
    encoderMaxSize := defaultHeaderTableSize
    goawayReceived := false
    lastGoawayReceived := none
    lastGoawaySent := none
    lastPeerStreamProcessed := 0
    applicationStreams := []
    processedStreams := []
    sendConnWindow := defaultWindow
    sendStreamDelta := fun _ => 0
    sendStreamBlocked := fun _ => false
    recvConnWindow := defaultWindow
    recvStreamDelta := fun _ => 0 }

/-- This endpoint's state of stream `s` (§5.1). -/
def Conn.streamState (c : Conn) (s : Nat) : StreamState := c.streams.state s

/-- §6.5.3: the settings the peer may be holding for this endpoint: the
acknowledged ones, and those after each unacknowledged SETTINGS frame in
order (the peer may have processed any prefix of them). -/
def settingsViews (acked : Settings) : List (List Setting) → List Settings
  | [] => [acked]
  | ps :: rest => acked :: settingsViews (acked.applyAll ps) rest

/-- The settings the peer may be holding for this endpoint. -/
def Conn.localViews (c : Conn) : List Settings :=
  (settingsViews c.localAcked c.localPending).drop c.localObserved

/-- §4.2: the largest SETTINGS_MAX_FRAME_SIZE the peer may be holding. -/
def Conn.localMaxFrameSize (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.maxFrameSize) 0

/-- §5.1.2: the largest SETTINGS_MAX_CONCURRENT_STREAMS the peer may be
holding (`none`: unlimited). -/
def Conn.localMaxConcurrent (c : Conn) : Option Nat :=
  c.localViews.foldl
    (fun acc s =>
      match acc, s.maxConcurrentStreams with
      | some a, some b => some (max a b)
      | _, _ => none)
    (some 0)

/-- §6.5.2, §6.6: the peer holds SETTINGS_ENABLE_PUSH = 0 for this endpoint
whatever it has processed: this endpoint set it to 0, the peer acknowledged
it, and no later SETTINGS frame changes it. -/
def Conn.pushDisabled (c : Conn) : Bool :=
  c.localAcked.enablePush == 0 && c.localViews.all (·.enablePush == 0)

/-- §6.9.2: the largest SETTINGS_INITIAL_WINDOW_SIZE the peer may be holding
for this endpoint. -/
def Conn.localInitialWindowMax (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.initialWindowSize) 0

/-- §6.8: frames this endpoint may discard after sending GOAWAY: on streams
initiated by the peer "with identifiers higher than the identified last
stream". -/
def Conn.discardable (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawaySent with
  | some last => c.role.peer.initiates s && s > last
  | none => false

/-- §6.8: a locally initiated stream above the peer's last GOAWAY cutoff
may be treated as never created and retried on another connection. -/
def Conn.unprocessedByPeer (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawayReceived with
  | some last => c.role.initiates s && s > last
  | none => false

/-- The fragments received so far of the field block a frame continues. -/
def Conn.recvPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.recvBlock.map Prod.snd).getD [] else []

/-- The fragments sent so far of the field block a frame continues. -/
def Conn.sendPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.sendBlock.map Prod.snd).getD [] else []

/-- §4.3 and RFC 7541 §3.1: a complete field representation may be delivered
before END_HEADERS. Its octets must actually decode against this connection's
context; an arbitrary claim of early application processing is insufficient. -/
def hpackHasDecodedField (history : List HpackEvent) (block : Bytes) : Bool :=
  match hpackHistory {} history with
  | none => false
  | some context =>
    (List.range (block.length + 1)).any fun n =>
      match hpackBlock context (block.take n) with
      | some (_, fields) => !fields.isEmpty
      | none => false

/-- §4.3, §6.6, §6.8: DATA and complete or incrementally decoded field
sections can reach the application. PUSH_PROMISE targets its promised stream. -/
def Conn.applicationStream (c : Conn) (f : Frame) : Option Nat :=
  match f with
  | .data s _ _ _ => some s
  | _ =>
    match f.fragment with
    | none => none
    | some fragment =>
      if f.endsBlock || hpackHasDecodedField c.decoderLog (c.recvPrefix f ++ fragment) then
        match f with
        | .headers s .. => some s
        | .pushPromise _ _ _ promised _ => some promised
        | .continuation .. => c.recvBlockTarget
        | _ => none
      else none

/-- §5.1, §6.8: data on reset streams and streams excluded by GOAWAY is
processed only for connection state, never delivered to the application. -/
def Conn.mayDeliver (c : Conn) (s : Nat) : Bool :=
  !c.discardable s && !c.streams.resetReceived s &&
    match c.streamState s with
    | .closed (.localReset _) _ _ | .closed .skipped _ _ => false
    | .closed _ true _ => false
    | _ => true

/-- §6.8: record actual upper-layer action, rather than merely receiving a
frame. Only peer-initiated streams contribute to Last-Stream-ID. -/
def Conn.markProcessed (c : Conn) (s : Nat) : Conn :=
  { c with
    processedStreams := s :: c.processedStreams
    lastPeerStreamProcessed :=
      if c.role.peer.initiates s then max c.lastPeerStreamProcessed s
      else c.lastPeerStreamProcessed }

/-- What the receiver judges at the moment a frame arrives, beyond the frames
exchanged: the clock-based judgements of §6.5.3 and §5.4.2, and the resource
judgement of §6.9. -/
structure Env where
  /-- The receiver cannot assign resources to handle a frame (§6.9). -/
  resourcesExhausted : Bool
  /-- An acknowledgement of a SETTINGS frame this endpoint sent has not come
  within what it judges a reasonable amount of time (§6.5.3). -/
  settingsAckOverdue : Bool
  /-- More than a round-trip time has passed since this endpoint sent
  RST_STREAM on the stream (§5.4.2). -/
  rttSinceReset : Nat → Bool

/-! ## Receiving a frame -/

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

/-- §6.2, §6.3: decode the 5 priority octets. -/
def decodePriority (bs : Bytes) : Priority :=
  let v := beNat (bs.take 4)
  { exclusive := v ≥ 2 ^ 31, dependency := v % 2 ^ 31, weight := beNat ((bs.drop 4).take 1) }

/-- §6.5.1: the list of 6-octet settings. -/
def decodeSettings : Bytes → List Setting
  | i0 :: i1 :: v0 :: v1 :: v2 :: v3 :: rest =>
    ⟨beNat [i0, i1], beNat [v0, v1, v2, v3]⟩ :: decodeSettings rest
  | _ => []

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

/-- §4.2, §6.5.2: the SETTINGS_MAX_FRAME_SIZE limit for a selected snapshot,
or the largest possible value when used as an isolated check. -/
def sizeLimitViolations (c : Conn) (h : FrameHeader) (view : Option Settings := none) :
    List Violation :=
  if h.length > (view.map (·.maxFrameSize)).getD c.localMaxFrameSize then
    [sizeViolation .exceedsMaxFrameSize (FrameType.ofNat h.type) h.streamId]
  else []

/-- §6.1 to §6.10: the stream identifier rules. -/
def streamIdViolations (h : FrameHeader) : List Violation :=
  match FrameType.ofNat h.type with
  | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
    if h.streamId == 0 then [conn .streamIdZero .protocolError] else []
  | .settings | .ping | .goaway =>
    if h.streamId != 0 then [conn .streamIdNonZero .protocolError] else []
  | .windowUpdate | .unknown _ => []

/-- §4.3, §5.5, §6.2, §6.6, §6.10: field block contiguity. -/
def fieldBlockViolations (c : Conn) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  match c.recvBlock with
  | some (s, _) =>
    if t == .continuation && h.streamId == s then []
    else [conn .fieldBlockInterrupted .protocolError]
  | none => if t == .continuation then [conn .unexpectedContinuation .protocolError] else []

/-- §3.4: the peer's first frame must be the SETTINGS frame of its preface
("This sequence MUST be followed by a SETTINGS frame"; the server's SETTINGS
"MUST be the first frame the server sends"). It is a SETTINGS frame without
ACK: "The SETTINGS frames received from a peer as part of the connection
preface MUST be acknowledged", and a frame with ACK must not be (§6.5).
"Clients and servers MUST treat an invalid connection preface as a connection
error (Section 5.4.1) of type PROTOCOL_ERROR." -/
def prefaceViolations (c : Conn) (h : FrameHeader) : List Violation :=
  if !c.peerPrefaceReceived && !(FrameType.ofNat h.type == .settings && !h.ack) then
    [conn .invalidPreface .protocolError]
  else []

/-- §4.3, §4.3.1: a frame that completes a field block: the reassembled block
("A receiving endpoint reassembles the field block by concatenating its
fragments and then decompresses the block") must decode, and must open with
the Dynamic Table Size Update that is due. -/
def compressionViolations (dec : HpackDecoder) (c : Conn) : Option Frame → List Violation
  | some f =>
    match f.fragment with
    | some frag =>
      if f.endsBlock then
        let block := c.recvPrefix f ++ frag
        fieldSectionViolations (dec c.decoderLog block) c.tableSizeUpdateDue block
      else []
    | none => []
  | none => []

/-- §5.1, §6.1, §6.4, §6.6, §6.9: the rules that depend on the state of the
frame's stream. They apply to defined frame types other than PRIORITY (which
"can be sent and received in any stream state", §5.1) and CONTINUATION
(which is part of the HEADERS or PUSH_PROMISE it follows, §5.1, and is
governed by `fieldBlockViolations`). Stream 0 is handled by
`streamIdViolations`. -/
def stateViolations (c : Conn) (t : FrameType) (s : Nat) (view : Option Settings := none) :
    List Violation :=
  let st := c.streamState s
  -- §6.1: DATA outside open and half-closed (local).
  -- A stream this endpoint already reset gets no further stream error; see
  -- `afterStreamReported`.
  let dataRule : List Violation :=
    if t == .data then
      match st with
      | .open | .halfClosedLocal => []
      | _ => [strm .dataNotOpen s .streamClosed]
    else []
  -- §5.1: the per-state receive rules.
  let perState : List Violation :=
    match st with
    | .idle =>
      if t == .headers then
        (if c.role == .server && Role.client.initiates s then []
         else [conn .idleHeaders .protocolError])
      else if t == .rstStream then [conn .rstStreamIdle .protocolError]
      else [conn .idleFrame .protocolError]
    | .reservedLocal =>
      if t == .rstStream || t == .windowUpdate then []
      else [conn .reservedLocalFrame .protocolError]
    | .reservedRemote =>
      if t == .headers || t == .rstStream then []
      else [conn .reservedRemoteFrame .protocolError]
    | .open | .halfClosedLocal => []
    | .halfClosedRemote =>
      if t == .windowUpdate || t == .rstStream then []
      else [strm .halfClosedRemoteFrame s .streamClosed]
    | .closed by_ _ peerSaw =>
      if by_ == .skipped && t == .headers then
        -- §5.1.1: an attempt to open a stream below an identifier its
        -- initiator already used.
        [conn .unexpectedStreamId .protocolError]
      else if peerSaw then
        [mayConn .closedAfterPeerSaw .protocolError, mayConn .closedFrame .streamClosed]
      else
        match by_ with
        | .localReset true => []
        | .localReset false | .localEndStream =>
          if t == .windowUpdate || t == .rstStream then []
          else [mayConn .closedFrame .streamClosed]
        | .peerClosed localEnd =>
          -- A peer that sent END_STREAM may still send WINDOW_UPDATE (§6.9:
          -- "A receiver MUST NOT treat this as an error"). If this endpoint
          -- had sent END_STREAM, the peer may also have sent RST_STREAM before
          -- processing it (§5.1, the exception for an endpoint that sends a
          -- frame with END_STREAM).
          if t == .windowUpdate || (localEnd && t == .rstStream) then []
          else [mayConn .closedFrame .streamClosed]
        | .skipped => [mayConn .closedFrame .streamClosed]
  -- §6.6: the stream a PUSH_PROMISE is associated with.
  let pushRule : List Violation :=
    if t == .pushPromise then
      match st with
      | .open | .halfClosedLocal => []
      | .closed (.localReset true) _ false => []
      | _ => [conn .pushOnBadStream .protocolError]
    else []
  -- §5.1.2: HEADERS that opens or activates a peer-initiated stream beyond
  -- the selected limit, or every possible limit for an isolated check.
  let concurrency : List Violation :=
    if t == .headers then
      let activates :=
        match st with
        | .idle => c.role == .server && Role.client.initiates s
        | .reservedRemote => true
        | _ => false
      match (match view with | some v => v.maxConcurrentStreams | none => c.localMaxConcurrent) with
      | some n =>
        if activates && c.streams.activeCount c.role.peer + 1 > n then
          [strm .concurrencyExceeded s .refusedStream]
        else []
      | none => []
    else []
  match t with
  | .priority | .continuation | .unknown _ => []
  | _ => if s == 0 then [] else dataRule ++ perState ++ pushRule ++ concurrency

/-- §8.4, §6.5.2, §6.6, §5.1.1: PUSH_PROMISE rules beyond the associated
stream's state. `promised` is the decoded Promised Stream ID. -/
def pushViolations (c : Conn) (promised : Nat) (view : Option Settings := none) :
    List Violation :=
  (if c.role == .server then [conn .pushToServer .protocolError] else []) ++
  (if (match view with
       | some v => c.localAcked.enablePush == 0 && v.enablePush == 0
       | none => c.pushDisabled) then [conn .pushDisabled .protocolError] else []) ++
  (if Role.server.initiates promised && c.streamState promised == .idle then []
   else [conn .pushIllegalPromisedId .protocolError])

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

/-- §6.9.2: each in-range SETTINGS_INITIAL_WINDOW_SIZE value, processed in
order (§6.5.3), sets every stream send window this endpoint keeps to the new
value plus that stream's delta; any window above 2^31-1 is a connection error
of type FLOW_CONTROL_ERROR. -/
def initialWindowViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap fun p =>
    if SettingId.ofNat p.id == .initialWindowSize && p.value ≤ maxWindow &&
        c.streams.ids.any (fun s =>
          (c.streamState s).keepsSendWindow &&
            decide ((p.value : Int) + c.sendStreamDelta s > (maxWindow : Int))) then
      [conn .initialWindowOverflow .flowControlError]
    else []

/-- §6.5.2, §6.9.2: the rules on the settings in a SETTINGS frame without
ACK. -/
def settingsViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap (settingValueViolations c.role) ++ initialWindowViolations c ps

/-- §6.9, §6.9.1: WINDOW_UPDATE increment rules. A stream window exists on the
streams where this endpoint keeps one (`StreamState.keepsSendWindow`). -/
def windowUpdateViolations (c : Conn) (s inc : Nat) : List Violation :=
  if inc == 0 then
    if s == 0 then [conn .zeroIncrement .protocolError]
    else [strm .zeroIncrement s .protocolError]
  else if s == 0 then
    if c.sendConnWindow + inc > (maxWindow : Int) then
      [conn .windowOverflow .flowControlError]
    else []
  else if (c.streamState s).keepsSendWindow &&
      decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s + inc >
        (maxWindow : Int)) then
    [strm .windowOverflow s .flowControlError]
  else []

/-- §5.2.1, §7, §5.4, §6.9.3: DATA beyond the advertised windows MAY be
reported as FLOW_CONTROL_ERROR. The whole payload counts (§6.1: "The entire
DATA frame payload is included in flow control, including the Pad Length and
Padding fields"). The selected snapshot supplies the stream initial window;
the isolated check defaults to the largest possible value. `ReceiveAllowed`
compares all snapshots to protect in-flight data (§6.9.3). Empty END_STREAM
DATA is explicitly permitted even when the window is negative (§6.9.1). -/
def dataFlowViolations (c : Conn) (s len : Nat) (endStream : Bool := false)
    (view : Option Settings := none) : List Violation :=
  if len == 0 && endStream then [] else
  (if (len : Int) > c.recvConnWindow then [mayConn .flowControlExceeded .flowControlError]
   else []) ++
  (if (len : Int) >
      (((view.map (·.initialWindowSize)).getD c.localInitialWindowMax : Nat) : Int) +
        c.recvStreamDelta s then
     [mayStrm .flowControlExceeded s .flowControlError]
   else [])

/-- §6.9: a receiver unable to assign resources to a frame exempt from flow
control MAY refuse it with FLOW_CONTROL_ERROR. -/
def resourceViolations (env : Env) (t : FrameType) (s : Nat) : List Violation :=
  if env.resourcesExhausted then
    match t with
    | .data | .unknown _ => []
    | _ =>
      mayConn .cannotAssignResources .flowControlError ::
        (if s == 0 then [] else [mayStrm .cannotAssignResources s .flowControlError])
  else []

/-- §6.5.3: the SETTINGS_TIMEOUT connection error this endpoint MAY issue
once an acknowledgement of a SETTINGS frame it sent is overdue. -/
def timeoutViolations (env : Env) (c : Conn) : List Violation :=
  if env.settingsAckOverdue && !c.localPending.isEmpty then
    [mayConn .settingsTimeout .settingsTimeout]
  else []

/-- §5.4: "The first stream error reported for a given stream prevents any
other errors on that stream from being reported"; §5.4.2: "an endpoint MAY
send additional RST_STREAM frames if it receives frames on a closed stream
after more than a round-trip time". Once this endpoint has sent RST_STREAM
on stream `s`, its stream errors are dropped, or only allowed once a
round-trip time has passed. -/
def afterStreamReported (env : Env) (c : Conn) (s : Nat) (vs : List Violation) :
    List Violation :=
  match c.streamState s with
  | .closed _ true _ =>
    vs.filterMap fun v =>
      if v.scope == .stream s then
        if env.rttSinceReset s then some { v with mandatory := false } else none
      else some v
  | _ => vs

/-- §6.4: "After receiving a RST_STREAM on a stream, the receiver MUST NOT
send additional frames for that stream, except for PRIORITY." A stream error
on a stream the peer reset cannot be sent as RST_STREAM, so it is not
required; it stays listed, so §5.4.1 ("An endpoint MAY choose to treat a
stream error as a connection error") still allows a connection error with its
code. `ReceiveAllowed` rules out the RST_STREAM itself. -/
def afterPeerReset (c : Conn) (s : Nat) (vs : List Violation) : List Violation :=
  if s != 0 && c.streams.resetReceived s then
    vs.map fun v => if v.scope == .stream s then { v with mandatory := false } else v
  else vs

/-- The rules that keep the connection-level state consistent: framing and
frame size, field block contiguity, stream identifiers, payload layout, the
preface, and field compression. §6.8: frames an endpoint discards after
GOAWAY "cannot be completely ignored", so these still apply to them. -/
def frameLevelViolations (dec : HpackDecoder) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Option Settings := none) :
    List Violation :=
  sizeLimitViolations c h view ++ fieldBlockViolations c h ++ streamIdViolations h ++
    structuralViolations h p ++ prefaceViolations c h ++
    compressionViolations dec c (decodeFrame h p)

/-- §6.5.3: every rule a received frame breaks for one atomic settings
snapshot. All setting-dependent rules use the same snapshot. -/
def receiveViolationsAt (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) (view : Settings) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let content : List Violation :=
    match decodeFrame h p with
    | some (.settings false ps) => settingsViolations c ps
    | some (.pushPromise _ _ _ promised _) => pushViolations c promised (some view)
    | some (.windowUpdate s inc) => windowUpdateViolations c s inc
    | some (.data s es _ _) => dataFlowViolations c s p.length es (some view)
    | _ => []
  afterPeerReset c s <| afterStreamReported env c s
    (frameLevelViolations dec c h p (some view) ++ stateViolations c t s (some view) ++ content ++
      resourceViolations env t s ++ timeoutViolations env c)

/-- §6.5.3: candidate violations across the still-possible settings
snapshots. `ReceiveAllowed` checks whole snapshots, not independent maxima. -/
def receiveViolations (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) : List Violation :=
  c.localViews.flatMap (receiveViolationsAt dec env c h p)

/-! ## What a receiver may do (§5.4, §6.8) -/

/-- The receiver's verdict on one frame. -/
inductive Response where
  /-- The frame is processed with this meaning (an unknown type is then
  discarded, §5.5). -/
  | accept (f : Frame)
  /-- §5.4.2: a stream error, sent as RST_STREAM on that stream. -/
  | streamError (streamId : Nat) (code : ErrorCode)
  /-- §5.4.1: a connection error: optionally GOAWAY, then the TCP connection
  is closed. -/
  | connectionError (code : ErrorCode)
  /-- §5.4: one stream error and one connection error may both be reported
  for a frame that violates rules of both scopes. -/
  | streamAndConnectionError (streamId : Nat) (streamCode connectionCode : ErrorCode)
  /-- §6.8: after sending GOAWAY, "the sender can discard frames for streams
  initiated by the receiver with identifiers higher than the identified last
  stream". The field block it carries is still decompressed and a DATA frame
  still counts against the connection window. -/
  | discard
  deriving DecidableEq, Repr

/-- §5.4: "an endpoint MAY use any applicable error code when it detects an
error condition; a generic error code (such as PROTOCOL_ERROR or
INTERNAL_ERROR) can always be used in place of more specific error codes." -/
def substitutes (required sent : ErrorCode) : Bool :=
  sent == required || sent == .protocolError || sent == .internalError

/-- The stream table after a received frame's own transition (§5.1), before
any response to it. -/
def streamsAfterFrame (ss : Streams) : Option Frame → Streams
  | some f => ss.onRecv f
  | none => ss

/-- §5.4.2, §6.4: whether a stream error can be reported as RST_STREAM.
Connection errors are checked separately so both scopes can be reported. -/
def CanReportStream (c : Conn) (h : FrameHeader) (decoded : Option Frame)
    (vs : List Violation) (s : Nat) (code : ErrorCode) : Prop :=
  FrameType.ofNat h.type ≠ .rstStream ∧
  (∃ v ∈ vs, v.scope = .stream s ∧ substitutes v.code code = true) ∧
  (streamsAfterFrame c.streams decoded).state s ≠ .idle ∧
  c.streams.resetReceived s = false ∧
  (code = .refusedStream → s ∉ c.processedStreams)

/-- §5.4, §5.4.1, §5.4.2, §6.4, §6.8: the responses a receiver in state `c`
may give to a frame with header `h` and payload `p` (as split from the input
by `parseHeader`).

* The frame may be accepted only when it breaks no MUST rule.
* "If a frame causes a connection error, that error MUST be reported": when a
  required connection error exists, the response is a connection error whose
  code is applicable to a detected error (or a frame §6.8 lets
  this endpoint discard is discarded; see below).
* "If an endpoint detects multiple different errors, it MAY choose to report
  any one of those errors": otherwise any listed error may be reported, and
  §5.4.1 "An endpoint MAY choose to treat a stream error as a connection
  error".
* §5.4.2 "To avoid looping, an endpoint MUST NOT send a RST_STREAM in
  response to a RST_STREAM frame."
* §6.4 "RST_STREAM frames MUST NOT be sent for a stream in the "idle"
  state": a stream error on a stream that is still idle after the frame (a
  PRIORITY frame of the wrong length, a frame of unknown type that is too
  large) cannot be sent as RST_STREAM; since the error must still be
  reported, it is reported as a connection error (§5.4.1).
* §6.4 "After receiving a RST_STREAM on a stream, the receiver MUST NOT send
  additional frames for that stream, except for PRIORITY": no stream error is
  sent on a stream the peer reset (`afterPeerReset` makes its stream errors
  optional, so a connection error or no error report remains).
* §6.8: a frame on a stream this endpoint may discard may be discarded,
  unless it breaks a required connection-level rule (`frameLevelViolations`).
-/
def ReceiveAllowedAt (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) (r : Response) : Prop :=
  let vs := receiveViolationsAt dec env c h p view
  let decoded := decodeFrame h p
  match r with
  | .accept f => c.discardable h.streamId = false ∧
      (∀ v ∈ vs, v.mandatory = false) ∧ decoded = some f
  | .streamError s code =>
    (∀ v ∈ vs, v.mandatory = true → v.scope ≠ .connection) ∧
    CanReportStream c h decoded vs s code
  | .connectionError code =>
    ∃ v ∈ vs, substitutes v.code code = true
  | .streamAndConnectionError s streamCode connectionCode =>
    CanReportStream c h decoded vs s streamCode ∧
    (∃ v ∈ vs, v.scope = .connection) ∧
    (∃ v ∈ vs, substitutes v.code connectionCode = true)
  | .discard =>
    c.discardable h.streamId = true ∧
    ∀ v ∈ frameLevelViolations dec c h p (some view),
      v.mandatory = true → v.scope ≠ .connection

/-- §6.5.3, §6.9.3: acceptance requires one common possible settings
snapshot. An error report must be justified for every possible snapshot,
so an unacknowledged reduction cannot reject legal in-flight traffic.
Snapshots remain correlated across frames through `Conn.observeSettings`. -/
def ReceiveAllowed (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (r : Response) : Prop :=
  dec = rfcHpackDecoder ∧
  match r with
  | .accept _ | .discard =>
    ∃ view ∈ c.localViews, ReceiveAllowedAt dec env c h p view r
  | _ => c.localViews ≠ [] ∧
    ∀ view ∈ c.localViews, ReceiveAllowedAt dec env c h p view r

/-- §6.5.3: preserve every settings history consistent with an accepted
frame by retaining the least compatible prefix and all later prefixes.
The peer may advance settings before the next frame, never undo them.
Rejected input is not evidence of conforming peer progress. -/
def Conn.observeSettings (dec : HpackDecoder) (env : Env) (c : Conn)
    (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  let compatible (view : Settings) : Bool :=
    match r with
    | .accept _ => (receiveViolationsAt dec env c h p view).all (fun v => !v.mandatory)
    | .discard => (frameLevelViolations dec c h p (some view)).all
        (fun v => !(v.mandatory && v.scope == .connection))
    | _ => true
  { c with localObserved := c.localObserved + c.localViews.findIdx compatible }

/-! ## Sending a frame -/

/-- The send rules, one constructor per rule. -/
inductive SendRule where
  /-- §5.4.1: the connection is closed. -/
  | connectionClosed
  /-- §4.1, §4.2: payload larger than the peer's SETTINGS_MAX_FRAME_SIZE (or
  than 24 bits). -/
  | frameTooLarge
  /-- §5.1.1, §6.2, §6.3, §6.6, §6.8: a stream identifier field wider than 31
  bits. -/
  | streamIdRange
  /-- §6.1, §6.2, §6.6: Pad Length is 8 bits: at most 255 padding octets. -/
  | padLengthRange
  /-- §6.1, §6.2, §6.6: "Padding octets MUST be set to zero when sending." -/
  | paddingNotZero
  /-- §6.2, §6.3: Weight is an unsigned 8-bit integer. -/
  | weightRange
  /-- Stream identifier 0 on a frame that must be associated with a stream
  (§6.1, §6.2, §6.3, §6.4, §6.6, §6.10). -/
  | streamIdZero
  /-- §4.3: a frame other than CONTINUATION on the same stream inside a
  field block, or CONTINUATION outside one. -/
  | fieldBlockOrder
  /-- §5.1: a frame type the stream's state does not allow sending. -/
  | stateForbids
  /-- §5.1, §5.1.1: HEADERS on an idle stream other than a new client stream
  sent by the client (odd identifier, §5.1.1). -/
  | badNewStream
  /-- §6.8: opening a stream after receiving GOAWAY. -/
  | afterGoaway
  /-- §5.1.2: "Endpoints MUST NOT exceed the limit set by their peer." -/
  | concurrencyLimit
  /-- §6.9.1: a flow-controlled frame longer than the space in either send
  window (except an empty DATA frame with END_STREAM). -/
  | flowControl
  /-- §6.6, §8.4: PUSH_PROMISE from a client. -/
  | pushFromClient
  /-- §6.5.2, §6.6: PUSH_PROMISE when the peer set ENABLE_PUSH to 0. -/
  | pushDisabled
  /-- §6.6: PUSH_PROMISE on a stream that is not a peer-initiated stream in
  open or half-closed (remote). -/
  | pushBadStream
  /-- §6.6, §5.1.1: the Promised Stream ID is not an idle server stream. -/
  | pushBadPromisedId
  /-- §6.5: SETTINGS with ACK and a nonempty payload, or an ACK with no
  SETTINGS frame to acknowledge. -/
  | settingsAck
  /-- §6.5.1: a setting identifier wider than 16 bits or value wider than 32
  bits. -/
  | settingRange
  /-- §6.5.2: a setting value the receiver must reject (ENABLE_PUSH not 0 or
  1, INITIAL_WINDOW_SIZE above 2^31-1, MAX_FRAME_SIZE out of range). -/
  | settingValue
  /-- §6.5.2: "A server MUST NOT explicitly set this value to 1." -/
  | serverEnablePush
  /-- §6.7: PING payload other than 8 octets. -/
  | pingLength
  /-- §6.7: a PING with ACK that does not answer a received PING with the
  identical payload. -/
  | pingAck
  /-- §6.8: "Endpoints MUST NOT increase the value they send in the last
  stream identifier." -/
  | goawayIncrease
  /-- §7: an error code wider than 32 bits. -/
  | errorCodeRange
  /-- §6.9: increment outside 1 .. 2^31-1. -/
  | incrementRange
  /-- §4.1, §5.5: a frame of unknown type whose type code is a defined one,
  or whose fields are wider than 8 bits. -/
  | unknownRange
  /-- §4.3.1: the first field block after an acknowledged table size
  reduction does not start with a conformant Dynamic Table Size Update. -/
  | missingTableSizeUpdate
  /-- §4.3.1: a Dynamic Table Size Update declaring a size above the peer's
  SETTINGS_HEADER_TABLE_SIZE in effect ("The HPACK encoder at that endpoint
  can set the dynamic table to any size up to the maximum value set by the
  decoder"). -/
  | tableSizeAboveMax
  /-- §3.4, §6.5: the first frame an endpoint sends is not a SETTINGS frame
  without ACK ("This sequence MUST be followed by a SETTINGS frame"; the
  server's SETTINGS "MUST be the first frame the server sends"; "A SETTINGS
  frame MUST be sent by both endpoints at the start of a connection"). -/
  | prefaceFirst
  /-- §6.5.3: "Once all values have been processed, the recipient MUST
  immediately emit a SETTINGS frame with the ACK flag set": another frame
  while an acknowledgement is owed. -/
  | settingsAckNotImmediate
  /-- §6.8: "The last stream identifier in the GOAWAY frame contains the
  highest-numbered stream identifier for which the sender of the GOAWAY frame
  might have taken some action on": a value below a peer stream this
  endpoint has actually processed at the application layer. -/
  | goawayBelowProcessed
  /-- §7: REFUSED_STREAM means no application processing has occurred. -/
  | refusedAfterProcessing
  /-- §4.3.1 and RFC 7541 §4.2: an encoder coalesces size changes into at
  most two updates, signaling the smallest and final capacities. -/
  | tableSizeUpdateOrder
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

/-- §5.1: whether the state of stream `s` allows sending a frame of type `t`
(PRIORITY is allowed in every state; CONTINUATION follows its field block).
"An endpoint MUST NOT send frames other than PRIORITY on a closed stream."
The RST_STREAM that reports a stream error in a received frame (for example
§6.1 STREAM_CLOSED for DATA on a closed stream) is governed by
`ReceiveAllowed` and `ResponseFrames`, not by this table. -/
def stateAllowsSend (st : StreamState) (t : FrameType) : Bool :=
  match t with
  | .priority | .continuation | .unknown _ => true
  | _ =>
    match st with
    | .idle => t == .headers
    | .reservedLocal => t == .headers || t == .rstStream
    | .reservedRemote => t == .rstStream || t == .windowUpdate
    | .open => true
    | .halfClosedLocal => t == .windowUpdate || t == .rstStream
    | .halfClosedRemote => true
    | .closed .. => false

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

/-- §6.9.1, §6.9.2: whether a flow-controlled frame of `len` octets fits both
send windows; the stream window is the peer's SETTINGS_INITIAL_WINDOW_SIZE
plus the stream's delta. "Frames with zero length with the END_STREAM flag
set (that is, an empty DATA frame) MAY be sent if there is no available space
in either flow-control window." A negative window allows nothing else
(§6.9.2). -/
def fitsWindows (c : Conn) (s len : Nat) (endStream : Bool) : Bool :=
  (len == 0 && endStream) ||
    (!c.sendStreamBlocked s && decide ((len : Int) ≤ c.sendConnWindow) &&
      decide ((len : Int) ≤ (c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s))

/-- §6.8: the Last-Stream-ID rules for a GOAWAY this endpoint sends, on its
own or for a connection error: a 31-bit value, never above the value of an
earlier GOAWAY ("Endpoints MUST NOT increase the value they send in the last
stream identifier"), and never below a peer stream this endpoint has
actually processed at the application layer. -/
def goawayLastViolations (c : Conn) (last : Nat) : List SendRule :=
  (if last > maxStreamId then [.streamIdRange] else []) ++
    (match c.lastGoawaySent with
     | some prev => if last > prev then [.goawayIncrease] else []
     | none => []) ++
    (if last < c.lastPeerStreamProcessed then [.goawayBelowProcessed] else [])

/-- Every send rule a frame `f` breaks when sent in state `c`. -/
def sendViolations (c : Conn) (f : Frame) : List SendRule :=
  let t := f.frameType
  let s := f.streamId
  let st := c.streamState s
  let general : List SendRule :=
    (if c.closed then [.connectionClosed] else []) ++
    (if f.payload.length > c.peerSettings.maxFrameSize || f.payload.length ≥ 2 ^ 24 then
       [.frameTooLarge] else []) ++
    (if s > maxStreamId then [.streamIdRange] else []) ++
    (match c.sendBlock with
     | some (b, _) => if t == .continuation && s == b then [] else [.fieldBlockOrder]
     | none => if t == .continuation then [.fieldBlockOrder] else []) ++
    (match t with
     | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
       if s == 0 then [.streamIdZero] else []
     | _ => []) ++
    (if s != 0 && !stateAllowsSend st t then [.stateForbids] else []) ++
    -- §6.4, §5.4.2: unknown extensions do not bypass reset finality.
    -- CONTINUATION still completes the logically earlier field block (§5.1).
    (match t with
     | .unknown _ =>
       if c.streams.resetReceived s ||
           (match st with | .closed _ true _ => true | _ => false) then [.stateForbids]
       else []
     | _ => []) ++
    -- §6.8: application responses cannot contradict our advertised cutoff.
    (if c.discardable s && (t == .headers || t == .data) then [.afterGoaway] else []) ++
    -- §3.4, §6.5: the preface SETTINGS comes first.
    (if !c.prefaceSent && !(match f with | .settings false _ => true | _ => false) then
       [.prefaceFirst] else []) ++
    -- §6.5.3: an owed SETTINGS acknowledgement goes out immediately, once the
    -- preface is sent and outside a field block of this endpoint (§4.3).
    (if c.prefaceSent && !c.settingsToAck.isEmpty && c.sendBlock.isNone &&
        !(match f with | .settings true _ => true | _ => false) then
       [.settingsAckNotImmediate] else []) ++
    -- §4.3.1: the reassembled block (the fragments sent so far in this block
    -- and this one) starts with a conformant Dynamic Table Size Update; until
    -- the block ends its octets must still be able to start one.
    (match c.mustSignalTableSize, f.fragment with
     | some m, some frag =>
       let block := c.sendPrefix f ++ frag
       if f.endsBlock then
         (if startsWithSizeUpdateAtMost block m then [] else [.missingTableSizeUpdate])
       else if sizeUpdatePrefixOk block m then [] else [.missingTableSizeUpdate]
     | _, _ => []) ++
    -- §4.3.1: every size the block's Dynamic Table Size Updates declare (those
    -- complete in the fragments sent so far) is at most the maximum the peer
    -- set and this endpoint acknowledged.
    (match f.fragment with
     | some frag =>
       let block := c.sendPrefix f ++ frag
       let updates := leadingSizeUpdates block.length block
       (if updates.all (· ≤ c.encoderMaxSize) then [] else [.tableSizeAboveMax]) ++
         (if updates.length ≤ 2 then [] else [.tableSizeUpdateOrder])
     | none => [])
  let specific : List SendRule :=
    match f with
    | .data s es pad _ =>
      padSendViolations pad ++
        (if fitsWindows c s f.payload.length es then [] else [.flowControl])
    | .headers s _ _ pad pri _ =>
      padSendViolations pad ++
        (match pri with | some p => prioritySendViolations p | none => []) ++
        (match st with
         | .idle =>
           (if c.role == .client && Role.client.initiates s then [] else [.badNewStream]) ++
             (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | .reservedLocal =>
           -- §5.1: this HEADERS opens the stream in half-closed (remote).
           (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | _ => [])
    | .priority _ p => prioritySendViolations p
    | .rstStream s code =>
      (if code.valid then [] else [.errorCodeRange]) ++
        (if code == .refusedStream && c.processedStreams.contains s then
           [.refusedAfterProcessing] else [])
    | .settings ack ps =>
      if ack then
        (if ps.isEmpty && !c.settingsToAck.isEmpty then [] else [.settingsAck])
      else ps.flatMap (settingSendViolations c.role)
    | .pushPromise s _ pad promised _ =>
      padSendViolations pad ++
        (if c.role == .server then [] else [.pushFromClient]) ++
        (if c.peerSettings.enablePush == 0 then [.pushDisabled] else []) ++
        (if Role.client.initiates s && (st == .open || st == .halfClosedRemote) then []
         else [.pushBadStream]) ++
        (if Role.server.initiates promised && c.streamState promised == .idle then []
         else [.pushBadPromisedId])
    | .ping ack d =>
      (if d.length != 8 then [.pingLength] else []) ++
        (if ack && !c.pendingPingAcks.contains d then [.pingAck] else [])
    | .goaway last code _ =>
      goawayLastViolations c last ++ (if code.valid then [] else [.errorCodeRange])
    | .windowUpdate _ inc =>
      if inc == 0 || inc > maxWindow then [.incrementRange] else []
    | .continuation .. => []
    | .unknown ty fl _ _ =>
      if ty < 256 && fl < 256 && (match FrameType.ofNat ty with | .unknown _ => true | _ => false)
      then [] else [.unknownRange]
  general ++ specific

/-- §4.3, §4.3.1: a sent field block must be valid HPACK for the peer's
decoder context. An unfinished fragment must extend to a valid block. -/
def SendCompressionValid (c : Conn) (f : Frame) : Prop :=
  match f.fragment with
  | none => True
  | some fragment =>
    let block := c.sendPrefix f ++ fragment
    if f.endsBlock then rfcHpackDecoder c.encoderLog block = true
    else ∃ suffix, rfcHpackDecoder c.encoderLog (block ++ suffix) = true

/-- §4, §6: a frame this endpoint may send now, including actual HPACK
validity rather than an unconstrained encoder verdict. -/
def SendValid (c : Conn) (f : Frame) : Prop :=
  sendViolations c f = [] ∧ SendCompressionValid c f

/-- The octets a sender may emit on its own as one frame: the encoding of a
frame it may send, preceded by the 24 magic octets when it is the client's
first frame (§3.4: "The client sends the client connection preface as the
first application data octets of a connection"). -/
def Emits (c : Conn) (bs : Bytes) : Prop :=
  ∃ f, SendValid c f ∧
    bs = (if c.role == .client && !c.prefaceSent then clientMagic else []) ++ encode f

/-! ## How the state changes -/

/-- §4.3, §4.3.1, §6.9: what every received frame not answered by a
connection error does: it completes the preface, extends or completes the
field block it belongs to (a completed block is decompressed and enters the
decoder context, its leading Dynamic Table Size Updates set the table size,
and the update that was due is discharged), and a DATA frame counts against
the connection window ("A receiver that receives a flow-controlled frame MUST
always account for its contribution against the connection flow-control
window, unless the receiver treats this as a connection error"). §4.3: "An
endpoint receiving HEADERS, PUSH_PROMISE, or CONTINUATION frames needs to
reassemble field blocks and perform decompression even if the frames are to
be discarded." -/
def Conn.recvCommon (c : Conn) (h : FrameHeader) (decoded : Option Frame) : Conn :=
  let c1 : Conn :=
    { c with
      peerPrefaceReceived := true
      recvConnWindow :=
        if FrameType.ofNat h.type == .data then c.recvConnWindow - h.length
        else c.recvConnWindow }
  match decoded with
  | some f =>
    match f.fragment with
    | some frag =>
      let block := c1.recvPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          recvBlock := none
          recvBlockTarget := none
          decoderLog := c1.decoderLog ++ [.block block]
          decoderTableSize := tableSizeAfter c1.decoderTableSize block
          tableSizeUpdateDue := none }
      else { c1 with
        recvBlock := some (f.streamId, block)
        recvBlockTarget := match f with
          | .headers s .. => some s
          | .pushPromise _ _ _ promised _ => some promised
          | _ => c1.recvBlockTarget }
    | none => c1
  | none => c1

/-- §6.9.2: a negative stream window blocks sending until credit is positive;
merely restoring it to zero does not clear that obligation. -/
def Conn.refreshSendBlocked (c : Conn) : Conn :=
  { c with sendStreamBlocked := fun s =>
      let window := (c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s
      decide (window < 0) || (c.sendStreamBlocked s && decide (window ≤ 0)) }

/-- §5.1, §6.5, §6.5.3, §6.7, §6.8, §6.9.1: what accepting frame `f` (whose
payload is `len` octets) does: the stream makes its transition;
DATA reduces the stream's advertised window; a
SETTINGS frame without ACK is applied and owes an acknowledgement; a SETTINGS
ACK confirms this endpoint's oldest unacknowledged SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE values take effect in the decoder (§4.3.1); a PING
without ACK owes a reply with the same data; GOAWAY is recorded; WINDOW_UPDATE
"updates the corresponding window by the amount specified in the frame". -/
def Conn.applyAccepted (c : Conn) (f : Frame) (len : Nat) : Conn :=
  let c1 : Conn :=
    { c with streams := c.streams.onRecv f }
  match f with
  | .data s _ _ _ => { c1 with recvStreamDelta := bumpAt c1.recvStreamDelta s (-(len : Int)) }
  | .settings false ps =>
    let updated := ps.foldl (fun acc p =>
      let next := { acc with peerSettings := acc.peerSettings.apply p }
      if SettingId.ofNat p.id == .initialWindowSize then next.refreshSendBlocked else next) c1
    { updated with settingsToAck := c1.settingsToAck ++ [ps] }
  | .settings true _ =>
    match c1.localPending with
    | [] => c1
    | ps :: rest =>
      { c1 with
        localAcked := c1.localAcked.applyAll ps
        localPending := rest
        localObserved := c1.localObserved - 1
        decoderLog := c1.decoderLog ++ (headerTableSizes ps).map HpackEvent.maxSize
        tableSizeUpdateDue := reducedBound c1.tableSizeUpdateDue c1.decoderTableSize ps }
  | .ping false d => { c1 with pendingPingAcks := c1.pendingPingAcks ++ [d] }
  | .goaway last _ _ => { c1 with goawayReceived := true, lastGoawayReceived := some last }
  | .windowUpdate 0 inc => { c1 with sendConnWindow := c1.sendConnWindow + inc }
  | .windowUpdate s inc =>
    ({ c1 with sendStreamDelta := bumpAt c1.sendStreamDelta s inc }).refreshSendBlocked
  | _ => c1

/-- The state after this endpoint's response to a received frame (before the
error frames of the response are sent). A connection error closes the
connection (§5.4.1: "the endpoint MUST close the TCP connection"). A stream
error applies the frame's stream transition; the RST_STREAM then sent closes
the stream. A discarded frame retains connection state, including identifier
allocation and promise reservations (§5.1.1, §6.6, §6.8). -/
def Conn.afterRecv (c : Conn) (h : FrameHeader) (p : Bytes) : Response → Conn
  | .connectionError _ => { c with closed := true }
  | .streamAndConnectionError _ _ _ => { c with closed := true }
  | .accept f =>
    let c1 := (c.recvCommon h (decodeFrame h p)).applyAccepted f p.length
    match c.applicationStream f with
    | some s =>
      if c.mayDeliver s then { c1 with applicationStreams := s :: c1.applicationStreams }
      else c1
    | none => c1
  | .streamError _ _ =>
    let c1 := c.recvCommon h (decodeFrame h p)
    { c1 with streams := streamsAfterFrame c1.streams (decodeFrame h p) }
  | .discard =>
    let c1 := c.recvCommon h (decodeFrame h p)
    match decodeFrame h p with
    | some (.headers s ..) =>
      if c.role == .server && Role.client.initiates s && c.streamState s == .idle then
        { c1 with streams := c1.streams.bump s }
      else c1
    | some (.pushPromise associated _ _ promised _) =>
      if c.role == .client && Role.client.initiates associated &&
          Role.server.initiates promised && c.streamState promised == .idle then
        { c1 with streams := (c1.streams.bump promised).set promised .reservedRemote }
      else c1
    | _ => c1

/-- §3.4, §4.3, §4.3.1, §5.1, §5.4.1, §6.5.3, §6.7, §6.8, §6.9.1: the state
after this endpoint sends frame `f`. The preface is sent; the stream makes its
transition; a field block opens, continues or ends (its leading Dynamic Table
Size Updates set the encoder's table size, and an owed update is discharged);
a SETTINGS ACK acknowledges the oldest received SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE becomes the encoder's maximum and whose reduction
below the encoder's table size must be signalled; a SETTINGS frame waits for its acknowledgement; an owed PING reply
is discharged; a GOAWAY records its Last-Stream-ID, and one for an error
condition (an error code other than NO_ERROR) closes the connection ("After
sending the GOAWAY frame for an error condition, the endpoint MUST close the
TCP connection"); DATA reduces both send windows by its length ("the sender
reduces the space available in both windows by the length of the transmitted
frame"); WINDOW_UPDATE enlarges the advertised window. -/
def Conn.afterSend (c : Conn) (f : Frame) : Conn :=
  let c1 : Conn := { c with prefaceSent := true, streams := c.streams.onSend f }
  let c1 :=
    if c.role.peer.initiates f.streamId &&
        (f.frameType == .headers || f.frameType == .data) then c1.markProcessed f.streamId
    else c1
  let c2 : Conn :=
    match f.fragment with
    | some frag =>
      let block := c1.sendPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          sendBlock := none
          encoderLog := c1.encoderLog ++ [.block block]
          encoderTableSize := tableSizeAfter c1.encoderTableSize block
          mustSignalTableSize := none }
      else { c1 with sendBlock := some (f.streamId, block) }
    | none => c1
  match f with
  | .settings true _ =>
    match c2.settingsToAck with
    | [] => c2
    | ps :: rest =>
      { c2 with
        settingsToAck := rest
        mustSignalTableSize := reducedBound c2.mustSignalTableSize c2.encoderTableSize ps
        encoderLog := c2.encoderLog ++ (headerTableSizes ps).map HpackEvent.maxSize
        encoderMaxSize := (headerTableSizes ps).getLastD c2.encoderMaxSize }
  | .settings false ps => { c2 with localPending := c2.localPending ++ [ps] }
  | .ping true d => { c2 with pendingPingAcks := c2.pendingPingAcks.erase d }
  | .goaway last code _ =>
    { c2 with lastGoawaySent := some last, closed := c2.closed || code != .noError }
  | .data s _ _ _ =>
    let n : Int := f.payload.length
    { c2 with
      sendConnWindow := c2.sendConnWindow - n
      sendStreamDelta := bumpAt c2.sendStreamDelta s (-n) }
  | .windowUpdate 0 inc => { c2 with recvConnWindow := c2.recvConnWindow + inc }
  | .windowUpdate s inc => { c2 with recvStreamDelta := bumpAt c2.recvStreamDelta s inc }
  | .rstStream s .refusedStream =>
    { c2 with applicationStreams := c2.applicationStreams.filter (· != s) }
  | _ => c2

/-- Send frames in order. -/
def Conn.sendAll (c : Conn) (out : List Frame) : Conn := out.foldl Conn.afterSend c

/-- Frames sent in order, each allowed by `SendValid` in the state left by the
ones before it. -/
def SendsValid : Conn → List Frame → Prop
  | _, [] => True
  | c, f :: fs => SendValid c f ∧ SendsValid (c.afterSend f) fs

/-- The frames that report an error may go out now: the preface is sent
(§3.4), no field block of this endpoint is in progress (§4.3: "Field blocks
MUST be transmitted as a contiguous sequence of frames"), and no SETTINGS
acknowledgement is owed (§6.5.3: it goes out "immediately"). -/
def Conn.readyToRespond (c : Conn) : Bool :=
  c.prefaceSent && c.sendBlock.isNone && c.settingsToAck.isEmpty

/-- The frames an endpoint may send ahead of an error frame to become ready
to send it (`Conn.readyToRespond`): its preface SETTINGS (§3.4), the
CONTINUATION frames that finish its own field block (§4.3), and the SETTINGS
acknowledgements it owes (§6.5.3). Each must still be allowed by `SendValid`
when sent. -/
def Frame.preliminary : Frame → Bool
  | .continuation .. => true
  | .settings .. => true
  | _ => false

/-- §6.9.1: "If a sender receives a WINDOW_UPDATE that causes a flow-control
window to exceed this maximum ... for the connection, a GOAWAY frame with an
error code of FLOW_CONTROL_ERROR is sent." -/
def goawayRequired (vs : List Violation) : Bool :=
  vs.any (fun v => v.rule == .windowOverflow && v.scope == .connection && v.mandatory)

/-- §5.4.1, §5.4.2, §6.4, §6.8, §6.9.1: the frames that carry the receiver's
response to a frame breaking the rules `vs`, sent from state `base`. An
accepted or discarded frame is answered by no error frame (the replies an
accepted frame obliges are recorded by `Conn.afterRecv` and sent under
`SendValid`). A stream error is one RST_STREAM on the stream with the error
code ("An endpoint that detects a stream error sends a RST_STREAM frame"). For
a connection error the endpoint "SHOULD first send a GOAWAY frame", which §3.4
allows omitting for an invalid preface and §6.8 for misbehaving peers, except
that §6.9.1 requires it for a connection window overflow; its Last-Stream-ID
obeys the §6.8 rules (`goawayLastViolations`). The connection is then closed
(`Conn.afterRecv`).

The error frame obeys the ordering rules of every frame (§3.4, §4.3, §6.5.3).
When the endpoint is not ready to send it, it first sends what makes it
ready (`Frame.preliminary`): the preface, the rest of its own field block, and
the owed SETTINGS acknowledgements. So a stream error is reported by
RST_STREAM, and a connection window overflow by GOAWAY, also while a field
block or an acknowledgement is outstanding. -/
def ResponseFrames (base : Conn) (vs : List Violation) : Response → List Frame → Prop
  | .accept _, out => out = []
  | .discard, out => out = []
  | .streamError s code, out =>
    ∃ pre, out = pre ++ [.rstStream s code] ∧ pre.all Frame.preliminary = true ∧
      SendsValid base pre ∧ (base.sendAll pre).readyToRespond = true ∧ code.valid = true
  | .connectionError code, out =>
    (out = [] ∧ goawayRequired vs = false) ∨
      ∃ pre last dbg, out = pre ++ [.goaway last code dbg] ∧
        pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
        (base.sendAll pre).readyToRespond = true ∧ code.valid = true ∧
        goawayLastViolations (base.sendAll pre) last = [] ∧
        SendValid (base.sendAll pre) (.goaway last code dbg)
  | .streamAndConnectionError s streamCode connectionCode, out =>
    ∃ pre last dbg,
      out = pre ++ [.rstStream s streamCode, .goaway last connectionCode dbg] ∧
      pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
      (base.sendAll pre).readyToRespond = true ∧ streamCode.valid = true ∧
      SendValid ((base.sendAll pre).afterSend (.rstStream s streamCode))
        (.goaway last connectionCode dbg)

/-- The state the error frames of a response go out from: for a stream error,
after the frame's own transition (§5.1); for a connection error, the state
before the frame, which is not processed (§5.4.1: it "prevents further
processing of the frame layer"). -/
def Conn.responseBase (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  match r with
  | .connectionError _ | .streamAndConnectionError _ _ _ => c
  | _ => c.afterRecv h p r

/-- §4.1, §6.5: a partial frame is not an error while more input can arrive.
At end of input, a frame identifiable as SETTINGS must not be incomplete.
Four octets suffice to identify its type even if its header is truncated. -/
def incompleteSettings (trailing : Bytes) : Bool :=
  (splitFrame trailing).isNone && trailing.length ≥ 4 && trailing[3]? == some 4

/-- What happens to one endpoint. -/
inductive Event where
  /-- §3.4: a server reads the octets of the client magic (at most 24), and
  sends `out` if they are invalid. -/
  | magic (octets : Bytes) (out : List Frame)
  /-- The endpoint receives one frame (its 9-octet header and exactly its
  payload), responds with `r`, and sends `out` to report an error. -/
  | recv (frame : Bytes) (r : Response) (out : List Frame)
  /-- The endpoint sends a frame on its own. -/
  | send (f : Frame)
  /-- §5.1: "Endpoints MAY use other signals to detect that a peer has
  received the frames that caused the stream to enter the closed state":
  this endpoint has such a signal for stream `s`. -/
  | peerSaw (s : Nat)
  /-- §6.8: accepted stream data is passed to a higher layer that might
  act on it. A framing implementation must record every such delivery. -/
  | process (s : Nat)
  /-- §5.4.3, §6.5: input ends with an optional partial frame. An incomplete
  SETTINGS frame is a connection error, rather than pending input. -/
  | eof (trailing : Bytes) (error : Option ErrorCode) (out : List Frame)
  /-- §5.4.1: "An endpoint can end a connection at any time." -/
  | close

/-- One step of an endpoint, with RFC 7541 decoding `dec` and the receiver's
judgements `env`. Nothing happens on a closed connection. -/
inductive Conn.Step (dec : HpackDecoder) (env : Env) : Conn → Event → Conn → Prop
  /-- §3.4: the client magic arrives intact. -/
  | magicValid {c : Conn} :
      c.closed = false → c.magicReceived = false →
      Conn.Step dec env c (.magic clientMagic []) { c with magicReceived := true }
  /-- §3.4: octets that cannot begin the client magic are an invalid preface:
  "a connection error (Section 5.4.1) of type PROTOCOL_ERROR. A GOAWAY frame
  (Section 6.8) MAY be omitted in this case". -/
  | magicInvalid {c : Conn} {octets : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → c.magicReceived = false →
      octets.length ≤ clientMagic.length → octets ≠ clientMagic.take octets.length →
      substitutes .protocolError code = true →
      ResponseFrames c [] (.connectionError code) out →
      Conn.Step dec env c (.magic octets out) ({ c with closed := true }.sendAll out)
  /-- A received frame: an allowed response, its error frames, and the
  resulting state. -/
  | recv {c : Conn} {frame : Bytes} {h : FrameHeader} {p : Bytes} {r : Response}
      {out : List Frame} :
      c.closed = false → c.magicReceived = true →
      parseHeader frame = some (h, p) → p.length = h.length →
      ReceiveAllowed dec env c h p r →
      ResponseFrames (c.responseBase h p r) (receiveViolations dec env c h p) r out →
      Conn.Step dec env c (.recv frame r out)
        (((c.observeSettings dec env h p r).afterRecv h p r).sendAll out)
  /-- A frame sent on the endpoint's own initiative. -/
  | send {c : Conn} {f : Frame} :
      SendValid c f → Conn.Step dec env c (.send f) (c.afterSend f)
  /-- §5.1: a signal that the peer processed the frame closing stream `s`. -/
  | peerSaw {c : Conn} (s : Nat) :
      c.closed = false →
      Conn.Step dec env c (.peerSaw s) { c with streams := c.streams.markPeerSaw s }
  /-- §6.8: only previously accepted application data can be delivered, and
  no delivery can contradict a GOAWAY cutoff already sent. -/
  | process {c : Conn} (s : Nat) :
      c.closed = false → s ∈ c.applicationStreams → c.discardable s = false →
      Conn.Step dec env c (.process s) (c.markProcessed s)
  /-- §5.4.3: termination without a complete next frame. -/
  | eof {c : Conn} (trailing : Bytes) :
      c.closed = false → splitFrame trailing = none → incompleteSettings trailing = false →
      Conn.Step dec env c (.eof trailing none []) { c with closed := true }
  /-- §6.5: an incomplete SETTINGS frame is a connection PROTOCOL_ERROR. -/
  | eofSettings {c : Conn} {trailing : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → incompleteSettings trailing = true →
      substitutes .protocolError code = true →
      ResponseFrames c [conn .incompleteSettings .protocolError] (.connectionError code) out →
      Conn.Step dec env c (.eof trailing (some code) out) ({ c with closed := true }.sendAll out)
  /-- §5.4.1: the endpoint ends the connection. -/
  | close {c : Conn} : c.closed = false → Conn.Step dec env c .close { c with closed := true }

/-- The states an endpoint can reach from the start of a connection. The
receive and send rules are meant for these states. -/
inductive Conn.Reachable (dec : HpackDecoder) : Conn → Prop
  | init (r : Role) : Conn.Reachable dec (Conn.init r)
  | step {c c' : Conn} (env : Env) (e : Event) :
      Conn.Reachable dec c → Conn.Step dec env c e c' → Conn.Reachable dec c'

/-! ## Replies an endpoint owes (§3.4, §6.5.3, §6.7) -/

/-- The frames an event sends. -/
def Event.sentFrames : Event → List Frame
  | .magic _ out => out
  | .recv _ _ out => out
  | .eof _ _ out => out
  | .send f => [f]
  | _ => []

/-- The frame an event receives and accepts. -/
def Event.accepted : Event → Option Frame
  | .recv _ (.accept f) _ => some f
  | _ => none

/-- §6.7: a PING without ACK, which owes a reply. -/
def Frame.owesPingReply : Frame → Bool
  | .ping false _ => true
  | _ => false

/-- §6.7: a PING with ACK. -/
def Frame.isPingReply : Frame → Bool
  | .ping true _ => true
  | _ => false

/-- §6.5.3: a SETTINGS frame without ACK, which owes an acknowledgement. -/
def Frame.owesSettingsAck : Frame → Bool
  | .settings false _ => true
  | _ => false

/-- §6.5.3: a SETTINGS frame with ACK. -/
def Frame.isSettingsAck : Frame → Bool
  | .settings true _ => true
  | _ => false

/-- `g 0 + ... + g (n - 1)`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow g n + g n

/-- An endless run of one endpoint from the start of a connection: its states,
the events between them, and the receiver's judgements at each step. No step
is possible on a closed connection, so an endless run never closes; a run
that closes is finite. -/
structure Conn.Run (dec : HpackDecoder) where
  role : Role
  state : Nat → Conn
  event : Nat → Event
  env : Nat → Env
  start : state 0 = Conn.init role
  step : ∀ i, Conn.Step dec (env i) (state i) (event i) (state (i + 1))

/-- The number of frames with property `q` received and accepted in the
first `n` events. -/
def Conn.Run.received {dec : HpackDecoder} (run : Conn.Run dec) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => match (run.event k).accepted with
    | some f => if q f then 1 else 0
    | none => 0) n

/-- The number of frames with property `q` sent in the first `n` events. -/
def Conn.Run.sent {dec : HpackDecoder} (run : Conn.Run dec) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => ((run.event k).sentFrames.filter q).length) n

/-- §3.4, §6.5.3, §6.7: every owed reply is sent. "Receivers of a PING frame
that does not include an ACK flag MUST send a PING frame with the ACK flag set
in response"; "Once all values have been processed, the recipient MUST
immediately emit a SETTINGS frame with the ACK flag set"; "The SETTINGS frames
received from a peer as part of the connection preface MUST be acknowledged".

`SendValid` lets a PING ACK answer only an owed PING with the same data
(`SendRule.pingAck`) and a SETTINGS ACK acknowledge only an owed SETTINGS frame
(`SendRule.settingsAck`). PING replies are counted separately for each opaque
payload, so replies to later PINGs cannot hide an unanswered PING with other
data. For every point of the run, replies catch up with requests accepted up
to that point. "Immediately" is the ordering rule `SendRule.settingsAckNotImmediate`
together with this property: the acknowledgement is the next frame sent once
the endpoint's preface is out and its own field block is finished, and it is
sent. A connection may end at any time (§5.4.1: "An endpoint can end a
connection at any time"), which ends what it owes; such a run is finite and
this property is about endless runs. An endpoint conforms when every endless
run of it satisfies this. -/
def Conn.Run.RepliesSent {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  (∀ i, ∃ j, run.received Frame.owesSettingsAck i ≤ run.sent Frame.isSettingsAck j) ∧
  (∀ payload i, ∃ j,
    run.received (fun f => f == .ping false payload) i ≤
      run.sent (fun f => f == .ping true payload) j)

/-- §4.3, §6.2, §6.6, §6.10: a sender that keeps the connection alive
finishes each field block with END_HEADERS; endless CONTINUATION fragments
cannot substitute for a complete field section. -/
def Conn.Run.BlocksCompleted {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  ∀ i, (run.state i).sendBlock.isSome = true →
    ∃ j, i ≤ j ∧ (run.state j).sendBlock = none

/-- §4.3, §6.5.3, §6.7: a continuing conforming run uses the fixed HPACK
semantics, sends every owed reply, and finishes each field block. -/
def Conn.Run.Conforms {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  dec = rfcHpackDecoder ∧ run.RepliesSent ∧ run.BlocksCompleted

/-! ## Sanity checks of the definitions on concrete frames -/

/-- A PING carrying 1..8 decodes to its meaning. -/
example :
    decodeFrame { length := 8, type := 6, flags := 0, reserved := false, streamId := 0 }
      [1, 2, 3, 4, 5, 6, 7, 8] = some (.ping false [1, 2, 3, 4, 5, 6, 7, 8]) := by decide

/-- A padded DATA frame whose Pad Length equals the payload length is
rejected. -/
example :
    structurallyValid { length := 3, type := 0, flags := 8, reserved := false, streamId := 1 }
      [3, 0, 0] = false := by decide

/-- The encoding of an empty SETTINGS ACK. -/
example : encode (.settings true []) = [0, 0, 0, 4, 1, 0, 0, 0, 0] := by decide

/-- §5.1.1: a server that receives HEADERS on stream 5 holds stream 3 as
skipped (closed), and stream 7 as idle. -/
example :
    (Streams.init.onRecv (.headers 5 false false none none [])).state 3 =
      .closed .skipped false false ∧
    (Streams.init.onRecv (.headers 5 false false none none [])).state 7 = .idle := by decide

/-- §5.1, §5.4.2: after this endpoint resets an open stream, the stream is
closed with the reset recorded. -/
example :
    ((Streams.init.onRecv (.headers 1 false false none none [])).onSend
      (.rstStream 1 .cancel)).state 1 = .closed (.localReset true) true false := by decide

/-- §5.1: a client stream this endpoint half-closed with END_STREAM and the
peer then closed records that END_STREAM was sent; §6.4: a later RST_STREAM
from the peer is recorded as received. -/
example :
    let ss := ((Streams.init.onSend (.headers 1 true true none none [])).onRecv
      (.data 1 true none []))
    ss.state 1 = .closed (.peerClosed true) false false ∧
      (ss.onRecv (.rstStream 1 .cancel)).resetReceived 1 = true := by decide

/-- §4.3.1: a block opening with the update "size 0" (0x20) declares size 0. -/
example : tableSizeAfter 4096 [0x20, 0x82] = 0 := by decide

/-- §6.9.1: an empty END_STREAM is legal even with a negative stream window. -/
example :
    let c := { Conn.init .client with recvStreamDelta := fun _ => -70000 }
    dataFlowViolations c 1 0 true = [] := by decide

/-- §4.3: a caller cannot bypass an invalid indexed field with a decoder
that claims every octet string is valid. -/
example :
    let c := { Conn.init .server with peerPrefaceReceived := true }
    let f := Frame.headers 1 false true none none [0x80]
    let env : Env := ⟨false, false, fun _ => false⟩
    ¬ ReceiveAllowed (fun _ _ => true) env c f.header f.payload (.accept f) := by
  dsimp only
  intro allowed
  have invalid := congrFun (congrFun allowed.1 []) [0x80]
  change true = false at invalid
  cases invalid

/-- §4.3: an encoder cannot emit the invalid HPACK index zero either. -/
example :
    let c := { Conn.init .client with prefaceSent := true }
    ¬ SendValid c (.headers 1 false true none none [0x80]) := by
  dsimp only
  intro allowed
  have invalid := allowed.2
  change false = true at invalid
  cases invalid

/-- §6.9.1: advertised credit does not reveal DATA already in flight;
the peer, rather than the WINDOW_UPDATE sender, checks actual overflow. -/
example :
    let c := { Conn.init .server with prefaceSent := true, recvConnWindow := maxWindow }
    sendViolations c (.windowUpdate 0 1) = [] := by decide

/-- §6.9.1: actual connection send-window overflow still requires an error. -/
example :
    let c := { Conn.init .server with sendConnWindow := maxWindow }
    windowUpdateViolations c 0 1 = [conn .windowOverflow .flowControlError] := by decide

/-- §6.9.2: a stream that became negative stays blocked at zero, unlike a
stream that merely spent all its credit. Positive credit resumes sending. -/
example :
    let c := { Conn.init .client with sendStreamDelta := fun _ => -10 }
    let reduced := c.applyAccepted (.settings false [⟨4, 0⟩]) 6
    let zero := reduced.applyAccepted (.windowUpdate 1 10) 4
    let positive := zero.applyAccepted (.windowUpdate 1 1) 4
    fitsWindows zero 1 0 false = false ∧ fitsWindows zero 1 0 true = true ∧
      fitsWindows positive 1 1 false = true := by decide

/-- §6.5.3, §6.9.2: repeated settings are applied in order; an intermediate
negative value followed by zero must not erase the sending restriction. -/
example :
    let c := { Conn.init .client with sendStreamDelta := fun _ => -10 }
    let changed := c.applyAccepted (.settings false [⟨4, 0⟩, ⟨4, 10⟩]) 12
    fitsWindows changed 1 0 false = false := by decide

/-- §6.5.3: frame size and concurrency must fit the same atomic settings
snapshot; neither of these snapshots permits the opening frame. -/
example :
    let c := { Conn.init .server with
      localAcked := { Settings.initial with maxFrameSize := 32768, maxConcurrentStreams := some 0 }
      localPending := [[⟨5, 16384⟩, ⟨3, 1⟩]] }
    let h : FrameHeader := ⟨16385, 1, 4, false, 1⟩
    c.localViews.all (fun view =>
      (sizeLimitViolations c h (some view) ++ stateViolations c .headers 1 (some view)).any
        (·.mandatory)) = true := by decide

/-- §6.5.3: an accepted stream that requires increased concurrency rules
out earlier settings snapshots, even before the SETTINGS ACK arrives. -/
example :
    let c := { Conn.init .server with
      peerPrefaceReceived := true
      localAcked := { Settings.initial with maxConcurrentStreams := some 0 }
      localPending := [[⟨3, 1⟩]] }
    let f := Frame.headers 1 false true none none [0x82]
    let env : Env := ⟨false, false, fun _ => false⟩
    (c.observeSettings rfcHpackDecoder env f.header f.payload (.accept f)).localObserved = 1 := by
  decide

/-- §4.1, §6.3, §6.8: ignored extension frames and priority signals do not
prove that an application acted on a stream. -/
example :
    ((Conn.init .server).applyAccepted (.unknown 10 0 99 []) 0).lastPeerStreamProcessed = 0 ∧
    ((Conn.init .server).applyAccepted (.priority 99 ⟨false, 0, 0⟩) 5).lastPeerStreamProcessed = 0 := by
  decide

/-- §6.8: accepting a complete field block makes it available to the
application; only actual processing raises Last-Stream-ID. -/
example :
    let c := Conn.init .server
    let f := Frame.headers 1 false true none none [0x82]
    let received := c.afterRecv f.header f.payload (.accept f)
    received.applicationStreams = [1] ∧ received.lastPeerStreamProcessed = 0 ∧
      (received.markProcessed 1).lastPeerStreamProcessed = 1 := by decide

/-- §6.8: an in-flight promise above a client's GOAWAY cutoff can change
compression and reservation state, but cannot become application input. -/
example :
    let c := { Conn.init .client with lastGoawaySent := some 0 }
    let f := Frame.pushPromise 1 true none 2 [0x82]
    (c.afterRecv f.header f.payload (.accept f)).applicationStreams = [] := by decide

/-- §7: a refused stream cannot subsequently be delivered to the application. -/
example :
    let c := { Conn.init .server with applicationStreams := [1] }
    (c.afterSend (.rstStream 1 .refusedStream)).applicationStreams = [] := by decide

/-- §4.3, §6.8 and RFC 7541 §3.1: an indexed field can reach the application
before END_HEADERS, while an unfinished literal alone cannot. -/
example :
    (Conn.init .server).applicationStream (.headers 1 false false none none [0x82]) = some 1 ∧
    (Conn.init .server).applicationStream (.headers 1 false false none none [0x40]) = none := by decide

/-- §7: REFUSED_STREAM cannot retract application processing already done. -/
example :
    let c := { Conn.init .server with
      prefaceSent := true
      streams := Streams.init.onRecv (.headers 1 false true none none [0x82])
      processedStreams := [1] }
    sendViolations c (.rstStream 1 .refusedStream) = [.refusedAfterProcessing] := by decide

/-- §6.5: truncation is identifiable both in the SETTINGS header and body;
a complete empty SETTINGS frame is not truncated. -/
example :
    incompleteSettings [0, 0, 6, 4] = true ∧
    incompleteSettings [0, 0, 6, 4, 0, 0, 0, 0, 0, 0] = true ∧
    incompleteSettings (encode (.settings false [])) = false := by decide

/-- §5.1.1, §6.8: discarded new streams still advance identifier allocation;
a lower unused identifier cannot subsequently be opened. -/
example :
    let c := { Conn.init .server with lastGoawaySent := some 3 }
    let f := Frame.headers 5 false true none none [0x82]
    let discarded := c.afterRecv f.header f.payload .discard
    discarded.streamState 3 = .closed .skipped false false ∧
      discarded.streams.activeCount .client = 0 ∧
      stateViolations discarded .headers 3 = [conn .unexpectedStreamId .protocolError] := by decide

/-! ## RFC 7541 Appendix C wire blocks

The examples below check bytes, ordered decoded fields, and the complete
dynamic table. Successive checks use the preceding expected context, so an
index that is shifted by insertion or eviction cannot silently change meaning.
-/

namespace Examples

private def pair (name value : String) : Bytes × Bytes := (hpackText name, hpackText value)
private def field (name value : String) : HpackField := ⟨hpackText name, hpackText value, false⟩
private def authority : Bytes × Bytes := pair ":authority" "www.example.com"
private def cache : Bytes × Bytes := pair "cache-control" "no-cache"
private def requestContext : HpackContext := { entries := [authority] }
private def cachedContext : HpackContext := { entries := [cache, authority] }
private def customContext : HpackContext :=
  { entries := [pair "custom-key" "custom-value", cache, authority] }
private def firstRequest : List HpackField := [field ":method" "GET", field ":scheme" "http",
  field ":path" "/", field ":authority" "www.example.com"]
private def thirdRequest : List HpackField := [field ":method" "GET", field ":scheme" "https",
  field ":path" "/index.html", field ":authority" "www.example.com", field "custom-key" "custom-value"]

/-- C.2.1 through C.2.4: all four independent representation examples. -/
example : hpackBlock {} ([0x40, 0x0a] ++ hpackText "custom-key" ++ [0x0d] ++ hpackText "custom-header") =
    some ({ entries := [pair "custom-key" "custom-header"] }, [field "custom-key" "custom-header"]) := by decide
example : hpackBlock {} ([0x04, 0x0c] ++ hpackText "/sample/path") =
    some ({}, [field ":path" "/sample/path"]) := by decide
example : hpackBlock {} ([0x10, 0x08] ++ hpackText "password" ++ [0x06] ++ hpackText "secret") =
    some ({}, [⟨hpackText "password", hpackText "secret", true⟩]) := by decide
example : hpackBlock {} [0x82] = some ({}, [field ":method" "GET"]) := by decide

/-- C.3: the three consecutive requests without Huffman coding. -/
example : hpackBlock {} ([0x82, 0x86, 0x84, 0x41, 0x0f] ++ hpackText "www.example.com") =
    some (requestContext, firstRequest) := by decide
example : hpackBlock requestContext
    ([0x82, 0x86, 0x84, 0xbe, 0x58, 0x08] ++ hpackText "no-cache") =
    some (cachedContext, firstRequest ++ [field "cache-control" "no-cache"]) := by decide
example : hpackBlock cachedContext
    ([0x82, 0x87, 0x85, 0xbf, 0x40, 0x0a] ++ hpackText "custom-key" ++ [0x0c] ++ hpackText "custom-value") =
    some (customContext, thirdRequest) := by decide

/- C.4: the same three requests with Huffman coding. -/
set_option maxRecDepth 10000 in
example : hpackBlock {} [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5,
    0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    some (requestContext, firstRequest) := by decide
set_option maxRecDepth 10000 in
example : hpackBlock requestContext
    [0x82, 0x86, 0x84, 0xbe, 0x58, 0x86, 0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] =
    some (cachedContext, firstRequest ++ [field "cache-control" "no-cache"]) := by decide
set_option maxRecDepth 10000 in
example : hpackBlock cachedContext
    [0x82, 0x87, 0x85, 0xbf, 0x40, 0x88, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d,
      0x7f, 0x89, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf] =
    some (customContext, thirdRequest) := by decide

private def date : Bytes × Bytes := pair "date" "Mon, 21 Oct 2013 20:13:21 GMT"
private def location : Bytes × Bytes := pair "location" "https://www.example.com"
private def privateCache : Bytes × Bytes := pair "cache-control" "private"
private def responseContext : HpackContext :=
  { entries := [location, date, privateCache, pair ":status" "302"], capacity := 256, maximum := 256 }
private def redirectedContext : HpackContext :=
  { responseContext with entries := [pair ":status" "307", location, date, privateCache] }
private def response (status : String) : List HpackField := [field ":status" status,
  field "cache-control" "private", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
  field "location" "https://www.example.com"]
private def cookie : String := "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
private def finalContext : HpackContext := { capacity := 256, maximum := 256, entries := [
  pair "set-cookie" cookie, pair "content-encoding" "gzip", pair "date" "Mon, 21 Oct 2013 20:13:22 GMT"] }
private def finalResponse : List HpackField := [field ":status" "200", field "cache-control" "private",
  field "date" "Mon, 21 Oct 2013 20:13:22 GMT", field "location" "https://www.example.com",
  field "content-encoding" "gzip", field "set-cookie" cookie]

/-- C.5: the three consecutive responses, including all evictions. -/
example : hpackBlock { capacity := 256, maximum := 256 }
    ([0x48, 0x03] ++ hpackText "302" ++ [0x58, 0x07] ++ hpackText "private" ++
      [0x61, 0x1d] ++ hpackText "Mon, 21 Oct 2013 20:13:21 GMT" ++
      [0x6e, 0x17] ++ hpackText "https://www.example.com") =
    some (responseContext, response "302") := by decide
example : hpackBlock responseContext [0x48, 0x03, 0x33, 0x30, 0x37, 0xc1, 0xc0, 0xbf] =
    some (redirectedContext, response "307") := by decide
example : hpackBlock redirectedContext
    ([0x88, 0xc1, 0x61, 0x1d] ++ hpackText "Mon, 21 Oct 2013 20:13:22 GMT" ++
      [0xc0, 0x5a, 0x04] ++ hpackText "gzip" ++ [0x77, 0x38] ++ hpackText cookie) =
    some (finalContext, finalResponse) := by decide

/- C.6: Huffman coding changes the wire size, but not fields or eviction. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
example : hpackBlock { capacity := 256, maximum := 256 }
    [0x48, 0x82, 0x64, 0x02, 0x58, 0x85, 0xae, 0xc3, 0x77, 0x1a, 0x4b, 0x61,
      0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05,
      0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff, 0x6e,
      0x91, 0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7, 0x8f, 0x0b, 0x97, 0xc8,
      0xe9, 0xae, 0x82, 0xae, 0x43, 0xd3] = some (responseContext, response "302") := by decide
set_option maxRecDepth 10000 in
example : hpackBlock responseContext [0x48, 0x83, 0x64, 0x0e, 0xff, 0xc1, 0xc0, 0xbf] =
    some (redirectedContext, response "307") := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
example : hpackBlock redirectedContext
    [0x88, 0xc1, 0x61, 0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8,
      0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff,
      0xc0, 0x5a, 0x83, 0x9b, 0xd9, 0xab, 0x77, 0xad, 0x94, 0xe7, 0x82, 0x1d, 0xd7,
      0xf2, 0xe6, 0xc7, 0xb3, 0x35, 0xdf, 0xdf, 0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf,
      0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1, 0xab, 0x27, 0x0f, 0xb5, 0x29, 0x1f, 0x95,
      0x87, 0x31, 0x60, 0x65, 0xc0, 0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06, 0x3d, 0x50,
      0x07] = some (finalContext, finalResponse) := by decide

/-- RFC 9113 section 6.9.2: the worked negative-window example. -/
example :
    let c := { Conn.init .client with
      prefaceSent := true
      streams := Streams.init.onSend (.headers 1 false true none none [])
      sendStreamDelta := fun _ => -61440 }
    let next := c.applyAccepted (.settings false [⟨4, 16384⟩]) 6
    (next.peerSettings.initialWindowSize : Int) + next.sendStreamDelta 1 = -45056 := by decide

/-- RFC 9113 section 3.4: the literal client preface octets. -/
example : clientMagic = [0x50, 0x52, 0x49, 0x20, 0x2a, 0x20, 0x48, 0x54, 0x54,
    0x50, 0x2f, 0x32, 0x2e, 0x30, 0x0d, 0x0a, 0x0d, 0x0a, 0x53, 0x4d,
    0x0d, 0x0a, 0x0d, 0x0a] := by decide

/-- A named valid trace begins with the server receiving the exact client magic. -/
private def serverStart : Conn := Conn.init .server
private def serverAfterMagic : Conn := { serverStart with magicReceived := true }
private def validPreface : Event := .magic clientMagic []
private def invalidPreface : Event := .magic [0] []
private def environment : Env := ⟨false, false, fun _ => false⟩

example : Conn.Step rfcHpackDecoder environment serverStart validPreface serverAfterMagic :=
  .magicValid rfl rfl

/-- A malformed magic string cannot take that successful transition. -/
example : ¬ Conn.Step rfcHpackDecoder environment serverStart invalidPreface serverAfterMagic := by
  intro h
  cases h

/-- A continuing client run sends its actual SETTINGS preface and remains
    quiescent while no peer frame arrives. -/
private def startupRun : Conn.Run rfcHpackDecoder where
  role := .client
  state := fun n => match n with
    | 0 => Conn.init .client
    | _ + 1 => (Conn.init .client).afterSend (.settings false [])
  event := fun n => match n with
    | 0 => .send (.settings false [])
    | _ + 1 => .peerSaw 1
  env := fun _ => environment
  start := rfl
  step := by
    intro n
    cases n with
    | zero => exact .send ⟨by decide, trivial⟩
    | succ n => exact .peerSaw 1 rfl

example : startupRun.Conforms := by
  have noReceive (q : Frame → Bool) (n : Nat) : startupRun.received q n = 0 := by
    have emptyEvent (k : Nat) : (startupRun.event k).accepted = none := by
      cases k <;> rfl
    unfold Conn.Run.received
    simp only [emptyEvent]
    induction n with
    | zero => rfl
    | succ n ih => simpa [sumBelow] using ih
  refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro payload i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro i h
    cases i <;> contradiction

/-- A client run cannot start with DATA instead of its SETTINGS preface. -/
example : ¬ ∃ run : Conn.Run rfcHpackDecoder,
    run.role = .client ∧ run.event 0 = .send (.data 1 true none [1]) := by
  rintro ⟨run, role, first⟩
  have step := run.step 0
  rw [run.start, role, first] at step
  have allowed {c c' : Conn} {env : Env} {f : Frame}
      (h : Conn.Step rfcHpackDecoder env c (.send f) c') : SendValid c f := by
    cases h with
    | send valid => exact valid
  have invalid : sendViolations (Conn.init .client) (.data 1 true none [1]) ≠ [] := by decide
  exact invalid (allowed step).1

end Examples

end Http2
