/-!
# HTTP/2 framing layer: specification from RFC 9113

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
  SETTINGS_HEADER_TABLE_SIZE.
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
  PROTOCOL_ERROR), and the receive and send rules of each state. The stream
  table that the receive and send rules read must be reachable from the
  initial table by these transitions (`Streams.Reachable`).
* §5.1.2  the concurrency limit, and §8.4: a server treats any PUSH_PROMISE
  as a connection error.
* §3.4, §6.5, §6.5.3  on the send side: the client magic and the SETTINGS
  frame that must open each endpoint's output, the acknowledgement of each
  received SETTINGS frame (after the preface, and immediately), and the
  replies a received SETTINGS or PING frame obliges (`SendContext.afterAccept`
  records them, `SendContext.afterSend` discharges them).

Window sizes, settings and similar connection facts are inputs
(`RecvContext`, `SendContext`); `SendContext.afterSend` states how sending a
frame changes the sender's own facts.

## Left out, with reasons

* HPACK decoding itself (RFC 7541). Reason: it is a separate RFC with its own
  specification. It enters here as the input `RecvContext.hpackDecodes`
  (§4.3: a block that does not decode is a connection error of type
  COMPRESSION_ERROR). The prefix-integer encoding of RFC 7541 §5.1 is stated
  here because §4.3.1 requires a conformant Dynamic Table Size Update at the
  start of a block.
* HTTP semantics of §8 (pseudo-header fields, malformed messages, field
  validity, CONNECT, server push request rules) except the §8.4 rule above.
  Reason: §8 is the HTTP mapping above the framing layer, outside the
  assigned sections.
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
  rules themselves are stated: `RecvContext.settingsAckOverdue` enables the
  allowed SETTINGS_TIMEOUT connection error, and `RecvContext.rttSinceReset`
  enables the allowed further RST_STREAM on a stream already reset.
* Which signals show that the peer has processed the frame that closed a
  stream (§5.1: "Endpoints MAY use other signals"; the RFC gives examples,
  not a list). Reason: the RFC leaves the set open. The endpoint's
  conclusion enters as the transition `Streams.markPeerSaw`, and the
  PROTOCOL_ERROR it then allows is stated.
* Liveness of the PING reply (§6.7: "MUST send a PING frame with the ACK flag
  set in response"). Reason: the RFC gives it no deadline, and a one-step
  relation cannot state "eventually". The owed reply is recorded
  (`SendContext.pendingPingAcks`) and only an owed reply may be sent.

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
  (local) stream, or its RST_STREAM. -/
  | peerClosed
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

/-- §5.1: "All streams start in the idle state." -/
def Streams.init : Streams := ⟨0, 0, fun _ => none⟩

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
      ss.set s (if es then .closed .peerClosed false false else .halfClosedLocal)
    | .open => if es then ss.set s .halfClosedRemote else ss
    | .halfClosedLocal => if es then ss.set s (.closed .peerClosed false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedRemote
      | .halfClosedLocal => ss.set s (.closed .peerClosed false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedRemote
  | .rstStream s _ =>
    match ss.state s with
    | .closed .. => ss
    | _ => ss.set s (.closed .peerClosed false true)
  | _ => ss

/-- §5.1: this endpoint has a signal that the peer processed the frames that
closed stream `s`. -/
def Streams.markPeerSaw (ss : Streams) (s : Nat) : Streams :=
  match ss.state s with
  | .closed by_ r _ => ss.set s (.closed by_ r true)
  | _ => ss

/-- The stream tables an endpoint can hold: the initial table changed by
the §5.1 transitions of frames sent and received, and by signals that the
peer processed a closing frame. -/
inductive Streams.Reachable : Streams → Prop
  | init : Streams.Reachable Streams.init
  | send {ss : Streams} (f : Frame) : Streams.Reachable ss → Streams.Reachable (ss.onSend f)
  | recv {ss : Streams} (f : Frame) : Streams.Reachable ss → Streams.Reachable (ss.onRecv f)
  | peerSaw {ss : Streams} (s : Nat) :
      Streams.Reachable ss → Streams.Reachable (ss.markPeerSaw s)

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

/-- §6.9.2: when SETTINGS_INITIAL_WINDOW_SIZE changes from `old` to `new`,
every stream flow-control window is adjusted by `new - old` (it may become
negative). The connection window is not changed (§6.9.2). -/
def adjustWindow (old new : Nat) (w : Int) : Int := w + ((new : Int) - (old : Int))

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

/-! ## Receiving a frame -/

/-- What the receiving endpoint knows when a frame arrives. -/
structure RecvContext where
  /-- The receiving endpoint. -/
  role : Role
  /-- The SETTINGS_MAX_FRAME_SIZE the receiver enforces (§4.2). -/
  localMaxFrameSize : Nat
  /-- §4.2: "All implementations MUST be capable of receiving and minimally
  processing frames up to 2^14 octets in length"; §6.5.2: the value is
  between 2^14 and 2^24-1, inclusive. -/
  localMaxFrameSizeRange :
    minMaxFrameSize ≤ localMaxFrameSize ∧ localMaxFrameSize ≤ maxMaxFrameSize
  /-- The receiver's advertised SETTINGS_MAX_CONCURRENT_STREAMS (§5.1.2);
  `none` is unlimited. -/
  localMaxConcurrentStreams : Option Nat
  /-- Number of peer-initiated streams that are open or half-closed (§5.1.2). -/
  peerActiveStreams : Nat
  /-- The receiver set SETTINGS_ENABLE_PUSH to 0 and the peer acknowledged it
  (§6.5.2, §6.6). -/
  pushDisabledAcked : Bool
  /-- `some s` while a field block on stream `s` is open: the last frame was
  HEADERS, PUSH_PROMISE or CONTINUATION on `s` without END_HEADERS (§4.3). -/
  fieldBlock : Option Nat
  /-- The receiver's view of the streams (§5.1, §5.1.1). -/
  streams : Streams
  /-- The view arises from the §5.1 transitions. -/
  streamsReachable : streams.Reachable
  /-- The SETTINGS values the peer has sent so far (§6.5). -/
  peerSettings : Settings
  /-- The receiver's send windows (§6.9.1): connection, and per stream
  (`none` when the receiver keeps no window for that stream). -/
  sendConnWindow : Int
  sendStreamWindow : Nat → Option Int
  /-- The send windows of all streams in open or half-closed (remote)
  (§6.9.2: the windows a change of SETTINGS_INITIAL_WINDOW_SIZE adjusts). -/
  activeSendWindows : List Int
  /-- The windows the peer may be using for its DATA (§5.2.1). Per §6.9.3 a
  reduction the peer has not yet acknowledged is not applied. -/
  recvConnWindow : Int
  recvStreamWindow : Nat → Option Int
  /-- The receiver cannot assign resources to handle a frame (§6.9). -/
  resourcesExhausted : Bool
  /-- This endpoint sent a SETTINGS frame and has not received its
  acknowledgement within what it judges a reasonable amount of time
  (§6.5.3). -/
  settingsAckOverdue : Bool
  /-- More than a round-trip time has passed since this endpoint sent
  RST_STREAM on the stream (§5.4.2). -/
  rttSinceReset : Nat → Bool

/-- The receiver's state of stream `s` (§5.1). -/
def RecvContext.streamState (ctx : RecvContext) (s : Nat) : StreamState := ctx.streams.state s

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

/-- §4.2, §6.5.2: the SETTINGS_MAX_FRAME_SIZE limit. -/
def sizeLimitViolations (ctx : RecvContext) (h : FrameHeader) : List Violation :=
  if h.length > ctx.localMaxFrameSize then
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
def fieldBlockViolations (ctx : RecvContext) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  match ctx.fieldBlock with
  | some s =>
    if t == .continuation && h.streamId == s then []
    else [conn .fieldBlockInterrupted .protocolError]
  | none => if t == .continuation then [conn .unexpectedContinuation .protocolError] else []

/-- §5.1, §6.1, §6.4, §6.6, §6.9: the rules that depend on the state of the
frame's stream. They apply to defined frame types other than PRIORITY (which
"can be sent and received in any stream state", §5.1) and CONTINUATION
(which is part of the HEADERS or PUSH_PROMISE it follows, §5.1, and is
governed by `fieldBlockViolations`). Stream 0 is handled by
`streamIdViolations`. -/
def stateViolations (ctx : RecvContext) (t : FrameType) (s : Nat) : List Violation :=
  let st := ctx.streamState s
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
        (if ctx.role == .server && Role.client.initiates s then []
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
        | .peerClosed =>
          -- A peer that sent END_STREAM may still send WINDOW_UPDATE (§6.9:
          -- "A receiver MUST NOT treat this as an error").
          if t == .windowUpdate then [] else [mayConn .closedFrame .streamClosed]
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
  -- the advertised limit.
  let concurrency : List Violation :=
    if t == .headers then
      let activates :=
        match st with
        | .idle => ctx.role == .server && Role.client.initiates s
        | .reservedRemote => true
        | _ => false
      match ctx.localMaxConcurrentStreams with
      | some n =>
        if activates && ctx.peerActiveStreams + 1 > n then
          [strm .concurrencyExceeded s .refusedStream]
        else []
      | none => []
    else []
  match t with
  | .priority | .continuation | .unknown _ => []
  | _ => if s == 0 then [] else dataRule ++ perState ++ pushRule ++ concurrency

/-- §8.4, §6.5.2, §6.6, §5.1.1: PUSH_PROMISE rules beyond the associated
stream's state. `promised` is the decoded Promised Stream ID. -/
def pushViolations (ctx : RecvContext) (promised : Nat) : List Violation :=
  (if ctx.role == .server then [conn .pushToServer .protocolError] else []) ++
  (if ctx.pushDisabledAcked then [conn .pushDisabled .protocolError] else []) ++
  (if Role.server.initiates promised && ctx.streamState promised == .idle then []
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
order (§6.5.3), adjusts every active stream window by its difference from
the value in force before the frame; any adjusted window above 2^31-1 is a
connection error of type FLOW_CONTROL_ERROR. -/
def initialWindowViolations (start : Nat) (windows : List Int) (ps : List Setting) :
    List Violation :=
  ps.flatMap fun p =>
    if SettingId.ofNat p.id == .initialWindowSize && p.value ≤ maxWindow &&
        windows.any (fun w => adjustWindow start p.value w > (maxWindow : Int)) then
      [conn .initialWindowOverflow .flowControlError]
    else []

/-- §6.5.2, §6.9.2: the rules on the settings in a SETTINGS frame without
ACK. -/
def settingsViolations (ctx : RecvContext) (ps : List Setting) : List Violation :=
  ps.flatMap (settingValueViolations ctx.role) ++
    initialWindowViolations ctx.peerSettings.initialWindowSize ctx.activeSendWindows ps

/-- §6.9, §6.9.1: WINDOW_UPDATE increment rules. -/
def windowUpdateViolations (ctx : RecvContext) (s inc : Nat) : List Violation :=
  if inc == 0 then
    if s == 0 then [conn .zeroIncrement .protocolError]
    else [strm .zeroIncrement s .protocolError]
  else if s == 0 then
    if ctx.sendConnWindow + inc > (maxWindow : Int) then
      [conn .windowOverflow .flowControlError]
    else []
  else
    match ctx.sendStreamWindow s with
    | some w => if w + inc > (maxWindow : Int) then [strm .windowOverflow s .flowControlError] else []
    | none => []

/-- §5.2.1, §7, §5.4: DATA beyond the advertised windows MAY be reported as
FLOW_CONTROL_ERROR. The whole payload counts (§6.1: "The entire DATA frame
payload is included in flow control, including the Pad Length and Padding
fields"). -/
def dataFlowViolations (ctx : RecvContext) (s len : Nat) : List Violation :=
  (if (len : Int) > ctx.recvConnWindow then [mayConn .flowControlExceeded .flowControlError]
   else []) ++
  (match ctx.recvStreamWindow s with
   | some w => if (len : Int) > w then [mayStrm .flowControlExceeded s .flowControlError] else []
   | none => [])

/-- §6.9: a receiver unable to assign resources to a frame exempt from flow
control MAY refuse it with FLOW_CONTROL_ERROR. -/
def resourceViolations (ctx : RecvContext) (t : FrameType) (s : Nat) : List Violation :=
  if ctx.resourcesExhausted then
    match t with
    | .data | .unknown _ => []
    | _ =>
      mayConn .cannotAssignResources .flowControlError ::
        (if s == 0 then [] else [mayStrm .cannotAssignResources s .flowControlError])
  else []

/-- §6.5.3: the SETTINGS_TIMEOUT connection error this endpoint MAY issue
once an acknowledgement is overdue. -/
def timeoutViolations (ctx : RecvContext) : List Violation :=
  if ctx.settingsAckOverdue then [mayConn .settingsTimeout .settingsTimeout] else []

/-- §5.4: "The first stream error reported for a given stream prevents any
other errors on that stream from being reported"; §5.4.2: "an endpoint MAY
send additional RST_STREAM frames if it receives frames on a closed stream
after more than a round-trip time". Once this endpoint has sent RST_STREAM
on stream `s`, its stream errors are dropped, or only allowed once a
round-trip time has passed. -/
def afterStreamReported (ctx : RecvContext) (s : Nat) (vs : List Violation) : List Violation :=
  match ctx.streamState s with
  | .closed _ true _ =>
    vs.filterMap fun v =>
      if v.scope == .stream s then
        if ctx.rttSinceReset s then some { v with mandatory := false } else none
      else some v
  | _ => vs

/-- Every rule a received frame (header `h`, payload `p`) breaks. -/
def receiveViolations (ctx : RecvContext) (h : FrameHeader) (p : Bytes) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let content : List Violation :=
    match decodeFrame h p with
    | some (.settings false ps) => settingsViolations ctx ps
    | some (.pushPromise _ _ _ promised _) => pushViolations ctx promised
    | some (.windowUpdate s inc) => windowUpdateViolations ctx s inc
    | some (.data s _ _ _) => dataFlowViolations ctx s p.length
    | _ => []
  afterStreamReported ctx s
    (sizeLimitViolations ctx h ++ fieldBlockViolations ctx h ++ streamIdViolations h ++
      structuralViolations h p ++ stateViolations ctx t s ++ content ++
      resourceViolations ctx t s ++ timeoutViolations ctx)

/-! ## What a receiver may do (§5.4) -/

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
  deriving DecidableEq, Repr

/-- §5.4: "an endpoint MAY use any applicable error code when it detects an
error condition; a generic error code (such as PROTOCOL_ERROR or
INTERNAL_ERROR) can always be used in place of more specific error codes." -/
def substitutes (required sent : ErrorCode) : Bool :=
  sent == required || sent == .protocolError || sent == .internalError

/-- §5.4, §5.4.1, §5.4.2: the responses allowed for a frame breaking the rules
`vs`, whose meaning is `decoded`.

* The frame may be accepted only when it breaks no MUST rule.
* "If a frame causes a connection error, that error MUST be reported": when a
  required connection error exists, the response is a connection error whose
  code comes from one of the required connection errors.
* "If an endpoint detects multiple different errors, it MAY choose to report
  any one of those errors": otherwise any listed error may be reported, and
  §5.4.1 "An endpoint MAY choose to treat a stream error as a connection
  error".
* §5.4.2 "To avoid looping, an endpoint MUST NOT send a RST_STREAM in
  response to a RST_STREAM frame." -/
def Allowed (vs : List Violation) (decoded : Option Frame) (isRstStream : Bool) :
    Response → Prop
  | .accept f => (∀ v ∈ vs, v.mandatory = false) ∧ decoded = some f
  | .streamError s c =>
    isRstStream = false ∧
    (∀ v ∈ vs, v.mandatory = true → v.scope ≠ .connection) ∧
    ∃ v ∈ vs, v.scope = .stream s ∧ substitutes v.code c = true
  | .connectionError c =>
    if vs.any (fun v => v.mandatory && v.scope == .connection) then
      ∃ v ∈ vs, v.mandatory = true ∧ v.scope = .connection ∧ substitutes v.code c = true
    else ∃ v ∈ vs, substitutes v.code c = true

/-- The responses a receiver may give to a frame with header `h` and payload
`p` (as split by `splitFrame`). -/
def ReceiveAllowed (ctx : RecvContext) (h : FrameHeader) (p : Bytes) (r : Response) : Prop :=
  Allowed (receiveViolations ctx h p) (decodeFrame h p) (FrameType.ofNat h.type == .rstStream) r

/-- §5.1: the receiver's stream table after its response to a frame whose
meaning is `decoded`. An accepted frame makes its transition; a stream error
makes the frame's transition (when it has a meaning) and then that of the
RST_STREAM that reports the error; after a connection error the connection
is closed. -/
def streamsAfterResponse (ss : Streams) (decoded : Option Frame) : Response → Streams
  | .accept f => ss.onRecv f
  | .streamError s c =>
    (match decoded with
     | some f => ss.onRecv f
     | none => ss).onSend (.rstStream s c)
  | .connectionError _ => ss

/-- §6.5.3, §6.7: the replies an accepted frame obliges. A SETTINGS frame
without ACK must be answered, once all its values are processed, with a
SETTINGS frame with ACK and an empty payload; a PING without ACK must be
answered with a PING with ACK and an identical payload. A PING with ACK must
not be answered ("An endpoint MUST NOT respond to PING frames containing this
flag"). `SendContext.afterAccept` records each owed reply; the send rules
allow a SETTINGS or PING ACK only as an owed reply and require the SETTINGS
ACK before any other frame. -/
def requiredReply : Frame → Option Frame
  | .settings false _ => some (.settings true [])
  | .ping false d => some (.ping true d)
  | _ => none

/-- §6.5, §6.5.3: the peer's settings after an accepted SETTINGS frame without
ACK. -/
def settingsAfter (peer : Settings) : Frame → Settings
  | .settings false ps => peer.applyAll ps
  | _ => peer

/-- §6.9.1: "A sender that receives a WINDOW_UPDATE frame updates the
corresponding window by the amount specified in the frame." -/
def windowAfterUpdate (w : Int) (inc : Nat) : Int := w + inc

/-- §6.9: "A receiver that receives a flow-controlled frame MUST always
account for its contribution against the connection flow-control window,
unless the receiver treats this as a connection error. This is necessary
even if the frame is in error." The connection receive window after a frame
with header `h` and response `r`. -/
def recvConnWindowAfter (w : Int) (h : FrameHeader) : Response → Int
  | .connectionError _ => w
  | _ => if FrameType.ofNat h.type == .data then w - h.length else w

/-! ## Field blocks (§4.3, §4.3.1) -/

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

/-- §4.3: a complete field section: one HEADERS or PUSH_PROMISE frame with
END_HEADERS, or one with END_HEADERS unset followed by CONTINUATION frames on
the same stream, of which only the last has END_HEADERS. -/
def FieldBlockFrames : List Frame → Prop
  | [] => False
  | first :: rest =>
    (first.frameType = .headers ∨ first.frameType = .pushPromise) ∧
    (∀ f ∈ rest, f.frameType = .continuation ∧ f.streamId = first.streamId) ∧
    (∀ f ∈ (first :: rest).dropLast, f.endsBlock = false) ∧
    ((first :: rest).getLast?.map Frame.endsBlock) = some true

/-- §4.3: "A receiving endpoint reassembles the field block by concatenating
its fragments." -/
def assembleFieldBlock (fs : List Frame) : Bytes :=
  fs.flatMap (fun f => (f.fragment).getD [])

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

/-- §4.3, §4.3.1: rules on a reassembled field block. `decodes` is the
receiver's HPACK decoding (RFC 7541) of the block; `reducedMax` is `some m`
when this is the first field block after the receiver's acknowledged
reduction of SETTINGS_HEADER_TABLE_SIZE to `m` below the current table size.
Both errors are connection errors of type COMPRESSION_ERROR. -/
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

/-- The state of a preface check. -/
inductive PrefaceCheck where
  | needMore
  | valid
  | invalid
  deriving DecidableEq, Repr

/-- §3.4: the first frame must be a SETTINGS frame (which "MAY be empty"). -/
def checkFirstFrameSettings (bs : Bytes) : PrefaceCheck :=
  match bs.drop 3 with
  | [] => .needMore
  | t :: _ => if t.toNat == FrameType.settings.toNat then .valid else .invalid

/-- §3.4: what a server receives first: the 24 magic octets, then a SETTINGS
frame. -/
def checkClientPreface (bs : Bytes) : PrefaceCheck :=
  if bs.length < clientMagic.length then
    if bs == clientMagic.take bs.length then .needMore else .invalid
  else if bs.take clientMagic.length == clientMagic then
    checkFirstFrameSettings (bs.drop clientMagic.length)
  else .invalid

/-- §3.4: what a client receives first: "a potentially empty SETTINGS frame
that MUST be the first frame the server sends". -/
def checkServerPreface (bs : Bytes) : PrefaceCheck := checkFirstFrameSettings bs

/-- §3.4: "Clients and servers MUST treat an invalid connection preface as a
connection error of type PROTOCOL_ERROR. A GOAWAY frame MAY be omitted." -/
def prefaceViolations : PrefaceCheck → List Violation
  | .invalid => [conn .invalidPreface .protocolError]
  | _ => []

/-! ## Sending a frame -/

/-- What the sending endpoint knows when it sends a frame. -/
structure SendContext where
  /-- The sending endpoint. -/
  role : Role
  /-- This endpoint has sent its connection preface (§3.4): for a client the
  24 magic octets and a SETTINGS frame, for a server a SETTINGS frame. -/
  prefaceSent : Bool
  /-- The settings the peer has sent (§6.5): the frame size limit, the
  concurrency limit, ENABLE_PUSH. -/
  peerSettings : Settings
  /-- `some s` while this endpoint is sending a field block on stream `s`
  (§4.3). -/
  fieldBlock : Option Nat
  /-- The fragments of that field block sent so far (§4.3). -/
  sendBlockSoFar : Bytes
  /-- The sender's view of the streams (§5.1, §5.1.1). -/
  streams : Streams
  /-- The view arises from the §5.1 transitions. -/
  streamsReachable : streams.Reachable
  /-- Streams this endpoint initiated that are open or half-closed (§5.1.2). -/
  localActiveStreams : Nat
  /-- A GOAWAY was received (§6.8: "Receivers of a GOAWAY frame MUST NOT open
  additional streams on the connection"). -/
  goawayReceived : Bool
  /-- The Last-Stream-ID of the last GOAWAY this endpoint sent (§6.8). -/
  lastGoawaySent : Option Nat
  /-- The highest peer-initiated stream on which this endpoint has taken
  some action (§6.8; 0 if none). -/
  lastPeerStreamProcessed : Nat
  /-- The send windows (§6.9.1). -/
  sendConnWindow : Int
  sendStreamWindow : Nat → Int
  /-- The receive windows this endpoint has advertised (§6.9.1). -/
  recvConnWindow : Int
  recvStreamWindow : Nat → Int
  /-- The last SETTINGS_INITIAL_WINDOW_SIZE value this endpoint sent (65,535
  before any): the old value the peer holds when it processes the next one
  (§6.9.2). -/
  localInitialWindowSent : Nat
  /-- The advertised windows of the streams in open or half-closed (local)
  in this endpoint's view, which the peer holds as open or half-closed
  (remote): the windows a change of SETTINGS_INITIAL_WINDOW_SIZE adjusts
  (§6.9.2). -/
  activeRecvWindows : List Int
  /-- Opaque data of received PINGs without ACK not yet answered (§6.7). -/
  pendingPingAcks : List Bytes
  /-- Received SETTINGS frames without ACK not yet acknowledged (§6.5.3). -/
  pendingSettingsAcks : Nat
  /-- `some m` when this endpoint acknowledged a reduction of the peer's
  SETTINGS_HEADER_TABLE_SIZE to `m` below its encoder's current table size
  and has not sent a complete field block since (§4.3.1). -/
  mustSignalTableSize : Option Nat

/-- The sender's state of stream `s` (§5.1). -/
def SendContext.streamState (ctx : SendContext) (s : Nat) : StreamState := ctx.streams.state s

/-- The send rules, one constructor per rule. -/
inductive SendRule where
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
  /-- §6.9.1: "A sender MUST NOT allow a flow-control window to exceed 2^31-1
  octets": a WINDOW_UPDATE that would take the window above it. -/
  | windowOverflow
  /-- §4.1, §5.5: a frame of unknown type whose type code is a defined one,
  or whose fields are wider than 8 bits. -/
  | unknownRange
  /-- §4.3.1: the first field block after an acknowledged table size
  reduction does not start with a conformant Dynamic Table Size Update. -/
  | missingTableSizeUpdate
  /-- §3.4, §6.5: the first frame an endpoint sends is not a SETTINGS frame
  without ACK ("This sequence MUST be followed by a SETTINGS frame"; the
  server's SETTINGS "MUST be the first frame the server sends"; "A SETTINGS
  frame MUST be sent by both endpoints at the start of a connection"). -/
  | prefaceFirst
  /-- §6.5.3: "Once all values have been processed, the recipient MUST
  immediately emit a SETTINGS frame with the ACK flag set": another frame
  while an acknowledgement is owed. -/
  | settingsAckNotImmediate
  /-- §6.9.1, §6.9.2: "A sender MUST NOT allow a flow-control window to
  exceed 2^31-1 octets": a SETTINGS_INITIAL_WINDOW_SIZE change that takes a
  window the peer holds above it. -/
  | initialWindowOverflow
  /-- §6.8: "The last stream identifier in the GOAWAY frame contains the
  highest-numbered stream identifier for which the sender of the GOAWAY frame
  might have taken some action on": a value below a peer stream this
  endpoint acted on. -/
  | goawayBelowProcessed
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

/-- §6.9.1: whether a flow-controlled frame of `len` octets fits both send
windows; "Frames with zero length with the END_STREAM flag set (that is, an
empty DATA frame) MAY be sent if there is no available space in either
flow-control window." A negative window allows nothing else (§6.9.2). -/
def fitsWindows (ctx : SendContext) (s len : Nat) (endStream : Bool) : Bool :=
  (len == 0 && endStream) ||
    ((len : Int) ≤ ctx.sendConnWindow && (len : Int) ≤ ctx.sendStreamWindow s)

/-- §6.9.2: each in-range SETTINGS_INITIAL_WINDOW_SIZE value, processed by
the peer in order (§6.5.3), adjusts every window the peer holds for an
active stream by its difference from the value the peer held before; none
may exceed 2^31-1 (§6.9.1). -/
def initialWindowSendViolations (ctx : SendContext) (ps : List Setting) : List SendRule :=
  if ps.any (fun p =>
      SettingId.ofNat p.id == .initialWindowSize && p.value ≤ maxWindow &&
        ctx.activeRecvWindows.any
          (fun w => adjustWindow ctx.localInitialWindowSent p.value w > (maxWindow : Int)))
  then [.initialWindowOverflow] else []

/-- §6.8: the Last-Stream-ID rules for a GOAWAY this endpoint sends, on its
own or for a connection error: a 31-bit value, never above the value of an
earlier GOAWAY ("Endpoints MUST NOT increase the value they send in the last
stream identifier"), and never below a peer stream this endpoint acted
on. -/
def goawayLastViolations (ctx : SendContext) (last : Nat) : List SendRule :=
  (if last > maxStreamId then [.streamIdRange] else []) ++
    (match ctx.lastGoawaySent with
     | some prev => if last > prev then [.goawayIncrease] else []
     | none => []) ++
    (if last < ctx.lastPeerStreamProcessed then [.goawayBelowProcessed] else [])

/-- Every send rule a frame `f` breaks when sent in context `ctx`. -/
def sendViolations (ctx : SendContext) (f : Frame) : List SendRule :=
  let t := f.frameType
  let s := f.streamId
  let st := ctx.streamState s
  let general : List SendRule :=
    (if f.payload.length > ctx.peerSettings.maxFrameSize || f.payload.length ≥ 2 ^ 24 then
       [.frameTooLarge] else []) ++
    (if s > maxStreamId then [.streamIdRange] else []) ++
    (match ctx.fieldBlock with
     | some b => if t == .continuation && s == b then [] else [.fieldBlockOrder]
     | none => if t == .continuation then [.fieldBlockOrder] else []) ++
    (match t with
     | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
       if s == 0 then [.streamIdZero] else []
     | _ => []) ++
    (if s != 0 && !stateAllowsSend st t then [.stateForbids] else []) ++
    -- §3.4, §6.5: the preface SETTINGS comes first.
    (if !ctx.prefaceSent && !(match f with | .settings false _ => true | _ => false) then
       [.prefaceFirst] else []) ++
    -- §6.5.3: an owed SETTINGS acknowledgement goes out immediately, once the
    -- preface is sent and outside a field block of this endpoint (§4.3).
    (if ctx.prefaceSent && ctx.pendingSettingsAcks > 0 && ctx.fieldBlock.isNone &&
        !(match f with | .settings true _ => true | _ => false) then
       [.settingsAckNotImmediate] else []) ++
    -- §4.3.1: the reassembled block (the fragments sent so far in this block
    -- and this one) starts with a conformant Dynamic Table Size Update; until
    -- the block ends its octets must still be able to start one.
    (match ctx.mustSignalTableSize, f.fragment with
     | some m, some frag =>
       let block := (if t == .continuation then ctx.sendBlockSoFar else []) ++ frag
       if f.endsBlock then
         (if startsWithSizeUpdateAtMost block m then [] else [.missingTableSizeUpdate])
       else if sizeUpdatePrefixOk block m then [] else [.missingTableSizeUpdate]
     | _, _ => [])
  let specific : List SendRule :=
    match f with
    | .data s es pad _ =>
      padSendViolations pad ++
        (if fitsWindows ctx s f.payload.length es then [] else [.flowControl])
    | .headers s _ _ pad pri _ =>
      padSendViolations pad ++
        (match pri with | some p => prioritySendViolations p | none => []) ++
        (match st with
         | .idle =>
           (if ctx.role == .client && Role.client.initiates s then [] else [.badNewStream]) ++
             (if ctx.goawayReceived then [.afterGoaway] else []) ++
             (match ctx.peerSettings.maxConcurrentStreams with
              | some n => if ctx.localActiveStreams + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | .reservedLocal =>
           -- §5.1: this HEADERS opens the stream in half-closed (remote).
           (if ctx.goawayReceived then [.afterGoaway] else []) ++
             (match ctx.peerSettings.maxConcurrentStreams with
              | some n => if ctx.localActiveStreams + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | _ => [])
    | .priority _ p => prioritySendViolations p
    | .rstStream _ c => if c.valid then [] else [.errorCodeRange]
    | .settings ack ps =>
      if ack then
        (if ps.isEmpty && ctx.pendingSettingsAcks > 0 then [] else [.settingsAck])
      else ps.flatMap (settingSendViolations ctx.role) ++ initialWindowSendViolations ctx ps
    | .pushPromise s _ pad promised _ =>
      padSendViolations pad ++
        (if ctx.role == .server then [] else [.pushFromClient]) ++
        (if ctx.peerSettings.enablePush == 0 then [.pushDisabled] else []) ++
        (if Role.client.initiates s && (st == .open || st == .halfClosedRemote) then []
         else [.pushBadStream]) ++
        (if Role.server.initiates promised && ctx.streamState promised == .idle then []
         else [.pushBadPromisedId])
    | .ping ack d =>
      (if d.length != 8 then [.pingLength] else []) ++
        (if ack && !ctx.pendingPingAcks.contains d then [.pingAck] else [])
    | .goaway last c _ =>
      goawayLastViolations ctx last ++ (if c.valid then [] else [.errorCodeRange])
    | .windowUpdate s inc =>
      (if inc == 0 || inc > maxWindow then [.incrementRange] else []) ++
        (let w := if s == 0 then ctx.recvConnWindow else ctx.recvStreamWindow s
         if w + inc > (maxWindow : Int) then [.windowOverflow] else [])
    | .continuation .. => []
    | .unknown ty fl _ _ =>
      if ty < 256 && fl < 256 && (match FrameType.ofNat ty with | .unknown _ => true | _ => false)
      then [] else [.unknownRange]
  general ++ specific

/-- A frame this endpoint may send now: it breaks no send rule. -/
def SendValid (ctx : SendContext) (f : Frame) : Prop := sendViolations ctx f = []

/-- The octets a sender may emit on its own as one frame: the encoding of a
frame it may send, preceded by the 24 magic octets when it is the client's
first frame (§3.4: "The client sends the client connection preface as the
first application data octets of a connection"). -/
def Emits (ctx : SendContext) (bs : Bytes) : Prop :=
  ∃ f, SendValid ctx f ∧
    bs = (if ctx.role == .client && !ctx.prefaceSent then clientMagic else []) ++ encode f

/-- §5.4.1, §5.4.2, §6.4, §6.8: the frames that carry the receiver's response
to a frame. An accepted frame is answered by no error frame (the replies it
obliges are recorded by `SendContext.afterAccept` and sent under
`SendValid`). A stream error is one RST_STREAM on the stream with the error
code. For a connection error the endpoint "SHOULD first send a GOAWAY
frame", which §3.4 allows omitting for an invalid preface and §6.8 for
misbehaving peers; its Last-Stream-ID obeys the §6.8 rules
(`goawayLastViolations`). After it, the endpoint "MUST close the TCP
connection". These frames go out after any field block this endpoint is
sending is complete (§4.3). -/
def ResponseFrames (ctx : SendContext) : Response → List Frame → Prop
  | .accept _, out => out = []
  | .streamError s c, out => out = [.rstStream s c] ∧ c.valid = true
  | .connectionError c, out =>
    out = [] ∨
      ∃ last dbg, out = [.goaway last c dbg] ∧ c.valid = true ∧ goawayLastViolations ctx last = []

/-- §6.5.3, §6.7, §6.8, §5.1: the sender's facts after this endpoint accepts
a received frame `f`: the reply it now owes (`requiredReply`), the peer's
settings (§6.5), a received GOAWAY, and the stream transition. -/
def SendContext.afterAccept (ctx : SendContext) (f : Frame) : SendContext :=
  let ctx' : SendContext :=
    { ctx with
      streams := ctx.streams.onRecv f
      streamsReachable := .recv f ctx.streamsReachable
      peerSettings := settingsAfter ctx.peerSettings f
      goawayReceived := ctx.goawayReceived || f.frameType == .goaway }
  match requiredReply f with
  | some (.settings true _) => { ctx' with pendingSettingsAcks := ctx'.pendingSettingsAcks + 1 }
  | some (.ping true d) => { ctx' with pendingPingAcks := ctx'.pendingPingAcks ++ [d] }
  | _ => ctx'

/-- §3.4, §4.3, §4.3.1, §5.1, §6.5.3, §6.7, §6.8, §6.9.1: the sender's facts
after it sends frame `f`. The preface is sent; the stream makes its
transition; a field block opens, continues or ends (and an owed Dynamic
Table Size Update is discharged when it ends); an owed acknowledgement is
discharged; a GOAWAY records its Last-Stream-ID; a SETTINGS frame records
its INITIAL_WINDOW_SIZE; DATA reduces both send windows by its length ("the
sender reduces the space available in both windows by the length of the
transmitted frame"); WINDOW_UPDATE enlarges the advertised window. -/
def SendContext.afterSend (ctx : SendContext) (f : Frame) : SendContext :=
  let c1 : SendContext :=
    { ctx with
      prefaceSent := true
      streams := ctx.streams.onSend f
      streamsReachable := .send f ctx.streamsReachable }
  let c2 : SendContext :=
    match f.fragment with
    | some frag =>
      if f.endsBlock then
        { c1 with fieldBlock := none, sendBlockSoFar := [], mustSignalTableSize := none }
      else
        { c1 with
          fieldBlock := some f.streamId
          sendBlockSoFar :=
            (if f.frameType == .continuation then c1.sendBlockSoFar else []) ++ frag }
    | none => c1
  match f with
  | .settings true _ => { c2 with pendingSettingsAcks := c2.pendingSettingsAcks - 1 }
  | .settings false ps =>
    { c2 with
      localInitialWindowSent :=
        (Settings.applyAll { initialWindowSize := c2.localInitialWindowSent } ps).initialWindowSize }
  | .ping true d => { c2 with pendingPingAcks := c2.pendingPingAcks.erase d }
  | .goaway last _ _ => { c2 with lastGoawaySent := some last }
  | .data s _ _ _ =>
    let n : Int := f.payload.length
    { c2 with
      sendConnWindow := c2.sendConnWindow - n
      sendStreamWindow := fun i => if i == s then c2.sendStreamWindow i - n else c2.sendStreamWindow i }
  | .windowUpdate s inc =>
    if s == 0 then { c2 with recvConnWindow := c2.recvConnWindow + inc }
    else
      { c2 with
        recvStreamWindow := fun i =>
          if i == s then c2.recvStreamWindow i + inc else c2.recvStreamWindow i }
  | _ => c2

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

end Http2
