/-!
# HTTP/3: stream types, frames, settings and error codes (RFC 9114)

This file states RFC 9114 Sections 6, 7 and 8 in Lean. It is written from the RFC
text alone and imports no translation of any implementation, so it can be used to
judge one.

The spec has two halves.

* Receiving. For every input a receiver can see (the bytes of a frame, the type of a
  new unidirectional stream, a push stream's push ID, the end or reset of a stream),
  `step` returns a `Verdict`: the decoded meaning of the input, the errors the RFC
  requires (`must`), the errors it permits (`may`), and the state after a successful
  step. `Allowed` says which outcomes a receiver may produce. Where several rules are
  broken at once the RFC gives no order between them, so any of their error codes is
  allowed. Where the RFC gives a choice (a MAY, or an error that is only required
  "if detected"), the choice is a `may` entry, never one fixed answer.
* Sending. `VarintEncoding`, `EncodesFrame` and `EncodesUniHeader` are relations: they
  give every byte string an encoder may produce for a value (RFC 9000 Section 16
  allows non-minimal integer encodings, so these are sets, not functions). The
  `Can*` predicates state the sender's MUST and MUST NOT rules on frame order,
  placement, push IDs, GOAWAY and settings.

Every definition cites the section it states. "§" alone means RFC 9114.

## Scope

Covered: the unidirectional stream header and the control, push and reserved stream
types (§6.2); request streams (§6.1) with the frame sequence of an HTTP message
(§4.1, which §7 and Table 1 rely on); the frame layout (§7.1) and every frame
defined in §7.2 (DATA, HEADERS, CANCEL_PUSH, SETTINGS, PUSH_PROMISE, GOAWAY,
MAX_PUSH_ID, reserved types); SETTINGS identifiers, defaults, reserved and duplicate
rules and the 0-RTT compatibility rules (§7.2.4); push ID rules (§4.6, §6.2.2,
§7.2.3, §7.2.5, §7.2.7); GOAWAY identifier rules (§5.2, §7.2.6); stream and
connection errors and every error code (§8, §8.1, §11.2.3), with the meaning of a
received code by context and the rules on which code a sender may use (§4.1.1, §8);
the server's 0-RTT acceptance and SETTINGS rules (§7.2.4.2); the closing of request,
response and push streams (§4.1); the reserved code points 0x1f * N + 0x21 for
stream types, frame types, settings and error codes.

Left out, with the reason:

* The QPACK encoding of field sections and the QPACK encoder and decoder streams
  (stream types 0x02 and 0x03) and settings (0x01, 0x07): RFC 9204 defines them and
  gets its own spec. Here a field section is opaque bytes on the wire, and the
  receiving rules take QPACK's decompressed field list as an input (`FieldList`).
  The two QPACK stream types are recognized so they are not treated as unknown.
* HTTP message semantics: pseudo-header and field validity, Content-Length against
  DATA lengths, Transfer-Encoding, CONNECT, and the rest of §4.1.2, §4.2 to §4.5.
  These are RFC 9110 rules carried by HTTP/3 and need their own spec. The one piece
  used here is whether a response header section is interim (1xx), which decides
  the frame sequence of a response (§4.1).
* Extensions that change existing protocol elements (§9): this spec describes a
  stack with no extensions negotiated, so every unknown type is ignored as §9
  requires.
* QUIC itself (RFC 9000): stream IDs are used only for their initiator and direction
  bits (RFC 9000 §2.1), and the one transport-parameter rule of §6.2 is stated.
* Timing rules ("as soon as the transport is ready", "in a reasonable amount of
  time") in §7.2.4.2 and §4.6, the rule that "clients MUST NOT make stream closure
  dependent on receiving a response" (§4.1), and SHOULD-level advice: they constrain when an
  endpoint acts, not which bytes are valid or which errors apply. SHOULD rules that
  name an error code appear as permitted (`may`) outcomes.
* Resource limits and H3_EXCESSIVE_LOAD (§10.5): Section 10 gives no wire rule, and
  the error code is listed in `H3Error`.
-/

namespace Http3Spec

/-- Bytes on the wire. -/
abbrev Bytes := List UInt8

/-! ## 1. Variable-length integers (RFC 9000 §16; used by RFC 9114 §6.2, §7.1, §7.2) -/

/-- The largest value a variable-length integer can carry, 2^62 - 1 (RFC 9000 §16,
Table 4). -/
def varintMax : Nat := 2 ^ 62 - 1

/-- The big-endian (network byte order) value of a byte string (RFC 9000 §16,
"network byte order"). -/
def beValue (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The encoding length in bytes that the two most significant bits of the first byte
select: 00 -> 1, 01 -> 2, 10 -> 4, 11 -> 8 (RFC 9000 §16, Table 4). -/
def varintLength (first : UInt8) : Nat := 2 ^ (first.toNat / 64)

/-- Decoding of a variable-length integer at the front of `bs` (RFC 9000 §16): the
length comes from the two most significant bits, and the value is the remaining
bits in network byte order. `none` means the bytes end before the integer does;
every complete byte string decodes, since all values in 0 to 2^62 - 1 are valid and
non-minimal encodings are permitted. Returns the value and the bytes after it. -/
def decodeVarint (bs : Bytes) : Option (Nat × Bytes) :=
  match bs with
  | [] => none
  | b :: _ =>
    let n := varintLength b
    if bs.length < n then none
    else some (beValue (bs.take n) % 2 ^ (8 * n - 2), bs.drop n)

/-- `VarintEncoding v bs`: `bs` is an encoding of `v` that RFC 9000 §16 permits. It has
length 2^k for some k < 4, the two most significant bits of its first byte are k,
and the other 8 * 2^k - 2 bits are `v` in network byte order. Any of the lengths
that fit `v` is allowed: "Values do not need to be encoded on the minimum number of
bytes necessary" (RFC 9000 §16; the one exception there, the QUIC frame type, is
not an HTTP/3 field). -/
def VarintEncoding (v : Nat) (bs : Bytes) : Prop :=
  ∃ k : Nat, k < 4 ∧ bs.length = 2 ^ k ∧ v < 2 ^ (8 * 2 ^ k - 2) ∧
    beValue bs = k * 2 ^ (8 * 2 ^ k - 2) + v

/-- The sample decodings of RFC 9000 Appendix A.1. -/
example : decodeVarint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] =
    some (151288809941952652, []) := by decide
example : decodeVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) := by decide
example : decodeVarint [0x7b, 0xbd] = some (15293, []) := by decide
example : decodeVarint [0x25] = some (37, []) := by decide
example : decodeVarint [0x40, 0x25] = some (37, []) := by decide

/-! ## 2. Code points -/

/-- The reserved code points 0x1f * N + 0x21 for N >= 0. They are reserved in the same
way for stream types (§6.2.3), frame types (§7.2.8), setting identifiers
(§7.2.4.1) and error codes (§8.1), "to exercise the requirement that unknown
[values] be ignored". They carry no meaning on receipt. -/
def isGrease (n : Nat) : Bool := 0x21 ≤ n && (n - 0x21) % 0x1f == 0

example : isGrease 0x21 = true ∧ isGrease 0x40 = true ∧ isGrease 0x3ffffffffffffffe = true ∧
    isGrease 0x22 = false := by decide

/-! Frame type codes (§7.2, §11.2.1 Table 2). -/
namespace FrameType
/-- DATA (§7.2.1). -/
def data : Nat := 0x00
/-- HEADERS (§7.2.2). -/
def headers : Nat := 0x01
/-- CANCEL_PUSH (§7.2.3). -/
def cancelPush : Nat := 0x03
/-- SETTINGS (§7.2.4). -/
def settings : Nat := 0x04
/-- PUSH_PROMISE (§7.2.5). -/
def pushPromise : Nat := 0x05
/-- GOAWAY (§7.2.6). -/
def goaway : Nat := 0x07
/-- MAX_PUSH_ID (§7.2.7). -/
def maxPushId : Nat := 0x0d
end FrameType

/-- Frame types used by HTTP/2 that have no HTTP/3 counterpart: 0x02, 0x06, 0x08 and
0x09 (§11.2.1 Table 2, "Reserved"). "These frame types MUST NOT be sent, and their
receipt MUST be treated as a connection error of type H3_FRAME_UNEXPECTED"
(§7.2.8). -/
def isReservedH2FrameType (t : Nat) : Bool := t == 0x02 || t == 0x06 || t == 0x08 || t == 0x09

/-- The frame types this document defines (§7.2). -/
def isDefinedFrameType (t : Nat) : Bool :=
  t == FrameType.data || t == FrameType.headers || t == FrameType.cancelPush ||
  t == FrameType.settings || t == FrameType.pushPromise || t == FrameType.goaway ||
  t == FrameType.maxPushId

/-! Unidirectional stream type codes (§6.2, §11.2.4 Table 5; RFC 9204 §4.2). -/
namespace StreamType
/-- Control stream (§6.2.1), sent by both endpoints. -/
def control : Nat := 0x00
/-- Push stream (§6.2.2), sent only by servers. -/
def push : Nat := 0x01
/-- QPACK encoder stream (RFC 9204 §4.2). -/
def qpackEncoder : Nat := 0x02
/-- QPACK decoder stream (RFC 9204 §4.2). -/
def qpackDecoder : Nat := 0x03
end StreamType

/-! Setting identifiers (§7.2.4.1, §11.2.2 Table 3). -/
namespace SettingId
/-- SETTINGS_MAX_FIELD_SECTION_SIZE; "The default value is unlimited" (§7.2.4.1). -/
def maxFieldSectionSize : Nat := 0x06
end SettingId

/-- Setting identifiers "defined in [HTTP/2] where there is no corresponding HTTP/3
setting": 0x02 (ENABLE_PUSH), 0x03 (MAX_CONCURRENT_STREAMS), 0x04
(INITIAL_WINDOW_SIZE), 0x05 (MAX_FRAME_SIZE) (§7.2.4.1, §11.2.2 Table 3, Appendix
A.3). "These reserved settings MUST NOT be sent, and their receipt MUST be treated
as a connection error of type H3_SETTINGS_ERROR" (§7.2.4.1). -/
def isReservedH2Setting (id : Nat) : Bool := id == 0x02 || id == 0x03 || id == 0x04 || id == 0x05

/-- Identifier 0x00 is listed "Reserved" in §11.2.2 Table 3, but HTTP/2 never defined
it (RFC 7540 §6.5.2 starts at 0x1), so the MUST rule of §7.2.4.1 does not name it.
A receiver may treat it as reserved (H3_SETTINGS_ERROR) or ignore it as an
identifier it does not understand; both are allowed. -/
def isTableReservedSetting (id : Nat) : Bool := id == 0x00

/-- Which endpoint the receiver or sender is. -/
inductive Role where
  | client
  | server
  deriving DecidableEq, Repr

/-! ## 3. Error codes (§8, §8.1, §11.2.3 Table 4) -/

/-- The HTTP/3 error codes (§8.1). -/
inductive H3Error where
  /-- H3_NO_ERROR: no error. -/
  | noError
  /-- H3_GENERAL_PROTOCOL_ERROR: protocol violation with no more specific code. -/
  | generalProtocolError
  /-- H3_INTERNAL_ERROR: internal error in the HTTP stack. -/
  | internalError
  /-- H3_STREAM_CREATION_ERROR: the peer created a stream that will not be accepted. -/
  | streamCreationError
  /-- H3_CLOSED_CRITICAL_STREAM: a stream required by the connection was closed or reset. -/
  | closedCriticalStream
  /-- H3_FRAME_UNEXPECTED: a frame not permitted in the current state or on the stream. -/
  | frameUnexpected
  /-- H3_FRAME_ERROR: a frame that fails the layout requirements or has an invalid size. -/
  | frameError
  /-- H3_EXCESSIVE_LOAD: the peer behaves in a way that might generate excessive load. -/
  | excessiveLoad
  /-- H3_ID_ERROR: a stream ID or push ID was used incorrectly. -/
  | idError
  /-- H3_SETTINGS_ERROR: an error in the payload of a SETTINGS frame. -/
  | settingsError
  /-- H3_MISSING_SETTINGS: no SETTINGS frame at the beginning of the control stream. -/
  | missingSettings
  /-- H3_REQUEST_REJECTED: request rejected without application processing. -/
  | requestRejected
  /-- H3_REQUEST_CANCELLED: the request or its response is cancelled. -/
  | requestCancelled
  /-- H3_REQUEST_INCOMPLETE: the client's stream ended without a full request. -/
  | requestIncomplete
  /-- H3_MESSAGE_ERROR: a malformed HTTP message. -/
  | messageError
  /-- H3_CONNECT_ERROR: the TCP connection for a CONNECT request was reset or closed. -/
  | connectError
  /-- H3_VERSION_FALLBACK: the operation cannot be served over HTTP/3. -/
  | versionFallback
  deriving DecidableEq, Repr

/-- The wire value of each error code (§8.1, §11.2.3 Table 4). -/
def H3Error.code : H3Error → Nat
  | .noError => 0x0100
  | .generalProtocolError => 0x0101
  | .internalError => 0x0102
  | .streamCreationError => 0x0103
  | .closedCriticalStream => 0x0104
  | .frameUnexpected => 0x0105
  | .frameError => 0x0106
  | .excessiveLoad => 0x0107
  | .idError => 0x0108
  | .settingsError => 0x0109
  | .missingSettings => 0x010a
  | .requestRejected => 0x010b
  | .requestCancelled => 0x010c
  | .requestIncomplete => 0x010d
  | .messageError => 0x010e
  | .connectError => 0x010f
  | .versionFallback => 0x0110

/-- All error codes, in code order. -/
def H3Error.all : List H3Error :=
  [.noError, .generalProtocolError, .internalError, .streamCreationError,
   .closedCriticalStream, .frameUnexpected, .frameError, .excessiveLoad, .idError,
   .settingsError, .missingSettings, .requestRejected, .requestCancelled,
   .requestIncomplete, .messageError, .connectError, .versionFallback]

/-- The error code a wire value names, if it is one this document defines (§8.1). The
reserved codes 0x1f * N + 0x21 are not defined codes (§8.1). -/
def knownErrorCode (n : Nat) : Option H3Error := H3Error.all.find? (fun e => e.code == n)

/-- The meaning of a received error code taken alone. "Receipt of an unknown error code
MUST be treated as equivalent to H3_NO_ERROR" (§8). The context rule is in
`codeMeanings`. -/
def interpretErrorCode (n : Nat) : H3Error :=
  match knownErrorCode n with
  | some e => e
  | none => .noError

/-- The kind of stream an error code on RESET_STREAM or STOP_SENDING refers to: a request
stream (§6.1), a push stream (§6.2.2), a control stream (§6.2.1), a QPACK stream (RFC
9204 §4.2), or another unidirectional stream (unknown or reserved type, or one whose
type was not read yet, §6.2). -/
inductive AbortStream where
  | request
  | push
  | control
  | qpack
  | other
  deriving DecidableEq, Repr

/-- Where an endpoint receives or sends an HTTP/3 error code (§8, §8.1: codes are used
"when abruptly terminating streams, aborting reading of streams, or immediately
closing HTTP/3 connections"): in a CONNECTION_CLOSE frame (RFC 9000 §19.19), on a
RESET_STREAM (RFC 9000 §19.4) or on a STOP_SENDING (RFC 9000 §19.5) for a stream. -/
inductive CodeSite where
  | connClose
  | resetStream (k : AbortStream)
  | stopSending (k : AbortStream)
  deriving DecidableEq, Repr

/-- Whether a site is an abort of a request stream, in either direction. -/
def CodeSite.onRequest : CodeSite → Bool
  | .resetStream .request | .stopSending .request => true
  | _ => false

/-- Whether a site is an abort of a request or push stream, in either direction. -/
def CodeSite.onMessage : CodeSite → Bool
  | .resetStream .request | .stopSending .request
  | .resetStream .push | .stopSending .push => true
  | _ => false

/-- A known code that arrives in a context the RFC rules out for it. `role` is the
receiver; `askedRejected` says the receiver (a server) had itself closed a direction
of this request stream with H3_REQUEST_REJECTED.

* H3_REQUEST_REJECTED received by a server on a request stream: "Clients MUST NOT use
  the H3_REQUEST_REJECTED error code, except when a server has requested closure of
  the request stream with this error code" (§4.1.1). The RFC does not say which frame
  the server's request is, so both a STOP_SENDING and a RESET_STREAM by the server with
  that code count.
* H3_REQUEST_INCOMPLETE received by a server: the code means "The client's stream
  terminated without containing a fully formed request" (§8.1), the server's complaint
  about the client's request stream (§4.1).
* H3_VERSION_FALLBACK received by a server: "The peer should retry over HTTP/1.1"
  (§8.1); retrying a request is the client's act, so only a server sends it.
* H3_MISSING_SETTINGS, H3_SETTINGS_ERROR and H3_CLOSED_CRITICAL_STREAM on a stream
  abort: they name conditions of the control streams and SETTINGS (§8.1), which the
  RFC makes connection errors only (§6.2.1, §7.2.4, §7.2.4.1, §7.2.4.2). -/
def unexpectedCode (role : Role) (site : CodeSite) (askedRejected : Bool) : H3Error → Bool
  | .requestRejected => role == .server && site.onRequest && !askedRejected
  | .requestIncomplete => role == .server
  | .versionFallback => role == .server
  | .missingSettings | .settingsError | .closedCriticalStream => site != .connClose
  | _ => false

/-- A known code in a context where the RFC itself uses it.

* H3_NO_ERROR anywhere: "used when the connection or stream needs to be closed, but
  there is no error to signal" (§8.1).
* H3_REQUEST_CANCELLED on a request or push stream abort, in either direction (§4.1.1,
  §4.6, §7.2.3).
* H3_REQUEST_REJECTED received by a client on a request stream reset (§4.1.1), and
  received by a server that had asked for it (§4.1.1).
* H3_REQUEST_INCOMPLETE received by a client on a request stream abort (§4.1).
* H3_MESSAGE_ERROR on a request or push stream abort (§4.1.2).
* H3_CONNECT_ERROR received by a client on a request stream reset (§4.4).
* H3_STREAM_CREATION_ERROR in a connection close (§6.1, §6.2.1, §6.2.2) and on a
  STOP_SENDING for an unknown unidirectional stream (§6.2).
* The codes of the connection errors of §4 to §7 and §8.1 (H3_GENERAL_PROTOCOL_ERROR,
  H3_INTERNAL_ERROR, H3_CLOSED_CRITICAL_STREAM, H3_FRAME_UNEXPECTED, H3_FRAME_ERROR,
  H3_EXCESSIVE_LOAD, H3_ID_ERROR, H3_SETTINGS_ERROR, H3_MISSING_SETTINGS) in a
  connection close.
* H3_VERSION_FALLBACK received by a client (§8.1). -/
def expectedCode (role : Role) (site : CodeSite) (askedRejected : Bool) : H3Error → Bool
  | .noError => true
  | .requestCancelled => site.onMessage
  | .requestRejected =>
    (role == .client && site == .resetStream .request) ||
    (role == .server && site.onRequest && askedRejected)
  | .requestIncomplete => role == .client && site.onRequest
  | .messageError => site.onMessage
  | .connectError => role == .client && site == .resetStream .request
  | .streamCreationError => site == .connClose || site == .stopSending .other
  | .generalProtocolError | .internalError | .closedCriticalStream | .frameUnexpected
  | .frameError | .excessiveLoad | .idError | .settingsError | .missingSettings =>
    site == .connClose
  | .versionFallback => role == .client

/-- The meanings a receiver may give a received error code (§8): "use of an error code in
an unexpected context or receipt of an unknown error code MUST be treated as
equivalent to H3_NO_ERROR".

* An unknown code (the reserved codes 0x1f * N + 0x21 included): H3_NO_ERROR only.
* A known code in a context the RFC rules out (`unexpectedCode`): H3_NO_ERROR only.
* A known code in a context where the RFC uses it (`expectedCode`): that code only.
* Any other known code: the RFC does not define which contexts are expected beyond
  the cases above, so the receiver may take the code as sent or as H3_NO_ERROR.

"However, closing a stream can have other effects regardless of the error code"
(§8): the meaning of the code does not undo the reset or the close. -/
def codeMeanings (role : Role) (site : CodeSite) (askedRejected : Bool) (n : Nat) :
    List H3Error :=
  match knownErrorCode n with
  | none => [.noError]
  | some e =>
    if unexpectedCode role site askedRejected e then [.noError]
    else if expectedCode role site askedRejected e then [e]
    else [e, .noError]

/-- The rules on which code an endpoint may send at a site (§4.1.1). `processed` says
the server passed some data of the request "to some higher layer of software that
might have taken some action as a result" (§4.1.1); `peerAskedRejected` says the
server closed a direction of this request stream with H3_REQUEST_REJECTED.

* "Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests that were
  partially or fully processed."
* "Clients MUST NOT use the H3_REQUEST_REJECTED error code, except when a server has
  requested closure of the request stream with this error code." -/
def CanSendCode (role : Role) (site : CodeSite) (processed peerAskedRejected : Bool)
    (e : H3Error) : Prop :=
  e = .requestRejected →
    (role = .server → site.onRequest = true → processed = false) ∧
    (role = .client → site.onRequest = true ∧ peerAskedRejected = true)

/-- The codes an endpoint may put on the wire when it means H3_NO_ERROR: 0x0100 itself
or a reserved code, which "Implementations SHOULD select ... with some probability
when they would have sent H3_NO_ERROR" (§8.1). -/
def NoErrorCodeChoice (n : Nat) : Prop := n = H3Error.noError.code ∨ (isGrease n = true ∧ n ≤ varintMax)

/-! ## 4. Frames (§7.1, §7.2) -/

/-- One SETTINGS parameter: an identifier and a value, both variable-length integers
(§7.2.4). -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- A decoded HTTP/3 frame: the meaning of a valid frame (§7.2). Field sections are
QPACK-encoded bytes, opaque at this layer (§7.2.2, §7.2.5). -/
inductive Frame where
  /-- DATA (type 0x00): arbitrary bytes of request or response content (§7.2.1). -/
  | data (payload : Bytes)
  /-- HEADERS (type 0x01): a QPACK-encoded field section (§7.2.2). -/
  | headers (fieldSection : Bytes)
  /-- CANCEL_PUSH (type 0x03): the push ID being cancelled (§7.2.3). -/
  | cancelPush (pushId : Nat)
  /-- SETTINGS (type 0x04): zero or more parameters, in wire order (§7.2.4). -/
  | settings (params : List Setting)
  /-- PUSH_PROMISE (type 0x05): a push ID and the promised request's encoded field
  section (§7.2.5). -/
  | pushPromise (pushId : Nat) (fieldSection : Bytes)
  /-- GOAWAY (type 0x07): a stream ID (from a server) or push ID (from a client)
  (§7.2.6). -/
  | goaway (id : Nat)
  /-- MAX_PUSH_ID (type 0x0d): the largest push ID the server may use (§7.2.7). -/
  | maxPushId (pushId : Nat)
  /-- A frame of a type this document does not define and that is not a reserved
  HTTP/2 type, including the reserved types 0x1f * N + 0x21. It has no meaning and
  is ignored (§7.2.8, §9). -/
  | unknown (type : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-- The type code a frame is sent with (§7.2). -/
def Frame.type : Frame → Nat
  | .data _ => FrameType.data
  | .headers _ => FrameType.headers
  | .cancelPush _ => FrameType.cancelPush
  | .settings _ => FrameType.settings
  | .pushPromise _ _ => FrameType.pushPromise
  | .goaway _ => FrameType.goaway
  | .maxPushId _ => FrameType.maxPushId
  | .unknown t _ => t

/-- A frame as split from a stream: its Type and its Frame Payload, whose length was
given by the Length field (§7.1, Figure 3). -/
structure RawFrame where
  type : Nat
  payload : Bytes
  deriving DecidableEq, Repr

/-- Splitting one frame from the front of a stream's bytes (§7.1): Type (i),
Length (i), then exactly Length bytes of payload. `none` means the bytes end inside
the frame. -/
def splitFrame (bs : Bytes) : Option (RawFrame × Bytes) :=
  match decodeVarint bs with
  | none => none
  | some (t, r1) =>
    match decodeVarint r1 with
    | none => none
    | some (len, r2) =>
      if r2.length < len then none else some (⟨t, r2.take len⟩, r2.drop len)

/-- Splitting a stream's frame bytes into frames: all complete frames in order, and the
bytes left over that do not make up a complete frame. Each frame takes at least two
bytes, so `fuel = bs.length` is enough. -/
def splitFramesAux : Nat → Bytes → List RawFrame × Bytes
  | 0, bs => ([], bs)
  | fuel + 1, bs =>
    match splitFrame bs with
    | none => ([], bs)
    | some (f, rest) =>
      let (fs, left) := splitFramesAux fuel rest
      (f :: fs, left)

/-- The frames of a stream's frame bytes and the trailing partial frame, if any (§7.1).
"When a stream terminates cleanly, if the last frame on the stream was truncated,
this MUST be treated as a connection error of type H3_FRAME_ERROR" (§7.1): that is
the case where the second component is not empty at a clean end. -/
def splitFrames (bs : Bytes) : List RawFrame × Bytes := splitFramesAux bs.length bs

/-- Decoding a payload that must be exactly one variable-length integer (CANCEL_PUSH
§7.2.3, GOAWAY §7.2.6, MAX_PUSH_ID §7.2.7). "A frame payload that contains
additional bytes after the identified fields or a frame payload that terminates
before the end of the identified fields MUST be treated as a connection error of
type H3_FRAME_ERROR" (§7.1). -/
def exactlyOneVarint (p : Bytes) : Option Nat :=
  match decodeVarint p with
  | some (v, []) => some v
  | _ => none

/-- Parsing a SETTINGS payload into parameters (§7.2.4, Figure 7): the parameters that
were complete, in order, and whether the payload was exactly a sequence of complete
parameters (§7.1). -/
def settingsParamsAux : Nat → Bytes → List Setting × Bool
  | 0, p => ([], p.isEmpty)
  | _ + 1, [] => ([], true)
  | fuel + 1, p =>
    match decodeVarint p with
    | none => ([], false)
    | some (id, r) =>
      match decodeVarint r with
      | none => ([], false)
      | some (v, r') =>
        let (rest, ok) := settingsParamsAux fuel r'
        (⟨id, v⟩ :: rest, ok)

/-- See `settingsParamsAux`. -/
def settingsParams (p : Bytes) : List Setting × Bool := settingsParamsAux p.length p

/-- Whether a list has a repeated element. -/
def hasDup : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Where an error applies (§8): a stream error resets or aborts one stream, a
connection error closes the connection. -/
inductive Err where
  | conn (e : H3Error)
  | stream (e : H3Error)
  deriving DecidableEq, Repr

/-- The result of checking one frame's payload by its type alone: its decoded meaning
when its layout is valid, the errors required (`must`) and the errors permitted
(`may`). -/
structure PayloadCheck where
  frame : Option Frame
  must : List Err := []
  may : List Err := []
  deriving DecidableEq, Repr

/-- Payload rules by frame type.

* Reserved HTTP/2 types: H3_FRAME_UNEXPECTED on receipt (§7.2.8).
* DATA, HEADERS: any payload (§7.2.1, §7.2.2).
* CANCEL_PUSH, GOAWAY, MAX_PUSH_ID: exactly one variable-length integer, else
  H3_FRAME_ERROR (§7.1, §7.2.3, §7.2.6, §7.2.7).
* PUSH_PROMISE: a variable-length integer then the field section; a payload that ends
  inside the push ID is H3_FRAME_ERROR (§7.1, §7.2.5).
* SETTINGS: a sequence of complete parameters, else H3_FRAME_ERROR (§7.1, §7.2.4). A
  reserved HTTP/2 identifier requires H3_SETTINGS_ERROR (§7.2.4.1). Identifier 0x00
  permits it (see `isTableReservedSetting`). A repeated identifier permits it: "A
  receiver MAY treat the presence of duplicate setting identifiers as a connection
  error of type H3_SETTINGS_ERROR" (§7.2.4). Identifiers it does not understand are
  kept in the decoded list and have no effect (§7.2.4, "MUST ignore"; see
  `SettingsValues`). When the layout is broken, the rules above still apply to the
  parameters that were complete before the break.
* Any other type: no meaning, any payload, ignored (§7.2.8, §9). -/
def checkPayload (r : RawFrame) : PayloadCheck :=
  let t := r.type
  let p := r.payload
  if isReservedH2FrameType t then
    { frame := none, must := [.conn .frameUnexpected] }
  else if t == FrameType.data then
    { frame := some (.data p) }
  else if t == FrameType.headers then
    { frame := some (.headers p) }
  else if t == FrameType.cancelPush then
    match exactlyOneVarint p with
    | some v => { frame := some (.cancelPush v) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.settings then
    let (ps, ok) := settingsParams p
    let reservedErr : List Err :=
      if ps.any (fun s => isReservedH2Setting s.id) then [.conn .settingsError] else []
    let mayErr : List Err :=
      (if ps.any (fun s => isTableReservedSetting s.id) then [.conn .settingsError] else []) ++
      (if hasDup (ps.map (·.id)) then [.conn .settingsError] else [])
    if ok then { frame := some (.settings ps), must := reservedErr, may := mayErr }
    else { frame := none, must := .conn .frameError :: reservedErr, may := mayErr }
  else if t == FrameType.pushPromise then
    match decodeVarint p with
    | some (v, fs) => { frame := some (.pushPromise v fs) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.goaway then
    match exactlyOneVarint p with
    | some v => { frame := some (.goaway v) }
    | none => { frame := none, must := [.conn .frameError] }
  else if t == FrameType.maxPushId then
    match exactlyOneVarint p with
    | some v => { frame := some (.maxPushId v) }
    | none => { frame := none, must := [.conn .frameError] }
  else
    { frame := some (.unknown t p) }

/-! ## 5. Settings values (§7.2.4.1, §7.2.4.2, §4.2.2) -/

/-- The settings this spec understands, as the receiver applies them. "All settings
begin at an initial value" (§7.2.4.2); SETTINGS_MAX_FIELD_SECTION_SIZE defaults to
unlimited (`none`) (§7.2.4.1). -/
structure SettingsValues where
  maxFieldSectionSize : Option Nat := none
  deriving DecidableEq, Repr

/-- The value of identifier `id` in a parameter list, if present. A list with a repeated
identifier is only accepted by a receiver that chose not to reject it (§7.2.4); this
takes the first occurrence. -/
def lookupSetting (ps : List Setting) (id : Nat) : Option Nat :=
  (ps.find? (fun s => s.id == id)).map (·.value)

/-- Applying a received SETTINGS frame: "When the SETTINGS frame arrives, any settings
are changed to their new values" (§7.2.4.2), a setting absent from the frame keeps
its default, and "An implementation MUST ignore any parameter with an identifier it
does not understand" (§7.2.4), which includes the reserved identifiers 0x1f * N +
0x21 (§7.2.4.1). -/
def SettingsValues.ofParams (ps : List Setting) : SettingsValues :=
  { maxFieldSectionSize := lookupSetting ps SettingId.maxFieldSectionSize }

/-- A decompressed field list: (name, value) pairs in order, as QPACK yields them. -/
abbrev FieldList := List (Bytes × Bytes)

/-- "The size of a field list is calculated based on the uncompressed size of fields,
including the length of the name and value in bytes plus an overhead of 32 bytes
for each field" (§4.2.2). A peer that received SETTINGS_MAX_FIELD_SECTION_SIZE
"SHOULD NOT send an HTTP message header that exceeds the indicated size" (§4.2.2). -/
def fieldListSize (fs : FieldList) : Nat :=
  fs.foldl (fun acc f => acc + f.1.length + f.2.length + 32) 0

/-- 0-RTT settings check (§7.2.4.2), for a client whose 0-RTT data the server accepted
and that complied with `remembered` (the stored settings, or defaults if none were
stored). The server's new SETTINGS "MUST NOT reduce any limits or alter any values
that might be violated by the client with its 0-RTT data", and omitting "a setting
value that the client understands (apart from reserved setting identifiers) that
was previously specified to have a non-default value" is also an error; both are
H3_SETTINGS_ERROR. For SETTINGS_MAX_FIELD_SECTION_SIZE (default unlimited): going
from unlimited to a limit reduces it, a smaller limit reduces it, and dropping a
stored limit is an omission. -/
def zeroRttSettingsViolation (remembered new : List Setting) : Bool :=
  match lookupSetting remembered SettingId.maxFieldSectionSize,
        lookupSetting new SettingId.maxFieldSectionSize with
  | none, none => false
  | none, some _ => true
  | some _, none => true
  | some a, some b => b < a

/-- Whether a server can determine that the settings a client remembered are compatible
with its current settings `cur` (§7.2.4.2): "Remembered settings are compatible if a
client complying with those settings would not violate the server's current
settings." `remembered` is what the server knows of them: `some ps` when it stored
or recovered the settings it advertised, `none` when it has no record, in which
case the client may comply with any stored values or with the defaults. For
SETTINGS_MAX_FIELD_SECTION_SIZE: a server with no limit is compatible with any
client; a server with a limit `c` needs a known remembered limit no larger than `c`
(a client complying with "unlimited" may send any size). -/
def rememberedCompatible (remembered : Option (List Setting)) (cur : SettingsValues) : Bool :=
  match cur.maxFieldSectionSize with
  | none => true
  | some c =>
    match remembered with
    | none => false
    | some ps =>
      match lookupSetting ps SettingId.maxFieldSectionSize with
      | some a => decide (a ≤ c)
      | none => false

/-! ## 6. Receiving: connection and stream state -/

/-- Stream ID types by the two low bits (RFC 9000 §2.1 Table 1): 0x0 client-initiated
bidirectional, 0x1 server-initiated bidirectional, 0x2 client-initiated
unidirectional, 0x3 server-initiated unidirectional. -/
def isClientBidi (sid : Nat) : Bool := sid % 4 == 0

/-- See `isClientBidi`. -/
def isServerBidi (sid : Nat) : Bool := sid % 4 == 1

/-- Connection state the receiving rules depend on. -/
structure ConnState where
  role : Role
  /-- Whether the peer has opened its control stream (§6.2.1). -/
  peerControlOpened : Bool := false
  /-- The peer's SETTINGS parameters, once received (§7.2.4). -/
  peerSettings : Option (List Setting) := none
  /-- The current maximum push ID. For a client, the largest value it has sent in
  MAX_PUSH_ID (recorded by `step` on a `.sent` event); for a server, the largest it
  has received. `none` until the first MAX_PUSH_ID: "The maximum push ID is unset
  when an HTTP/3 connection is created" (§7.2.7). -/
  maxPushId : Option Nat := none
  /-- Push IDs promised so far, with the decompressed request field list. For a
  server, the promises it has sent (§7.2.3), recorded by `step` on a `.sent` event;
  for a client, the promises it has received (§7.2.5). -/
  promised : List (Nat × FieldList) := []
  /-- Client: push IDs already seen in a push stream header (§6.2.2). -/
  pushStreamIds : List Nat := []
  /-- The identifier in the last GOAWAY received (§5.2). -/
  lastGoaway : Option Nat := none
  /-- Client: the settings it complied with for 0-RTT, when the server accepted its
  0-RTT data (§7.2.4.2). -/
  zeroRttAccepted : Option (List Setting) := none
  deriving Repr

/-- The progress of one HTTP message on a request or push stream (§4.1): waiting for
the header section (`sawInterim` records an interim response already received),
inside the content, or after the trailer section. -/
inductive MsgPhase where
  | header (sawInterim : Bool)
  | body
  | trailers
  deriving DecidableEq, Repr

/-- What a receiver is reading on one stream. -/
inductive StreamState where
  /-- A stream the receiver has not seen yet. -/
  | fresh
  /-- A peer-initiated unidirectional stream whose type has not been read (§6.2). -/
  | awaitingType
  /-- Client: a push stream whose push ID has not been read (§6.2.2). -/
  | awaitingPushId
  /-- The peer's control stream; `settingsSeen` once its first frame was SETTINGS
  (§6.2.1). -/
  | control (settingsSeen : Bool)
  /-- Server: a request stream, reading the request (§6.1, §4.1). `askedRejected` once
  the server closed a direction of this stream with H3_REQUEST_REJECTED (§4.1.1). -/
  | request (phase : MsgPhase) (askedRejected : Bool)
  /-- Client: one of its request streams, reading the response (§4.1). -/
  | response (phase : MsgPhase)
  /-- Client: a push stream for `pushId`, reading the pushed response (§6.2.2, §4.1). -/
  | push (pushId : Nat) (phase : MsgPhase)
  /-- A QPACK encoder or decoder stream; its content is RFC 9204's (out of scope). -/
  | qpack
  /-- A unidirectional stream of unknown type being discarded (§6.2). -/
  | discarded
  /-- A unidirectional stream this endpoint opened, of kind `k`: its control stream,
  a push stream (server), a QPACK stream or a reserved one. The receiver sees only the
  peer's STOP_SENDING on it and the closing of its sending part. -/
  | own (k : AbortStream)
  deriving DecidableEq, Repr

/-- The state of a request stream a client has just opened: it reads a response. -/
def StreamState.newRequest : StreamState := .response (.header false)

/-- What a receiver sees on a stream.

The events of a stream come from its bytes: a peer-initiated unidirectional stream
starts with its type (`decodeVarint`, §6.2), a push stream then has its push ID
(`decodeVarint`, §6.2.2), and the rest is frames (`splitFrames`, §7.1). -/
inductive Event where
  /-- The peer opened a bidirectional stream with this stream ID (§6.1). -/
  | newBidi (streamId : Nat)
  /-- The peer opened a unidirectional stream (§6.2). -/
  | newUni
  /-- The stream type at the start of a unidirectional stream (§6.2). -/
  | streamType (type : Nat)
  /-- The push ID following stream type 0x01 (§6.2.2). -/
  | pushId (id : Nat)
  /-- A complete frame. `fields` is the field list QPACK decompressed from the
  frame's field section; it is read only for HEADERS and PUSH_PROMISE. -/
  | frame (r : RawFrame) (fields : FieldList)
  /-- The peer ended the stream cleanly; `leftover` is what remained after the last
  complete frame (§7.1). -/
  | finish (leftover : Bytes)
  /-- The peer reset the stream with this error code (§8, RFC 9000 §2.4, §19.4). -/
  | reset (code : Nat)
  /-- The peer asked this endpoint to stop sending on the stream, with this error code
  (STOP_SENDING, RFC 9000 §19.5). -/
  | stopSending (code : Nat)
  /-- The sending part of this endpoint's own stream closed, cleanly or by reset,
  whatever the cause (RFC 9000 §3.1). -/
  | sendClosed
  /-- This endpoint reset its sending part or aborted reading on this stream with this
  error code (§4.1.1). -/
  | localAbort (code : Nat)
  /-- The peer closed the connection with this application error code
  (CONNECTION_CLOSE, RFC 9000 §19.19; §8). Delivered to any stream. -/
  | connClose (code : Nat)
  /-- This endpoint sent frame `f` on some stream; `fields` is the decompressed field
  list of a PUSH_PROMISE. It records the sender's side of the push ID state that the
  receiving rules check (§7.2.3, §7.2.5, §7.2.7). Delivered to any stream. -/
  | sent (f : Frame) (fields : FieldList)
  deriving Repr

/-- What a receiver does with one event. -/
inductive Outcome where
  /-- Process the event and continue (for an unknown stream type: discard its data). -/
  | ok
  /-- Close the connection with this error (§8). -/
  | connError (e : H3Error)
  /-- Reset or abort this stream with this error (§8). -/
  | streamError (e : H3Error)
  /-- Stop reading an unknown unidirectional stream with this wire code (§6.2). -/
  | abortReading (code : Nat)
  deriving DecidableEq, Repr

/-- The rules for one event: required and permitted errors, whether aborting the read
is permitted, the decoded frame (when the event is a frame with a valid layout), the
meanings the receiver may give an error code the event carries (`codeMeanings`; empty
when the event carries none), and the state after a successful step. -/
structure Verdict where
  must : List Err := []
  may : List Err := []
  abortOk : Bool := false
  frame : Option Frame := none
  peerCodes : List H3Error := []
  next : ConnState × StreamState
  deriving Repr

/-- Which outcomes a receiver may produce.

* `ok` only when no MUST rule is broken.
* A connection error with any listed code, required or permitted. A listed stream
  error may also be raised as a connection error: "An endpoint MAY choose to treat a
  stream error as a connection error" (§8).
* A stream error only with a listed stream-error code.
* Aborting the read only where the verdict allows it (§6.2). -/
def Allowed (v : Verdict) : Outcome → Prop
  | .ok => v.must = []
  | .connError e => Err.conn e ∈ v.must ++ v.may ∨ Err.stream e ∈ v.must ++ v.may
  | .streamError e => Err.stream e ∈ v.must ++ v.may
  | .abortReading _ => v.abortOk = true

/-- A push ID is beyond the current maximum: no MAX_PUSH_ID yet, or larger than it
(§4.6, §7.2.3, §7.2.5, §7.2.7). -/
def beyondMaxPushId (max : Option Nat) (v : Nat) : Bool :=
  match max with
  | none => true
  | some m => decide (m < v)

/-- An error when a condition holds. -/
def errIf (b : Bool) (e : Err) : List Err := if b then [e] else []

/-- Whether a response header section is interim (1xx): its `:status` field starts
with the digit 1. This only decides the frame sequence (§4.1, "zero or more interim
HTTP responses ... followed by a single final HTTP response"); the validity of the
field itself is HTTP semantics (§4.3.2), out of scope. -/
def isInterim (fs : FieldList) : Bool :=
  match fs.find? (fun f => f.1 == ":status".toUTF8.toList) with
  | some (_, v) => v.head? == some 0x31
  | none => false

/-- A frame on the peer's control stream (§6.2.1, §7.2, Table 1).

* First frame not SETTINGS: H3_MISSING_SETTINGS (§6.2.1). This holds for every other
  type, unknown ones included; §9 adds that an unknown type "does not satisfy that
  requirement".
* A second SETTINGS: H3_FRAME_UNEXPECTED (§7.2.4).
* DATA, HEADERS, PUSH_PROMISE: H3_FRAME_UNEXPECTED (§7.2.1, §7.2.2, §7.2.5).
* MAX_PUSH_ID received by a client: H3_FRAME_UNEXPECTED (§7.2.7).
* CANCEL_PUSH beyond the current maximum push ID: H3_ID_ERROR (§7.2.3). Received by a
  server for a push ID not yet promised: H3_ID_ERROR (§7.2.3). A client may receive
  one for a push ID it has not seen promised (§7.2.3, reordering).
* GOAWAY received by a client that is not a client-initiated bidirectional stream ID:
  H3_ID_ERROR (§7.2.6). Larger than an earlier GOAWAY: H3_ID_ERROR (§5.2).
* MAX_PUSH_ID received by a server smaller than an earlier one: H3_ID_ERROR (§7.2.7).
* SETTINGS received by a client whose 0-RTT data was accepted, incompatible with the
  remembered settings: H3_SETTINGS_ERROR (§7.2.4.2).
* Unknown and reserved types: ignored (§7.2.8, §9). -/
def controlFrame (c : ConnState) (settingsSeen : Bool) (r : RawFrame) : Verdict :=
  let pc := checkPayload r
  let missing := errIf (!settingsSeen && r.type != FrameType.settings) (.conn .missingSettings)
  let placement :=
    errIf (r.type == FrameType.data || r.type == FrameType.headers ||
           r.type == FrameType.pushPromise) (.conn .frameUnexpected) ++
    errIf (r.type == FrameType.settings && settingsSeen) (.conn .frameUnexpected) ++
    errIf (r.type == FrameType.maxPushId && c.role == .client) (.conn .frameUnexpected)
  let (valueErrs, c') : List Err × ConnState :=
    match pc.frame with
    | some (.cancelPush v) =>
      (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++
       errIf (c.role == .server && !(c.promised.any (fun p => p.1 == v))) (.conn .idError), c)
    | some (.goaway v) =>
      (errIf (c.role == .client && !isClientBidi v) (.conn .idError) ++
       errIf (match c.lastGoaway with | some p => decide (p < v) | none => false) (.conn .idError),
       { c with lastGoaway := some v })
    | some (.maxPushId v) =>
      if c.role == .server then
        (errIf (match c.maxPushId with | some p => decide (v < p) | none => false) (.conn .idError),
         { c with maxPushId := some v })
      else ([], c)
    | some (.settings ps) =>
      if settingsSeen then ([], c)
      else
        (errIf (c.role == .client &&
                 (match c.zeroRttAccepted with
                  | some rem => zeroRttSettingsViolation rem ps
                  | none => false)) (.conn .settingsError),
         { c with peerSettings := some ps })
    | _ => ([], c)
  { must := pc.must ++ missing ++ placement ++ valueErrs
    may := pc.may
    frame := pc.frame
    next := (c', .control true) }

/-- What a request or push stream carries, from the receiver's side. -/
inductive MsgKind where
  /-- Server reading a request. -/
  | request
  /-- Client reading a response on its request stream. -/
  | response
  /-- Client reading a pushed response. -/
  | push
  deriving DecidableEq, Repr

/-- The frame sequence of one HTTP message (§4.1): "the header section ... sent as a
single HEADERS frame", "optionally, the content ... as a series of DATA frames",
"optionally, the trailer section ... as a single HEADERS frame"; a response may be
preceded by interim responses, which "do not contain content or trailer sections".
"Receipt of an invalid sequence of frames MUST be treated as a connection error of
type H3_FRAME_UNEXPECTED. In particular, a DATA frame before any HEADERS frame, or a
HEADERS or DATA frame after the trailing HEADERS frame, is considered invalid." A HEADERS
after the trailers is named there as an invalid sequence of frames, so it requires
H3_FRAME_UNEXPECTED alone: a malformed message (H3_MESSAGE_ERROR) is "an otherwise
valid sequence of frames" (§4.1.2), which this is not. Content after an interim
response is a DATA frame after a header section, a valid sequence of frames by
frame type, made invalid only by the interim status, which "do[es] not contain
content" (§4.1): read as an invalid frame sequence it is H3_FRAME_UNEXPECTED, read
as an invalid sequence of HTTP messages it is malformed (§4.1.2); the RFC does not
pick one, so either code is allowed.

Returns the required errors and the next phase. -/
def messageSequence (k : MsgKind) (ph : MsgPhase) (r : RawFrame) (fields : FieldList) :
    List Err × MsgPhase :=
  if r.type == FrameType.data then
    match ph with
    | .header false => ([.conn .frameUnexpected], ph)
    | .header true => ([.conn .frameUnexpected, .stream .messageError], ph)
    | .body => ([], .body)
    | .trailers => ([.conn .frameUnexpected], ph)
  else if r.type == FrameType.headers then
    match ph with
    | .header _ =>
      if k != .request && isInterim fields then ([], .header true) else ([], .body)
    | .body => ([], .trailers)
    | .trailers => ([.conn .frameUnexpected], ph)
  else ([], ph)

/-- A frame on a request stream or push stream (§4.1, §7.2, Table 1).

* CANCEL_PUSH, SETTINGS, GOAWAY, MAX_PUSH_ID: H3_FRAME_UNEXPECTED (§7.2.3, §7.2.4,
  §7.2.6 with Table 1, §7.2.7).
* PUSH_PROMISE received by a server: H3_FRAME_UNEXPECTED (§7.2.5). On a push stream:
  H3_FRAME_UNEXPECTED (§4.1). Received by a client on a request stream: allowed
  anywhere in the response (§4.1); a push ID beyond the maximum the client has sent,
  or with no MAX_PUSH_ID sent, is H3_ID_ERROR (§7.2.5, §4.6); a push ID already
  promised with a different decompressed field list is H3_GENERAL_PROTOCOL_ERROR when
  the client compares them, which it SHOULD but need not do (§7.2.5).
* DATA and HEADERS: see `messageSequence`.
* Unknown and reserved types: allowed anywhere, ignored (§4.1, §7.2.8, §9). -/
def messageFrame (c : ConnState) (k : MsgKind) (ph : MsgPhase) (mk : MsgPhase → StreamState)
    (r : RawFrame) (fields : FieldList) : Verdict :=
  let pc := checkPayload r
  let controlOnly :=
    errIf (r.type == FrameType.cancelPush || r.type == FrameType.settings ||
           r.type == FrameType.goaway || r.type == FrameType.maxPushId) (.conn .frameUnexpected)
  let promiseErr := errIf (r.type == FrameType.pushPromise && k != .response) (.conn .frameUnexpected)
  let (seqErrs, ph') := messageSequence k ph r fields
  let (pushMust, pushMay, c') : List Err × List Err × ConnState :=
    match k, pc.frame with
    | .response, some (.pushPromise v _) =>
      let earlier := c.promised.find? (fun p => p.1 == v)
      (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError),
       errIf (match earlier with | some (_, fs) => fs != fields | none => false)
         (.conn .generalProtocolError),
       match earlier with
       | some _ => c
       | none => { c with promised := c.promised ++ [(v, fields)] })
    | _, _ => ([], [], c)
  { must := pc.must ++ controlOnly ++ promiseErr ++ seqErrs ++ pushMust
    may := pc.may ++ pushMay
    frame := pc.frame
    next := (c', mk ph') }

/-- The clean end of a request or push stream. A truncated last frame is
H3_FRAME_ERROR (§7.1). A request stream that ends before a complete request permits
H3_REQUEST_INCOMPLETE on the response stream (§4.1, SHOULD). A response or push
stream that ends before a final response breaks "followed by a single final HTTP
response" (§4.1, §6.2.2): it is an invalid sequence of HTTP messages, so the
response is malformed (§4.1.2). At the clean end the client always sees this, and
"Malformed requests or responses that are detected MUST be treated as a stream error
of type H3_MESSAGE_ERROR" and "Clients MUST NOT accept a malformed response"
(§4.1.2), so H3_MESSAGE_ERROR is required. -/
def messageFinish (c : ConnState) (k : MsgKind) (ph : MsgPhase) (mk : MsgPhase → StreamState)
    (leftover : Bytes) : Verdict :=
  let incomplete := match ph with | .header _ => true | _ => false
  { must := errIf (!leftover.isEmpty) (.conn .frameError) ++
            errIf (incomplete && k != .request) (.stream .messageError)
    may := errIf (incomplete && k == .request) (.stream .requestIncomplete)
    next := (c, mk ph) }

/-- The kind of stream a stream state belongs to, for reading error codes (§8.1). -/
def StreamState.kind : StreamState → AbortStream
  | .request _ _ | .response _ => .request
  | .awaitingPushId | .push _ _ => .push
  | .control _ => .control
  | .qpack => .qpack
  | .own k => k
  | .fresh | .awaitingType | .discarded => .other

/-- Whether the receiver (a server) closed a direction of this request stream with
H3_REQUEST_REJECTED (§4.1.1). -/
def StreamState.askedRejected : StreamState → Bool
  | .request _ a => a
  | _ => false

/-- Recording a frame this endpoint sent, for the push ID rules the receiver checks: a
server's PUSH_PROMISE adds a promise, against which a client's CANCEL_PUSH is judged
(§7.2.3, "a push ID that has not yet been mentioned by a PUSH_PROMISE frame"); a
client's MAX_PUSH_ID sets the maximum push ID, against which push IDs from the
server are judged (§4.6, §7.2.5, §7.2.7). -/
def recordSent (c : ConnState) (f : Frame) (fields : FieldList) : ConnState :=
  match c.role, f with
  | .server, .pushPromise v _ =>
    if c.promised.any (fun p => p.1 == v) then c
    else { c with promised := c.promised ++ [(v, fields)] }
  | .client, .maxPushId v =>
    { c with maxPushId := some (match c.maxPushId with | some p => max p v | none => v) }
  | _, _ => c

/-- One receiving step on one stream (§6, §7, §8).

New streams:
* A server-initiated bidirectional stream received by a client: H3_STREAM_CREATION_ERROR
  (§6.1). A client-initiated one received by a server is a request stream (§6.1).
* Stream type 0x00: the peer's control stream; a second one is H3_STREAM_CREATION_ERROR
  (§6.2.1).
* Stream type 0x01 received by a server: H3_STREAM_CREATION_ERROR (§6.2.2). Received by
  a client: a push stream; its push ID is next.
* Stream types 0x02, 0x03: QPACK streams (RFC 9204, out of scope).
* Any other type, the reserved ones included: unknown. "Recipients of unknown stream
  types MUST either abort reading of the stream or discard incoming data without
  further processing" and "MUST NOT consider unknown stream types to be a connection
  error of any kind" (§6.2). Both choices are allowed; the abort code is the
  recipient's choice (SHOULD be H3_STREAM_CREATION_ERROR or a reserved code).
* A push ID with no MAX_PUSH_ID sent or beyond the maximum: H3_ID_ERROR (§4.6). A push
  ID already used in another push stream header: H3_ID_ERROR "If a client detects"
  it (§6.2.2), so a permitted error, not a required one.
* "A receiver MUST tolerate unidirectional streams being closed or reset prior to the
  reception of the unidirectional stream header" (§6.2).

The control streams: frames per `controlFrame`. "If either control stream is closed
at any point, this MUST be treated as a connection error of type
H3_CLOSED_CRITICAL_STREAM" (§6.2.1): for the peer's control stream, a clean end and a
reset alike (a clean end inside a frame also breaks §7.1); for this endpoint's own
control stream, the closing of its sending part for any cause, and a STOP_SENDING
from the peer, since "the receiver MUST NOT request that the sender close the control
stream" and the request closes it (RFC 9000 §3.5).

Request and push streams: per `messageFrame` and `messageFinish`; a reset by the peer
is a cancellation, not an error (§4.1.1).

Error codes: a reset, a STOP_SENDING and a connection close carry a code, whose
allowed meanings are given by `codeMeanings` (§8). -/
def streamStep (c : ConnState) (s : StreamState) (ev : Event) : Verdict :=
  match s, ev with
  | .fresh, .newBidi sid =>
    match c.role with
    | .client =>
      { must := errIf (isServerBidi sid) (.conn .streamCreationError), next := (c, .discarded) }
    | .server =>
      if isClientBidi sid then { next := (c, .request (.header false) false) }
      else { next := (c, .discarded) }
  | .fresh, .newUni => { next := (c, .awaitingType) }
  | .awaitingType, .streamType t =>
    if t == StreamType.control then
      { must := errIf c.peerControlOpened (.conn .streamCreationError)
        next := ({ c with peerControlOpened := true }, .control false) }
    else if t == StreamType.push then
      match c.role with
      | .server => { must := [.conn .streamCreationError], next := (c, .discarded) }
      | .client => { next := (c, .awaitingPushId) }
    else if t == StreamType.qpackEncoder || t == StreamType.qpackDecoder then
      { next := (c, .qpack) }
    else
      { abortOk := true, next := (c, .discarded) }
  | .awaitingPushId, .pushId v =>
    { must := errIf (beyondMaxPushId c.maxPushId v) (.conn .idError)
      may := errIf (c.pushStreamIds.contains v) (.conn .idError)
      next := ({ c with pushStreamIds := c.pushStreamIds ++ [v] }, .push v (.header false)) }
  | .awaitingType, .finish _ => { next := (c, .discarded) }
  | .awaitingType, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .other) false code, next := (c, .discarded) }
  | .awaitingPushId, .finish _ => { next := (c, .discarded) }
  | .awaitingPushId, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .push) false code, next := (c, .discarded) }
  | .control seen, .frame r _ => controlFrame c seen r
  | .control seen, .finish leftover =>
    { must := .conn .closedCriticalStream :: errIf (!leftover.isEmpty) (.conn .frameError)
      next := (c, .control seen) }
  | .control seen, .reset code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.resetStream .control) false code
      next := (c, .control seen) }
  | .own .control, .stopSending code =>
    { must := [.conn .closedCriticalStream]
      peerCodes := codeMeanings c.role (.stopSending .control) false code
      next := (c, .own .control) }
  | .own .control, .sendClosed =>
    { must := [.conn .closedCriticalStream], next := (c, .own .control) }
  | .request ph a, .frame r fs => messageFrame c .request ph (fun p => .request p a) r fs
  | .response ph, .frame r fs => messageFrame c .response ph .response r fs
  | .push pid ph, .frame r fs => messageFrame c .push ph (.push pid) r fs
  | .request ph a, .finish l => messageFinish c .request ph (fun p => .request p a) l
  | .response ph, .finish l => messageFinish c .response ph .response l
  | .push pid ph, .finish l => messageFinish c .push ph (.push pid) l
  | .request ph a, .localAbort code =>
    { next := (c, .request ph (a || code == H3Error.requestRejected.code)) }
  | s, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream s.kind) s.askedRejected code, next := (c, s) }
  | s, .stopSending code =>
    { peerCodes := codeMeanings c.role (.stopSending s.kind) s.askedRejected code, next := (c, s) }
  | s, _ => { next := (c, s) }

/-- One receiving step (§6, §7, §8): events for the whole connection (a connection
close, a frame this endpoint sent) first, then `streamStep`. A connection close's code
has the meanings `codeMeanings` gives for a CONNECTION_CLOSE (§8). -/
def step (c : ConnState) (s : StreamState) (ev : Event) : Verdict :=
  match ev with
  | .connClose code => { peerCodes := codeMeanings c.role .connClose false code, next := (c, s) }
  | .sent f fields => { next := (recordSent c f fields, s) }
  | _ => streamStep c s ev

/-! ## 7. Sending: encodings -/

/-- `SettingsEncoding ps bs`: `bs` is a SETTINGS payload for the parameters `ps`, in
order, each "a setting identifier and a value, both encoded as QUIC variable-length
integers" (§7.2.4, Figure 7). -/
inductive SettingsEncoding : List Setting → Bytes → Prop where
  | nil : SettingsEncoding [] []
  | cons {s : Setting} {ps : List Setting} {a b rest : Bytes} :
      VarintEncoding s.id a → VarintEncoding s.value b → SettingsEncoding ps rest →
      SettingsEncoding (s :: ps) (a ++ b ++ rest)

/-- `PayloadEncoding f p`: `p` is a Frame Payload for `f` that contains "exactly the
fields identified in its description" (§7.1, §7.2). -/
def PayloadEncoding : Frame → Bytes → Prop
  | .data d, p => p = d
  | .headers fs, p => p = fs
  | .cancelPush v, p => VarintEncoding v p
  | .settings ps, p => SettingsEncoding ps p
  | .pushPromise v fs, p => ∃ a, VarintEncoding v a ∧ p = a ++ fs
  | .goaway v, p => VarintEncoding v p
  | .maxPushId v, p => VarintEncoding v p
  | .unknown _ d, p => p = d

/-- `EncodesFrame f bs`: `bs` is an encoding of frame `f` (§7.1, Figure 3): Type (i),
Length (i), Frame Payload, where the Length field is exactly the payload length
(§7.1, §10.8: "the length of a frame exactly matches the length of the fields it
contains"). A frame whose payload length exceeds 2^62 - 1 has no encoding. -/
def EncodesFrame (f : Frame) (bs : Bytes) : Prop :=
  ∃ te le p, VarintEncoding f.type te ∧ PayloadEncoding f p ∧ VarintEncoding p.length le ∧
    bs = te ++ le ++ p

/-- What a unidirectional stream an endpoint opens starts with (§6.2, Figures 1 and 2). -/
inductive UniHeader where
  /-- Stream type 0x00 (§6.2.1). -/
  | control
  /-- Stream type 0x01 then the push ID (§6.2.2). -/
  | push (pushId : Nat)
  /-- Stream type 0x02 or 0x03 (RFC 9204 §4.2). -/
  | qpack (encoder : Bool)
  /-- A reserved stream type 0x1f * N + 0x21, which "can be sent when application-layer
  padding is desired" (§6.2.3). -/
  | reserved (type : Nat)
  deriving DecidableEq, Repr

/-- `EncodesUniHeader h bs`: `bs` is an encoding of the stream header `h` (§6.2,
§6.2.2, §6.2.3). A reserved type must be of the form 0x1f * N + 0x21. -/
def EncodesUniHeader : UniHeader → Bytes → Prop
  | .control, bs => VarintEncoding StreamType.control bs
  | .push v, bs => ∃ a b, VarintEncoding StreamType.push a ∧ VarintEncoding v b ∧ bs = a ++ b
  | .qpack true, bs => VarintEncoding StreamType.qpackEncoder bs
  | .qpack false, bs => VarintEncoding StreamType.qpackDecoder bs
  | .reserved t, bs => isGrease t = true ∧ VarintEncoding t bs

/-! ## 8. Sending: rules -/

/-- Rules on a frame's own content that every sender follows.

* SETTINGS: "The same setting identifier MUST NOT occur more than once" (§7.2.4); the
  reserved HTTP/2 identifiers "MUST NOT be sent" (§7.2.4.1).
* A frame of an undefined type: never a reserved HTTP/2 type, which "MUST NOT be sent"
  (§7.2.8). Other undefined types are reserved types (§7.2.8) or extension types
  (§9). -/
def SendableFrame : Frame → Prop
  | .settings ps => hasDup (ps.map (·.id)) = false ∧ ∀ s ∈ ps, isReservedH2Setting s.id = false
  | .unknown t _ => isReservedH2FrameType t = false ∧ isDefinedFrameType t = false
  | _ => True

/-- State the sending rules depend on. -/
structure SendState where
  role : Role
  /-- Whether this endpoint has opened its control stream (§6.2.1). -/
  controlOpened : Bool := false
  /-- Frames sent so far on its control stream, oldest first. -/
  controlSent : List Frame := []
  /-- The current maximum push ID: for a client the largest MAX_PUSH_ID it sent, for a
  server the largest it received (§7.2.7). -/
  maxPushId : Option Nat := none
  /-- Server: push IDs promised so far and their decompressed request field lists
  (§7.2.5). -/
  promised : List (Nat × FieldList) := []
  /-- Server: push IDs used in push stream headers so far (§6.2.2). -/
  pushStreamIds : List Nat := []
  /-- Client: push IDs it has received in PUSH_PROMISE frames. A server must treat
  CANCEL_PUSH for a push ID "not yet mentioned by a PUSH_PROMISE frame" as
  H3_ID_ERROR (§7.2.3), so these are the push IDs a client can cancel. -/
  knownPushIds : List Nat := []
  /-- Whether a GOAWAY was received from the peer (§5.2). -/
  goawayReceived : Bool := false
  /-- The endpoint's current settings, the values its SETTINGS frame advertises
  (§7.2.4.1, §7.2.4.2). -/
  settings : SettingsValues := {}
  /-- Server: `some r` once it accepted the client's 0-RTT data, where `r` is what it
  knows of the settings the client remembered (see `rememberedCompatible`) (§7.2.4.2). -/
  zeroRttAccepted : Option (Option (List Setting)) := none

/-- "Each side MUST initiate a single control stream" (§6.2.1). -/
def CanOpenControlStream (s : SendState) : Prop := s.controlOpened = false

/-- "The sender MUST NOT close the control stream" (§6.2.1). -/
def CanCloseControlStream (_ : SendState) : Prop := False

/-- "the receiver MUST NOT request that the sender close the control stream" (§6.2.1):
an endpoint never aborts reading the peer's control stream. -/
def CanAbortReadingPeerControlStream (_ : SendState) : Prop := False

/-- Rules for a frame sent on the endpoint's own control stream.

* The first frame is SETTINGS, and SETTINGS is never sent again (§6.2.1, §7.2.4).
* DATA, HEADERS and PUSH_PROMISE are never sent on it (§7.2.1, §7.2.2, §7.2.5, Table 1).
* MAX_PUSH_ID: "A server MUST NOT send a MAX_PUSH_ID frame" (§7.2.7); "A MAX_PUSH_ID
  frame cannot reduce the maximum push ID" (§7.2.7).
* GOAWAY: from a server, a client-initiated bidirectional stream ID (§7.2.6); "the
  identifier in each frame MUST NOT be greater than the identifier in any previous
  frame" (§5.2).
* CANCEL_PUSH: a push ID within the current maximum, since the receiver must treat a
  larger one as H3_ID_ERROR (§7.2.3); from a client, a push ID the server has used,
  since a server must treat an unpromised one as H3_ID_ERROR (§7.2.3).
* SETTINGS from a server that accepted 0-RTT data (§7.2.4.2): "its SETTINGS frame MUST
  NOT reduce any limits or alter any values that might be violated by the client with
  its 0-RTT data" (judged against the remembered settings when the server knows
  them; when it does not, the client may have complied with any value, so no limit
  may be set), and "The server MUST include all settings that differ from their
  default values". -/
def CanSendControlFrame (s : SendState) (f : Frame) : Prop :=
  SendableFrame f ∧
  (s.controlSent = [] → f.type = FrameType.settings) ∧
  (s.controlSent ≠ [] → f.type ≠ FrameType.settings) ∧
  f.type ≠ FrameType.data ∧ f.type ≠ FrameType.headers ∧ f.type ≠ FrameType.pushPromise ∧
  (match f with
   | .maxPushId v => s.role = .client ∧ ∀ p, Frame.maxPushId p ∈ s.controlSent → p ≤ v
   | .goaway v =>
     (s.role = .server → isClientBidi v = true) ∧ ∀ p, Frame.goaway p ∈ s.controlSent → v ≤ p
   | .cancelPush v =>
     beyondMaxPushId s.maxPushId v = false ∧
     (s.role = .client → v ∈ s.knownPushIds)
   | .settings ps =>
     s.role = .server →
       ∀ rem, s.zeroRttAccepted = some rem →
         (match rem with
          | some r => zeroRttSettingsViolation r ps = false
          | none => lookupSetting ps SettingId.maxFieldSectionSize = none) ∧
         (∀ v, s.settings.maxFieldSectionSize = some v →
           lookupSetting ps SettingId.maxFieldSectionSize = some v)
   | _ => True)

/-- Accepting 0-RTT data (§7.2.4.2): "If the server cannot determine that the settings
remembered by a client are compatible with its current settings, it MUST NOT accept
0-RTT data." `remembered` is what the server knows of the client's remembered
settings. Accepting is never required ("A server MAY accept 0-RTT"). -/
def CanAcceptZeroRtt (s : SendState) (remembered : Option (List Setting)) : Prop :=
  s.role = .server ∧ rememberedCompatible remembered s.settings = true

/-- The largest GOAWAY identifier a server may send to start a graceful shutdown,
2^62 - 4, the largest client-initiated bidirectional stream ID; a client may send
2^62 - 1 (§5.2). -/
def maxGoawayId : Role → Nat
  | .server => 2 ^ 62 - 4
  | .client => 2 ^ 62 - 1

/-- HTTP/3 does not use server-initiated bidirectional streams, and a client "MUST treat
receipt of a server-initiated bidirectional stream as a connection error" (§6.1);
request streams are opened by clients (§6.1), and "Endpoints MUST NOT initiate new
requests ... on the connection after receipt of a GOAWAY frame from the peer"
(§5.2). -/
def CanOpenRequest (s : SendState) : Prop := s.role = .client ∧ s.goawayReceived = false

/-- Opening a push stream: "Only servers can push" (§6.2.2); the push ID must be within
the maximum the client sent, and a server cannot push before any MAX_PUSH_ID (§4.6,
§7.2.7); "Each push ID MUST only be used once in a push stream header" (§6.2.2). -/
def CanOpenPushStream (s : SendState) (v : Nat) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧ v ∉ s.pushStreamIds

/-- Sending PUSH_PROMISE on a request stream: "A client MUST NOT send a PUSH_PROMISE
frame" (§7.2.5); "A server MUST NOT use a push ID that is larger than the client has
provided in a MAX_PUSH_ID frame" (§7.2.5); a push ID promised again carries the
same fields in the same order with identical names and values (§7.2.5, §4.6); and no
new pushes after a GOAWAY from the peer (§5.2). -/
def CanSendPushPromise (s : SendState) (v : Nat) (fields : FieldList) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧
  (∀ fs, (v, fs) ∈ s.promised → fs = fields) ∧
  (s.goawayReceived = true → ∃ fs, (v, fs) ∈ s.promised)

/-- Rules for a frame sent on a request stream or push stream, given the message phase
on that stream from the sender's side and the decompressed fields of a HEADERS
frame. `k` names the message sent: `.request` for a client's request, `.response`
for a server's response on a request stream, `.push` for a pushed response. The frame follows the message sequence of §4.1 with no error (see
`messageSequence`; a client sends a single request, a server interim responses then a
single final response), and control-stream frames are never sent there (Table 1).
PUSH_PROMISE goes only on a request stream from a server (§4.1, §7.2.5) and is
checked by `CanSendPushPromise`. -/
def CanSendMessageFrame (s : SendState) (k : MsgKind) (ph : MsgPhase) (f : Frame)
    (fields : FieldList) : Prop :=
  SendableFrame f ∧
  f.type ≠ FrameType.cancelPush ∧ f.type ≠ FrameType.settings ∧
  f.type ≠ FrameType.goaway ∧ f.type ≠ FrameType.maxPushId ∧
  (messageSequence k ph ⟨f.type, []⟩ fields).1 = [] ∧
  (match f with
   | .pushPromise v _ => k = .response ∧ CanSendPushPromise s v fields
   | _ => True)

/-- The message phase on a request or push stream after the sender sent `frames` (each
with the decompressed fields of a HEADERS frame), following the frame sequence of
§4.1 (`messageSequence`). -/
def sentPhase (k : MsgKind) : MsgPhase → List (Frame × FieldList) → MsgPhase
  | ph, [] => ph
  | ph, (f, fs) :: rest => sentPhase k (messageSequence k ph ⟨f.type, []⟩ fs).2 rest

/-- How the sending part of a stream ends: cleanly (FIN) or by RESET_STREAM with a wire
error code (RFC 9000 §3.1). -/
inductive SendEnd where
  | fin
  | reset (code : Nat)
  deriving DecidableEq, Repr

/-- The rules for the whole sending part of a request stream (`k = .request` for the
client's request, `.response` for the server's response) or a push stream
(`k = .push`). `frames` are the frames sent on it in order; `close` is how it ended,
or `none` when the connection closed first (open streams "are implicitly closed when
the connection is closed", §5.3).

* Each frame obeys `CanSendMessageFrame` in the phase the frames before it reached,
  under the sender state at the moment it was sent (paired with it in `frames`).
* "After sending a request, a client MUST close the stream for sending" and "After
  sending a final response, the server MUST close the stream for sending" (§4.1):
  while the connection lives, the sending part ends, so `close` is `none` only when the
  connection closed.
* A clean end comes only after a complete message: a client "MUST send only a single
  request", a server sends "zero or more interim HTTP responses ... followed by a
  single final HTTP response" (§4.1, and §6.2.2 for push streams). A FIN in the header
  phase (no header section yet, or only interim responses) ends the stream without
  one, which the receiver treats as incomplete or malformed (`messageFinish`).
* A reset may come at any point (§4.1.1); its code obeys `CanSendCode` (left to the
  caller, who knows whether the request was processed).
* Nothing is sent after the end: `frames` is all there is. -/
def MessageSendHistoryOk (k : MsgKind) (frames : List (SendState × Frame × FieldList))
    (close : Option SendEnd) (connClosed : Bool) : Prop :=
  (∀ pre s f fs post, frames = pre ++ (s, f, fs) :: post →
    CanSendMessageFrame s k (sentPhase k (.header false) (pre.map (·.2))) f fs) ∧
  (close = none → connClosed = true) ∧
  (close = some .fin →
    match sentPhase k (.header false) (frames.map (·.2)) with
    | .header _ => False
    | _ => True)

/-- "The transport parameters sent by both clients and servers MUST allow the peer to
create at least three unidirectional streams" (§6.2); `initialMaxStreamsUni` is the
QUIC initial_max_streams_uni transport parameter (RFC 9000 §18.2). -/
def TransportParamsOk (initialMaxStreamsUni : Nat) : Prop := 3 ≤ initialMaxStreamsUni

/-! ## 9. Checks of the definitions against RFC text -/

/-- A SETTINGS frame with a reserved HTTP/2 identifier (0x02 = ENABLE_PUSH, value 1)
requires H3_SETTINGS_ERROR (§7.2.4.1, Appendix A.3). -/
example : (checkPayload ⟨0x04, [0x02, 0x01]⟩).must = [.conn .settingsError] := by decide

/-- A SETTINGS payload that ends inside a parameter requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x04, [0x06]⟩).must = [.conn .frameError] := by decide

/-- A GOAWAY payload with a byte after the integer requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x07, [0x00, 0x00]⟩).must = [.conn .frameError] := by decide

/-- A reserved frame type (0x21) decodes as an unknown frame with no error (§7.2.8). -/
example : checkPayload ⟨0x21, [0xff]⟩ = { frame := some (.unknown 0x21 [0xff]) } := by decide

/-- Unknown and reserved error codes mean H3_NO_ERROR (§8). -/
example : interpretErrorCode 0x21 = .noError ∧ interpretErrorCode 0x0108 = .idError := by decide

/-- H3_REQUEST_REJECTED from a client on a request stream reset means H3_NO_ERROR unless
the server asked for it (§4.1.1, §8); from a server it is the code itself. -/
example : codeMeanings .server (.resetStream .request) false 0x010b = [.noError] ∧
    codeMeanings .server (.resetStream .request) true 0x010b = [.requestRejected] ∧
    codeMeanings .client (.resetStream .request) false 0x010b = [.requestRejected] := by
  decide

/-- H3_MISSING_SETTINGS on a stream reset means H3_NO_ERROR (§6.2.1, §8). -/
example : codeMeanings .client (.resetStream .request) false 0x010a = [.noError] := by decide

/-- A HEADERS frame after the trailers requires H3_FRAME_UNEXPECTED alone (§4.1). -/
example : (messageSequence .request .trailers ⟨0x01, []⟩ []).1 = [.conn .frameUnexpected] := by
  decide

/-- A response stream that ends cleanly before a final response requires
H3_MESSAGE_ERROR (§4.1, §4.1.2). -/
example : (messageFinish { role := .client } .response (.header true) .response []).must =
    [.stream .messageError] := by decide

/-- The peer's STOP_SENDING on this endpoint's control stream requires
H3_CLOSED_CRITICAL_STREAM (§6.2.1). -/
example : (step { role := .server } (.own .control) (.stopSending 0x0100)).must =
    [.conn .closedCriticalStream] := by decide

end Http3Spec
