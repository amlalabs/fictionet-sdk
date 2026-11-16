import QpackProtoSpec
import WirePrelude

/-!
# HTTP/3: stream types, frames, settings and error codes (RFC 9114)

## MUST and MUST NOT requirements

Sections below are RFC 9114 unless another RFC is named. Sender predicates and
receiver checks are listed separately where the same requirement binds both.
The scope and exclusions below apply to this table; a name denotes the existing
rule, not a claim that the Rust implementation has proved it.

| Section | Mandatory requirement | Definition |
| --- | --- | --- |
| 3.2, 6.2.1, 7.2.4 | Send SETTINGS first on the single control stream at connection startup. | `ConnectionSendOk`, `CanOpenControlStream`, `CanSendControlFrame`, `InitialSendState` |
| 4.1 | Send only one request per request stream; reject multiple requests or a response after a final response as malformed. | `headerSection`, `CanSendMessageFrame`, `MessageSendHistoryOk` |
| 4.1 | Reject DATA before HEADERS and HEADERS or DATA after trailers with H3_FRAME_UNEXPECTED. | `msgFrame`, `CanSendMessageFrame` |
| 4.1 | Reject PUSH_PROMISE on a push stream with H3_FRAME_UNEXPECTED. | `messageFrame`, `CanSendMessageFrame` |
| 4.1 | Never use Transfer-Encoding. | `isConnectionSpecific`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck` |
| 4.1 | Close sending after a request or final response; do not wait for a response to close a non-CONNECT request. | `MessageSendHistoryOk`, `RequestClosureIndependent` |
| 4.1 | Do not discard a complete response merely because the request was abruptly terminated. | `streamStep`, `messageFinish` |
| 4.1.1 | A server cannot send H3_REQUEST_REJECTED for any processed request. | `CanSendCode` |
| 4.1.1 | A client cannot send H3_REQUEST_REJECTED except as an echo of the server's closure request. | `CanSendCode` |
| 4.1.2 | Detected malformed messages require stream H3_MESSAGE_ERROR; clients cannot accept malformed responses. | `headerSection`, `endOfMessage`, `Allowed`, `CanSendMessageFrame` |
| 4.1.2 | A content-bearing message with Content-Length differing from its total DATA length is malformed. | `contentLengthRule`, `endOfMessage`, `messageFinish` |
| 4.2 | Encode lowercase field names; treat uppercase names as malformed. | `validFieldName`, `badFieldLines`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck`, `CanSendMessageFrame` |
| 4.2 | Do not generate connection-specific fields; treat their receipt as malformed. | `isConnectionSpecific`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck`, `CanSendMessageFrame` |
| 4.2 | TE is restricted to the value trailers in request headers. | `teBad`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck` |
| 4.3 | Do not generate undefined pseudo-headers. | `requestPseudo`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck`, `CanSendMessageFrame` |
| 4.3 | Request pseudo-headers cannot occur in responses, response pseudo-headers in requests, or any pseudo-header in trailers; invalid or undefined ones make the message malformed. | `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck` |
| 4.3 | Put pseudo-headers before regular fields; reject the reverse ordering as malformed. | `pseudoAfterRegular`, `requestHeaderCheck`, `responseHeaderCheck`, `trailersCheck` |
| 4.3.1 | HTTP and HTTPS authority cannot contain userinfo. | `isAuthority`, `requestHeaderCheck` |
| 4.3.1 | HTTP and HTTPS path cannot be empty; use slash for an absent path, with the OPTIONS asterisk exception. | `validPath`, `requestHeaderCheck` |
| 4.3.1 | Non-CONNECT requests contain exactly one method, scheme and path. | `requestHeaderCheck` |
| 4.3.1 | Schemes with mandatory authority require authority or Host; present authority and Host are nonempty and agree when both occur. Scheme-dependent errors outside HTTP and HTTPS are conditional (`may`). | `requestHeaderCheck` |
| 4.3.1 | Without target authority, a scheme that does not require it forbids authority and Host. Target matching is an upper-layer obligation. | `Http3Engine.TargetMatches` (engine boundary) |
| 4.3.2 | Every response includes status. | `responseHeaderCheck` |
| 4.4 | CONNECT uses method CONNECT, omits scheme and path, and carries host and explicit port in authority. | `isAuthorityForm`, `requestHeaderCheck` |
| 4.4 | After CONNECT succeeds reject other known frame types with H3_FRAME_UNEXPECTED. | `msgFrame`, `CanSendMessageFrame`, `MessageSendHistoryOk` |
| 4.6 | Reject push streams without a permitted push ID with connection H3_ID_ERROR. | `beyondMaxPushId`, `step` |
| 4.6, 7.2.5 | Repeated promises for an ID have identical ordered names and values. | `messageFrame`, `CanSendPushPromise` |
| 4.6 | Push only for an authority served by the server. | `PushableRequest` |
| 4.6 | Do not use pushed responses to unsafe, uncacheable, or content-bearing promised requests. | `pushedRequestUsable`, `pushUnusable`, `deferredPushCheck`, `CanAcceptPush` |
| 5.2 | Do not initiate requests or promise pushes after receiving GOAWAY. | `CanOpenRequest`, `CanSendPushPromise` |
| 5.2 | Successive sent GOAWAY identifiers cannot increase; increasing received identifiers require connection H3_ID_ERROR. | `CanSendControlFrame`, `controlFrame` |
| 5.4 | Without GOAWAY, assume outstanding requests might have been processed. | `goawayFate` |
| 6.1 | A server-initiated bidirectional stream requires connection H3_STREAM_CREATION_ERROR. | `step` |
| 6.2 | Permit at least three peer unidirectional streams. | `TransportParamsOk` |
| 6.2 | Discard or stop unknown streams; their type cannot cause a connection error of any kind. | `step`, `streamStep` |
| 6.2, 9 | Do not send a stream type that changes existing semantics before support is known. | `CanOpenUnknownStream` |
| 6.2 | Tolerate closure or reset before the unidirectional header arrives. | `streamStep` |
| 6.2.1 | A non-SETTINGS first control frame requires connection H3_MISSING_SETTINGS. | `controlFrame` |
| 6.2.1 | A second peer control stream requires connection H3_STREAM_CREATION_ERROR. | `step` |
| 6.2.1 | Do not close the control stream or request peer closure. | `CanCloseControlStream`, `CanAbortReadingPeerControlStream` |
| 6.2.1 | Control-stream closure requires connection H3_CLOSED_CRITICAL_STREAM. | `streamStep` |
| 6.2.2 | A client-initiated push stream requires connection H3_STREAM_CREATION_ERROR. | `step`, `CanOpenPushStream` |
| 6.2.2 | Use each push ID in only one push-stream header; duplicate receipt requires connection H3_ID_ERROR. | `CanOpenPushStream`, `step` |
| 6.2.3 | Reserved streams have no meaning on receipt. | `step`, `streamStep` |
| 7.1 | Payloads contain exactly their specified fields; missing or extra bytes require connection H3_FRAME_ERROR. | `checkPayload`, `PayloadEncoding`, `EncodesFrame` |
| 7.1, 10.8 | Check redundant lengths for agreement. | `splitFrame`, `checkPayload`, `EncodesFrame` |
| 7.1 | Clean stream termination inside a frame requires connection H3_FRAME_ERROR. | `streamStep` |
| 7.2.1 | Associate DATA with a request or response; DATA on control requires connection H3_FRAME_UNEXPECTED. | `controlFrame`, `msgFrame`, `CanSendControlFrame`, `CanSendMessageFrame` |
| 7.2.2 | HEADERS on control requires connection H3_FRAME_UNEXPECTED. | `controlFrame`, `CanSendControlFrame` |
| 7.2.3 | CANCEL_PUSH off control requires connection H3_FRAME_UNEXPECTED. | `messageFrame`, `CanSendMessageFrame` |
| 7.2.3 | CANCEL_PUSH beyond the permitted maximum requires connection H3_ID_ERROR. | `controlFrame`, `CanSendControlFrame` |
| 7.2.3 | An unpromised CANCEL_PUSH received by a server requires connection H3_ID_ERROR. | `controlFrame`, `CanSendControlFrame` |
| 7.2.4 | Never send a subsequent SETTINGS; receipt requires connection H3_FRAME_UNEXPECTED. | `CanSendControlFrame`, `controlFrame` |
| 7.2.4 | Never send SETTINGS off control; receipt requires connection H3_FRAME_UNEXPECTED. | `CanSendMessageFrame`, `messageFrame` |
| 7.2.4 | Do not repeat a setting identifier; receiver rejection remains optional. | `SendableFrame`, `checkPayload` |
| 7.2.4 | Ignore unknown setting identifiers. | `SettingsValues.ofParams` |
| 7.2.4.1 | Reserved grease settings have no meaning. | `SettingsValues.ofParams` |
| 7.2.4.1 | Never send reserved HTTP/2 settings; receipt requires connection H3_SETTINGS_ERROR. | `SendableFrame`, `checkPayload` |
| 7.2.4.2 | All sends obey the current understanding of peer settings. | `SendState.peerSettings`, `CanSendControlFrame`, `CanSendMessageFrame` |
| 7.2.4.2 | SETTINGS never depends on peer data and is sent at the first transport opportunity. | `SettingsWithoutPeerData` |
| 7.2.4.2 | A 0-RTT client obeys remembered settings or defaults, then newly received settings. | `SendState.peerSettings`, `CanSendMessageFrame` |
| 7.2.4.2 | Reject 0-RTT when remembered settings cannot be established compatible. | `rememberedCompatible`, `CanAcceptZeroRtt` |
| 7.2.4.2 | Accepted 0-RTT forbids incompatible new settings; include every nondefault setting. | `CanSendControlFrame` |
| 7.2.4.2 | Incompatible settings or omission of an understood nondefault remembered setting after accepting 0-RTT require connection H3_SETTINGS_ERROR. | `zeroRttSettingsViolation`, `controlFrame` |
| 7.2.5 | Never promise above the allowed push ID; receipt requires connection H3_ID_ERROR. | `CanSendPushPromise`, `messageFrame` |
| 7.2.5 | A detected mismatch in repeated promises requires connection H3_GENERAL_PROTOCOL_ERROR. | `messageFrame` |
| 7.2.5 | PUSH_PROMISE on control requires connection H3_FRAME_UNEXPECTED. | `controlFrame`, `CanSendControlFrame` |
| 7.2.5 | Clients never send PUSH_PROMISE; servers reject it with connection H3_FRAME_UNEXPECTED. | `CanSendPushPromise`, `messageFrame` |
| 7.2.6 | A server GOAWAY uses a client bidirectional stream ID; other types require connection H3_ID_ERROR. | `CanSendControlFrame`, `controlFrame` |
| 7.2.6 | GOAWAY off control requires connection H3_FRAME_UNEXPECTED. | `messageFrame`, `CanSendMessageFrame` |
| 7.2.7 | MAX_PUSH_ID off control requires connection H3_FRAME_UNEXPECTED. | `messageFrame`, `CanSendMessageFrame` |
| 7.2.7 | Servers never send MAX_PUSH_ID; clients reject it with connection H3_FRAME_UNEXPECTED. | `CanSendControlFrame`, `controlFrame` |
| 7.2.7 | A decreasing MAX_PUSH_ID requires connection H3_ID_ERROR. | `controlFrame`, `CanSendControlFrame` |
| 7.2.8 | Grease frames have no meaning. | `checkPayload`, `controlFrame`, `messageFrame` |
| 7.2.8 | Never send reserved HTTP/2 frame types; receipt requires connection H3_FRAME_UNEXPECTED. | `SendableFrame`, `checkPayload` |
| 8 | Unknown error codes have H3_NO_ERROR semantics. | `interpretErrorCode`, `codeMeanings` |
| 9 | Ignore unknown extensible values and discard or stop streams of unknown type. | `checkPayload`, `SettingsValues.ofParams`, `interpretErrorCode`, `step`, `streamStep` |
| 10.3 | Invalid field names and values make messages malformed. | `validFieldName`, `validFieldValue`, `badFieldLines` |
| 10.4 | Push authority excludes resources belonging to another tenant. Authority checking is an upper-layer input. | `PushableRequest` |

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
  allowed. The scope is not a free choice: when any rule requires a connection error,
  the receiver closes the connection, since §8 lets a stream error be raised as a
  connection error but never the reverse. Where the RFC gives a choice (a MAY, or an error that is only required
  "if detected"), the choice is a `may` entry, never one fixed answer.
* Sending. `VarintEncoding`, `EncodesFrame` and `EncodesUniHeader` are relations: they
  give every byte string an encoder may produce for a value (RFC 9000 Section 16
  allows non-minimal integer encodings, so these are sets, not functions). The
  `Can*` predicates state the sender's MUST and MUST NOT rules on frame order,
  placement, field sections, push IDs, GOAWAY and settings.

Every definition cites the section it states. "§" alone means RFC 9114.

## Scope

Covered: the unidirectional stream header and the control, push and reserved stream
types (§6.2); request streams (§6.1) with the frame sequence of an HTTP message
(§4.1, which §7 and Table 1 rely on); the frame layout (§7.1) and every frame
defined in §7.2 (DATA, HEADERS, CANCEL_PUSH, SETTINGS, PUSH_PROMISE, GOAWAY,
MAX_PUSH_ID, reserved types); SETTINGS identifiers, defaults, reserved and duplicate
rules and the 0-RTT compatibility rules (§7.2.4); push ID rules (§4.6, §6.2.2,
§7.2.3, §7.2.5, §7.2.7); GOAWAY identifier rules and what a GOAWAY means for the
requests and pushes at or above its identifier (§5.2, §5.4, §7.2.6); stream and
connection errors and every error code (§8, §8.1, §11.2.3), with the meaning of a
received code by context and the rules on which code a sender may use (§4.1.1, §8);
the server's 0-RTT acceptance and SETTINGS rules, the sender's duty to comply with its
current understanding of the peer's settings, stored ones for 0-RTT included, and the
rule that SETTINGS does not wait on peer data (§7.2.4.2); the closing of request,
response and push streams (§4.1); the reserved code points 0x1f * N + 0x21 for
stream types, frame types, settings and error codes; the obligation to open a
control stream and send SETTINGS on it (§6.2.1, §7.2.4).

Also covered are the HTTP/3 rules on a message's field sections, each of which ends
in H3_MESSAGE_ERROR (§4.1.2): field name and value characters and uppercase names
(§4.2, §4.1.2), connection-specific fields, TE and Transfer-Encoding (§4.1, §4.2),
pseudo-header fields (which are defined, where they may appear, their order, which
are required and their values: §4.3, §4.3.1, §4.3.2), the form of a CONNECT request
and the frames allowed once CONNECT has completed (§4.4), the 101 status (§4.5),
Content-Length against the DATA lengths (§4.1.2), an invalid sequence of HTTP
messages (§4.1, §4.1.2), and which requests a server may push (§4.6). Field and URI
grammar comes from the documents RFC 9114 points to for it: RFC 9110 §5.1, §5.5,
§5.6.2 (field names and values), RFC 3986 §3.1 to §3.4 (scheme, authority, path,
query), RFC 9110 §7.1 and §9.3.6 (CONNECT's authority-form), RFC 9110 §15 (status
codes), and RFC 9110 §6.4.1, §8.6 (which messages are defined as having content, and
Content-Length syntax).

Left out, with the reason:

* The QPACK encoding of field sections and the QPACK encoder and decoder streams
  (stream types 0x02 and 0x03) and settings (0x01, 0x07): RFC 9204 defines them and
  gets its own spec. Here a field section is opaque bytes on the wire, and the
  receiving rules take QPACK's decompressed field list as an input (`FieldList`).
  The two QPACK stream types are recognized so they are not treated as unknown.
* RFC 9110 rules that RFC 9114 does not tie to an HTTP/3 error or wire rule: what
  methods, status codes and fields mean; which fields may appear in a trailer
  section (RFC 9110 §6.5.1 lets a recipient discard or keep such fields, with no
  error); DATA on a response defined as having no content (RFC 9110 §6.4.1; §4.1.2
  makes only the Content-Length mismatch malformed); more than one Host field (RFC
  9110 §7.2 answers it with a 400 status, not an HTTP/3 error). The joining of
  cookie field lines (§4.2.1) applies when fields are passed to a context other
  than HTTP/2 or HTTP/3, not to the HTTP/3 wire.
* Rules for intermediaries only: not forwarding a malformed message (§4.1.2),
  removing connection-specific fields when translating from HTTP/1.x (§4.2),
  omitting :authority for a method-specific form and creating Host when translating
  to HTTP/1.1 (§4.3.1), and the CONNECT proxy's handling of its TCP connection
  (§4.4). They bind an endpoint only in its dealings with another protocol, not on
  the HTTP/3 connection. The HTTP/3 side of CONNECT (request form, frames after
  completion, H3_CONNECT_ERROR) is covered.
* The client's check that the server is authoritative for a pushed request's origin
  (§4.6, §3.3) and the caching of pushed responses (§4.6): these are TLS certificate
  checks (RFC 9110 §4.3) and HTTP caching (RFC 9111), not HTTP/3 wire rules. The
  server's rule that it pushes only for an authority it serves is covered, and so is
  the client's rule that a pushed response to a request that is not cacheable, not
  known to be safe or indicates request content "MUST NOT be used" (`pushUnusable`,
  `CanAcceptPush`); a response that is not used is not cached either.
* Extensions that change existing protocol elements (§9): this spec describes a
  stack with no extensions negotiated, so every unknown type is ignored as §9
  requires.
* QUIC itself (RFC 9000): stream IDs are used only for their initiator and direction
  bits (RFC 9000 §2.1), and the one transport-parameter rule of §6.2 is stated.
* SHOULD-level scheduling advice, including "in a reasonable amount of time" in
  §4.6, does not impose an unconditional deadline. Mandatory startup timing is
  covered by `SettingsWithoutPeerData`: every execution sends SETTINGS at its first
  transport send opportunity, including executions without received peer data.
  The request closure dependency rule is stated by `RequestClosureIndependent`.
  SHOULD rules that name an error code appear as permitted (`may`) outcomes.
* Resource limits and H3_EXCESSIVE_LOAD (§10.5): Section 10 gives no wire rule, and
  the error code is listed in `H3Error`.
-/

namespace Http3Spec

/-- Bytes on the wire (§6.2, §7.1). -/
abbrev Bytes := List UInt8

/-! ## 1. Variable-length integers (RFC 9000 §16; used by RFC 9114 §6.2, §7.1, §7.2) -/

/-- The largest value a variable-length integer can carry, 2^62 - 1 (RFC 9000 §16,
Table 4). -/
def varintMax : Nat := 2 ^ 62 - 1

/-- The big-endian (network byte order) value of a byte string (RFC 9000 §16,
"network byte order"). -/
def beValue (bs : Bytes) : Nat := Wire.beNat (bs.map fun b => ⟨b.toBitVec⟩)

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

/-- Identifier 0x00 is listed "Reserved" in §11.2.2 Table 3, but is not a setting
defined by HTTP/2. The rejection rule of §7.2.4.1 therefore does not apply.
Like other unknown identifiers, it MUST be ignored (§7.2.4). -/
def isTableReservedSetting (id : Nat) : Bool := id == 0x00

/-- Which endpoint the receiver or sender is (§6.1, §6.2.2). -/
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

/-- All error codes, in code order (§8.1). -/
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

/-- Whether a site is an abort of a request stream, in either direction (§8, §6.1). -/
def CodeSite.onRequest : CodeSite → Bool
  | .resetStream .request | .stopSending .request => true
  | _ => false

/-- Whether a site is an abort of a request or push stream (§8, §6.1, §6.2.2). -/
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
* H3_REQUEST_REJECTED received by a client on a request stream abort, in either
  direction (§4.1.1: the server "SHOULD abort its response stream" with it, and a
  server may also request "closure of the request stream with this error code",
  which is a STOP_SENDING), and received by a server that had asked for it (§4.1.1).
* H3_REQUEST_INCOMPLETE received by a client on a request stream abort (§4.1).
* H3_MESSAGE_ERROR on a request or push stream abort (§4.1.2).
* H3_CONNECT_ERROR received by a client on a request stream abort, in either
  direction: "A TCP connection error is signaled by abruptly terminating the stream"
  (§4.4), which resets the sending part and aborts reading (§4.1.1).
* The stream-error codes H3_REQUEST_INCOMPLETE (received by a client, §4.1),
  H3_MESSAGE_ERROR (§4.1.2) and H3_CONNECT_ERROR (received by a client, §4.4) in a
  connection close: "An endpoint MAY choose to treat a stream error as a connection
  error" (§8).
* H3_STREAM_CREATION_ERROR in a connection close (§6.1, §6.2.1, §6.2.2) and on a
  STOP_SENDING for an unknown unidirectional stream (§6.2).
* The codes of the connection errors of §4 to §7 and §8.1 (H3_GENERAL_PROTOCOL_ERROR,
  H3_INTERNAL_ERROR, H3_CLOSED_CRITICAL_STREAM, H3_FRAME_UNEXPECTED, H3_FRAME_ERROR,
  H3_EXCESSIVE_LOAD, H3_ID_ERROR, H3_SETTINGS_ERROR, H3_MISSING_SETTINGS) in a
  connection close.
* H3_VERSION_FALLBACK received by a client (§8.1). -/
def expectedCode (role : Role) (site : CodeSite) (askedRejected : Bool) : H3Error → Bool
  | .noError => true
  | .requestCancelled => site.onMessage || site == .connClose
  | .requestRejected =>
    (role == .client && (site.onRequest || site == .connClose)) ||
    (role == .server && site.onRequest && askedRejected)
  | .requestIncomplete => role == .client && (site.onRequest || site == .connClose)
  | .messageError => site.onMessage || site == .connClose
  | .connectError => role == .client && (site.onRequest || site == .connClose)
  | .streamCreationError => site == .connClose || site == .stopSending .other
  | .generalProtocolError | .internalError | .excessiveLoad => true
  | .closedCriticalStream | .frameUnexpected
  | .frameError | .idError | .settingsError | .missingSettings =>
    site == .connClose
  | .versionFallback => role == .client && (site.onRequest || site == .connClose)

/-- The meanings a receiver may give a received error code (§8): "use of an error code in
an unexpected context or receipt of an unknown error code MUST be treated as
equivalent to H3_NO_ERROR".

* An unknown code (the reserved codes 0x1f * N + 0x21 included): H3_NO_ERROR only.
* A known code in a context the RFC rules out (`unexpectedCode`): H3_NO_ERROR only.
* A known code in a context where the RFC uses it (`expectedCode`): that code only.
* Any other known code: H3_NO_ERROR, since its context does not match the condition
  it describes (§8, §8.1). General protocol, internal and load errors can arise on
  streams as well as connections; request-specific codes cannot describe an
  unrelated unidirectional stream.

"However, closing a stream can have other effects regardless of the error code"
(§8): the meaning of the code does not undo the reset or the close. -/
def codeMeanings (role : Role) (site : CodeSite) (askedRejected : Bool) (n : Nat) :
    List H3Error :=
  match knownErrorCode n with
  | none => [.noError]
  | some e =>
    if unexpectedCode role site askedRejected e then [.noError]
    else if expectedCode role site askedRejected e then [e]
    else [.noError]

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
    (role = .server → processed = false) ∧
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
bytes, so `fuel = bs.length` is enough (§7.1). -/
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

/-- See `settingsParamsAux` (§7.1, §7.2.4). -/
def settingsParams (p : Bytes) : List Setting × Bool := settingsParamsAux p.length p

/-- Whether a list has a repeated element, for duplicate identifiers (§7.2.4). -/
def hasDup : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/-- Where an error applies (§8): a stream error resets or aborts one stream, a
connection error closes the connection. -/
inductive Err where
  | conn (e : H3Error)
  | stream (e : H3Error)
  deriving DecidableEq, Repr

/-- Whether an error is a connection error (§8). -/
def Err.isConn : Err → Bool
  | .conn _ => true
  | .stream _ => false

/-- An error when a protocol condition holds (§8). -/
def errIf (b : Bool) (e : Err) : List Err := if b then [e] else []

/-- The result of checking one frame's payload by its type alone: its decoded meaning
when its layout is valid, the errors required (`must`) and the errors permitted
(`may`) (§7.1, §7.2, §8). -/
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
  is ignored (see `isTableReservedSetting`). A repeated identifier permits it: "A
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

/-- A decompressed field list: (name, value) pairs in order, as QPACK yields them
(§7.2.2, §7.2.5). This must be the actual decompression of the accompanying encoded
field section; a caller cannot substitute unrelated fields. QPACK conformance is
the RFC 9204 boundary, not a second choice of HTTP/3 meaning. -/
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

/-! ## 6. HTTP messages: field sections, control data and content length

§4.1.2: "A malformed request or response is one that is an otherwise valid sequence
of frames but is invalid due to: the presence of prohibited fields or pseudo-header
fields, the absence of mandatory pseudo-header fields, invalid values for
pseudo-header fields, pseudo-header fields after fields, an invalid sequence of HTTP
messages, the inclusion of uppercase field names, or the inclusion of invalid
characters in field names or values", and one whose Content-Length does not equal the
sum of the DATA frame lengths. "Malformed requests or responses that are detected
MUST be treated as a stream error of type H3_MESSAGE_ERROR." Every condition below is
visible in the field list or the frames received, so a receiver always detects it,
and the error is required; where the RFC leaves a choice the error is permitted. -/

/-- The bytes of an ASCII string for field syntax (§4.2, §4.3; literals are ASCII). -/
abbrev lit := Qpack.ascii

/-- DIGIT (RFC 5234 Appendix B.1). -/
def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- ALPHA (RFC 5234 Appendix B.1). -/
def isAlpha (b : UInt8) : Bool := (0x41 ≤ b && b ≤ 0x5a) || (0x61 ≤ b && b ≤ 0x7a)

/-- An uppercase ASCII letter (§4.2). -/
def isUpper (b : UInt8) : Bool := 0x41 ≤ b && b ≤ 0x5a

/-- HEXDIG (RFC 5234 Appendix B.1; case-insensitive as RFC 3986 §2.1 says). -/
def isHexDig (b : UInt8) : Bool := isDigit b || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

/-- ASCII lowercase of one byte (§4.2; RFC 9110 §5.6.2). -/
def toLowerAscii (b : UInt8) : UInt8 := if isUpper b then b + 0x20 else b

/-- ASCII lowercase of a byte string, for the case-insensitive comparisons of schemes
(RFC 3986 §3.1) and of the TE value (RFC 9110 §10.1.4, §5.6.2: tokens compare
case-insensitively here). -/
def lower (bs : Bytes) : Bytes := bs.map toLowerAscii

/-- The value of decimal digits in Content-Length or status (RFC 9110 §8.6, §15). -/
def decimalValue (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0

/-- tchar (RFC 9110 §5.6.2): "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
"^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA. -/
def isTchar (b : UInt8) : Bool := isDigit b || isAlpha b || (lit "!#$%&'*+-.^_`|~").contains b

/-- token = 1*tchar (RFC 9110 §5.6.2). -/
def isToken (bs : Bytes) : Bool := !bs.isEmpty && bs.all isTchar

/-- A pseudo-header field name begins with ":" (§4.3). -/
def isPseudo («name» : Bytes) : Bool := «name».head? == some 0x3a

/-- Valid characters in a field name: a field name is a token (RFC 9110 §5.1), and a
pseudo-header field name is ":" followed by one (§4.3). Uppercase letters are tchars;
their ban is the separate rule of §4.2. -/
def validFieldName («name» : Bytes) : Bool :=
  match «name» with
  | [] => false
  | c :: rest => if c == 0x3a then isToken rest else isToken «name»

/-- field-vchar = VCHAR / obs-text (RFC 9110 §5.5). -/
def isFieldVchar (b : UInt8) : Bool := (0x21 ≤ b && b ≤ 0x7e) || 0x80 ≤ b

/-- Valid characters in a field value: "Any request or response that contains a
character not permitted in a field value MUST be treated as malformed. Valid characters
are defined by the 'field-content' ABNF rule in Section 5.5 of [HTTP]" (§10.3, §4.1.2).
field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ] (RFC 9110
§5.5) permits field-vchar, SP and HTAB, never CR, LF, NUL or another control. The rule
is on characters, not their position: SP or HTAB at the start or end of a value is not
an invalid character, and RFC 9114 has no rule against it. RFC 9110 §5.5 says what a
receiver does with it instead: "When a specific version of HTTP allows such whitespace
to appear in a message, a field parsing implementation MUST exclude such whitespace
prior to evaluating the field value" (`fieldValue`). The empty value is valid. -/
def validFieldValue (v : Bytes) : Bool :=
  v.all (fun b => isFieldVchar b || b == 0x20 || b == 0x09)

/-- Optional whitespace, OWS = *( SP / HTAB ) (RFC 9110 §5.6.3), removed from both ends. -/
def trimOws (bs : Bytes) : Bytes :=
  let ws := fun b : UInt8 => b == 0x20 || b == 0x09
  ((bs.dropWhile ws).reverse.dropWhile ws).reverse

/-- The value a receiver evaluates for a field line (RFC 9110 §5.5): the transmitted
value with leading and trailing SP and HTAB excluded. This applies to HTTP fields;
pseudo-header fields "are not HTTP fields" (§4.3), so their values are evaluated as
sent, and a value with surrounding whitespace is judged by the pseudo-header's own
grammar. -/
def fieldValue (f : Bytes × Bytes) : Bytes := if isPseudo f.1 then f.2 else trimOws f.2

/-- A field line with invalid characters in its name or value, or an uppercase
character in its name (§4.1.2, §4.2: "A request or response containing uppercase
characters in field names MUST be treated as malformed"). -/
def badFieldLines (fs : FieldList) : Bool :=
  fs.any (fun f => !validFieldName f.1 || f.1.any isUpper || !validFieldValue f.2)

/-- A pseudo-header field after a regular field: "Any request or response that contains
a pseudo-header field that appears in a header section after a regular header field
MUST be treated as malformed" (§4.3). -/
def pseudoAfterRegular : FieldList → Bool
  | [] => false
  | f :: rest => if isPseudo f.1 then pseudoAfterRegular rest else rest.any (fun g => isPseudo g.1)

/-- Connection-specific fields: Connection itself and the fields RFC 9110 §7.6.1 names
as connection-specific (Proxy-Connection, Keep-Alive, Transfer-Encoding, Upgrade; TE
is handled by `teBad`). "any message containing connection-specific fields MUST be
treated as malformed" (§4.2); "the Transfer-Encoding header field MUST NOT be used"
(§4.1); the Upgrade mechanism is not supported (§4.5). Names are compared in
lowercase, the only form a well-formed message carries (§4.2). -/
def isConnectionSpecific («name» : Bytes) : Bool :=
  «name» == lit "connection" || «name» == lit "proxy-connection" || «name» == lit "keep-alive" ||
  «name» == lit "transfer-encoding" || «name» == lit "upgrade"

/-- TE: "The only exception to this is the TE header field, which MAY be present in an
HTTP/3 request header; when it is, it MUST NOT contain any value other than
'trailers'" (§4.2). `inRequestHeader` says whether the field line is in a request's
header section; elsewhere TE is a connection-specific field. -/
def teBad (inRequestHeader : Bool) (f : Bytes × Bytes) : Bool :=
  f.1 == lit "te" && (!inRequestHeader || lower (fieldValue f) != lit "trailers")

/-- The evaluated values (`fieldValue`) of every field line with this (lowercase) name,
in order (§4.2, §4.3; RFC 9110 §5.5). -/
def valuesOf (fs : FieldList) («name» : String) : List Bytes :=
  fs.filterMap (fun f => if f.1 == lit «name» then some (fieldValue f) else none)

/-! URI components (RFC 3986), for the values of :scheme, :authority and :path. -/

/-- unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" (RFC 3986 §2.3). -/
def isUnreserved (b : UInt8) : Bool :=
  isAlpha b || isDigit b || b == 0x2d || b == 0x2e || b == 0x5f || b == 0x7e

/-- sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="
(RFC 3986 §2.2). -/
def isSubDelim (b : UInt8) : Bool := (lit "!$&'()*+,;=").contains b

/-- pchar = unreserved / pct-encoded / sub-delims / ":" / "@" (RFC 3986 §3.3), without
pct-encoded, which `pctOk` handles. -/
def isPchar (b : UInt8) : Bool := isUnreserved b || isSubDelim b || b == 0x3a || b == 0x40

/-- A string of `allowed` characters and pct-encoded octets, pct-encoded = "%" HEXDIG
HEXDIG (RFC 3986 §2.1). -/
def pctOk (allowed : UInt8 → Bool) : Bytes → Bool
  | [] => true
  | c :: rest =>
    if c == 0x25 then
      match rest with
      | a :: b :: r => isHexDig a && isHexDig b && pctOk allowed r
      | _ => false
    else allowed c && pctOk allowed rest

/-- Split URI and field components at `sep` ("" gives [""])
(RFC 3986 §3.2 to §3.4; RFC 9110 §8.6). -/
def splitOnByte (sep : UInt8) (bs : Bytes) : List Bytes :=
  bs.foldr (fun b acc =>
    if b == sep then [] :: acc
    else match acc with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs) [[]]

/-- Split a URI component at its first delimiter (RFC 3986 §3.2 to §3.4). -/
def splitFirst (sep : UInt8) : Bytes → Bytes × Option Bytes
  | [] => ([], none)
  | b :: rest =>
    if b == sep then ([], some rest)
    else let p := splitFirst sep rest; (b :: p.1, p.2)

/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) (RFC 3986 §3.1). -/
def isScheme (s : Bytes) : Bool :=
  match s with
  | [] => false
  | c :: rest =>
    isAlpha c && rest.all (fun b => isAlpha b || isDigit b || b == 0x2b || b == 0x2d || b == 0x2e)

/-- dec-octet: 0 to 255 in decimal without leading zeros (RFC 3986 §3.2.2). -/
def isDecOctet (g : Bytes) : Bool :=
  1 ≤ g.length && g.length ≤ 3 && g.all isDigit && (g.length == 1 || g.head? != some 0x30) &&
  decide (decimalValue g ≤ 255)

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet (RFC 3986 §3.2.2). -/
def isIPv4 (bs : Bytes) : Bool :=
  let gs := splitOnByte 0x2e bs
  gs.length == 4 && gs.all isDecOctet

/-- h16 = 1*4HEXDIG (RFC 3986 §3.2.2). -/
def isH16 (g : Bytes) : Bool := 1 ≤ g.length && g.length ≤ 4 && g.all isHexDig

/-- The number of 16-bit pieces in one side of an IPv6 address (the part before or after
"::", or the whole address), each an h16 separated by ":", where the last piece of
the address may be an IPv4address standing for two pieces (ls32, RFC 3986 §3.2.2).
`none` if the side is not of that form. -/
def ipv6Pieces (side : Bytes) (endsAddress : Bool) : Option Nat :=
  if side.isEmpty then some 0
  else
    let gs := splitOnByte 0x3a side
    match gs.getLast? with
    | none => none
    | some g =>
      if endsAddress && isIPv4 g && gs.dropLast.all isH16 then some (gs.length + 1)
      else if gs.all isH16 then some gs.length
      else none

/-- The bytes before and after the first "::", if any (RFC 3986 §3.2.2). -/
def splitDoubleColon : Bytes → Option (Bytes × Bytes)
  | [] => none
  | a :: rest =>
    match rest with
    | b :: rest' =>
      if a == 0x3a && b == 0x3a then some ([], rest')
      else (splitDoubleColon rest).map (fun p => (a :: p.1, p.2))
    | [] => none

/-- IPv6address (RFC 3986 §3.2.2): eight pieces, or at most seven around a single "::"
that stands for one or more zero pieces; the nine ABNF alternatives are exactly these
cases. -/
def isIPv6 (bs : Bytes) : Bool :=
  match splitDoubleColon bs with
  | none => ipv6Pieces bs true == some 8
  | some (l, r) =>
    match ipv6Pieces l false, ipv6Pieces r true with
    | some a, some b => decide (a + b ≤ 7)
    | _, _ => false

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) (RFC 3986 §3.2.2). -/
def isIPvFuture (bs : Bytes) : Bool :=
  match bs with
  | [] => false
  | v :: rest =>
    (v == 0x76 || v == 0x56) &&
    (match splitFirst 0x2e rest with
     | (hex, some tail) =>
       !hex.isEmpty && hex.all isHexDig && !tail.isEmpty &&
       tail.all (fun b => isUnreserved b || isSubDelim b || b == 0x3a)
     | (_, none) => false)

/-- host = IP-literal / IPv4address / reg-name, IP-literal = "[" ( IPv6address /
IPvFuture ) "]", reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986
§3.2.2). Every IPv4address is also a reg-name. -/
def isHost (h : Bytes) : Bool :=
  match h with
  | [] => true
  | c :: rest =>
    if c == 0x5b then
      match rest.getLast? with
      | some e => e == 0x5d && (isIPv6 rest.dropLast || isIPvFuture rest.dropLast)
      | none => false
    else pctOk (fun b => isUnreserved b || isSubDelim b) h

/-- Splitting host [ ":" port ]: an IP-literal ends at "]"; a reg-name or IPv4address
cannot contain ":", so the first ":" starts the port. `none` if an IP-literal is not
closed or is followed by something other than ":" (RFC 3986 §3.2). -/
def parseHostPort (hp : Bytes) : Option (Bytes × Option Bytes) :=
  match hp with
  | [] => some ([], none)
  | c :: rest =>
    if c == 0x5b then
      match splitFirst 0x5d rest with
      | (ins, some after) =>
        match after with
        | [] => some (c :: ins ++ [0x5d], none)
        | d :: port => if d == 0x3a then some (c :: ins ++ [0x5d], some port) else none
      | (_, none) => none
    else some (splitFirst 0x3a hp)

/-- port = *DIGIT (RFC 3986 §3.2.3). -/
def isPort (p : Bytes) : Bool := p.all isDigit

/-- authority = [ userinfo "@" ] host [ ":" port ], userinfo = *( unreserved /
pct-encoded / sub-delims / ":" ) (RFC 3986 §3.2, §3.2.1). -/
def isAuthority (a : Bytes) : Bool :=
  let (ui, hp) : Option Bytes × Bytes :=
    match splitFirst 0x40 a with
    | (u, some rest) => (some u, rest)
    | (_, none) => (none, a)
  (match ui with
   | some u => pctOk (fun b => isUnreserved b || isSubDelim b || b == 0x3a) u
   | none => true) &&
  (match parseHostPort hp with
   | some (h, p) => isHost h && (match p with | some p => isPort p | none => true)
   | none => false)

/-- The host of an authority with no userinfo is empty. RFC 9110 §4.2.1 and §4.2.2:
an "http" or "https" URI with an empty host identifier is invalid. -/
def emptyHost (a : Bytes) : Bool :=
  match parseHostPort a with
  | some (h, _) => h.isEmpty
  | none => true

/-- The :authority of a CONNECT request: "the host and port to connect to (equivalent to
the authority-form of the request-target of CONNECT requests; see Section 7.1 of
[HTTP])" (§4.4). authority-form = uri-host ":" port (RFC 9110 §7.1), with no userinfo;
"There is no default port; a client MUST send the port number" (RFC 9110 §9.3.6), so
the port is not empty; and a host to connect to is not empty. -/
def isAuthorityForm (a : Bytes) : Bool :=
  !a.contains 0x40 &&
  (match parseHostPort a with
   | some (h, some p) => !h.isEmpty && isHost h && !p.isEmpty && isPort p
   | _ => false)

/-- path-absolute = "/" [ segment-nz *( "/" segment ) ], segment = *pchar, segment-nz =
1*pchar (RFC 3986 §3.3): a "/" not followed by a second "/", then pchars and "/". -/
def isPathAbsolute (p : Bytes) : Bool :=
  match p with
  | [] => false
  | c :: rest => c == 0x2f && rest.head? != some 0x2f && pctOk (fun b => isPchar b || b == 0x2f) rest

/-- query = *( pchar / "/" / "?" ) (RFC 3986 §3.4). -/
def isQuery (q : Bytes) : Bool := pctOk (fun b => isPchar b || b == 0x2f || b == 0x3f) q

/-- A valid :path value (§4.3.1): "the path and query parts of the target URI (the
'path-absolute' production and optionally a ? character followed by the 'query'
production)"; it "MUST NOT be empty for 'http' or 'https' URIs"; "An OPTIONS request
that does not include a path component includes the value *" (the asterisk-form,
which RFC 9110 §7.1 allows only for OPTIONS). `http` says the scheme is http or
https. -/
def validPath (http : Bool) (method p : Bytes) : Bool :=
  if p == lit "*" then method == lit "OPTIONS"
  else if p.isEmpty then !http
  else
    match splitFirst 0x3f p with
    | (path, none) => isPathAbsolute path
    | (path, some q) => isPathAbsolute path && isQuery q

/-- A :status value: "the HTTP status code" (§4.3.2), a three-digit integer (RFC 9110
§15). -/
def parseStatus (v : Bytes) : Option Nat :=
  if v.length == 3 && v.all isDigit then some (decimalValue v) else none

/-- A valid status code in HTTP/3: in 100 to 599 (RFC 9110 §15: "Values outside the range
100..599 are invalid"), and not 101, since "HTTP/3 does not support ... the 101
(Switching Protocols) informational status code" (§4.5). -/
def validStatus (n : Nat) : Bool := 100 ≤ n && n ≤ 599 && n != 101

/-- The status of a response header section with exactly one valid-syntax :status
(§4.3.2; RFC 9110 §15). -/
def statusOf (fs : FieldList) : Option Nat :=
  match valuesOf fs ":status" with
  | [v] => parseStatus v
  | _ => none

/-- Whether a field section is malformed: `must` when a MUST rule makes it malformed,
`may` when the RFC leaves the receiver a choice (§4.1.2). -/
structure Malformed where
  must : Bool := false
  may : Bool := false
  deriving DecidableEq, Repr

/-- The pseudo-header fields defined for requests (§4.3.1). -/
def requestPseudo : List Bytes := [lit ":method", lit ":scheme", lit ":authority", lit ":path"]

/-- Whether a scheme is "http" or "https" (compared case-insensitively, RFC 3986 §3.1).
These are the schemes §4.3.1 names as having "a mandatory authority component". -/
def isHttpScheme (s : Bytes) : Bool := lower s == lit "http" || lower s == lit "https"

/-- A request header section (§4.1.2, §4.2, §4.3, §4.3.1, §4.4).

Every request:
* field characters and uppercase names (`badFieldLines`), pseudo-header fields after
  regular ones (`pseudoAfterRegular`), pseudo-header fields that are not defined for
  requests ("Endpoints MUST treat a request or response that contains undefined or
  invalid pseudo-header fields as malformed"; response pseudo-headers "MUST NOT appear
  in requests", §4.3), connection-specific fields and TE other than "trailers" (§4.2);
* exactly one :method: required for every request, CONNECT included (§4.3.1, §4.4).

A CONNECT request (:method "CONNECT", case-sensitive as methods are, RFC 9110 §9.1):
":scheme and :path pseudo-header fields are omitted", and ":authority ... contains the
host and port to connect to" (`isAuthorityForm`); "A CONNECT request that does not
conform to these restrictions is malformed" (§4.4).

Any other request:
* "exactly one value for the :method, :scheme, and :path pseudo-header fields"; the
  method is a token (RFC 9110 §9.1), the scheme a scheme (RFC 3986 §3.1), the path
  per `validPath`; ":authority" is an authority (RFC 3986 §3.2), and for http and https
  has no userinfo ("MUST NOT include the deprecated userinfo subcomponent") and a
  host (RFC 9110 §4.2.1); "An HTTP request that omits mandatory pseudo-header fields
  or contains invalid values for those pseudo-header fields is malformed" (§4.3.1).
* For a scheme with a mandatory authority component, "the request MUST contain either
  an :authority pseudo-header field or a Host header field. If these fields are
  present, they MUST NOT be empty. If both fields are present, they MUST contain the
  same value." For a scheme without one, when no authority is in the request target
  (no :authority), "the request MUST NOT contain the :authority pseudo-header or Host
  header fields". http and https have a mandatory authority; for other schemes
  whether they do is defined by the scheme, which this spec does not know, so a
  receiver may apply either rule (`may`).
* A repeated :authority: §4.3.1 requires "exactly one value" only for :method, :scheme
  and :path, so a receiver may treat two :authority fields as an invalid value or
  not (`may`). -/
def requestHeaderCheck (fs : FieldList) : Malformed :=
  let base :=
    badFieldLines fs || pseudoAfterRegular fs ||
    fs.any (fun f => isPseudo f.1 && !requestPseudo.contains f.1) ||
    fs.any (fun f => isConnectionSpecific f.1 || teBad true f)
  let auths := valuesOf fs ":authority"
  let hosts := valuesOf fs "host"
  match valuesOf fs ":method" with
  | [m] =>
    if m == lit "CONNECT" then
      { must := base || !(valuesOf fs ":scheme").isEmpty || !(valuesOf fs ":path").isEmpty ||
                auths.isEmpty || auths.any (fun a => !isAuthorityForm a)
        may := decide (1 < auths.length) }
    else
      match valuesOf fs ":scheme", valuesOf fs ":path" with
      | [s], [p] =>
        let http := isHttpScheme s
        let mandatoryBroken :=
          (auths.isEmpty && hosts.isEmpty) || auths.any List.isEmpty || hosts.any List.isEmpty ||
          (!auths.isEmpty && hosts.any (fun h => auths.any (fun a => a != h)))
        let absentBroken := auths.isEmpty && !hosts.isEmpty
        { must := base || !isToken m || !isScheme s || !validPath http m p ||
                  auths.any (fun a => !isAuthority a) ||
                  (http && (mandatoryBroken || auths.any (fun a => a.contains 0x40 || emptyHost a)))
          may := decide (1 < auths.length) || (!http && (mandatoryBroken || absentBroken)) }
      | _, _ => { must := true }
  | _ => { must := true }

/-- A response header section, interim or final (§4.1.2, §4.2, §4.3, §4.3.2, §4.5):
field characters and uppercase names, pseudo-header fields after regular ones, any
pseudo-header field other than :status (undefined ones, and request pseudo-headers,
which "MUST NOT appear in responses", §4.3), connection-specific fields, and TE, which
is allowed only in a request header (§4.2). "a single ':status' pseudo-header field
... MUST be included in all responses; otherwise, the response is malformed"
(§4.3.2); its value must be a valid status (`validStatus`). -/
def responseHeaderCheck (fs : FieldList) : Malformed :=
  { must := badFieldLines fs || pseudoAfterRegular fs ||
            fs.any (fun f => isPseudo f.1 && f.1 != lit ":status") ||
            fs.any (fun f => isConnectionSpecific f.1 || teBad false f) ||
            (match valuesOf fs ":status" with
             | [v] => match parseStatus v with
               | some n => !validStatus n
               | none => true
             | _ => true) }

/-- A trailer section (§4.1.2, §4.2, §4.3): field characters and uppercase names,
connection-specific fields and TE, and any pseudo-header field: "Pseudo-header fields
MUST NOT appear in trailer sections" (§4.3). A second request, or a response after a
final response, arrives as a HEADERS frame after the header section and so as a
trailer section with pseudo-header fields: "receipt of multiple requests or receipt of
an additional HTTP response following a final HTTP response MUST be treated as
malformed" (§4.1). -/
def trailersCheck (fs : FieldList) : Malformed :=
  { must := badFieldLines fs || fs.any (fun f => isPseudo f.1) ||
            fs.any (fun f => isConnectionSpecific f.1 || teBad false f) }

/-- What the Content-Length field lines of a header section declare (RFC 9110 §8.6,
Content-Length = 1*DIGIT): absent; one value; the same value repeated (in several
field lines or a comma-separated list), which "a recipient MAY either reject ... or
replace ... with a single valid Content-Length field"; or invalid (a non-number, or
different values). -/
inductive ContentLength where
  | absent
  | value (n : Nat)
  | repeated (n : Nat)
  | invalid
  deriving DecidableEq, Repr

/-- Parse Content-Length as described by `ContentLength` (RFC 9110 §8.6). -/
def contentLengthOf (fs : FieldList) : ContentLength :=
  let elems := (valuesOf fs "content-length").flatMap (fun v => (splitOnByte 0x2c v).map trimOws)
  match elems with
  | [] => .absent
  | e :: es =>
    if elems.any (fun x => x.isEmpty || !x.all isDigit) then .invalid
    else if es.all (fun x => decimalValue x == decimalValue e) then
      (if es.isEmpty then .value (decimalValue e) else .repeated (decimalValue e))
    else .invalid

/-- What a request or push stream carries (§4.1, §6.1, §6.2.2). -/
inductive MsgKind where
  /-- A request, on a request stream (§4.1). -/
  | request
  /-- A response, on a request stream (§4.1). -/
  | response
  /-- A pushed response, on a push stream (§4.1, §6.2.2). -/
  | push
  deriving DecidableEq, Repr

/-- Whether a message "is defined as having content when it contains a Content-Length
header field" (§4.1.2): `none` when this depends on a request method that is not
known. A request is, except CONNECT: "A CONNECT request message does not have content"
(RFC 9110 §9.3.6). A response is not when it answers HEAD, is 1xx, 204 or 304, or is a
2xx answering CONNECT (RFC 9110 §6.4.1). `method` is the request's method; `status`
the response's. -/
def definedWithContent (k : MsgKind) (method : Option Bytes) (status : Option Nat) :
    Option Bool :=
  match k with
  | .request => some (method != some (lit "CONNECT"))
  | .response | .push =>
    let byStatus := match status with
      | some s => s < 200 || s == 204 || s == 304
      | none => false
    if byStatus then some false
    else
      match method with
      | none => none
      | some m =>
        some !(m == lit "HEAD" ||
               (m == lit "CONNECT" &&
                (match status with | some s => 200 ≤ s && s < 300 | none => false)))

/-- The Content-Length rule at the header section (§4.1.2): whether the declaration is
malformed now (`must`, `may`), the length the DATA frames must add up to, and whether
a mismatch is required to be an error (`strict`). A message defined as having no
content may carry any Content-Length ("can have a non-zero Content-Length header
field"). For one defined as having content, an invalid value never equals the sum of
the DATA lengths, and a repeated value may be rejected (RFC 9110 §8.6). When the
receiver does not know whether the message is defined as having content, each of these
errors is permitted, not required. -/
def contentLengthRule (defined : Option Bool) (cl : ContentLength) :
    Malformed × Option Nat × Bool :=
  match defined, cl with
  | some false, _ => ({}, none, false)
  | _, .absent => ({}, none, false)
  | some true, .invalid => ({ must := true }, none, false)
  | some true, .value n => ({}, some n, true)
  | some true, .repeated n => ({ may := true }, some n, true)
  | none, .invalid => ({ may := true }, none, false)
  | none, .value n => ({}, some n, false)
  | none, .repeated n => ({ may := true }, some n, false)

/-- The progress of one HTTP message on a request or push stream (§4.1): waiting for
the header section (`sawInterim` records an interim response already received),
inside the content, or after the trailer section. -/
inductive MsgPhase where
  | header (sawInterim : Bool)
  | body
  | trailers
  deriving DecidableEq, Repr

/-- The state of an HTTP message on one direction of a request or push stream (§4.1). -/
structure MsgState where
  phase : MsgPhase := .header false
  /-- The method of the request this message is or answers: read from the request's
  own header section, or for a response the method of the request it answers (known
  to the client that sent it, and to the server from the request), or for a pushed
  response the method of the promised request. `none` while unknown. -/
  method : Option Bytes := none
  /-- The Content-Length the DATA lengths must add up to, when the message is (or may
  be) defined as having content and declares one (`contentLengthRule`). -/
  contentLength : Option Nat := none
  /-- Whether a Content-Length mismatch is a required error (`contentLengthRule`). -/
  clStrict : Bool := false
  /-- The sum of the DATA frame lengths so far (§4.1.2). -/
  dataLen : Nat := 0
  /-- Whether the CONNECT method has completed on this stream, so the stream is a
  tunnel (§4.4): the request was CONNECT and a 2xx final response was sent. -/
  tunnel : Bool := false
  /-- The final response fields, retained when a push arrives before its promise
  so method-dependent checks can be completed later (§4.6, §4.1.2). -/
  finalFields : Option FieldList := none
  /-- The server requested closure with H3_REQUEST_REJECTED, allowing a client to
  echo that code (§4.1.1). -/
  peerAskedRejected : Bool := false
  deriving DecidableEq, Repr

/-- The stream error for a malformed message (§4.1.2). -/
def msgErr : Err := .stream .messageError

/-- The Content-Length check at the end of a message (§4.1.2): the DATA lengths must
equal the declared Content-Length. Returns the required and permitted errors. -/
def endOfMessage (m : MsgState) : List Err × List Err :=
  match m.contentLength with
  | some n =>
    if m.dataLen == n then ([], [])
    else if m.clStrict then ([msgErr], []) else ([], [msgErr])
  | none => ([], [])

/-- A header section (the HEADERS frame in the header phase): the field checks for its
kind, the Content-Length rule, and the next state. An interim response (status 1xx)
keeps the header phase (§4.1, "zero or more interim HTTP responses ... followed by a
single final HTTP response"). A 2xx final response to CONNECT completes the CONNECT
method (§4.4: "Once this connection is successfully established, the proxy sends a
HEADERS frame containing a 2xx series status code"). -/
def headerSection (k : MsgKind) (m : MsgState) (fs : FieldList) :
    List Err × List Err × MsgState :=
  match k with
  | .request =>
    let c := requestHeaderCheck fs
    let method := (valuesOf fs ":method").head?
    let (cl, len, strict) := contentLengthRule (definedWithContent .request method none)
      (contentLengthOf fs)
    (errIf (c.must || cl.must) msgErr, errIf (c.may || cl.may) msgErr,
     { m with phase := .body, method := method, contentLength := len, clStrict := strict })
  | .response | .push =>
    let c := responseHeaderCheck fs
    let st := statusOf fs
    let interim := match st with | some s => decide (s < 200) | none => false
    if interim then (errIf c.must msgErr, errIf c.may msgErr, { m with phase := .header true })
    else
      let (cl, len, strict) := contentLengthRule (definedWithContent k m.method st)
        (contentLengthOf fs)
      let tunnel := k == .response && m.method == some (lit "CONNECT") &&
        (match st with | some s => 200 ≤ s && s < 300 | none => false)
      (errIf (c.must || cl.must) msgErr, errIf (c.may || cl.may) msgErr,
       { m with phase := .body, contentLength := len, clStrict := strict, tunnel := tunnel,
                finalFields := some fs })

/-- One frame of type `type` (payload length `len`, decompressed fields `fields` for
HEADERS) in an HTTP message (§4.1, §4.1.2, §4.4). Returns the required errors, the
permitted errors and the next state. Frames of other types do not change the message.

Frame sequence (§4.1): "the header section ... sent as a single HEADERS frame",
"optionally, the content ... as a series of DATA frames", "optionally, the trailer
section ... as a single HEADERS frame"; interim responses "do not contain content or
trailer sections". "Receipt of an invalid sequence of frames MUST be treated as a
connection error of type H3_FRAME_UNEXPECTED. In particular, a DATA frame before any
HEADERS frame, or a HEADERS or DATA frame after the trailing HEADERS frame, is
considered invalid." A HEADERS after the trailers is named there as an invalid
sequence of frames, so it requires H3_FRAME_UNEXPECTED alone: a malformed message
(H3_MESSAGE_ERROR) is "an otherwise valid sequence of frames" (§4.1.2), which this is
not. Content after an interim response is a DATA frame after a header section, a
valid sequence of frames by frame type, made invalid only by the interim status: read
as an invalid frame sequence it is H3_FRAME_UNEXPECTED, read as an invalid sequence of
HTTP messages it is malformed (§4.1.2); the RFC does not pick one, so either code is
allowed.

Field sections: the header section per `headerSection`, the trailer section per
`trailersCheck`, which also ends the content and so applies the Content-Length check
(`endOfMessage`). DATA lengths add up; once they exceed the Content-Length the message
is malformed, which a receiver may report at once (`may`) and must report by the end
of the message.

CONNECT (§4.4): "Once the CONNECT method has completed, only DATA frames are permitted
to be sent on the stream. ... Receipt of any other known frame type MUST be treated as
a connection error of type H3_FRAME_UNEXPECTED." The known frame types are those this
document defines (the reserved HTTP/2 types are an error anywhere, §7.2.8); unknown
types stay allowed. DATA in a tunnel is tunnel data, not content. -/
def msgFrame (k : MsgKind) (m : MsgState) (type len : Nat) (fields : FieldList) :
    List Err × List Err × MsgState :=
  if m.tunnel then
    if type == FrameType.data then ([], [], m)
    else if isDefinedFrameType type then ([.conn .frameUnexpected], [], m)
    else ([], [], m)
  else if type == FrameType.data then
    match m.phase with
    | .header false => ([.conn .frameUnexpected], [], m)
    | .header true => ([.conn .frameUnexpected, msgErr], [], m)
    | .body =>
      let m' := { m with dataLen := m.dataLen + len }
      ([], (match m.contentLength with
            | some n => errIf (decide (n < m'.dataLen)) msgErr
            | none => []), m')
    | .trailers => ([.conn .frameUnexpected], [], m)
  else if type == FrameType.headers then
    match m.phase with
    | .header _ => headerSection k m fields
    | .body =>
      let c := trailersCheck fields
      let (em, ey) := endOfMessage m
      (errIf c.must msgErr ++ em, errIf c.may msgErr ++ ey, { m with phase := .trailers })
    | .trailers => ([.conn .frameUnexpected], [], m)
  else ([], [], m)

/-- Completing CONNECT from the server's side (§4.4): the server sent a 2xx final
response to a CONNECT request on this stream. -/
def openTunnel (m : MsgState) (sentFields : FieldList) : MsgState :=
  if m.method == some (lit "CONNECT") &&
     (match statusOf sentFields with | some s => 200 ≤ s && s < 300 | none => false)
  then { m with tunnel := true } else m

/-- The method of a promised request, from the PUSH_PROMISE field list (§4.6). -/
def promisedMethod (promised : List (Nat × FieldList)) (pushId : Nat) : Option Bytes :=
  (promised.find? (fun p => p.1 == pushId)).bind (fun p => (valuesOf p.2 ":method").head?)

/-- Whether a client may use the response to a promised request with field list `fs`
(§4.6): "Clients SHOULD send a CANCEL_PUSH frame upon receipt of a PUSH_PROMISE frame
carrying a request that is not cacheable, is not known to be safe, that indicates the
presence of request content, or for which it does not consider the server
authoritative. Any corresponding responses MUST NOT be used or cached."

* Cacheable and known to be safe: of the methods RFC 9110 defines, the safe ones are
  GET, HEAD, OPTIONS and TRACE (§9.2.1) and the cacheable ones GET, HEAD and POST
  (§9.2.3), so the method is exactly one :method of GET or HEAD. Any other method,
  an unknown one included, is not known to be both.
* No request content indicated: Content-Length absent or 0 (RFC 9110 §8.6). A non-zero,
  invalid or conflicting Content-Length indicates content (Transfer-Encoding already
  makes the promise malformed, §4.1).
* The authority check is the TLS one left out in the header. -/
def pushedRequestUsable (fs : FieldList) : Bool :=
  (valuesOf fs ":method" == [lit "GET"] || valuesOf fs ":method" == [lit "HEAD"]) &&
  (match contentLengthOf fs with
   | .absent | .value 0 | .repeated 0 => true
   | _ => false)

/-- Whether a client knows that a push must not be used: its promise has arrived and
the promised request is not one whose response may be used (`pushedRequestUsable`).
Before the promise arrives, "both the associated client request and the pushed request
header fields are unknown" and the client "can buffer the stream data in expectation
of the matching PUSH_PROMISE" (§4.6). -/
def pushUnusable (promised : List (Nat × FieldList)) (pushId : Nat) : Bool :=
  match promised.find? (fun p => p.1 == pushId) with
  | some (_, fs) => !pushedRequestUsable fs
  | none => false

/-- A pushed response retained across stream reordering (§4.6). A completed response
still needs method-dependent validation if its PUSH_PROMISE arrives later (§4.1.2).
The message state and clean end are recorded from received events, not supplied
as a separate assertion by the receiver. -/
structure PushReception where
  id : Nat
  message : MsgState
  ended : Bool := false
  deriving Repr

/-- Recheck a pushed response once its promised method is known (§4.6, §4.1.2).
The saved final fields determine whether Content-Length applies. A completed body
or trailers require the exact length; an unfinished body may report excess early. -/
def deferredPushCheck (promised : List (Nat × FieldList)) (p : PushReception) :
    List Err × List Err :=
  match promisedMethod promised p.id, p.message.finalFields with
  | some method, some fields =>
    let (bad, len, strict) := contentLengthRule
      (definedWithContent .push (some method) (statusOf fields)) (contentLengthOf fields)
    let m := { p.message with method := some method, contentLength := len, clStrict := strict }
    let (must, may) :=
      if p.ended || m.phase == .trailers then endOfMessage m
      else ([], match len with
                | some n => errIf (decide (n < m.dataLen)) msgErr
                | none => [])
    (errIf bad.must msgErr ++ must, errIf bad.may msgErr ++ may)
  | _, _ => ([], [])

/-! ## 7. Receiving: connection and stream state -/

/-- Stream ID types by the two low bits (RFC 9000 §2.1 Table 1): 0x0 client-initiated
bidirectional, 0x1 server-initiated bidirectional, 0x2 client-initiated
unidirectional, 0x3 server-initiated unidirectional. -/
def isClientBidi (sid : Nat) : Bool := sid % 4 == 0

/-- Server bidirectional stream classification (RFC 9000 §2.1; §6.1). -/
def isServerBidi (sid : Nat) : Bool := sid % 4 == 1

/-- Connection state the receiving rules depend on (§6, §7, §8). -/
structure ConnState where
  role : Role
  /-- Requests whose data has reached an application layer (§4.1.1). -/
  processedRequests : List Nat := []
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
  /-- Received push message progress, including clean completion before the promise
  arrives (§4.6, §4.1.2). -/
  receivedPushes : List PushReception := []
  /-- The identifier in the last GOAWAY received (§5.2). Since a GOAWAY may never carry
  a larger identifier than an earlier one, this is the smallest received. -/
  lastGoaway : Option Nat := none
  /-- The smallest identifier this endpoint has sent in a GOAWAY (§5.2), recorded by
  `step` on a `.sent` event: a stream ID from a server, a push ID from a client. -/
  sentGoaway : Option Nat := none
  /-- Client: the settings it complied with for 0-RTT, when the server accepted its
  0-RTT data (§7.2.4.2). -/
  zeroRttAccepted : Option (List Setting) := none
  deriving Repr

/-- Whether a request or push is at or above the identifier of a GOAWAY `g` (§5.2):
"Requests or pushes with the indicated identifier or greater are rejected (Section
4.1.1) by the sender of the GOAWAY." -/
def goawayCovers (g : Option Nat) (id : Nat) : Bool :=
  match g with
  | some n => decide (n ≤ id)
  | none => false

/-- What the peer's GOAWAY says about one of this endpoint's requests (a client, by
stream ID) or pushes (a server, by push ID) (§5.2, §5.4). -/
inductive GoawayFate where
  /-- At or above the identifier: rejected by the peer. For a request, "those requests
  will not be processed. Clients can safely retry unprocessed requests on a different
  HTTP connection"; for a push, "those pushes will not be accepted". -/
  | rejected
  /-- Below the identifier, or no GOAWAY received: "Requests on stream IDs less than
  the stream ID in a GOAWAY frame from the server might have been processed"; "If a
  connection terminates without a GOAWAY frame, clients MUST assume that any request
  that was sent, whether in whole or in part, might have been processed" (§5.4). -/
  | mightBeProcessed
  deriving DecidableEq, Repr

/-- See `GoawayFate`. A later GOAWAY with a lower identifier, a reset with
H3_REQUEST_REJECTED (`codeMeanings`) or a response settles a request below the
identifier (§5.2). -/
def goawayFate (c : ConnState) (id : Nat) : GoawayFate :=
  if goawayCovers c.lastGoaway id then .rejected else .mightBeProcessed

/-- What a receiver is reading on one stream (§6). -/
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
  /-- Server: request stream `sid`, reading the request (§6.1, §4.1). `askedRejected`
  once the server closed a direction of this stream with H3_REQUEST_REJECTED
  (§4.1.1). -/
  | request (sid : Nat) (m : MsgState) (askedRejected : Bool)
  /-- Client: one of its request streams, reading the response (§4.1). -/
  | response (m : MsgState)
  /-- Client: a push stream for `pushId`, reading the pushed response (§6.2.2, §4.1). -/
  | push (pushId : Nat) (m : MsgState)
  /-- A QPACK encoder or decoder stream; its content is RFC 9204's (out of scope). -/
  | qpack
  /-- A unidirectional stream of unknown type being discarded (§6.2), or a request or
  push stream the receiver rejected or cancelled. -/
  | discarded
  /-- A unidirectional stream this endpoint opened, of kind `k`: its control stream,
  a push stream (server), a QPACK stream or a reserved one. The receiver sees only the
  peer's STOP_SENDING on it and the closing of its sending part. -/
  | own (k : AbortStream)
  deriving DecidableEq, Repr

/-- The state of a request stream a client has just opened: it reads a response (§6.1). -/
def StreamState.newRequest : StreamState := .response {}

/-- What a receiver sees on a stream.

The events of a stream come from its bytes: a peer-initiated unidirectional stream
starts with its type (`decodeVarint`, §6.2), a push stream then has its push ID
(`decodeVarint`, §6.2.2), and the rest is frames (`splitFrames`, §7.1). -/
inductive Event where
  /-- The local server passed request data to an application layer (§4.1.1). -/
  | processedRequest (streamId : Nat)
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
  /-- This endpoint sent a HEADERS frame on this request stream, with this
  decompressed field list: the client's request header (which gives the method its
  response answers) or the server's response (which completes CONNECT when 2xx,
  §4.4). -/
  | sentHeaders (fields : FieldList)
  /-- The peer closed the connection with this application error code
  (CONNECTION_CLOSE, RFC 9000 §19.19; §8). Delivered to any stream. -/
  | connClose (code : Nat)
  /-- This endpoint sent frame `f` on some stream; `fields` is the decompressed field
  list of a PUSH_PROMISE. It records the sender's side of the push ID and GOAWAY
  state that the receiving rules check (§5.2, §7.2.3, §7.2.5, §7.2.7). Delivered to
  any stream. -/
  | sent (f : Frame) (fields : FieldList)
  deriving Repr

/-- What a receiver does with one event (§6, §7, §8). -/
inductive Outcome where
  /-- Process the event and continue (for an unknown stream type: discard its data). -/
  | ok
  /-- Close the connection with this error (§8). -/
  | connError (e : H3Error)
  /-- Reset or abort this stream with this error (§8). -/
  | streamError (e : H3Error)
  /-- A deferred error on the indicated push, whose promise can arrive on a different
  request stream (§4.6, §4.1.2, §8). -/
  | pushError (pushId : Nat) (e : H3Error)
  /-- Reset both the current stream and affected pushes without promoting their
  errors to a connection error (§8, §4.1.2). -/
  | streamErrors (current : Option H3Error) (pushes : List (Nat × H3Error))
  /-- Stop reading an unknown unidirectional stream with this wire code (§6.2). -/
  | abortReading (code : Nat)
  /-- Do not process the request or push this stream carries: pass none of its data to
  a higher layer (§4.1.1, "rejected"; §5.2). With `some n`, also cancel it now by
  aborting the stream with wire code n, whose choice `CanSendCode` governs (a server
  "SHOULD abort its response stream with the error code H3_REQUEST_REJECTED",
  §4.1.1); with `none`, leave the stream (a later cancel is advice only, §5.2:
  "SHOULD explicitly cancel"). The stream is then `.discarded`. -/
  | reject (code : Option Nat)
  deriving DecidableEq, Repr

/-- The rules for one event: required and permitted errors, whether aborting the read
is permitted, whether the request or push on the stream must not be processed
(`mustReject`) or may be cancelled (`cancelOk`), the decoded frame (when the event is a
frame with a valid layout), the meanings the receiver may give an error code the event
carries (`codeMeanings`; empty when the event carries none), and the state after a
successful step (§6, §7, §8). -/
structure Verdict where
  must : List Err := []
  may : List Err := []
  /-- Deferred message errors belong to the push, not the request stream carrying
  its later promise (§4.6, §4.1.2). -/
  pushMust : List (Nat × H3Error) := []
  pushMay : List (Nat × H3Error) := []
  abortOk : Bool := false
  mustReject : Bool := false
  cancelOk : Bool := false
  /-- Context for an outgoing cancellation code (§4.1.1, §8). -/
  rejectRole : Role := .client
  rejectProcessed : Bool := false
  rejectAsked : Bool := false
  rejectSite : CodeSite := .resetStream .request
  frame : Option Frame := none
  peerCodes : List H3Error := []
  next : ConnState × StreamState
  deriving Repr

/-- Which outcomes a receiver may produce.

* `ok` only when no MUST rule is broken and the request or push need not be rejected.
* A connection error with any listed code, required or permitted. A listed stream
  error may also be raised as a connection error: "An endpoint MAY choose to treat a
  stream error as a connection error" (§8).
  H3_GENERAL_PROTOCOL_ERROR may replace a more specific error when the endpoint
  declines to use that code (§8.1); this does not change the required error scope.
* A stream error only with a listed stream-error code, and only when no connection
  error is required. §8 lets an endpoint raise a stream error as a connection error,
  never the reverse, so a required connection error (for example "A client MUST treat
  receipt of a PUSH_PROMISE frame that contains a larger push ID ... as a connection
  error of type H3_ID_ERROR", §7.2.5) cannot be met by resetting one stream.
* Aborting the read only where the verdict allows it (§6.2).
* Rejecting the request or push when it must be rejected (§5.2), or where the request
  or push may be cancelled: "Once a request stream has been opened, the request MAY
  be cancelled by either endpoint" (§4.1.1), and a client may cancel a push (§4.6,
  §7.2.3). -/
def Allowed (v : Verdict) : Outcome → Prop
  | .ok => v.must = [] ∧ v.pushMust = [] ∧ v.mustReject = false
  | .connError e =>
    Err.conn e ∈ v.must ++ v.may ∨ Err.stream e ∈ v.must ++ v.may ∨
    (∃ pid, (pid, e) ∈ v.pushMust ++ v.pushMay) ∨
    (e = .generalProtocolError ∧
      (v.must ++ v.may ≠ [] ∨ v.pushMust ++ v.pushMay ≠ []))
  | .streamError e =>
    (Err.stream e ∈ v.must ++ v.may ∨
      (e = .generalProtocolError ∧ ∃ specific, Err.stream specific ∈ v.must ++ v.may)) ∧
    v.must.any Err.isConn = false ∧ v.pushMust = []
  | .pushError pid e =>
    ((pid, e) ∈ v.pushMust ++ v.pushMay ∨
      (e = .generalProtocolError ∧ ∃ specific, (pid, specific) ∈ v.pushMust ++ v.pushMay)) ∧
    v.must = [] ∧ ∀ other specific, (other, specific) ∈ v.pushMust → other = pid
  | .streamErrors current pushes =>
    v.must.any Err.isConn = false ∧
    (current ≠ none ∨ pushes ≠ []) ∧
    (v.must ≠ [] → current ≠ none) ∧
    (∀ e, current = some e →
      Err.stream e ∈ v.must ++ v.may ∨
      (e = .generalProtocolError ∧ ∃ specific, Err.stream specific ∈ v.must ++ v.may)) ∧
    (∀ pid e, (pid, e) ∈ pushes →
      (pid, e) ∈ v.pushMust ++ v.pushMay ∨
      (e = .generalProtocolError ∧ ∃ specific, (pid, specific) ∈ v.pushMust ++ v.pushMay)) ∧
    (∀ pid e, (pid, e) ∈ v.pushMust → ∃ chosen, (pid, chosen) ∈ pushes)
  | .abortReading code =>
    v.abortOk = true ∧ code ≤ varintMax ∧ v.must = [] ∧ v.pushMust = [] ∧
    ∀ e, knownErrorCode code = some e →
      CanSendCode v.rejectRole (.stopSending .other) false false e
  | .reject code =>
    v.must = [] ∧ v.pushMust = [] ∧ (v.mustReject = true ∨ v.cancelOk = true) ∧
    (∀ n, code = some n → n ≤ varintMax ∧
      ∀ e, knownErrorCode n = some e →
        CanSendCode v.rejectRole v.rejectSite v.rejectProcessed v.rejectAsked e)

/-- A push ID is beyond the current maximum: no MAX_PUSH_ID yet, or larger than it
(§4.6, §7.2.3, §7.2.5, §7.2.7). -/
def beyondMaxPushId (max : Option Nat) (v : Nat) : Bool :=
  match max with
  | none => true
  | some m => decide (m < v)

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
  H3_ID_ERROR (§7.2.6). Larger than an earlier GOAWAY: H3_ID_ERROR (§5.2). Its meaning
  for this endpoint's requests or pushes is `goawayFate` over the recorded
  identifier.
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

/-- A frame on a request stream or push stream (§4.1, §4.4, §7.2, Table 1). `rej` says
the request or push must not be processed: it is at or above this endpoint's GOAWAY
identifier (§5.2), or it is a push whose promised request makes its response one that
"MUST NOT be used" (§4.6, `pushUnusable`).

* CANCEL_PUSH, SETTINGS, GOAWAY, MAX_PUSH_ID: H3_FRAME_UNEXPECTED (§7.2.3, §7.2.4,
  §7.2.6 with Table 1, §7.2.7).
* PUSH_PROMISE received by a server: H3_FRAME_UNEXPECTED (§7.2.5). On a push stream:
  H3_FRAME_UNEXPECTED (§4.1). Received by a client on a request stream: allowed
  anywhere in the response (§4.1) until CONNECT completes (§4.4, in `msgFrame`); a
  push ID beyond the maximum the client has sent, or with no MAX_PUSH_ID sent, is
  H3_ID_ERROR (§7.2.5, §4.6); a push ID already promised with a different decompressed
  field list is H3_GENERAL_PROTOCOL_ERROR when the client compares them, which it
  SHOULD but need not do (§7.2.5). The promised field section is a request header
  section, so a malformed one is H3_MESSAGE_ERROR (§4.1.2, `requestHeaderCheck`); the
  RFC does not say which stream the stream error applies to.
* DATA and HEADERS, and every frame once CONNECT has completed: see `msgFrame`.
* Unknown and reserved types: allowed anywhere, ignored (§4.1, §7.2.8, §9). -/
def messageFrame (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (r : RawFrame) (fields : FieldList) : Verdict :=
  let pc := checkPayload r
  let controlOnly :=
    errIf (r.type == FrameType.cancelPush || r.type == FrameType.settings ||
           r.type == FrameType.goaway || r.type == FrameType.maxPushId) (.conn .frameUnexpected)
  let promiseErr := errIf (r.type == FrameType.pushPromise && k != .response) (.conn .frameUnexpected)
  let (seqMust, seqMay, m') := msgFrame k m r.type r.payload.length fields
  let (pushMust, pushMay, c') : List Err × List Err × ConnState :=
    match k, pc.frame with
    | .response, some (.pushPromise v _) =>
      let earlier := c.promised.find? (fun p => p.1 == v)
      let rc := requestHeaderCheck fields
      (errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++ errIf rc.must msgErr,
       errIf (match earlier with | some (_, fs) => fs != fields | none => false)
         (.conn .generalProtocolError) ++ errIf rc.may msgErr,
       match earlier with
       | some _ => c
       | none => { c with promised := c.promised ++ [(v, fields)] })
    | _, _ => ([], [], c)
  let deferred : List (Nat × List Err × List Err) :=
    match k, pc.frame with
    | .response, some (.pushPromise pid _) =>
      (c.receivedPushes.filter (fun p => p.id == pid)).map (fun p =>
        let (must, may) := deferredPushCheck c'.promised p
        (pid, must, may))
    | _, _ => []
  { must := pc.must ++ controlOnly ++ promiseErr ++ seqMust ++ pushMust
    may := pc.may ++ seqMay ++ pushMay
    pushMust := deferred.flatMap (fun (pid, must, _) =>
      must.filterMap (fun e => match e with | .stream code => some (pid, code) | _ => none))
    pushMay := deferred.flatMap (fun (pid, _, may) =>
      may.filterMap (fun e => match e with | .stream code => some (pid, code) | _ => none))
    mustReject := rej
    cancelOk := true
    rejectRole := c.role
    rejectProcessed := match mk m with
      | .request sid _ _ => c.processedRequests.contains sid
      | _ => false
    rejectAsked := m.peerAskedRejected
    rejectSite := .resetStream (if k == .push then .push else .request)
    frame := pc.frame
    next := (c', mk m') }

/-- The clean end of a request or push stream. A truncated last frame is
H3_FRAME_ERROR (§7.1). A request stream that ends before a complete request permits
H3_REQUEST_INCOMPLETE on the response stream (§4.1, SHOULD). A response or push
stream that ends before a final response breaks "followed by a single final HTTP
response" (§4.1, §6.2.2): it is an invalid sequence of HTTP messages, so the
response is malformed (§4.1.2). At the clean end the client always sees this, and
"Malformed requests or responses that are detected MUST be treated as a stream error
of type H3_MESSAGE_ERROR" and "Clients MUST NOT accept a malformed response"
(§4.1.2), so H3_MESSAGE_ERROR is required. A clean end in the content ends the
message, so the Content-Length check applies (`endOfMessage`, §4.1.2: "When a stream
is closed, this indicates the end of the final HTTP message", §4.1); a tunnel carries
no content (§4.4). -/
def messageFinish (c : ConnState) (k : MsgKind) (m : MsgState) (rej : Bool)
    (mk : MsgState → StreamState) (leftover : Bytes) : Verdict :=
  let incomplete := match m.phase with | .header _ => true | _ => false
  let (clMust, clMay) : List Err × List Err :=
    match m.tunnel, m.phase with
    | false, .body => endOfMessage m
    | _, _ => ([], [])
  { must := errIf (!leftover.isEmpty) (.conn .frameError) ++
            errIf (incomplete && k != .request) msgErr ++ clMust
    may := errIf (incomplete && k == .request) (.stream .requestIncomplete) ++ clMay
    mustReject := rej
    cancelOk := true
    rejectRole := c.role
    rejectProcessed := match mk m with
      | .request sid _ _ => c.processedRequests.contains sid
      | _ => false
    rejectAsked := m.peerAskedRejected
    rejectSite := .resetStream (if k == .push then .push else .request)
    next := (c, mk m) }

/-- The kind of stream a stream state belongs to, for reading error codes (§8.1). -/
def StreamState.kind : StreamState → AbortStream
  | .request _ _ _ | .response _ => .request
  | .awaitingPushId | .push _ _ => .push
  | .control _ => .control
  | .qpack => .qpack
  | .own k => k
  | .fresh | .awaitingType | .discarded => .other

/-- Whether the receiver (a server) closed a direction of this request stream with
H3_REQUEST_REJECTED (§4.1.1). -/
def StreamState.askedRejected : StreamState → Bool
  | .request _ _ a => a
  | _ => false

/-- Recording a frame this endpoint sent, for the rules the receiver checks: a
server's PUSH_PROMISE adds a promise, against which a client's CANCEL_PUSH is judged
(§7.2.3, "a push ID that has not yet been mentioned by a PUSH_PROMISE frame"); a
client's MAX_PUSH_ID sets the maximum push ID, against which push IDs from the
server are judged (§4.6, §7.2.5, §7.2.7); a GOAWAY sets the identifier at and above
which this endpoint rejects requests (a server) or pushes (a client) (§5.2). -/
def recordSent (c : ConnState) (f : Frame) (fields : FieldList) : ConnState :=
  match c.role, f with
  | .server, .pushPromise v _ =>
    if c.promised.any (fun p => p.1 == v) then c
    else { c with promised := c.promised ++ [(v, fields)] }
  | .client, .maxPushId v =>
    { c with maxPushId := some (match c.maxPushId with | some p => max p v | none => v) }
  | _, .goaway v =>
    { c with sentGoaway := some (match c.sentGoaway with | some p => min p v | none => v) }
  | _, _ => c

/-- One receiving step on one stream (§5.2, §6, §7, §8).

New streams:
* A server-initiated bidirectional stream received by a client: H3_STREAM_CREATION_ERROR
  (§6.1). A client-initiated one received by a server is a request stream (§6.1); if
  its stream ID is at or above a GOAWAY the server sent, the request "will not be
  processed" and is rejected (§5.2), on this and every later event of the stream.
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
  ID already used in another push stream header: "If a client detects that a push
  stream header includes a push ID that was used in another push stream header, the
  client MUST treat this as a connection error of type H3_ID_ERROR" (§6.2.2); the
  receiver keeps every push ID seen, so it always detects the reuse, and the error is
  required. A push ID at or above a GOAWAY the client sent is rejected (§5.2: "the
  client will reject pushes with push IDs greater than or equal to this value"). A
  push whose promise has arrived and carries a request that is not cacheable, not
  known to be safe or indicates request content is rejected on every event of its
  push stream: "Any corresponding responses MUST NOT be used" (§4.6,
  `pushUnusable`). The promise may arrive after the push stream (§4.6), so each event
  checks the promises received so far.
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
is a cancellation, not an error (§4.1.1). The HEADERS this endpoint sends on a request
stream give the client its request's method and complete CONNECT on the server
(`openTunnel`).

Error codes: a reset, a STOP_SENDING and a connection close carry a code, whose
allowed meanings are given by `codeMeanings` (§8). -/
def streamStep (c : ConnState) (s : StreamState) (ev : Event) : Verdict :=
  match s, ev with
  | .fresh, .newBidi sid =>
    match c.role with
    | .client =>
      { must := errIf (isServerBidi sid) (.conn .streamCreationError), next := (c, .discarded) }
    | .server =>
      if isClientBidi sid then
        { mustReject := goawayCovers c.sentGoaway sid
          cancelOk := true
          next := (c, .request sid {} false) }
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
    { must := errIf (beyondMaxPushId c.maxPushId v) (.conn .idError) ++
              errIf (c.pushStreamIds.contains v) (.conn .idError)
      mustReject := goawayCovers c.sentGoaway v || pushUnusable c.promised v
      cancelOk := true
      next := ({ c with pushStreamIds := c.pushStreamIds ++ [v] },
               .push v { method := promisedMethod c.promised v }) }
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
  | .request sid m a, .frame r fs =>
    messageFrame c .request m (goawayCovers c.sentGoaway sid) (fun m => .request sid m a) r fs
  | .response m, .frame r fs => messageFrame c .response m false .response r fs
  | .push pid m, .frame r fs =>
    messageFrame c .push m (goawayCovers c.sentGoaway pid || pushUnusable c.promised pid)
      (.push pid) r fs
  | .request sid m a, .finish l =>
    messageFinish c .request m (goawayCovers c.sentGoaway sid) (fun m => .request sid m a) l
  | .response m, .finish l => messageFinish c .response m false .response l
  | .push pid m, .finish l =>
    messageFinish c .push m (goawayCovers c.sentGoaway pid || pushUnusable c.promised pid)
      (.push pid) l
  | .request sid m a, .localAbort code =>
    { next := (c, .request sid m (a || code == H3Error.requestRejected.code)) }
  | .request sid m a, .sentHeaders fs => { next := (c, .request sid (openTunnel m fs) a) }
  | .response m, .sentHeaders fs =>
    { next := (c, .response (match m.method with
                             | none => { m with method := (valuesOf fs ":method").head? }
                             | some _ => m)) }
  | .response m, .reset code =>
    { peerCodes := codeMeanings c.role (.resetStream .request) false code
      next := (c, .response { m with
        peerAskedRejected := m.peerAskedRejected || code == H3Error.requestRejected.code }) }
  | .response m, .stopSending code =>
    { peerCodes := codeMeanings c.role (.stopSending .request) false code
      next := (c, .response { m with
        peerAskedRejected := m.peerAskedRejected || code == H3Error.requestRejected.code }) }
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
  | .reset code =>
    match s with
    | .push pid _ =>
      { peerCodes := codeMeanings c.role (.resetStream .push) false code
        next := ({ c with receivedPushes := c.receivedPushes.filter (fun p => p.id != pid) },
                 .discarded) }
    | _ => streamStep c s ev
  | .localAbort _ =>
    match s with
    | .push pid _ =>
      { next := ({ c with receivedPushes := c.receivedPushes.filter (fun p => p.id != pid) },
                 .discarded) }
    | _ => streamStep c s ev
  | .processedRequest sid =>
    { next := ({ c with processedRequests := sid :: c.processedRequests }, s) }
  | .connClose code => { peerCodes := codeMeanings c.role .connClose false code, next := (c, s) }
  | .sent f fields => { next := (recordSent c f fields, s) }
  | _ =>
    let s := match s with
      | .push pid m =>
        let method := promisedMethod c.promised pid
        match method, m.finalFields with
        | some _, some fields =>
          let (_, len, strict) := contentLengthRule
            (definedWithContent .push method (statusOf fields)) (contentLengthOf fields)
          .push pid { m with method := method, contentLength := len, clStrict := strict }
        | some _, none => .push pid { m with method := method }
        | _, _ => s
      | _ => s
    let v := { streamStep c s ev with
      rejectRole := c.role
      rejectProcessed := match s with
        | .request sid _ _ => c.processedRequests.contains sid
        | _ => false
      rejectAsked := match s with
        | .response m => m.peerAskedRejected
        | _ => s.askedRejected
      rejectSite := .resetStream s.kind }
    match v.next.2 with
    | .push pid m =>
      let ended := (match ev with | .finish _ => true | _ => false) ||
        (c.receivedPushes.any (fun old => old.id == pid && old.ended))
      let p : PushReception := ⟨pid, m, ended⟩
      let (must, may) := deferredPushCheck v.next.1.promised p
      { v with
        must := v.must ++ must
        may := v.may ++ may
        next := ({ v.next.1 with receivedPushes :=
                    p :: v.next.1.receivedPushes.filter (fun old => old.id != pid) }, v.next.2) }
    | _ => v

/-! ## 8. Sending: encodings -/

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
  | .unknown t d, p =>
    isDefinedFrameType t = false ∧ isReservedH2FrameType t = false ∧ p = d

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
  /-- An unsupported extension type that does not change existing protocol semantics
  may be sent without negotiation (§6.2). Permission is checked by
  `CanOpenUnknownStream`; the bytes here encode only its type. -/
  | unknown (type : Nat)
  deriving DecidableEq, Repr

/-- `EncodesUniHeader h bs`: `bs` is an encoding of the stream header `h` (§6.2,
§6.2.2, §6.2.3). A reserved type must be of the form 0x1f * N + 0x21. -/
def EncodesUniHeader : UniHeader → Bytes → Prop
  | .control, bs => VarintEncoding StreamType.control bs
  | .push v, bs => ∃ a b, VarintEncoding StreamType.push a ∧ VarintEncoding v b ∧ bs = a ++ b
  | .qpack true, bs => VarintEncoding StreamType.qpackEncoder bs
  | .qpack false, bs => VarintEncoding StreamType.qpackDecoder bs
  | .reserved t, bs => isGrease t = true ∧ VarintEncoding t bs
  | .unknown t, bs =>
    t ≠ StreamType.control ∧ t ≠ StreamType.push ∧
    t ≠ StreamType.qpackEncoder ∧ t ≠ StreamType.qpackDecoder ∧ VarintEncoding t bs

/-! ## 9. Sending: rules -/

/-- Rules on a frame's own content that every sender follows.

* SETTINGS: "The same setting identifier MUST NOT occur more than once" (§7.2.4); the
  reserved HTTP/2 identifiers "MUST NOT be sent" (§7.2.4.1).
* Every frame has an actual wire encoding, including all integer and payload-length
  bounds (§7.1, RFC 9000 §16).
* A frame of an undefined type: never a reserved HTTP/2 type, which "MUST NOT be sent"
  (§7.2.8). Other undefined types are reserved types (§7.2.8) or extension types
  (§9). -/
def SendableFrame (f : Frame) : Prop :=
  (∃ bytes, EncodesFrame f bytes) ∧
  match f with
  | .settings ps => hasDup (ps.map (·.id)) = false ∧
    ∀ s ∈ ps, isReservedH2Setting s.id = false
  | .unknown t _ => isReservedH2FrameType t = false ∧ isDefinedFrameType t = false
  | _ => True

/-- The DATA length of a frame (0 for other frames) (§7.2.1, §4.1.2). -/
def Frame.dataLen : Frame → Nat
  | .data d => d.length
  | _ => 0

/-- State the sending rules depend on (§6, §7). -/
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
  /-- Server: push IDs the client cancelled with CANCEL_PUSH (§7.2.3). -/
  peerCancelledPushes : List Nat := []
  /-- Client: the PUSH_PROMISE frames it has received, as push ID and decompressed
  request field list. A server must treat CANCEL_PUSH for a push ID "not yet mentioned
  by a PUSH_PROMISE frame" as H3_ID_ERROR (§7.2.3), so these are the push IDs a client
  can cancel; the field lists decide which pushed responses it may use (§4.6). -/
  receivedPromises : List (Nat × FieldList) := []
  /-- The identifier of the last GOAWAY received from the peer, if any (§5.2). -/
  peerGoaway : Option Nat := none
  /-- Server: the stream IDs of the requests it has processed, in the sense of §4.1.1
  (some data "passed to some higher layer of software that might have taken some
  action as a result"). -/
  processedRequests : List Nat := []
  /-- Client: the push IDs of the pushes it has accepted (processed a pushed response
  for) (§5.2). -/
  acceptedPushes : List Nat := []
  /-- Server: the authorities it is authoritative for (§4.6, RFC 9110 §4.3). -/
  authoritative : List Bytes := []
  /-- The endpoint's current settings, the values its SETTINGS frame advertises
  (§7.2.4.1, §7.2.4.2). -/
  settings : SettingsValues := {}
  /-- Server: `some r` once it accepted the client's 0-RTT data, where `r` is what it
  knows of the settings the client remembered (see `rememberedCompatible`) (§7.2.4.2). -/
  zeroRttAccepted : Option (Option (List Setting)) := none
  /-- The parameters of the SETTINGS frame received from the peer, once it arrived
  (§7.2.4.2). -/
  peerSettingsReceived : Option (List Setting) := none
  /-- Client: `some stored` when it is attempting 0-RTT, where `stored` is the server
  settings it stored with the resumption information, or `none` when it stored none
  (§7.2.4.2: clients "MAY opt not to store settings in certain cases"). -/
  zeroRttStored : Option (Option (List Setting)) := none
  /-- Client: TLS accepted the attempted early data (§7.2.4.2). Attempting early
  data alone does not impose the accepted-0-RTT compatibility check. -/
  peerAcceptedZeroRtt : Bool := false

/-- The sender's "current understanding of the peer's settings" (§7.2.4.2). Once the
peer's SETTINGS frame has arrived, its values: "When the SETTINGS frame arrives, any
settings are changed to their new values", and "Once a server has provided new
settings, clients MUST comply with those values". Before that, the initial values:
"For servers, the initial value of each client setting is the default value"; "For
clients using a 1-RTT QUIC connection, the initial value of each server setting is
the default value"; for a client attempting 0-RTT, "the initial value of each server
setting is the value used in the previous session", and "A client MUST comply with
stored settings -- or default values if no values are stored -- when attempting
0-RTT". -/
def SendState.peerSettings (s : SendState) : SettingsValues :=
  match s.peerSettingsReceived with
  | some ps => SettingsValues.ofParams ps
  | none =>
    match s.role, s.zeroRttStored with
    | .client, some (some ps) => SettingsValues.ofParams ps
    | _, _ => {}

/-- Whether a field section follows the peer's advertised size advice (§4.2.2).
SETTINGS_MAX_FIELD_SECTION_SIZE is explicitly a SHOULD NOT, not a wire validity
condition. The general compliance rule of §7.2.4.2 does not change the setting's
defined semantics. This predicate records the advice separately from mandatory
frame validity; the peer can refuse an oversized message (§4.2.2). -/
def withinPeerFieldLimit (peer : SettingsValues) (fields : FieldList) : Bool :=
  match peer.maxFieldSectionSize with
  | some n => decide (fieldListSize fields ≤ n)
  | none => true

/-- "Each side MUST initiate a single control stream" (§6.2.1): never a second one. -/
def CanOpenControlStream (s : SendState) : Prop := s.controlOpened = false

/-- Unknown unidirectional types may be sent before support is known, except types
whose definition changes existing protocol state or semantics (§6.2). The two
Boolean facts describe the extension definition and the negotiated peer support;
they are not choices made for each transmitted stream. Reserved types have no
semantics (§6.2.3). QPACK is required by HTTP/3 and is handled separately. -/
def CanOpenUnknownStream (t : Nat) (changesExisting peerSupports : Bool) : Prop :=
  t ≤ varintMax ∧ t ≠ StreamType.control ∧ t ≠ StreamType.push ∧
  t ≠ StreamType.qpackEncoder ∧ t ≠ StreamType.qpackDecoder ∧
  (isGrease t = true → changesExisting = false) ∧
  (changesExisting = true → peerSupports = true)

/-- The obligation half of §6.2.1 and §7.2.4: "Each side MUST initiate a single control
stream at the beginning of the connection and send its SETTINGS frame as the first
frame on this stream"; "A SETTINGS frame MUST be sent as the first frame of each
control stream ... by each peer". This is the required state after transport first
permits sending; `SettingsWithoutPeerData` binds it to every actual send opportunity.
A connection that closes before the transport is ready has no such opportunity. -/
def ConnectionSendOk (s : SendState) : Prop :=
  s.controlOpened = true ∧ ∃ ps rest, s.controlSent = Frame.settings ps :: rest

/-- State after one transport send opportunity at startup (§6.2.1, §7.2.4.2).
An opportunity is the transport being able to send application data, not a later
application-selected wakeup. Incoming peer events do not postpone this opportunity.
`state` is the actual sending state after servicing it. -/
structure StartupObservation where
  transportReady : Bool
  connectionOpen : Bool
  state : SendState

/-- SETTINGS is sent at the beginning of the connection, as soon as transport can
send, with no received-peer-data prerequisite (§6.2.1, §7.2.4.2). `runs` is the
endpoint's complete execution relation, indexed by incoming peer data. Every
execution, including every nondeterministic branch, must have opened the control
stream and sent SETTINGS at each ready observation. A no-peer-data execution must
exist and must reach a send opportunity; an empty relation or a single successful
branch cannot satisfy this contract for an endpoint that also waits for peer data.
No wall-clock duration is invented: readiness is the RFC's scheduling boundary. -/
def SettingsWithoutPeerData
    (runs : List (Nat × Bytes) → (Nat → StartupObservation) → Prop) : Prop :=
  (∃ trace, runs [] trace ∧ ∃ n,
    (trace n).transportReady = true ∧ (trace n).connectionOpen = true) ∧
  ∀ received trace, runs received trace → ∀ n,
    (trace n).transportReady = true → (trace n).connectionOpen = true →
    ConnectionSendOk (trace n).state

/-- A completed non-CONNECT request must close for sending without waiting for a
response (§4.1). The execution relation covers every response-arrival schedule,
including none. `closedAt` is the state after the request's completion opportunity,
so this is a dependency constraint rather than an arbitrary elapsed-time bound. -/
def RequestClosureIndependent (method : Bytes)
    (runs : List FieldList → Bool → Prop) : Prop :=
  method ≠ lit "CONNECT" →
    (∃ closedAt, runs [] closedAt) ∧
    ∀ responses closedAt, runs responses closedAt → closedAt = true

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
  frame" (§5.2). The identifier says which requests or pushes "were or might be
  processed", and those at or above it "are rejected (Section 4.1.1) by the sender"
  (§5.2), which by §4.1.1 means not processed: so a server's GOAWAY is above every
  request it processed, and a client's above every push it accepted.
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
  s.controlOpened = true ∧ SendableFrame f ∧
  (s.controlSent = [] → f.type = FrameType.settings) ∧
  (s.controlSent ≠ [] → f.type ≠ FrameType.settings) ∧
  f.type ≠ FrameType.data ∧ f.type ≠ FrameType.headers ∧ f.type ≠ FrameType.pushPromise ∧
  (match f with
   | .maxPushId v => s.role = .client ∧ ∀ p, Frame.maxPushId p ∈ s.controlSent → p ≤ v
   | .goaway v =>
     (s.role = .server → isClientBidi v = true) ∧ (∀ p, Frame.goaway p ∈ s.controlSent → v ≤ p) ∧
     (s.role = .server → ∀ sid ∈ s.processedRequests, sid < v) ∧
     (s.role = .client → ∀ p ∈ s.acceptedPushes, p < v)
   | .cancelPush v =>
     beyondMaxPushId s.maxPushId v = false ∧
     (s.role = .client → ∃ fs, (v, fs) ∈ s.receivedPromises) ∧
     (s.role = .server → ∃ fs, (v, fs) ∈ s.promised)
   | .settings ps =>
     SettingsValues.ofParams ps = s.settings ∧ (s.role = .server →
       ∀ rem, s.zeroRttAccepted = some rem →
         (match rem with
          | some r => zeroRttSettingsViolation r ps = false
          | none => lookupSetting ps SettingId.maxFieldSectionSize = none) ∧
         (∀ v, s.settings.maxFieldSectionSize = some v →
           lookupSetting ps SettingId.maxFieldSectionSize = some v))
   | _ => True)

/-- Processing a request (§4.1.1 "processed", §5.2): a server that sent a GOAWAY rejects
requests with a stream ID at or above its identifier, so it processes only requests
below every GOAWAY it sent. -/
def CanProcessRequest (s : SendState) (sid : Nat) : Prop :=
  s.role = .server ∧ ∀ n, Frame.goaway n ∈ s.controlSent → sid < n

/-- Accepting a push, that is using its pushed response (§5.2, §4.6): a client that sent
a GOAWAY "will reject pushes with push IDs greater than or equal to this value", so it
accepts only pushes below every GOAWAY it sent. It uses a pushed response only once
the promise has arrived, since until then "the associated client request and the
pushed request header fields are unknown" (§4.6), and only when the promised request
lets it (`pushedRequestUsable`): for a request "that is not cacheable, is not known to
be safe, that indicates the presence of request content ... Any corresponding
responses MUST NOT be used or cached" (§4.6). -/
def CanAcceptPush (s : SendState) (pushId : Nat) : Prop :=
  s.role = .client ∧ (∀ n, Frame.goaway n ∈ s.controlSent → pushId < n) ∧
  ∃ fs, (pushId, fs) ∈ s.receivedPromises ∧ pushedRequestUsable fs = true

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
def CanOpenRequest (s : SendState) : Prop := s.role = .client ∧ s.peerGoaway = none

/-- Opening a push stream: "Only servers can push" (§6.2.2); the push ID must be within
the maximum the client sent, and a server cannot push before any MAX_PUSH_ID (§4.6,
§7.2.7); "Each push ID MUST only be used once in a push stream header" (§6.2.2). After
CANCEL_PUSH from the client, "If the server has not yet created a push stream, it does
not create one"; a server that sent CANCEL_PUSH "will not be fulfilling a promise that
was previously sent" (§7.2.3). -/
def CanOpenPushStream (s : SendState) (v : Nat) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧ v ∉ s.pushStreamIds ∧
  v ∉ s.peerCancelledPushes ∧ Frame.cancelPush v ∉ s.controlSent ∧
  ∃ fields, (v, fields) ∈ s.promised

/-- A request a server may push (§4.6): "A server MAY push requests that have the
following properties: cacheable; safe; does not include request content or a trailer
section", and "The server MUST include a value in the :authority pseudo-header field
for which the server is authoritative". The promised request is a well-formed request
header section (`requestHeaderCheck`); its method is safe and cacheable, which of the
methods RFC 9110 defines are GET and HEAD (§9.2.1, §9.2.3); it declares no content
(no Content-Length, or 0; Transfer-Encoding is already malformed). A PUSH_PROMISE
carries only a header section, so there is no trailer section. -/
def PushableRequest (s : SendState) (fields : FieldList) : Prop :=
  (requestHeaderCheck fields).must = false ∧ (requestHeaderCheck fields).may = false ∧
  (valuesOf fields ":method" = [lit "GET"] ∨ valuesOf fields ":method" = [lit "HEAD"]) ∧
  (contentLengthOf fields = .absent ∨ contentLengthOf fields = .value 0) ∧
  ∃ a, valuesOf fields ":authority" = [a] ∧ a ∈ s.authoritative

/-- Sending PUSH_PROMISE on a request stream: "A client MUST NOT send a PUSH_PROMISE
frame" (§7.2.5); "A server MUST NOT use a push ID that is larger than the client has
provided in a MAX_PUSH_ID frame" (§7.2.5); a push ID promised again carries the
same fields in the same order with identical names and values (§7.2.5, §4.6); no new
pushes after a GOAWAY from the peer (§5.2); the request is one a server may push
(`PushableRequest`). -/
def CanSendPushPromise (s : SendState) (v : Nat) (fields : FieldList) : Prop :=
  s.role = .server ∧ beyondMaxPushId s.maxPushId v = false ∧
  (∀ fs, (v, fs) ∈ s.promised → fs = fields) ∧
  (s.peerGoaway ≠ none → ∃ fs, (v, fs) ∈ s.promised) ∧
  PushableRequest s fields

/-- Rules for a frame sent on a request stream or push stream, given the message state
on that stream from the sender's side and the decompressed fields of a HEADERS or
PUSH_PROMISE frame. `k` names the message sent: `.request` for a client's request,
`.response` for a server's response on a request stream, `.push` for a pushed
response.

* The frame follows the message rules with no error, required or permitted
  (`msgFrame`): the frame sequence of §4.1 (a client sends a single request, a server
  interim responses then a single final response), well-formed field sections
  (§4.1.2, §4.2, §4.3, §4.4; "Characters in field names MUST be converted to lowercase
  prior to their encoding", "An endpoint MUST NOT generate an HTTP/3 field section
  containing connection-specific fields", "Endpoints MUST NOT generate pseudo-header
  fields other than those defined in this document", "All pseudo-header fields MUST
  appear in the header section before regular header fields", "A CONNECT request MUST
  be constructed as follows"), and DATA lengths within the Content-Length.
* Control-stream frames are never sent there (Table 1).
* Once CONNECT has completed, "only DATA frames are permitted to be sent on the
  stream" (§4.4); reserved frame types "MAY be sent on any stream where frames are
  allowed to be sent" (§7.2.8), so they stay allowed.
* PUSH_PROMISE goes only on a request stream from a server (§4.1, §7.2.5) and is
  checked by `CanSendPushPromise`.
* The sender role agrees with the message direction (§6.1, §6.2.2).
  `withinPeerFieldLimit` separately records the SHOULD advice of §4.2.2; it is not
  a mandatory validity condition on these frames. -/
def CanSendMessageFrame (s : SendState) (k : MsgKind) (m : MsgState) (f : Frame)
    (fields : FieldList) : Prop :=
  (match k with | .request => s.role = .client | .response | .push => s.role = .server) ∧
  SendableFrame f ∧
  f.type ≠ FrameType.cancelPush ∧ f.type ≠ FrameType.settings ∧
  f.type ≠ FrameType.goaway ∧ f.type ≠ FrameType.maxPushId ∧
  (msgFrame k m f.type f.dataLen fields).1 = [] ∧
  (msgFrame k m f.type f.dataLen fields).2.1 = [] ∧
  (m.tunnel = true → f.type = FrameType.data ∨ isGrease f.type = true) ∧
  (match f with
   | .pushPromise v _ =>
     k = .response ∧ CanSendPushPromise s v fields
   | _ => True)

/-- Connection actions that can occur between two message frames (§6, §7).
They provide the provenance of sender snapshots. Received control frames and
promises are peer inputs; all local actions must satisfy the sending rules. -/
inductive SendAction where
  | openControl
  | control (frame : Frame)
  | promise (id : Nat) (fields : FieldList)
  | openPush (id : Nat)
  | receiveControl (raw : RawFrame)
  /-- A successfully retained promise (§7.2.5). Malformed promises whose streams
  were reset are not retained in this connection-state history (§4.1.2). -/
  | receivePromise (id : Nat) (fields : FieldList)
  | processRequest (id : Nat)
  | acceptPush (id : Nat)

/-- The receive view of a sender's connection history (§7.2.3 to §7.2.7).
Local control frames and promises are already recorded; peer state is never reset
between message frames. -/
def SendState.receiveView (s : SendState) : ConnState :=
  { role := s.role, maxPushId := s.maxPushId, promised :=
      if s.role == .server then s.promised else s.receivedPromises,
    lastGoaway := s.peerGoaway, peerSettings := s.peerSettingsReceived,
    zeroRttAccepted := if s.role == .client && s.peerAcceptedZeroRtt
      then s.zeroRttStored.map (fun ps => ps.getD []) else none }

/-- The connection state after a sent frame (§5.2, §7.2.3 to §7.2.7).
This transition records every promise and control frame so later permissions cannot
be checked against a fabricated empty history. -/
def SendState.afterFrame (s : SendState) (f : Frame) (fields : FieldList) : SendState :=
  match f with
  | .pushPromise pid _ =>
    if s.promised.any (fun p => p.1 == pid) then s
    else { s with promised := s.promised ++ [(pid, fields)] }
  | .settings _ | .cancelPush _ | .goaway _ | .maxPushId _ =>
    { s with controlSent := s.controlSent ++ [f], maxPushId :=
        match f with | .maxPushId pid => some pid | _ => s.maxPushId }
  | _ => s

/-- One checked connection transition (§6, §7). Incoming frames must permit success
under the same receive rules as `step`. Outgoing actions use their mandatory
permissions, and each resulting state is fixed by the actual action. -/
def SendTransition (s : SendState) (a : SendAction) (next : SendState) : Prop :=
  match a with
  | .openControl => CanOpenControlStream s ∧ next = { s with controlOpened := true }
  | .control f =>
    s.controlOpened = true ∧ CanSendControlFrame s f ∧
    next = (match f with
      | .unknown _ _ => { s with controlSent := s.controlSent ++ [f] }
      | _ => s.afterFrame f [])
  | .promise pid fields =>
    CanSendPushPromise s pid fields ∧ next = s.afterFrame (.pushPromise pid []) fields
  | .openPush pid =>
    CanOpenPushStream s pid ∧ next = { s with pushStreamIds := s.pushStreamIds ++ [pid] }
  | .receiveControl raw =>
    let v := controlFrame s.receiveView s.peerSettingsReceived.isSome raw
    Allowed v .ok ∧ next = { s with
      maxPushId := v.next.1.maxPushId
      peerGoaway := v.next.1.lastGoaway
      peerSettingsReceived := v.next.1.peerSettings
      peerCancelledPushes := match v.frame with
        | some (.cancelPush pid) => s.peerCancelledPushes ++ [pid]
        | _ => s.peerCancelledPushes }
  | .receivePromise pid fields =>
    s.role = .client ∧ beyondMaxPushId s.maxPushId pid = false ∧
    (requestHeaderCheck fields).must = false ∧
    next = { s with receivedPromises :=
      if s.receivedPromises.any (fun p => p.1 == pid) then s.receivedPromises
      else s.receivedPromises ++ [(pid, fields)] }
  | .processRequest sid =>
    CanProcessRequest s sid ∧ next = { s with processedRequests := s.processedRequests ++ [sid] }
  | .acceptPush pid =>
    CanAcceptPush s pid ∧ next = { s with acceptedPushes := s.acceptedPushes ++ [pid] }

/-- A sequence of actual connection actions (§6, §7). All intermediate states are
determined by `SendTransition`, rather than independently asserted snapshots. -/
inductive SendTransitions : SendState → List SendAction → SendState → Prop where
  | nil (s) : SendTransitions s [] s
  | cons {s mid last a rest} :
      SendTransition s a mid → SendTransitions mid rest last →
      SendTransitions s (a :: rest) last

/-- A fresh connection has no prior streams, frames, promises or application
processing (§6.2.1, §7.2.4.2, §7.2.7). Local settings, authority and TLS resumption
facts are configuration, not invented protocol history. -/
def InitialSendState (s : SendState) : Prop :=
  s.controlOpened = false ∧ s.controlSent = [] ∧ s.maxPushId = none ∧
  s.promised = [] ∧ s.pushStreamIds = [] ∧ s.peerCancelledPushes = [] ∧
  s.receivedPromises = [] ∧ s.peerGoaway = none ∧ s.processedRequests = [] ∧
  s.acceptedPushes = [] ∧ s.peerSettingsReceived = none ∧
  (s.peerAcceptedZeroRtt = true → s.role = .client ∧ s.zeroRttStored.isSome = true) ∧
  (∀ remembered, s.zeroRttAccepted = some remembered → CanAcceptZeroRtt s remembered)

/-- One frame a sender sent on a request or push stream: the sender state when it was
sent, whether the CONNECT method had completed by then from the sender's view (for a
client, it had received the 2xx response; a server's own 2xx is seen by `msgFrame`),
the frame, and the decompressed fields of a HEADERS or PUSH_PROMISE (§4.1, §4.4, §7.2). -/
structure SentFrame where
  state : SendState
  connectDone : Bool
  frame : Frame
  fields : FieldList
  /-- Actual connection actions since the preceding message frame (§6, §7). -/
  before : List SendAction := []
  /-- A response header received on this request stream since the preceding send.
  Only a successful response to CONNECT can witness `connectDone` (§4.4). -/
  peerHeaders : List FieldList := []

/-- Sender snapshots arise from a single connection history (§6, §7), and sending
a PUSH_PROMISE changes that history before the next frame can be checked. -/
def MessageConnectionHistory (s : SendState) : List SentFrame → Prop
  | [] => True
  | sf :: rest =>
    SendTransitions s sf.before sf.state ∧
    MessageConnectionHistory (sf.state.afterFrame sf.frame sf.fields) rest

/-- Whether the first final response is successful (§4.1, §4.4). Interim responses
may precede it; a later 2xx cannot turn a failed final response into CONNECT success.
Once completed, later frames cannot undo the tunnel transition. -/
def receivedConnectComplete : List FieldList → Bool
  | [] => false
  | fields :: rest =>
    if (responseHeaderCheck fields).must then false
    else match statusOf fields with
      | some status => if status < 200 then receivedConnectComplete rest else status < 300
      | none => false

/-- CONNECT completion is evidenced by the first final response received on the
same request stream (§4.4). A server's own response is handled by `msgFrame`.
The response history starts at the beginning of the request stream (§4.1). -/
def ConnectWitness (method : Option Bytes) (frames : List SentFrame) : Prop :=
  method = some (lit "CONNECT") ∧
  receivedConnectComplete (frames.flatMap (·.peerHeaders)) = true

/-- A message state with witnessed peer CONNECT completion added (§4.4). -/
def MsgState.withConnect (m : MsgState) (done : Bool) : MsgState :=
  { m with tunnel := m.tunnel || done }

/-- The message state on a request or push stream after the sender sent `frames`, by
`msgFrame` (§4.1, §4.4). -/
def sentMsg (k : MsgKind) : MsgState → List SentFrame → MsgState
  | m, [] => m
  | m, sf :: rest =>
    sentMsg k (msgFrame k (m.withConnect sf.connectDone) sf.frame.type sf.frame.dataLen
      sf.fields).2.2 rest

/-- How the sending part of a stream ends: cleanly (FIN) or by RESET_STREAM with a wire
error code (RFC 9000 §3.1). -/
inductive SendEnd where
  | fin
  | reset (code : Nat)
  deriving DecidableEq, Repr

/-- The rules for the whole sending part of a request stream (`k = .request` for the
client's request, `.response` for the server's response) or a push stream
(`k = .push`). `init` is the message state before the first frame: for `.response`
its `method` is the method of the request answered, for `.push` that of the promised
request. Every other initial message field has its fresh value. The method may be
unknown for an error response to a malformed request (§4.1.2).
`frames` are the frames sent on it in order; `close` is how it ended, or
`none` when the connection closed first (open streams "are implicitly closed when the
connection is closed", §5.3).
`streamId` identifies the actual request for processing checks; `closingActions`
records connection actions between the last frame and closure. `peerCloseCodes`
contains actual RESET_STREAM and STOP_SENDING codes received on this stream before
the local close, not codes the sender may choose as witnesses (§4.1.1, §8).

* Each frame obeys `CanSendMessageFrame` in the message state the frames before it
  reached, under the sender state at the moment it was sent.
* "After sending a request, a client MUST close the stream for sending" and "After
  sending a final response, the server MUST close the stream for sending" (§4.1):
  while the connection lives, the sending part ends, so `close` is `none` only when the
  connection closed.
* A clean end comes only after a complete message: a client "MUST send only a single
  request", a server sends "zero or more interim HTTP responses ... followed by a
  single final HTTP response" (§4.1, and §6.2.2 for push streams). A FIN in the header
  phase (no header section yet, or only interim responses) ends the stream without
  one, which the receiver treats as incomplete or malformed (`messageFinish`). A FIN
  in the content ends the message, so the DATA lengths equal the Content-Length
  (§4.1.2), unless CONNECT completed (§4.4).
* A reset may come at any point (§4.1.1); its code obeys `CanSendCode` using recorded
  application processing and actual peer closure codes.
* Nothing is sent after the end: `frames` is all there is. -/
def MessageSendHistoryOk (k : MsgKind) (init : MsgState) (frames : List SentFrame)
    (close : Option SendEnd) (connClosed : Bool) (streamId : Nat := 0)
    (closingActions : List SendAction := []) (peerCloseCodes : List Nat := []) : Prop :=
  init = { method := init.method } ∧
  (k = .request → init.method = none) ∧
  (k = .push → ∃ method, init.method = some method ∧ isToken method = true) ∧
  (∃ initial final, InitialSendState initial ∧
    (match k with | .request => initial.role = .client | _ => initial.role = .server) ∧
    MessageConnectionHistory initial frames ∧
    SendTransitions
      (match frames.getLast? with
       | some sf => sf.state.afterFrame sf.frame sf.fields
       | none => initial) closingActions final ∧
    (∀ code, close = some (.reset code) → code ≤ varintMax ∧
      ∀ e, knownErrorCode code = some e →
        CanSendCode final.role (.resetStream (if k == .push then .push else .request))
          (final.processedRequests.contains streamId)
          (peerCloseCodes.contains H3Error.requestRejected.code) e)) ∧
  (∀ pre sf post, frames = pre ++ sf :: post →
    (sf.connectDone = true ↔
      k = .request ∧ ConnectWitness (sentMsg k init pre).method (pre ++ [sf]))) ∧
  (∀ pre sf post, frames = pre ++ sf :: post →
    CanSendMessageFrame sf.state k ((sentMsg k init pre).withConnect sf.connectDone)
      sf.frame sf.fields) ∧
  (close = none → connClosed = true) ∧
  (close = some .fin →
    (match (sentMsg k init frames).phase with
     | .header _ => False
     | _ => True) ∧
    ((sentMsg k init frames).tunnel = false → (sentMsg k init frames).phase = .body →
      endOfMessage (sentMsg k init frames) = ([], [])))

/-- "The transport parameters sent by both clients and servers MUST allow the peer to
create at least three unidirectional streams" (§6.2); `initialMaxStreamsUni` is the
QUIC initial_max_streams_uni transport parameter (RFC 9000 §18.2). -/
def TransportParamsOk (initialMaxStreamsUni : Nat) : Prop := 3 ≤ initialMaxStreamsUni

/-! ## 10. Checks of the definitions against RFC text -/

/-- RFC 9114 Section 5.2 gives these maximum GOAWAY identifiers for the
two-stage shutdown example. The server value denotes a client bidirectional
stream, while the client value is the largest push ID. -/
example : maxGoawayId .server = 4611686018427387900 ∧
    maxGoawayId .client = 4611686018427387903 ∧
    isClientBidi (maxGoawayId .server) = true := by decide

/-- Instances of RFC 9114 Figures 3 and 7: an empty SETTINGS frame and a
SETTINGS frame advertising a field-section limit of 64. Unlike QUIC frame
types, the HTTP/3 type may use a nonminimal varint (RFC 9000 Section 16). -/
example : splitFrame [0x04, 0x00] = some (⟨0x04, []⟩, []) ∧
    splitFrame [0x40, 0x04, 0x03, 0x06, 0x40, 0x40] =
      some (⟨0x04, [0x06, 0x40, 0x40]⟩, []) ∧
    (checkPayload ⟨0x04, [0x06, 0x40, 0x40]⟩).frame =
      some (.settings [⟨0x06, 64⟩]) := by decide

/-- RFC 9114 Sections 7.1 and 6.2.1: a truncated frame waits while the stream
is open. Clean control-stream closure requires both the truncation error and
the independently required critical-stream error. -/
example : splitFrame [0x04, 0x02, 0x06] = none ∧
    (step { role := .client } (.control false) (.finish [0x04, 0x02, 0x06])).must =
      [.conn .closedCriticalStream, .conn .frameError] := by decide

/-- A SETTINGS frame with a reserved HTTP/2 identifier (0x02 = ENABLE_PUSH, value 1)
requires H3_SETTINGS_ERROR (§7.2.4.1, Appendix A.3). -/
example : (checkPayload ⟨0x04, [0x02, 0x01]⟩).must = [.conn .settingsError] := by decide +kernel

/-- A SETTINGS payload that ends inside a parameter requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x04, [0x06]⟩).must = [.conn .frameError] := by decide +kernel

/-- A GOAWAY payload with a byte after the integer requires H3_FRAME_ERROR (§7.1). -/
example : (checkPayload ⟨0x07, [0x00, 0x00]⟩).must = [.conn .frameError] := by decide +kernel

/-- A reserved frame type (0x21) decodes as an unknown frame with no error (§7.2.8). -/
example : checkPayload ⟨0x21, [0xff]⟩ = { frame := some (.unknown 0x21 [0xff]) } := by decide +kernel

/-- Unknown and reserved error codes mean H3_NO_ERROR (§8). -/
example : interpretErrorCode 0x21 = .noError ∧ interpretErrorCode 0x0108 = .idError := by decide +kernel

/-- H3_REQUEST_REJECTED from a client on a request stream reset means H3_NO_ERROR unless
the server asked for it (§4.1.1, §8); from a server it is the code itself, on a reset
or a STOP_SENDING. -/
example : codeMeanings .server (.resetStream .request) false 0x010b = [.noError] ∧
    codeMeanings .server (.resetStream .request) true 0x010b = [.requestRejected] ∧
    codeMeanings .client (.resetStream .request) false 0x010b = [.requestRejected] ∧
    codeMeanings .client (.stopSending .request) false 0x010b = [.requestRejected] := by
  decide +kernel

/-- H3_MESSAGE_ERROR in a connection close keeps its meaning (§8, §4.1.2). -/
example : codeMeanings .client .connClose false 0x010e = [.messageError] := by decide +kernel

/-- H3_MISSING_SETTINGS on a stream reset means H3_NO_ERROR (§6.2.1, §8). -/
example : codeMeanings .client (.resetStream .request) false 0x010a = [.noError] := by decide +kernel

/-- A HEADERS frame after the trailers requires H3_FRAME_UNEXPECTED alone (§4.1). -/
example : (msgFrame .request { phase := .trailers } 0x01 0 []).1 = [.conn .frameUnexpected] := by
  decide +kernel

/-- A response stream that ends cleanly before a final response requires
H3_MESSAGE_ERROR (§4.1, §4.1.2). -/
example : (messageFinish { role := .client } .response { phase := .header true } false
    .response []).must = [msgErr] := by decide +kernel

/-- The peer's STOP_SENDING on this endpoint's control stream requires
H3_CLOSED_CRITICAL_STREAM (§6.2.1). -/
example : (step { role := .server } (.own .control) (.stopSending 0x0100)).must =
    [.conn .closedCriticalStream] := by decide +kernel

/-- A reused push ID in a push stream header requires H3_ID_ERROR (§6.2.2). -/
example : (step { role := .client, maxPushId := some 5, pushStreamIds := [3] } .awaitingPushId
    (.pushId 3)).must = [.conn .idError] := by decide +kernel

/-- A request stream at or above the server's own GOAWAY must be rejected (§5.2). -/
example : (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 8)).mustReject = true ∧
    (step { role := .server, sentGoaway := some 8 } .fresh (.newBidi 4)).mustReject = false := by
  decide +kernel

/-- A well-formed GET request header section is not malformed (§4.3.1). -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/a?b")] = {} := by decide +kernel

/-- An uppercase field name makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "example.com"), (lit ":path", lit "/"),
     (lit "Accept", lit "*/*")]).must = true := by decide +kernel

/-- A CONNECT request with :path, or without a port, is malformed (§4.4). -/
example : (requestHeaderCheck
    [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443"),
     (lit ":path", lit "/")]).must = true ∧
    (requestHeaderCheck [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com")]).must
      = true ∧
    (requestHeaderCheck
      [(lit ":method", lit "CONNECT"), (lit ":authority", lit "example.com:443")]) = {} := by
  decide +kernel

/-- A response without :status, or with 101, is malformed (§4.3.2, §4.5). -/
example : (responseHeaderCheck [(lit "server", lit "x")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "101")]).must = true ∧
    (responseHeaderCheck [(lit ":status", lit "200")]).must = false := by decide +kernel

/-- TE other than "trailers" makes a request malformed (§4.2). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"), (lit "te", lit "gzip")]).must = true := by
  decide +kernel

/-- IPv6 literals (RFC 3986 §3.2.2). -/
example : isHost (lit "[::1]") = true ∧ isHost (lit "[2001:db8::7]") = true ∧
    isHost (lit "[1:2:3:4:5:6:7:8:9]") = false ∧ isHost (lit "[::ffff:192.0.2.1]") = true := by
  decide +kernel

/-- Once CONNECT has completed, a HEADERS frame requires H3_FRAME_UNEXPECTED (§4.4). -/
example : (msgFrame .response { phase := .body, tunnel := true } 0x01 0 []).1 =
    [.conn .frameUnexpected] := by decide +kernel

/-- A request whose DATA falls short of its Content-Length at the clean end requires
H3_MESSAGE_ERROR (§4.1.2). -/
example : (messageFinish { role := .server } .request
    { phase := .body, contentLength := some 10, clStrict := true, dataLen := 4 } false
    (fun m => .request 0 m false) []).must = [msgErr] := by decide +kernel

/-- A client receives, on a request stream, a PUSH_PROMISE whose push ID (5) is above its
MAX_PUSH_ID (0) and whose field list lacks :scheme and :path. H3_ID_ERROR is a required
connection error (§7.2.5), so resetting only the stream is not allowed (§8), while
closing the connection with either code is. -/
example :
    let v := step { role := .client, maxPushId := some 0 } (.response { phase := .body })
      (.frame ⟨0x05, [0x05]⟩ [(lit ":method", lit "GET")])
    v.must = [.conn .idError, msgErr] ∧ ¬ Allowed v (.streamError .messageError) ∧
      Allowed v (.connError .idError) ∧ Allowed v (.connError .messageError) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [Allowed]

/-- SP and HTAB around a field value are not invalid characters (§10.3, RFC 9110 §5.5),
and the evaluated value excludes them: " trailers " is TE "trailers". -/
example : requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", lit " */*\t"), (lit "te", lit " trailers ")] = {} := by decide +kernel

/-- A NUL in a field value is an invalid character (§10.3). -/
example : (requestHeaderCheck
    [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
     (lit ":authority", lit "a"), (lit ":path", lit "/"),
     (lit "accept", [0x61, 0x00])]).must = true := by decide +kernel

/-- A push stream whose promise carried a POST, or a GET with a non-zero Content-Length,
must not be used (§4.6); one for a GET with no content may be. -/
example :
    (step { role := .client, promised := [(1, [(lit ":method", lit "POST")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client,
            promised := [(1, [(lit ":method", lit "GET"), (lit "content-length", lit "4")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = true ∧
    (step { role := .client, promised := [(1, [(lit ":method", lit "GET")])] }
      (.push 1 {}) (.frame ⟨0x01, []⟩ [(lit ":status", lit "200")])).mustReject = false := by
  decide +kernel

/-- A header of size 76 exceeds the remembered advisory limit of 40; the new server
limit of 100 replaces that advice (§7.2.4.2, §4.2.2). -/
example :
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]) } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = false ∧
    withinPeerFieldLimit
      ({ role := .client, zeroRttStored := some (some [⟨0x06, 40⟩]),
         peerSettingsReceived := some [⟨0x06, 100⟩] } : SendState).peerSettings
      [(lit ":method", lit "GET"), (lit "a", lit "b")] = true := by decide +kernel

/-- A single unknown setting zero is ignored; duplicate zero identifiers retain
the separately permitted duplicate error (§7.2.4, §7.2.4.1). -/
example : (checkPayload ⟨0x04, [0x00, 0x01]⟩).must = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01]⟩).may = [] ∧
    (checkPayload ⟨0x04, [0x00, 0x01, 0x00, 0x02]⟩).may = [.conn .settingsError] := by
  decide +kernel

/-- A general error can replace a critical-stream error, but cannot reduce its
connection scope (§8, §8.1). -/
example :
    let v := step { role := .client } (.control true) (.finish [])
    Allowed v (.connError .generalProtocolError) ∧
      ¬ Allowed v (.streamError .generalProtocolError) := by
  simp (config := { decide := true }) [Allowed, step, streamStep]

/-- Request error codes on unrelated streams have no request meaning (§8), while
generic internal errors can refer to a stream (§8.1). -/
example : codeMeanings .client (.resetStream .other) false 0x010d = [.noError] ∧
    codeMeanings .client (.resetStream .push) false 0x010b = [.noError] ∧
    codeMeanings .client (.resetStream .other) false 0x0102 = [.internalError] := by
  decide +kernel

/-- Connection promotion does not permit claiming a processed request was rejected
without processing (§4.1.1, §8). -/
example : ¬ CanSendCode .server .connClose true false .requestRejected := by
  unfold CanSendCode
  decide

/-- An unknown-frame constructor cannot encode the SETTINGS type (§7.1, §7.2.4). -/
example : ¬ PayloadEncoding (.unknown 0x04 []) [] := by
  unfold PayloadEncoding
  decide

/-- Safe unknown stream types need not be grease types (§6.2). -/
example : EncodesUniHeader (.unknown 0x10) [0x10] ∧
    CanOpenUnknownStream 0x10 false false := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    exact ⟨0, by decide, by decide, by decide, by decide⟩
  · unfold CanOpenUnknownStream
    decide

/-- The first final response settles CONNECT success; a later status cannot replace
it, and interim responses may precede success (§4.1, §4.4). -/
example : receivedConnectComplete
    [[(lit ":status", lit "404")], [(lit ":status", lit "200")]] = false ∧
    receivedConnectComplete
    [[(lit ":status", lit "103")], [(lit ":status", lit "200")]] = true := by
  decide +kernel

/-- A whole sending history cannot begin in the body phase and send an empty FIN
without ever sending request headers (§4.1, §6.1). -/
example : ¬ MessageSendHistoryOk .request { phase := .body } [] (some .fin) false := by
  simp [MessageSendHistoryOk]

/-- A client cannot send a pushed response, even if the message framing itself is
valid (§6.2.2). -/
example : ¬ CanSendMessageFrame { role := .client } .push {} (.headers [])
    [(lit ":status", lit "200")] := by
  simp [CanSendMessageFrame]

/-- A GET promise arriving after a pushed response has cleanly ended completes the
mandatory Content-Length check on that push (§4.6, §4.1.2). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [(0, .messageError)] := by
  decide +kernel

/-- A late HEAD promise does not impose a content-length equality on its response
(§4.6, §4.1.2; RFC 9110 §6.4.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "1")])
    let e := step h.next.1 h.next.2 (.finish [])
    let p := step e.next.1 (.response {}) (.frame ⟨0x05, [0]⟩
      [(lit ":method", lit "HEAD"), (lit ":scheme", lit "https"),
       (lit ":authority", lit "example.com"), (lit ":path", lit "/")])
    p.pushMust = [] ∧ p.pushMay = [] := by
  decide +kernel

/-- Invalid Content-Length syntax is retained for a late promise; resetting the
push discards pending acceptance rather than demanding a later clean-end check
(§4.6, §4.1.2, §7.1). -/
example :
    let h := step { role := .client, maxPushId := some 0 } (.push 0 {})
      (.frame ⟨0x01, []⟩ [(lit ":status", lit "200"), (lit "content-length", lit "bad")])
    let fields := [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
                   (lit ":authority", lit "example.com"), (lit ":path", lit "/")]
    let p := step h.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    let r := step h.next.1 h.next.2 (.reset 0x010c)
    let afterReset := step r.next.1 (.response {}) (.frame ⟨0x05, [0]⟩ fields)
    p.pushMust = [(0, .messageError)] ∧ afterReset.pushMust = [] := by
  decide +kernel

/-- Simultaneous malformed-message errors can reset the request and affected push
without closing the connection (§8). -/
example : Allowed
    { must := [msgErr], pushMust := [(0, .messageError)],
      next := ({ role := .client }, .response {}) }
    (.streamErrors (some .messageError) [(0, .messageError)]) := by
  simp [Allowed, msgErr, Err.isConn]

/-! Named sender histories check the startup relation itself, in addition to
the wire and receiver checks above (RFC 9114 Sections 6.2.1 and 7.2.4). -/

namespace Examples

def fresh : SendState := { role := .client }
def opened : SendState := { fresh with controlOpened := true }
def started : SendState := opened.afterFrame (.settings []) []
def startupRun : List SendAction := [.openControl, .control (.settings [])]
def missingSettingsRun : List SendAction := [.openControl, .control (.goaway 0)]

example : InitialSendState fresh := by
  simp [InitialSendState, fresh]

example : SendTransitions fresh startupRun started := by
  apply SendTransitions.cons (mid := opened)
  · exact ⟨rfl, rfl⟩
  · apply SendTransitions.cons
    · refine ⟨rfl, ?_, rfl⟩
      have encoding : ∃ bytes, EncodesFrame (.settings []) bytes := by
        refine ⟨[4, 0], [4], [0], [], ?_, SettingsEncoding.nil, ?_, rfl⟩
        · exact ⟨0, by decide, rfl, by decide, by decide⟩
        · exact ⟨0, by decide, rfl, by decide, by decide⟩
      simpa [CanSendControlFrame, SendableFrame, opened, fresh, Frame.type,
        FrameType.settings, FrameType.data, FrameType.headers, FrameType.pushPromise,
        hasDup, SettingsValues.ofParams, lookupSetting] using encoding
    · exact SendTransitions.nil _

example (final : SendState) : ¬ SendTransitions fresh missingSettingsRun final := by
  intro history
  cases history with
  | cons openedStep rest =>
    rcases openedStep with ⟨_, rfl⟩
    cases rest with
    | cons sent _ =>
      have firstSettings := sent.2.1.2.2.1 rfl
      cases firstSettings

end Examples

end Http3Spec
