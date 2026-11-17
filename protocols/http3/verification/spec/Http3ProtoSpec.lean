import QpackProtoSpec
import WirePrelude
import HttpSemantics

/-!
# HTTP/3: stream types, frames, settings and error codes (RFC 9114)

## MUST and MUST NOT requirements

Stateful rules named below are in Http3EngineSpec.ProtocolState; their public
Http3Spec names are unchanged.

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

/-- RFC 9000 section 16: choosing a wider encoding never admits a value
outside the sixty-two-bit domain. -/
theorem varintEncoding_bound {v : Nat} {bs : Bytes} (h : VarintEncoding v bs) :
    v < 2 ^ 62 := by
  obtain ⟨k, hk, _, hv, _⟩ := h
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at hv ⊢ <;> omega

theorem varintEncoding_refuses {v : Nat} (large : 2 ^ 62 ≤ v) (bs : Bytes) :
    ¬ VarintEncoding v bs := by
  intro h
  have := varintEncoding_bound h
  omega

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

/-- Byte-preserving projection into the shared HTTP meaning. QPACK metadata
stays with its field line in the engine; HTTP grammar sees these octets. -/
def semanticsByte (byte : UInt8) : Wire.Byte := ⟨byte.toBitVec⟩
def protocolByte (byte : Wire.Byte) : UInt8 := UInt8.ofBitVec byte.bv
def semanticsBytes (bytes : Bytes) : Wire.Bytes := bytes.map semanticsByte
def protocolBytes (bytes : Wire.Bytes) : Bytes := bytes.map protocolByte
def semanticsField (field : Bytes × Bytes) : HttpSemantics.Field :=
  ⟨semanticsBytes field.1, semanticsBytes field.2⟩
def semanticsFields (fields : FieldList) : List HttpSemantics.Field := fields.map semanticsField

theorem protocol_semantics_byte (byte : UInt8) : protocolByte (semanticsByte byte) = byte := rfl
theorem semantics_protocol_byte (byte : Wire.Byte) : semanticsByte (protocolByte byte) = byte := rfl
theorem protocol_semantics_bytes (bytes : Bytes) : protocolBytes (semanticsBytes bytes) = bytes := by
  simp [protocolBytes, semanticsBytes, List.map_map, Function.comp_def, protocol_semantics_byte]
theorem semantics_protocol_bytes (bytes : Wire.Bytes) : semanticsBytes (protocolBytes bytes) = bytes := by
  simp [protocolBytes, semanticsBytes, List.map_map, Function.comp_def, semantics_protocol_byte]

/-- "The size of a field list is calculated based on the uncompressed size of fields,
including the length of the name and value in bytes plus an overhead of 32 bytes
for each field" (§4.2.2). A peer that received SETTINGS_MAX_FIELD_SECTION_SIZE
"SHOULD NOT send an HTTP message header that exceeds the indicated size" (§4.2.2). -/
def fieldListSize (fs : FieldList) : Nat :=
  fs.foldl (fun acc f => acc + f.1.length + f.2.length + 32) 0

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
def isDigit (b : UInt8) : Bool := HttpSemantics.digit (semanticsByte b)

/-- ALPHA (RFC 5234 Appendix B.1). -/
def isAlpha (b : UInt8) : Bool := HttpSemantics.alpha (semanticsByte b)

/-- An uppercase ASCII letter (§4.2). -/
def isUpper (b : UInt8) : Bool := HttpSemantics.upper (semanticsByte b)

/-- HEXDIG (RFC 5234 Appendix B.1; case-insensitive as RFC 3986 §2.1 says). -/
def isHexDig (b : UInt8) : Bool := HttpSemantics.hexdig (semanticsByte b)

/-- ASCII lowercase of one byte (§4.2; RFC 9110 §5.6.2). -/
def toLowerAscii (b : UInt8) : UInt8 := protocolByte (HttpSemantics.lowerByte (semanticsByte b))

/-- ASCII lowercase of a byte string, for the case-insensitive comparisons of schemes
(RFC 3986 §3.1) and of the TE value (RFC 9110 §10.1.4, §5.6.2: tokens compare
case-insensitively here). -/
def lower (bs : Bytes) : Bytes := protocolBytes (HttpSemantics.lower (semanticsBytes bs))

/-- The value of decimal digits in Content-Length or status (RFC 9110 §8.6, §15). -/
def decimalValue (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0

/-- tchar (RFC 9110 §5.6.2): "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
"^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA. -/
def isTchar (b : UInt8) : Bool := HttpSemantics.tchar (semanticsByte b)

/-- token = 1*tchar (RFC 9110 §5.6.2). -/
def isToken (bs : Bytes) : Bool := HttpSemantics.fieldName (semanticsBytes bs)

/-- A pseudo-header field name begins with ":" (§4.3). -/
def isPseudo («name» : Bytes) : Bool := HttpSemantics.pseudo (semanticsBytes «name»)

/-- Valid characters in a field name: a field name is a token (RFC 9110 §5.1), and a
pseudo-header field name is ":" followed by one (§4.3). Uppercase letters are tchars;
their ban is the separate rule of §4.2. -/
def validFieldName («name» : Bytes) : Bool :=
  match «name» with
  | [] => false
  | c :: rest => if c == 0x3a then isToken rest else isToken «name»

/-- field-vchar = VCHAR / obs-text (RFC 9110 §5.5). -/
def isFieldVchar (b : UInt8) : Bool := HttpSemantics.fieldVchar (semanticsByte b)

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
def validFieldValue (v : Bytes) : Bool := HttpSemantics.fieldChars (semanticsBytes v)

/-- Optional whitespace, OWS = *( SP / HTAB ) (RFC 9110 §5.6.3), removed from both ends. -/
def trimOws (bs : Bytes) : Bytes := protocolBytes (HttpSemantics.trim (semanticsBytes bs))

/-- The value a receiver evaluates for a field line (RFC 9110 §5.5): the transmitted
value with leading and trailing SP and HTAB excluded. This applies to HTTP fields;
pseudo-header fields "are not HTTP fields" (§4.3), so their values are evaluated as
sent, and a value with surrounding whitespace is judged by the pseudo-header's own
grammar. -/
def fieldValue (f : Bytes × Bytes) : Bytes := protocolBytes (HttpSemantics.evaluated (semanticsField f))

/-- A field line with invalid characters in its name or value, or an uppercase
character in its name (§4.1.2, §4.2: "A request or response containing uppercase
characters in field names MUST be treated as malformed"). -/
def badFieldLines (fs : FieldList) : Bool :=
  (semanticsFields fs).any (fun f => !HttpSemantics.receivedField .http3 f)

/-- A pseudo-header field after a regular field: "Any request or response that contains
a pseudo-header field that appears in a header section after a regular header field
MUST be treated as malformed" (§4.3). -/
def pseudoAfterRegular (fs : FieldList) : Bool := !HttpSemantics.pseudoOrder false (semanticsFields fs)

/-- Connection-specific fields: Connection itself and the fields RFC 9110 §7.6.1 names
as connection-specific (Proxy-Connection, Keep-Alive, Transfer-Encoding, Upgrade; TE
is handled by `teBad`). "any message containing connection-specific fields MUST be
treated as malformed" (§4.2); "the Transfer-Encoding header field MUST NOT be used"
(§4.1); the Upgrade mechanism is not supported (§4.5). Names are compared in
lowercase, the only form a well-formed message carries (§4.2). -/
def isConnectionSpecific («name» : Bytes) : Bool :=
  HttpSemantics.connectionSpecific (semanticsBytes «name»)

/-- TE: "The only exception to this is the TE header field, which MAY be present in an
HTTP/3 request header; when it is, it MUST NOT contain any value other than
'trailers'" (§4.2). `inRequestHeader` says whether the field line is in a request's
header section; elsewhere TE is a connection-specific field. RFC 9110 sections
5.6.1 and 10.1.4 give its list grammar. Comparing the entire value to one token
incorrectly rejected permitted repeated trailers tokens and receiver empty
members. The shared grammar supplies that rule without weakening the prohibition
on any other coding. Sender list generation has its own stricter rule. -/
def teBad (inRequestHeader : Bool) (f : Bytes × Bytes) : Bool :=
  !HttpSemantics.teValid (if inRequestHeader then .request else .response) [semanticsField f]

/-- The evaluated values (`fieldValue`) of every field line with this (lowercase) name,
in order (§4.2, §4.3; RFC 9110 §5.5). -/
def valuesOf (fs : FieldList) («name» : String) : List Bytes :=
  (HttpSemantics.evaluatedValues (semanticsFields fs) (HttpSemantics.ascii «name»)).map protocolBytes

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
abbrev ContentLength := HttpSemantics.ContentLength

/-- Parse Content-Length as described by `ContentLength` (RFC 9110 §8.6). -/
def contentLengthOf (fs : FieldList) : ContentLength :=
  HttpSemantics.contentLength .http3 (semanticsFields fs)

/-- RFC 9114 section 4.2 and RFC 9110 sections 5.6.1 and 10.1.4:
received TE uses the list grammar, and no coding other than trailers passes. -/
example : teBad true (lit "te", lit "trailers, , TRAILERS") = false ∧
    teBad true (lit "te", lit "trailers, gzip") = true ∧
    teBad false (lit "te", lit "trailers") = true := by decide +kernel

/-- RFC 9110 section 8.6: HTTP/3's repeated-decimal recovery does not permit
empty members. No HTTP/1-specific recovery is imported into this version. -/
example : contentLengthOf [(lit "content-length", lit "5, 5")] = .repeated 5 ∧
    contentLengthOf [(lit "content-length", lit "5,,5")] = .invalid := by decide +kernel

example : badFieldLines [(lit "X-Test", lit "value")] = true ∧
    badFieldLines [(lit "x-test", [0x0d])] = true ∧
    fieldValue (lit "x-test", lit "  value\t") = lit "value" := by decide +kernel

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

/-! ## Interface: the codec as the engine uses it

Below the codec are ordered stream octets. The network binding uses QUIC
(RFC 9000 Section 2). Above it is the HTTP/3 engine (`Http3EngineSpec`).
`Codec` gives five whole-input mathematical meanings. The runtime parser
interface is `Streaming.VarintReader` and `Streaming.FrameReader` in the
`Http3Streaming` module.
It does not require retaining an entire frame or its accumulated DATA.

* Receive. A peer's unidirectional stream starts with its type, and a push
  stream then has its push ID, each one variable-length integer
  (`decodeVarint`, §6.2, §6.2.2). The rest of a control, request or push
  stream is frames: `splitFrame` takes one frame off the front of the
  buffered octets, or returns `none` while the octets end inside it (§7.1),
  and `checkPayload` gives its meaning by type alone, with the errors its
  layout requires (§7.1, §7.2). The rules that depend on the stream and the
  connection (placement, order, settings, push IDs) are the engine's.
* Send. A frame is written as `EncodesFrame` allows, and the header of a
  unidirectional stream this endpoint opens as `EncodesUniHeader` allows.
  Each write returns octets whenever some encoding exists.

`CodecObligations` constrains the whole-input view. The incremental interfaces
have concrete state, result transfer, source suffix, and chunking obligations.
Their completed runs recover these same whole-input meanings. -/

namespace Interface

/-- Whole-input meanings. A streaming implementation uses a ghost completed
trace to expose this view, not a runtime whole-frame buffer. -/
structure Codec where
  /-- Read one variable-length integer: a stream type or a push ID. -/
  readVarint : Bytes → Option (Nat × Bytes)
  /-- Take one frame off the front of a stream's frame octets. -/
  splitFrame : Bytes → Option (RawFrame × Bytes)
  /-- Check a frame's payload by its type. -/
  checkPayload : RawFrame → PayloadCheck
  /-- Write a frame; `none` when it has no encoding. -/
  writeFrame : Frame → Option Bytes
  /-- Write a unidirectional stream header; `none` when it has no encoding. -/
  writeUniHeader : UniHeader → Option Bytes

/-- A frame split from a stream leaves strictly fewer octets, so an adapter
that splits until `none` stops (§7.1). -/
theorem splitFrame_shorter {bs rest : Bytes} {r : RawFrame}
    (h : splitFrame bs = some (r, rest)) : rest.length < bs.length := by
  unfold splitFrame at h
  match hb : bs with
  | [] => simp [decodeVarint] at h
  | b :: bs' =>
    rw [← hb] at h
    cases h1 : decodeVarint bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨t, r1⟩ := p
      have hr1 : r1.length < bs.length := by
        rw [hb] at h1
        simp only [decodeVarint] at h1
        split at h1
        · simp at h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2, hb]
          simp only [List.length_drop, List.length_cons]
          have : 1 ≤ varintLength b := Nat.one_le_two_pow
          omega
      cases h2 : decodeVarint r1 with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨len, r2⟩ := q
        have hr2 : r2.length ≤ r1.length := by
          cases r1 with
          | nil => simp [decodeVarint] at h2
          | cons c cs =>
            simp only [decodeVarint] at h2
            split at h2
            · simp at h2
            · simp only [Option.some.injEq, Prod.mk.injEq] at h2
              rw [← h2.2]
              simp
        simp only [h1, h2] at h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          have hlen : bs.length = (b :: bs').length := by rw [hb]
          simp only [List.length_drop]
          omega

/-! ### Checks -/

/-- An empty SETTINGS frame, type 0x04 and length 0 (§7.2.4), splits off
whole and decodes with no error; the GOAWAY after it waits for its last
octet. -/
example : (splitFrame [0x04, 0x00, 0x07, 0x01]).map (fun p => (checkPayload p.1, p.2)) =
    some ({ frame := some (.settings []) }, [0x07, 0x01]) := by decide
example : splitFrame [0x07, 0x01] = none := by decide

/-- A GOAWAY whose payload has an extra octet after the stream ID is a
connection error of type H3_FRAME_ERROR (§7.1, §7.2.6). -/
example : (splitFrame [0x07, 0x02, 0x00, 0x00]).map (fun p => checkPayload p.1) =
    some { frame := none, must := [.conn .frameError] } := by decide

/-- A push stream header, type 0x01 then push ID 0 (§6.2.2), read as two
variable-length integers. -/
example : (decodeVarint [0x01, 0x00]).bind (fun p => decodeVarint p.2) = some (0, []) := by decide

/-! ### Obligations -/

/-- What the whole-input codec view proves. Runtime streaming also discharges
its concrete incremental obligations and completion bridges. -/
structure CodecObligations (c : Codec) : Prop where
  /-- Variable-length integers are read as RFC 9000 Section 16 states. -/
  readVarint : ∀ b, c.readVarint b = decodeVarint b
  /-- Frames are split as §7.1 states. -/
  splitFrame : ∀ b, c.splitFrame b = splitFrame b
  /-- Payloads are checked as §7.1 and §7.2 state. -/
  checkPayload : ∀ r, c.checkPayload r = checkPayload r
  /-- A written frame is one encoding of it (§7.1, §7.2). -/
  writeFrameSound : ∀ f b, c.writeFrame f = some b → EncodesFrame f b
  /-- A frame that has an encoding is written. -/
  writeFrameComplete : ∀ f, (∃ b, EncodesFrame f b) → ∃ b, c.writeFrame f = some b
  /-- A written stream header is one encoding of it (§6.2). -/
  writeUniHeaderSound : ∀ h b, c.writeUniHeader h = some b → EncodesUniHeader h b
  /-- A stream header that has an encoding is written. -/
  writeUniHeaderComplete : ∀ h, (∃ b, EncodesUniHeader h b) → ∃ b, c.writeUniHeader h = some b

end Interface

/-! ## Incremental wire interface

RFC 9114 sections 6.2 and 7.1 use QUIC variable integers at stream and frame
boundaries. A partial integer needs at most seven retained octets. It is decoded
once when complete. Payload streaming below does not buffer a complete frame.
The existing whole-input functions remain the byte meanings.
-/

namespace Streaming

inductive Varint where
  | first
  | tail (first : UInt8) (bytes : Bytes)
  deriving DecidableEq, Repr

def Varint.prefix : Varint → Bytes
  | .first => []
  | .tail byte bytes => byte :: bytes

def Varint.Valid : Varint → Prop
  | .first => True
  | .tail byte bytes => bytes.length + 1 < varintLength byte

instance (state : Varint) : Decidable state.Valid := by
  cases state <;> unfold Varint.Valid <;> infer_instance

inductive VarintResult where
  | more (state : Varint)
  | value (value : Nat) (rest : Bytes)
  deriving DecidableEq, Repr

/-- Copy at most the missing header bytes. A large source suffix stays with
the caller. The completed header is decoded exactly once; an incomplete header
is not passed repeatedly to `decodeVarint`. -/
def varintTail (first : UInt8) (stored input : Bytes) : VarintResult :=
  let width := varintLength first
  let needed := width - (stored.length + 1)
  if input.length < needed then .more (.tail first (stored ++ input))
  else
    let header := first :: (stored ++ input.take needed)
    .value (beValue header % 2 ^ (8 * width - 2)) (input.drop needed)

def Varint.feed : Varint → Bytes → VarintResult
  | .first, [] => .more .first
  | .first, byte :: rest => varintTail byte [] rest
  | .tail byte stored, input => varintTail byte stored input

theorem varint_width (byte : UInt8) : 1 ≤ varintLength byte ∧ varintLength byte ≤ 8 := by
  have bits := byte.toNat_lt
  have high : byte.toNat / 64 ≤ 3 := by omega
  exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) high⟩

private theorem decode_with_prefix (first : UInt8) (stored input : Bytes)
    (room : stored.length + 1 ≤ varintLength first) :
    decodeVarint ((first :: stored) ++ input) =
      if input.length < varintLength first - (stored.length + 1) then none
      else some (beValue (first :: (stored ++ input.take (varintLength first - (stored.length + 1)))) %
        2 ^ (8 * varintLength first - 2), input.drop (varintLength first - (stored.length + 1))) := by
  have takeEq : ((first :: stored) ++ input).take (varintLength first) =
      (first :: stored) ++ input.take (varintLength first - (stored.length + 1)) := by
    rw [List.take_append, List.take_of_length_le (by simpa using room)]
    rfl
  have dropEq : ((first :: stored) ++ input).drop (varintLength first) =
      input.drop (varintLength first - (stored.length + 1)) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simpa using room)]
    rfl
  change (if ((first :: stored) ++ input).length < varintLength first then none
    else some (beValue (((first :: stored) ++ input).take (varintLength first)) %
      2 ^ (8 * varintLength first - 2), ((first :: stored) ++ input).drop (varintLength first))) = _
  rw [takeEq, dropEq]
  have same : ((first :: stored) ++ input).length < varintLength first ↔
      input.length < varintLength first - (stored.length + 1) := by
    simp only [List.length_append, List.length_cons]
    omega
  by_cases short : input.length < varintLength first - (stored.length + 1)
  · rw [ite_eq_left (same.mpr short), ite_eq_left short]
  · rw [ite_eq_right (fun h => short (same.mp h)), ite_eq_right short]
    rfl

theorem decodeVarint_append {bytes rest : Bytes} {value : Nat}
    (decoded : decodeVarint bytes = some (value, rest)) (future : Bytes) :
    decodeVarint (bytes ++ future) = some (value, rest ++ future) := by
  cases bytes with
  | nil => cases decoded
  | cons first stored =>
      simp only [decodeVarint] at decoded
      split at decoded
      · cases decoded
      · rename_i enough
        have room : varintLength first ≤ (first :: stored).length := by omega
        simp only [Option.some.injEq, Prod.mk.injEq] at decoded
        rcases decoded with ⟨rfl, rfl⟩
        have large : ¬ ((first :: stored) ++ future).length < varintLength first := by
          simp only [List.length_append]
          omega
        change (if ((first :: stored) ++ future).length < varintLength first then none else _) = _
        rw [ite_eq_right large, List.take_append_of_le_length room, List.drop_append_of_le_length room]

/-- Exact whole-input meaning. On incomplete input, all accepted bytes are
in the bounded header state. On completion, the source suffix is untouched. -/
def VarintResult.Meaning (before : Varint) (input : Bytes) : VarintResult → Prop
  | .more state => state.Valid ∧ state.prefix = before.prefix ++ input ∧
      decodeVarint (before.prefix ++ input) = none
  | .value number rest => decodeVarint (before.prefix ++ input) = some (number, rest)

private theorem varintTail_meaning (first : UInt8) (stored input : Bytes)
    (room : stored.length + 1 ≤ varintLength first) :
    VarintResult.Meaning (.tail first stored) input (varintTail first stored input) := by
  simp only [varintTail]
  split
  · rename_i short
    refine ⟨?_, rfl, ?_⟩
    · simp only [Varint.Valid, List.length_append]
      omega
    · exact (decode_with_prefix first stored input room).trans (ite_eq_left short)
  · rename_i enough
    exact (decode_with_prefix first stored input room).trans (ite_eq_right enough)

theorem Varint.feed_meaning (state : Varint) (input : Bytes) (valid : state.Valid) :
    VarintResult.Meaning state input (state.feed input) := by
  cases state with
  | first =>
      cases input with
      | nil => exact ⟨trivial, rfl, rfl⟩
      | cons first rest =>
          have meaning := varintTail_meaning first [] rest (varint_width first).1
          cases h : varintTail first [] rest <;> simpa [Varint.feed, h, VarintResult.Meaning, Varint.prefix] using meaning
  | tail first stored => exact varintTail_meaning _ _ _ (Nat.le_of_lt valid)

theorem Varint.retained (state : Varint) (valid : state.Valid) : state.prefix.length ≤ 7 := by
  cases state with
  | first => simp [Varint.prefix]
  | tail first stored =>
      have width := (varint_width first).2
      simp only [Varint.Valid] at valid
      simp only [Varint.prefix, List.length_cons]
      omega

/-- The partial-header relation is a residual meaning for every future
suffix. Completing an integer also preserves every following byte. -/
theorem Varint.feed_future (state : Varint) (input future : Bytes) (valid : state.Valid) :
    match state.feed input with
    | .more next => decodeVarint (state.prefix ++ input ++ future) = decodeVarint (next.prefix ++ future)
    | .value value rest => decodeVarint (state.prefix ++ input ++ future) = some (value, rest ++ future) := by
  have meaning := state.feed_meaning input valid
  cases fed : state.feed input with
  | more next =>
      simp only [fed, VarintResult.Meaning] at meaning ⊢
      rw [meaning.2.1]
  | value value rest =>
      simp only [fed, VarintResult.Meaning] at meaning ⊢
      exact decodeVarint_append meaning future

inductive VarintRead (σ : Type) where
  | more (state : σ)
  | value (number : Nat) (rest : Bytes)

def VarintRead.view {σ : Type} (view : σ → Varint) : VarintRead σ → VarintResult
  | .more state => .more (view state)
  | .value number rest => .value number rest

structure VarintReader (σ : Type) where
  start : σ
  feed : σ → Bytes → VarintRead σ
  view : σ → Varint

/-- A concrete parser-state interface used by stream types, push IDs,
SETTINGS fields and frame type/length headers. -/
structure VarintObligations {σ : Type} (reader : VarintReader σ) : Prop where
  start : reader.view reader.start = .first
  feed : ∀ state input, (reader.feed state input).view reader.view = (reader.view state).feed input

def varintReference : VarintReader Varint := ⟨.first, fun state input =>
  match state.feed input with
  | .more next => .more next
  | .value number rest => .value number rest, id⟩
theorem varintReference_meets : VarintObligations varintReference := by
  refine ⟨rfl, ?_⟩
  intro state input
  change VarintRead.view id (match state.feed input with
    | .more next => .more next
    | .value number rest => .value number rest) = state.feed input
  cases state.feed input <;> rfl

example : Varint.first.feed [0x40] = .more (.tail 0x40 []) := by decide
example : (Varint.tail 0x40 []).feed [0x25, 0xff] = .value 37 [0xff] := by decide
example : Varint.first.feed [0xc2, 0x19, 0x7c, 0x5e] =
    .more (.tail 0xc2 [0x19, 0x7c, 0x5e]) := by decide
example : (Varint.tail 0xc2 [0x19, 0x7c, 0x5e]).feed [0xff, 0x14, 0xe8, 0x8c, 0] =
    .value 151288809941952652 [0] := by decide
example : ¬ (Varint.tail 0x40 [0x25]).Valid := by decide

#print axioms Varint.feed_meaning
#print axioms Varint.feed_future
#print axioms Varint.retained
#print axioms varintReference_meets

end Streaming

end Http3Spec
