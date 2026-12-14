import HttpSemantics.Spec.Part
import Qpack.Spec.ProtoSpec
import WirePrelude
import WireVarint

section

/-!
# HTTP/3: stream types, frames, settings and error codes (RFC 9114)

## MUST and MUST NOT requirements

Stateful rules named below are in Http3ProtocolState; their public
Http3Spec names are unchanged.

Sections below are RFC 9114 unless another RFC is named. Sender predicates and
receiver checks are listed separately where the same requirement binds both.
The scope and exclusions below apply to this table; a name denotes the rule
that states the requirement.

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
| 4.3.1 | Without target authority, a scheme that does not require it forbids authority and Host. Target matching is an upper-layer obligation. | Target matching: not yet stated here. |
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
| 9 | Do not use an extension frame type that changes existing semantics before it is negotiated. | `CanSendExtensionFrame` |
| 6.2 | Abort reading an unknown stream type with H3_STREAM_CREATION_ERROR or a reserved code (SHOULD). | `UnknownStreamAbortCode` |
| 3.1, 3.2, 3.3, 4.1, 4.1.1, 4.2.1, 4.4, 4.6, 5.2, 6.1, 6.2, 6.2.3, 7.2.3, 10.5, 10.6, 10.9 | Recommendations (SHOULD) left to the endpoint, and MUST rules whose facts come from TLS, the URI layer, the cache or the content coding. | `TransportParamsRecommended`, `CriticalStreamsFirst`, `PushIdSequential`, `PushIdsLimited`, `RequestStopCodeRecommended`, `CancelCodeRecommended`, `CanUseResponse`, `AutomaticRetryRecommended`, `CanCloseTunnelSending`, `CloseAnnounced`, `GracefulCloseCodeRecommended`, `ReservedStreamResetCode`, `ClientCancelPushRecommended`, `PushAbortCodeRecommended`, `ClientConnectionOk`, `CanRequestOrigin`, `CanUsePushedResponse`, `CanStorePushedResponse`, `ZeroRttReplayOk`, `CanCompressContent`, `CookiesPassedOutside` |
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
| 7.2.4.2 | Reject 0-RTT when remembered settings (field section size and the two QPACK limits) cannot be established compatible, or when no SETTINGS frame could then obey the 0-RTT rules. | `rememberedCompatible`, `CanAcceptZeroRtt`, `ZeroRttSettingsOk` |
| 7.2.4.2 | Accepted 0-RTT forbids incompatible new settings; include every nondefault setting. | `CanSendControlFrame`, `ZeroRttSettingsOk` |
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

* The QPACK encoding of field sections, the QPACK encoder and decoder streams
  (stream types 0x02 and 0x03) and what the QPACK settings (0x01, 0x07) mean for
  compression: RFC 9204 defines them and gets its own spec. Here a field section is
  opaque bytes on the wire, and the receiving rules take QPACK's decompressed field
  list as an input (`FieldList`). The two QPACK stream types are recognized so they
  are not treated as unknown. The values of the two QPACK settings are kept
  (`SettingsValues`), because the 0-RTT rules of §7.2.4.2 cover every setting.
* RFC 9110 rules that RFC 9114 does not tie to an HTTP/3 error or wire rule: what
  methods, status codes and fields mean; which fields may appear in a trailer
  section (RFC 9110 §6.5.1 lets a recipient discard or keep such fields, with no
  error); DATA on a response defined as having no content (RFC 9110 §6.4.1; §4.1.2
  makes only the Content-Length mismatch malformed); more than one Host field (RFC
  9110 §7.2 answers it with a 400 status, not an HTTP/3 error). The joining of
  cookie field lines (§4.2.1) applies when fields are passed to a context other
  than HTTP/2 or HTTP/3, not to the HTTP/3 wire; it is stated for that hand-over
  (`CookiesPassedOutside`).
* Rules for intermediaries only: not forwarding a malformed message (§4.1.2),
  removing connection-specific fields when translating from HTTP/1.x (§4.2),
  omitting :authority for a method-specific form and creating Host when translating
  to HTTP/1.1 (§4.3.1), and the CONNECT proxy's handling of its TCP connection
  (§4.4). They bind an endpoint only in its dealings with another protocol, not on
  the HTTP/3 connection. The HTTP/3 side of CONNECT (request form, frames after
  completion, H3_CONNECT_ERROR) is covered.
* How a certificate is verified (RFC 9110 §4.3.4), how a cache decides what it may
  store (RFC 9111), how replay is mitigated (RFC 8470) and how content is compressed:
  TLS, the HTTP cache and the content coding do these. The HTTP/3 rules that depend
  on their results are stated over those results as given facts: the client's
  certificate and host-indication rules (§3.1, §3.2: `ClientConnectionOk`), using a
  connection for an origin (§3.1.2, §3.3: `CanRequestOrigin`), using and storing a
  pushed response (§4.6: `CanUsePushedResponse`, `CanStorePushedResponse`), replay
  mitigation with 0-RTT (§10.9: `ZeroRttReplayOk`) and compression of mixed content
  (§10.6: `CanCompressContent`). The server's rule that it pushes only for an
  authority it serves is covered, and so is the client's rule that a pushed response
  to a request that is not cacheable, not known to be safe or indicates request
  content "MUST NOT be used" (`pushUnusable`, `CanAcceptPush`).
* What a particular extension defines (§9): this spec describes a stack with no
  extensions negotiated, so every unknown type is ignored as §9 requires. The rule
  that an extension changing existing protocol elements is negotiated before use is
  stated for stream types and frame types (`CanOpenUnknownStream`,
  `CanSendExtensionFrame`).
* QUIC itself (RFC 9000): stream IDs are used only for their initiator and direction
  bits (RFC 9000 §2.1), and the one transport-parameter rule of §6.2 is stated.
* SHOULD-level scheduling advice, including "in a reasonable amount of time"
  (RFC 9114 §4.6), does not impose an unconditional deadline. Mandatory startup timing is
  covered by `SettingsWithoutPeerData`: every execution sends SETTINGS at its first
  transport send opportunity, including executions without received peer data.
  The request closure dependency rule is stated by `RequestClosureIndependent`.
  SHOULD rules that name an error code for a received fault appear as permitted
  (`may`) outcomes; SHOULD rules on the endpoint's own choices (codes it sends,
  transport parameters, push IDs, GOAWAY before closing) are stated as the
  recommendation predicates of the state rules, apart from the MUST rules.
* Resource limits and H3_EXCESSIVE_LOAD (§10.5): Section 10 gives no wire rule, and
  the error code is listed in `H3Error`.
-/

namespace Http3Spec

/- RFC 9114 §6.2, verbatim:

   Each endpoint needs to create at least one unidirectional stream for
   the HTTP control stream.  QPACK requires two additional
   unidirectional streams, and other extensions might require further
   streams.  Therefore, the transport parameters sent by both clients
   and servers MUST allow the peer to create at least three
   unidirectional streams.  These transport parameters SHOULD also
   provide at least 1,024 bytes of flow-control credit to each
   unidirectional stream.

   Note that an endpoint is not required to grant additional credits to
   create more unidirectional streams if its peer consumes all the
   initial credits before creating the critical unidirectional streams.
   Endpoints SHOULD create the HTTP control stream as well as the
   unidirectional streams required by mandatory extensions (such as the
   QPACK encoder and decoder streams) first, and then create additional
   streams as allowed by their peer.

   If the stream header indicates a stream type that is not supported by
   the recipient, the remainder of the stream cannot be consumed as the
   semantics are unknown.  Recipients of unknown stream types MUST
   either abort reading of the stream or discard incoming data without
   further processing.  If reading is aborted, the recipient SHOULD use
   the H3_STREAM_CREATION_ERROR error code or a reserved error code
   (Section 8.1).  The recipient MUST NOT consider unknown stream types
   to be a connection error of any kind.

   As certain stream types can affect connection state, a recipient
   SHOULD NOT discard data from incoming unidirectional streams prior to
   reading the stream type.

   Implementations MAY send stream types before knowing whether the peer
   supports them.  However, stream types that could modify the state or
   semantics of existing protocol components, including QPACK or other
   extensions, MUST NOT be sent until the peer is known to support them.

   A sender can close or reset a unidirectional stream unless otherwise
   specified.  A receiver MUST tolerate unidirectional streams being
   closed or reset prior to the reception of the unidirectional stream
   header.
-/

/- RFC 9114 §7.1, verbatim:

   All frames have the following format:

   HTTP/3 Frame Format {
     Type (i),
     Length (i),
     Frame Payload (..),
   }

                       Figure 3: HTTP/3 Frame Format

   A frame includes the following fields:

   Type:  A variable-length integer that identifies the frame type.

   Length:  A variable-length integer that describes the length in bytes
      of the Frame Payload.

   Frame Payload:  A payload, the semantics of which are determined by
      the Type field.

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- Bytes on the wire (§6.2, §7.1). -/
abbrev Bytes := List UInt8

/-! ## 1. Variable-length integers (RFC 9000 §16; used by RFC 9114 §6.2, §7.1, §7.2)

The integer is the shared one in `WireVarint` (`Wire.Varint`), which the QUIC
spec uses too. Its definitions there are the ones that were here;
`Http3VarintEquivalence` proves each equal or equivalent to its earlier text. -/

/- RFC 9000 §16, verbatim:

   QUIC packets and frames commonly use a variable-length encoding for
   non-negative integer values.  This encoding ensures that smaller
   integer values need fewer bytes to encode.

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.  Table 4
   summarizes the encoding properties.

          +======+========+=============+=======================+
          | 2MSB | Length | Usable Bits | Range                 |
          +======+========+=============+=======================+
          | 00   | 1      | 6           | 0-63                  |
          +------+--------+-------------+-----------------------+
          | 01   | 2      | 14          | 0-16383               |
          +------+--------+-------------+-----------------------+
          | 10   | 4      | 30          | 0-1073741823          |
          +------+--------+-------------+-----------------------+
          | 11   | 8      | 62          | 0-4611686018427387903 |
          +------+--------+-------------+-----------------------+

                   Table 4: Summary of Integer Encodings

   An example of a decoding algorithm and sample encodings are shown in
   Appendix A.1.

   Values do not need to be encoded on the minimum number of bytes
   necessary, with the sole exception of the Frame Type field; see
   Section 12.4.

   Versions (Section 15), packet numbers sent in the header
   (Section 17.1), and the length of connection IDs in long header
   packets (Section 17.2) are described using integers but do not use
   this encoding.
-/

/-- The largest value a variable-length integer can carry, 2^62 - 1 (RFC 9000 §16,
Table 4). -/
abbrev varintMax : Nat := Wire.Varint.max

/- RFC 9114 §7.1, verbatim:

7.1.  Frame Layout

   All frames have the following format:

   HTTP/3 Frame Format {
     Type (i),
     Length (i),
     Frame Payload (..),
   }

                       Figure 3: HTTP/3 Frame Format

   A frame includes the following fields:

   Type:  A variable-length integer that identifies the frame type.

   Length:  A variable-length integer that describes the length in bytes
      of the Frame Payload.

   Frame Payload:  A payload, the semantics of which are determined by
-/

/-- Decoding of a variable-length integer at the front of `bs` (RFC 9000 §16): the
length comes from the two most significant bits, and the value is the remaining
bits in network byte order. `none` means the bytes end before the integer does;
every complete byte string decodes, since all values in 0 to 2^62 - 1 are valid and
non-minimal encodings are permitted. Returns the value and the bytes after it. -/
abbrev decodeVarint (bs : Bytes) : Option (Nat × Bytes) := Wire.Varint.decode bs

/- RFC 9000 §16, verbatim:

   Values do not need to be encoded on the minimum number of bytes
   necessary, with the sole exception of the Frame Type field; see
   Section 12.4.
-/

/- RFC 9114 §7.1, verbatim:

7.1.  Frame Layout

   All frames have the following format:

   HTTP/3 Frame Format {
     Type (i),
     Length (i),
     Frame Payload (..),
   }

                       Figure 3: HTTP/3 Frame Format

   A frame includes the following fields:

   Type:  A variable-length integer that identifies the frame type.

   Length:  A variable-length integer that describes the length in bytes
      of the Frame Payload.

   Frame Payload:  A payload, the semantics of which are determined by
-/

/-- `VarintEncoding v bs`: `bs` is an encoding of `v` that RFC 9000 §16 permits. It has
length 2^k for some k < 4, the two most significant bits of its first byte are k,
and the other 8 * 2^k - 2 bits are `v` in network byte order. Any of the lengths
that fit `v` is allowed: "Values do not need to be encoded on the minimum number of
bytes necessary" (RFC 9000 §16; the one exception there, the QUIC frame type, is
not an HTTP/3 field). -/
abbrev VarintEncoding (v : Nat) (bs : Bytes) : Prop := Wire.Varint.Encodes v bs

/-! ## 2. Code points -/

/- RFC 9114 §6.2.3, verbatim:

   Stream types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored.  These streams have no semantics, and they can be
   sent when application-layer padding is desired.  They MAY also be
   sent on connections where no data is currently being transferred.
   Endpoints MUST NOT consider these streams to have any meaning upon
   receipt.

   The payload and length of the stream are selected in any manner the
   sending implementation chooses.  When sending a reserved stream type,
   the implementation MAY either terminate the stream cleanly or reset
   it.  When resetting the stream, either the H3_NO_ERROR error code or
   a reserved error code (Section 8.1) SHOULD be used.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored (Section 9).  These frames have no semantics, and
   they MAY be sent on any stream where frames are allowed to be sent.
   This enables their use for application-layer padding.  Endpoints MUST
   NOT consider these frames to have any meaning upon receipt.

   The payload and length of the frames are selected in any manner the
   implementation chooses.

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   The following settings are defined in HTTP/3:

   SETTINGS_MAX_FIELD_SECTION_SIZE (0x06):  The default value is
      unlimited.  See Section 4.2.2 for usage.

   Setting identifiers of the format 0x1f * N + 0x21 for non-negative
   integer values of N are reserved to exercise the requirement that
   unknown identifiers be ignored.  Such settings have no defined
   meaning.  Endpoints SHOULD include at least one such setting in their
   SETTINGS frame.  Endpoints MUST NOT consider such settings to have
   any meaning upon receipt.

   Because the setting has no defined meaning, the value of the setting
   can be any value the implementation selects.

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.

   Additional settings can be defined by extensions to HTTP/3; see
   Section 9 for more details.
-/

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The reserved code points 0x1f * N + 0x21 for N >= 0. They are reserved in the same
way for stream types (§6.2.3), frame types (§7.2.8), setting identifiers
(§7.2.4.1) and error codes (§8.1), "to exercise the requirement that unknown
[values] be ignored". They carry no meaning on receipt. -/
def isGrease (n : Nat) : Bool := 0x21 ≤ n && (n - 0x21) % 0x1f == 0

/-! Frame type codes (§7.2, §11.2.1 Table 2). -/
namespace FrameType
/- RFC 9114 §7.2.1, verbatim:

   DATA frames (type=0x00) convey arbitrary, variable-length sequences
   of bytes associated with HTTP request or response content.

   DATA frames MUST be associated with an HTTP request or response.  If
   a DATA frame is received on a control stream, the recipient MUST
   respond with a connection error of type H3_FRAME_UNEXPECTED.

   DATA Frame {
     Type (i) = 0x00,
     Length (i),
     Data (..),
   }

                            Figure 4: DATA Frame
-/

/-- DATA (§7.2.1). -/
def data : Nat := 0x00
/- RFC 9114 §7.2.2, verbatim:

   The HEADERS frame (type=0x01) is used to carry an HTTP field section
   that is encoded using QPACK.  See [QPACK] for more details.

   HEADERS Frame {
     Type (i) = 0x01,
     Length (i),
     Encoded Field Section (..),
   }

                          Figure 5: HEADERS Frame

   HEADERS frames can only be sent on request streams or push streams.
   If a HEADERS frame is received on a control stream, the recipient
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.
-/

/-- HEADERS (§7.2.2). -/
def headers : Nat := 0x01
/- RFC 9114 §7.2.3, verbatim:

   The CANCEL_PUSH frame (type=0x03) is used to request cancellation of
   a server push prior to the push stream being received.  The
   CANCEL_PUSH frame identifies a server push by push ID (see
   Section 4.6), encoded as a variable-length integer.

   When a client sends a CANCEL_PUSH frame, it is indicating that it
   does not wish to receive the promised resource.  The server SHOULD
   abort sending the resource, but the mechanism to do so depends on the
   state of the corresponding push stream.  If the server has not yet
   created a push stream, it does not create one.  If the push stream is
   open, the server SHOULD abruptly terminate that stream.  If the push
   stream has already ended, the server MAY still abruptly terminate the
   stream or MAY take no action.

   A server sends a CANCEL_PUSH frame to indicate that it will not be
   fulfilling a promise that was previously sent.  The client cannot
   expect the corresponding promise to be fulfilled, unless it has
   already received and processed the promised response.  Regardless of
   whether a push stream has been opened, a server SHOULD send a
   CANCEL_PUSH frame when it determines that promise will not be
   fulfilled.  If a stream has already been opened, the server can abort
   sending on the stream with an error code of H3_REQUEST_CANCELLED.

   Sending a CANCEL_PUSH frame has no direct effect on the state of
   existing push streams.  A client SHOULD NOT send a CANCEL_PUSH frame
   when it has already received a corresponding push stream.  A push
   stream could arrive after a client has sent a CANCEL_PUSH frame,
   because a server might not have processed the CANCEL_PUSH.  The
   client SHOULD abort reading the stream with an error code of
   H3_REQUEST_CANCELLED.

   A CANCEL_PUSH frame is sent on the control stream.  Receiving a
   CANCEL_PUSH frame on a stream other than the control stream MUST be
   treated as a connection error of type H3_FRAME_UNEXPECTED.

   CANCEL_PUSH Frame {
     Type (i) = 0x03,
     Length (i),
     Push ID (i),
   }

                        Figure 6: CANCEL_PUSH Frame

   The CANCEL_PUSH frame carries a push ID encoded as a variable-length
   integer.  The Push ID field identifies the server push that is being
   cancelled; see Section 4.6.  If a CANCEL_PUSH frame is received that
   references a push ID greater than currently allowed on the
   connection, this MUST be treated as a connection error of type
   H3_ID_ERROR.

   If the client receives a CANCEL_PUSH frame, that frame might identify
   a push ID that has not yet been mentioned by a PUSH_PROMISE frame due
   to reordering.  If a server receives a CANCEL_PUSH frame for a push
   ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST
   be treated as a connection error of type H3_ID_ERROR.
-/

/-- CANCEL_PUSH (§7.2.3). -/
def cancelPush : Nat := 0x03
/- RFC 9114 §7.2.4, verbatim:

   The SETTINGS frame (type=0x04) conveys configuration parameters that
   affect how endpoints communicate, such as preferences and constraints
   on peer behavior.  Individually, a SETTINGS parameter can also be
   referred to as a "setting"; the identifier and value of each setting
   parameter can be referred to as a "setting identifier" and a "setting
   value".

   SETTINGS frames always apply to an entire HTTP/3 connection, never a
   single stream.  A SETTINGS frame MUST be sent as the first frame of
   each control stream (see Section 6.2.1) by each peer, and it MUST NOT
   be sent subsequently.  If an endpoint receives a second SETTINGS
   frame on the control stream, the endpoint MUST respond with a
   connection error of type H3_FRAME_UNEXPECTED.

   SETTINGS frames MUST NOT be sent on any stream other than the control
   stream.  If an endpoint receives a SETTINGS frame on a different
   stream, the endpoint MUST respond with a connection error of type
   H3_FRAME_UNEXPECTED.

   SETTINGS parameters are not negotiated; they describe characteristics
   of the sending peer that can be used by the receiving peer.  However,
   a negotiation can be implied by the use of SETTINGS: each peer uses
   SETTINGS to advertise a set of supported values.  The definition of
   the setting would describe how each peer combines the two sets to
   conclude which choice will be used.  SETTINGS does not provide a
   mechanism to identify when the choice takes effect.

   Different values for the same parameter can be advertised by each
   peer.  For example, a client might be willing to consume a very large
   response field section, while servers are more cautious about request
   size.

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.

   The payload of a SETTINGS frame consists of zero or more parameters.
   Each parameter consists of a setting identifier and a value, both
   encoded as QUIC variable-length integers.

   Setting {
     Identifier (i),
     Value (i),
   }

   SETTINGS Frame {
     Type (i) = 0x04,
     Length (i),
     Setting (..) ...,
   }

                          Figure 7: SETTINGS Frame

   An implementation MUST ignore any parameter with an identifier it
   does not understand.
-/

/-- SETTINGS (§7.2.4). -/
def settings : Nat := 0x04
/- RFC 9114 §7.2.5, verbatim:

   The PUSH_PROMISE frame (type=0x05) is used to carry a promised
   request header section from server to client on a request stream.

   PUSH_PROMISE Frame {
     Type (i) = 0x05,
     Length (i),
     Push ID (i),
     Encoded Field Section (..),
   }

                        Figure 8: PUSH_PROMISE Frame

   The payload consists of:

   Push ID:  A variable-length integer that identifies the server push
      operation.  A push ID is used in push stream headers (Section 4.6)
      and CANCEL_PUSH frames.

   Encoded Field Section:  QPACK-encoded request header fields for the
      promised response.  See [QPACK] for more details.

   A server MUST NOT use a push ID that is larger than the client has
   provided in a MAX_PUSH_ID frame (Section 7.2.7).  A client MUST treat
   receipt of a PUSH_PROMISE frame that contains a larger push ID than
   the client has advertised as a connection error of H3_ID_ERROR.

   A server MAY use the same push ID in multiple PUSH_PROMISE frames.
   If so, the decompressed request header sets MUST contain the same
   fields in the same order, and both the name and the value in each
   field MUST be exact matches.  Clients SHOULD compare the request
   header sections for resources promised multiple times.  If a client
   receives a push ID that has already been promised and detects a
   mismatch, it MUST respond with a connection error of type
   H3_GENERAL_PROTOCOL_ERROR.  If the decompressed field sections match
   exactly, the client SHOULD associate the pushed content with each
   stream on which a PUSH_PROMISE frame was received.

   Allowing duplicate references to the same push ID is primarily to
   reduce duplication caused by concurrent requests.  A server SHOULD
   avoid reusing a push ID over a long period.  Clients are likely to
   consume server push responses and not retain them for reuse over
   time.  Clients that see a PUSH_PROMISE frame that uses a push ID that
   they have already consumed and discarded are forced to ignore the
   promise.

   If a PUSH_PROMISE frame is received on the control stream, the client
   MUST respond with a connection error of type H3_FRAME_UNEXPECTED.

   A client MUST NOT send a PUSH_PROMISE frame.  A server MUST treat the
   receipt of a PUSH_PROMISE frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   See Section 4.6 for a description of the overall server push
   mechanism.
-/

/-- PUSH_PROMISE (§7.2.5). -/
def pushPromise : Nat := 0x05
/- RFC 9114 §7.2.6, verbatim:

   The GOAWAY frame (type=0x07) is used to initiate graceful shutdown of
   an HTTP/3 connection by either endpoint.  GOAWAY allows an endpoint
   to stop accepting new requests or pushes while still finishing
   processing of previously received requests and pushes.  This enables
   administrative actions, like server maintenance.  GOAWAY by itself
   does not close a connection.

   GOAWAY Frame {
     Type (i) = 0x07,
     Length (i),
     Stream ID/Push ID (i),
   }

                           Figure 9: GOAWAY Frame

   The GOAWAY frame is always sent on the control stream.  In the
   server-to-client direction, it carries a QUIC stream ID for a client-
   initiated bidirectional stream encoded as a variable-length integer.
   A client MUST treat receipt of a GOAWAY frame containing a stream ID
   of any other type as a connection error of type H3_ID_ERROR.

   In the client-to-server direction, the GOAWAY frame carries a push ID
   encoded as a variable-length integer.

   The GOAWAY frame applies to the entire connection, not a specific
   stream.  A client MUST treat a GOAWAY frame on a stream other than
   the control stream as a connection error of type H3_FRAME_UNEXPECTED.

   See Section 5.2 for more information on the use of the GOAWAY frame.
-/

/-- GOAWAY (§7.2.6). -/
def goaway : Nat := 0x07
/- RFC 9114 §7.2.7, verbatim:

   The MAX_PUSH_ID frame (type=0x0d) is used by clients to control the
   number of server pushes that the server can initiate.  This sets the
   maximum value for a push ID that the server can use in PUSH_PROMISE
   and CANCEL_PUSH frames.  Consequently, this also limits the number of
   push streams that the server can initiate in addition to the limit
   maintained by the QUIC transport.

   The MAX_PUSH_ID frame is always sent on the control stream.  Receipt
   of a MAX_PUSH_ID frame on any other stream MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.

   A server MUST NOT send a MAX_PUSH_ID frame.  A client MUST treat the
   receipt of a MAX_PUSH_ID frame as a connection error of type
   H3_FRAME_UNEXPECTED.

   The maximum push ID is unset when an HTTP/3 connection is created,
   meaning that a server cannot push until it receives a MAX_PUSH_ID
   frame.  A client that wishes to manage the number of promised server
   pushes can increase the maximum push ID by sending MAX_PUSH_ID frames
   as the server fulfills or cancels server pushes.

   MAX_PUSH_ID Frame {
     Type (i) = 0x0d,
     Length (i),
     Push ID (i),
   }

                        Figure 10: MAX_PUSH_ID Frame

   The MAX_PUSH_ID frame carries a single variable-length integer that
   identifies the maximum value for a push ID that the server can use;
   see Section 4.6.  A MAX_PUSH_ID frame cannot reduce the maximum push
   ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than
   previously received MUST be treated as a connection error of type
   H3_ID_ERROR.
-/

/-- MAX_PUSH_ID (§7.2.7). -/
def maxPushId : Nat := 0x0d
end FrameType

/- RFC 9114 §7.2.8, verbatim:

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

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


end Http3Spec

end
