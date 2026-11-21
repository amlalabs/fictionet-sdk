import QpackProtoSpec
import WirePrelude
import WireVarint
import HttpSemantics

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
* SHOULD-level scheduling advice, including "in a reasonable amount of time" in
  §4.6, does not impose an unconditional deadline. Mandatory startup timing is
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

/-- RFC 9000 section 16: choosing a wider encoding never admits a value
outside the sixty-two-bit domain. -/
theorem varintEncoding_bound {v : Nat} {bs : Bytes} (h : VarintEncoding v bs) :
    v < 2 ^ 62 :=
  Wire.Varint.encodes_bound h

theorem varintEncoding_refuses {v : Nat} (large : 2 ^ 62 ≤ v) (bs : Bytes) :
    ¬ VarintEncoding v bs :=
  Wire.Varint.encodes_refuses large bs

/-- The sample decodings of RFC 9000 Appendix A.1. -/
example : decodeVarint [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] =
    some (151288809941952652, []) := by decide
example : decodeVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) := by decide
example : decodeVarint [0x7b, 0xbd] = some (15293, []) := by decide
example : decodeVarint [0x25] = some (37, []) := by decide
example : decodeVarint [0x40, 0x25] = some (37, []) := by decide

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

example : isGrease 0x21 = true ∧ isGrease 0x40 = true ∧ isGrease 0x3ffffffffffffffe = true ∧
    isGrease 0x22 = false := by decide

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

/-! Unidirectional stream type codes (§6.2, §11.2.4 Table 5; RFC 9204 §4.2). -/
namespace StreamType
/- RFC 9114 §6.2.1, verbatim:

   A control stream is indicated by a stream type of 0x00.  Data on this
   stream consists of HTTP/3 frames, as defined in Section 7.2.

   Each side MUST initiate a single control stream at the beginning of
   the connection and send its SETTINGS frame as the first frame on this
   stream.  If the first frame of the control stream is any other frame
   type, this MUST be treated as a connection error of type
   H3_MISSING_SETTINGS.  Only one control stream per peer is permitted;
   receipt of a second stream claiming to be a control stream MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.  The
   sender MUST NOT close the control stream, and the receiver MUST NOT
   request that the sender close the control stream.  If either control
   stream is closed at any point, this MUST be treated as a connection
   error of type H3_CLOSED_CRITICAL_STREAM.  Connection errors are
   described in Section 8.

   Because the contents of the control stream are used to manage the
   behavior of other streams, endpoints SHOULD provide enough flow-
   control credit to keep the peer's control stream from becoming
   blocked.

   A pair of unidirectional streams is used rather than a single
   bidirectional stream.  This allows either peer to send data as soon
   as it is able.  Depending on whether 0-RTT is available on the QUIC
   connection, either client or server might be able to send stream data
   first.
-/

/-- Control stream (§6.2.1), sent by both endpoints. -/
def control : Nat := 0x00
/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/-- Push stream (§6.2.2), sent only by servers. -/
def push : Nat := 0x01
/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

/-- QPACK encoder stream (RFC 9204 §4.2). -/
def qpackEncoder : Nat := 0x02
/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

/-- QPACK decoder stream (RFC 9204 §4.2). -/
def qpackDecoder : Nat := 0x03
end StreamType

/-! Setting identifiers (§7.2.4.1, §11.2.2 Table 3). -/
namespace SettingId
/- RFC 9114 §7.2.4.1, verbatim:

   SETTINGS_MAX_FIELD_SECTION_SIZE (0x06):  The default value is
      unlimited.  See Section 4.2.2 for usage.
-/

/-- SETTINGS_MAX_FIELD_SECTION_SIZE; "The default value is unlimited" (§7.2.4.1). -/
def maxFieldSectionSize : Nat := 0x06
/- RFC 9204 §5, verbatim:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.
-/

/-- SETTINGS_QPACK_MAX_TABLE_CAPACITY; "The default value is zero" (RFC 9204 §5). -/
abbrev qpackMaxTableCapacity : Nat := 0x01
/- RFC 9204 §5, verbatim:

   SETTINGS_QPACK_MAX_TABLE_CAPACITY (0x01):  The default value is zero.
      See Section 3.2 for usage.  This is the equivalent of the
      SETTINGS_HEADER_TABLE_SIZE from HTTP/2.
-/

/-- SETTINGS_QPACK_BLOCKED_STREAMS; "The default value is zero" (RFC 9204 §5). -/
abbrev qpackBlockedStreams : Nat := 0x07
end SettingId

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.
-/

/-- Setting identifiers "defined in [HTTP/2] where there is no corresponding HTTP/3
setting": 0x02 (ENABLE_PUSH), 0x03 (MAX_CONCURRENT_STREAMS), 0x04
(INITIAL_WINDOW_SIZE), 0x05 (MAX_FRAME_SIZE) (§7.2.4.1, §11.2.2 Table 3, Appendix
A.3). "These reserved settings MUST NOT be sent, and their receipt MUST be treated
as a connection error of type H3_SETTINGS_ERROR" (§7.2.4.1). -/
def isReservedH2Setting (id : Nat) : Bool := id == 0x02 || id == 0x03 || id == 0x04 || id == 0x05

/- RFC 9114 §11.2.2, verbatim:

   This document establishes a registry for HTTP/3 settings.  The
   "HTTP/3 Settings" registry governs a 62-bit space.  This registry
   follows the QUIC registry policy; see Section 11.2.  Permanent
   registrations in this registry are assigned using the Specification
   Required policy ([RFC8126]), except for values between 0x00 and 0x3f
   (in hexadecimal; inclusive), which are assigned using Standards
   Action or IESG Approval as defined in Sections 4.9 and 4.10 of
   [RFC8126].

   While this registry is separate from the "HTTP/2 Settings" registry
   defined in [HTTP/2], it is preferable that the assignments parallel
   each other.  If an entry is present in only one registry, every
   effort SHOULD be made to avoid assigning the corresponding value to
   an unrelated operation.  Expert reviewers MAY reject unrelated
   registrations that would conflict with the same value in the
   corresponding registry.

   In addition to common fields as described in Section 11.2, permanent
   registrations in this registry MUST include the following fields:

   Setting Name:  A symbolic name for the setting.  Specifying a setting
      name is optional.

   Default:  The value of the setting unless otherwise indicated.  A
      default SHOULD be the most restrictive possible value.

   The entries in Table 3 are registered by this document.

     +========================+=======+=================+===========+
     | Setting Name           | Value | Specification   | Default   |
     +========================+=======+=================+===========+
     | Reserved               |  0x00 | This document   | N/A       |
     +------------------------+-------+-----------------+-----------+
     | Reserved               |  0x02 | This document   | N/A       |
     +------------------------+-------+-----------------+-----------+
     | Reserved               |  0x03 | This document   | N/A       |
     +------------------------+-------+-----------------+-----------+
     | Reserved               |  0x04 | This document   | N/A       |
     +------------------------+-------+-----------------+-----------+
     | Reserved               |  0x05 | This document   | N/A       |
     +------------------------+-------+-----------------+-----------+
     | MAX_FIELD_SECTION_SIZE |  0x06 | Section 7.2.4.1 | Unlimited |
     +------------------------+-------+-----------------+-----------+

                     Table 3: Initial HTTP/3 Settings

   For formatting reasons, setting names can be abbreviated by removing
   the 'SETTINGS_' prefix.

   Each code of the format 0x1f * N + 0x21 for non-negative integer
   values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe)
   MUST NOT be assigned by IANA and MUST NOT appear in the listing of
   assigned values.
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

/-- Identifier 0x00 is listed "Reserved" in §11.2.2 Table 3, but is not a setting
defined by HTTP/2. The rejection rule of §7.2.4.1 therefore does not apply.
Like other unknown identifiers, it MUST be ignored (§7.2.4). -/
def isTableReservedSetting (id : Nat) : Bool := id == 0x00

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/-- Which endpoint the receiver or sender is (§6.1, §6.2.2). -/
inductive Role where
  | client
  | server
  deriving DecidableEq, Repr

/-! ## 3. Error codes (§8, §8.1, §11.2.3 Table 4) -/

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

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

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/- RFC 9114 §11.2.3, verbatim:

   Registrations for error codes are required to include a description
   of the error code.  An expert reviewer is advised to examine new
   registrations for possible duplication with existing error codes.
   Use of existing registrations is to be encouraged, but not mandated.
   Use of values that are registered in the "HTTP/2 Error Code" registry
   is discouraged, and expert reviewers MAY reject such registrations.

   In addition to common fields as described in Section 11.2, this
   registry includes two additional fields.  Permanent registrations in
   this registry MUST include the following field:

   Each code of the format 0x1f * N + 0x21 for non-negative integer
   values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe)
   MUST NOT be assigned by IANA and MUST NOT appear in the listing of
   assigned values.
-/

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

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- All error codes, in code order (§8.1). -/
def H3Error.all : List H3Error :=
  [.noError, .generalProtocolError, .internalError, .streamCreationError,
   .closedCriticalStream, .frameUnexpected, .frameError, .excessiveLoad, .idError,
   .settingsError, .missingSettings, .requestRejected, .requestCancelled,
   .requestIncomplete, .messageError, .connectError, .versionFallback]

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The error code a wire value names, if it is one this document defines (§8.1). The
reserved codes 0x1f * N + 0x21 are not defined codes (§8.1). -/
def knownErrorCode (n : Nat) : Option H3Error := H3Error.all.find? (fun e => e.code == n)

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The meaning of a received error code taken alone. "... receipt of an unknown error
code MUST be treated as equivalent to H3_NO_ERROR" (§8). The context rule is in
`codeMeanings`. -/
def interpretErrorCode (n : Nat) : H3Error :=
  match knownErrorCode n with
  | some e => e
  | none => .noError

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/- RFC 9114 §6.2.1, verbatim:

   A control stream is indicated by a stream type of 0x00.  Data on this
   stream consists of HTTP/3 frames, as defined in Section 7.2.

   Each side MUST initiate a single control stream at the beginning of
   the connection and send its SETTINGS frame as the first frame on this
   stream.  If the first frame of the control stream is any other frame
   type, this MUST be treated as a connection error of type
   H3_MISSING_SETTINGS.  Only one control stream per peer is permitted;
   receipt of a second stream claiming to be a control stream MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.  The
   sender MUST NOT close the control stream, and the receiver MUST NOT
   request that the sender close the control stream.  If either control
   stream is closed at any point, this MUST be treated as a connection
   error of type H3_CLOSED_CRITICAL_STREAM.  Connection errors are
   described in Section 8.

   Because the contents of the control stream are used to manage the
   behavior of other streams, endpoints SHOULD provide enough flow-
   control credit to keep the peer's control stream from becoming
   blocked.

   A pair of unidirectional streams is used rather than a single
   bidirectional stream.  This allows either peer to send data as soon
   as it is able.  Depending on whether 0-RTT is available on the QUIC
   connection, either client or server might be able to send stream data
   first.
-/

/- RFC 9204 §4.2, verbatim:

   QPACK defines two unidirectional stream types:

   *  An encoder stream is a unidirectional stream of type 0x02.  It
      carries an unframed sequence of encoder instructions from encoder
      to decoder.

   *  A decoder stream is a unidirectional stream of type 0x03.  It
      carries an unframed sequence of decoder instructions from decoder
      to encoder.

   HTTP/3 endpoints contain a QPACK encoder and decoder.  Each endpoint
   MUST initiate, at most, one encoder stream and, at most, one decoder
   stream.  Receipt of a second instance of either stream type MUST be
   treated as a connection error of type H3_STREAM_CREATION_ERROR.

   The sender MUST NOT close either of these streams, and the receiver
   MUST NOT request that the sender close either of these streams.
   Closure of either unidirectional stream type MUST be treated as a
   connection error of type H3_CLOSED_CRITICAL_STREAM.

   An endpoint MAY avoid creating an encoder stream if it will not be
   used (for example, if its encoder does not wish to use the dynamic
   table or if the maximum size of the dynamic table permitted by the
   peer is zero).

   An endpoint MAY avoid creating a decoder stream if its decoder sets
   the maximum capacity of the dynamic table to zero.

   An endpoint MUST allow its peer to create an encoder stream and a
   decoder stream even if the connection's settings prevent their use.
-/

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

/- RFC 9114 §8.1, verbatim:

   The following error codes are defined for use when abruptly
   terminating streams, aborting reading of streams, or immediately
   closing HTTP/3 connections.
-/

/-- Where an endpoint receives or sends an HTTP/3 error code (§8, §8.1: codes are used
"when abruptly terminating streams, aborting reading of streams, or immediately
closing HTTP/3 connections"): in a CONNECTION_CLOSE frame (RFC 9000 §19.19), on a
RESET_STREAM (RFC 9000 §19.4) or on a STOP_SENDING (RFC 9000 §19.5) for a stream. -/
inductive CodeSite where
  | connClose
  | resetStream (k : AbortStream)
  | stopSending (k : AbortStream)
  deriving DecidableEq, Repr

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/-- Whether a site is an abort of a request stream, in either direction (§8, §6.1). -/
def CodeSite.onRequest : CodeSite → Bool
  | .resetStream .request | .stopSending .request => true
  | _ => false

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/-- Whether a site is an abort of a request or push stream (§8, §6.1, §6.2.2). -/
def CodeSite.onMessage : CodeSite → Bool
  | .resetStream .request | .stopSending .request
  | .resetStream .push | .stopSending .push => true
  | _ => false

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/- RFC 9114 §8.1, verbatim:

   H3_REQUEST_INCOMPLETE (0x010d):  The client's stream terminated
      without containing a fully formed request.
-/

/- RFC 9114 §8.1, verbatim:

   H3_VERSION_FALLBACK (0x0110):  The requested operation cannot be
      served over HTTP/3.  The peer should retry over HTTP/1.1.
-/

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

/- RFC 9114 §4.1, verbatim:

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.
-/

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

/- RFC 9114 §4.4, verbatim:

   A TCP connection error is signaled by abruptly terminating the
   stream.  A proxy treats any error in the TCP connection, which
   includes receiving a TCP segment with the RST bit set, as a stream
   error of type H3_CONNECT_ERROR.
-/

/- RFC 9114 §8, verbatim:

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.
-/

/- RFC 9114 §8.1, verbatim:

   H3_NO_ERROR (0x0100):  No error.  This is used when the connection or
      stream needs to be closed, but there is no error to signal.
-/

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

/- RFC 9114 §8, verbatim:

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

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
(§8): the meaning of the code does not undo the reset or the close.

The optional CONNECT context is absent when the caller has no request
metadata. A known non-CONNECT request cannot give H3_CONNECT_ERROR its TCP
tunnel meaning. Stateful HTTP/3 receivers supply their actual method. -/
def codeMeanings (role : Role) (site : CodeSite) (askedRejected : Bool) (n : Nat)
    (connectRequest : Option Bool := none) :
    List H3Error :=
  match knownErrorCode n with
  | none => [.noError]
  | some e =>
    if e = .connectError ∧ connectRequest = some false then [.noError]
    else if unexpectedCode role site askedRejected e then [.noError]
    else if expectedCode role site askedRejected e then [e]
    else [.noError]

/- RFC 9114 §4.1.1, verbatim:

   When the server cancels a request without performing any application
   processing, the request is considered "rejected".  The server SHOULD
   abort its response stream with the error code H3_REQUEST_REJECTED.
   In this context, "processed" means that some data from the stream was
   passed to some higher layer of software that might have taken some
   action as a result.  The client can treat requests rejected by the
   server as though they had never been sent at all, thereby allowing
   them to be retried later.
-/

/- RFC 9114 §4.1.1, verbatim:

   Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
   that were partially or fully processed.  When a server abandons a
   response after partial processing, it SHOULD abort its response
   stream with the error code H3_REQUEST_CANCELLED.
-/

/- RFC 9114 §4.1.1, verbatim:

   Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel
   requests.  Upon receipt of this error code, a server MAY abruptly
   terminate the response using the error code H3_REQUEST_REJECTED if no
   processing was performed.  Clients MUST NOT use the
   H3_REQUEST_REJECTED error code, except when a server has requested
   closure of the request stream with this error code.
-/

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

/- RFC 9114 §6.2.3, verbatim:

   The payload and length of the stream are selected in any manner the
   sending implementation chooses.  When sending a reserved stream type,
   the implementation MAY either terminate the stream cleanly or reset
   it.  When resetting the stream, either the H3_NO_ERROR error code or
   a reserved error code (Section 8.1) SHOULD be used.
-/

/- RFC 9114 §8.1, verbatim:

   Error codes of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   error codes be treated as equivalent to H3_NO_ERROR (Section 9).
   Implementations SHOULD select an error code from this space with some
   probability when they would have sent H3_NO_ERROR.
-/

/-- The codes an endpoint may put on the wire when it means H3_NO_ERROR: 0x0100 itself
or a reserved code, which "Implementations SHOULD select ... with some probability
when they would have sent H3_NO_ERROR" (§8.1). -/
def NoErrorCodeChoice (n : Nat) : Prop := n = H3Error.noError.code ∨ (isGrease n = true ∧ n ≤ varintMax)

/-! ## 4. Frames (§7.1, §7.2) -/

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

/-- One SETTINGS parameter: an identifier and a value, both variable-length integers
(§7.2.4). -/
structure Setting where
  id : Nat
  value : Nat
  deriving DecidableEq, Repr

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

/-- A frame as split from a stream: its Type and its Frame Payload, whose length was
given by the Length field (§7.1, Figure 3). -/
structure RawFrame where
  type : Nat
  payload : Bytes
  deriving DecidableEq, Repr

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

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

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

/- RFC 9114 §7.1, verbatim:

   When a stream terminates cleanly, if the last frame on the stream was
   truncated, this MUST be treated as a connection error of type
   H3_FRAME_ERROR.  Streams that terminate abruptly may be reset at any
   point in a frame.
-/

/-- The frames of a stream's frame bytes and the trailing partial frame, if any (§7.1).
"When a stream terminates cleanly, if the last frame on the stream was truncated,
this MUST be treated as a connection error of type H3_FRAME_ERROR" (§7.1): that is
the case where the second component is not empty at a clean end. -/
def splitFrames (bs : Bytes) : List RawFrame × Bytes := splitFramesAux bs.length bs

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/-- Decoding a payload that must be exactly one variable-length integer (CANCEL_PUSH
§7.2.3, GOAWAY §7.2.6, MAX_PUSH_ID §7.2.7). "A frame payload that contains
additional bytes after the identified fields or a frame payload that terminates
before the end of the identified fields MUST be treated as a connection error of
type H3_FRAME_ERROR" (§7.1). -/
def exactlyOneVarint (p : Bytes) : Option Nat :=
  match decodeVarint p with
  | some (v, []) => some v
  | _ => none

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

/-- See `settingsParamsAux` (§7.1, §7.2.4). -/
def settingsParams (p : Bytes) : List Setting × Bool := settingsParamsAux p.length p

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

/-- Whether a list has a repeated element, for duplicate identifiers (§7.2.4). -/
def hasDup : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDup xs

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- Where an error applies (§8): a stream error resets or aborts one stream, a
connection error closes the connection. -/
inductive Err where
  | conn (e : H3Error)
  | stream (e : H3Error)
  deriving DecidableEq, Repr

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- Whether an error is a connection error (§8). -/
def Err.isConn : Err → Bool
  | .conn _ => true
  | .stream _ => false

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- An error when a protocol condition holds (§8). -/
def errIf (b : Bool) (e : Err) : List Err := if b then [e] else []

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

/- RFC 9114 §8, verbatim:

   When a stream cannot be completed successfully, QUIC allows the
   application to abruptly terminate (reset) that stream and communicate
   a reason; see Section 2.4 of [QUIC-TRANSPORT].  This is referred to
   as a "stream error".  An HTTP/3 implementation can decide to close a
   QUIC stream and communicate the type of error.  Wire encodings of
   error codes are defined in Section 8.1.  Stream errors are distinct
   from HTTP status codes that indicate error conditions.  Stream errors
   indicate that the sender did not transfer or consume the full request
   or response, while HTTP status codes indicate the result of a request
   that was successfully received.

   If an entire connection needs to be terminated, QUIC similarly
   provides mechanisms to communicate a reason; see Section 5.3 of
   [QUIC-TRANSPORT].  This is referred to as a "connection error".
   Similar to stream errors, an HTTP/3 implementation can terminate a
   QUIC connection and communicate the reason using an error code from
   Section 8.1.

   Although the reasons for closing streams and connections are called
   "errors", these actions do not necessarily indicate a problem with
   the connection or either implementation.  For example, a stream can
   be reset if the requested resource is no longer needed.

   An endpoint MAY choose to treat a stream error as a connection error
   under certain circumstances, closing the entire connection in
   response to a condition on a single stream.  Implementations need to
   consider the impact on outstanding requests before making this
   choice.

   Because new error codes can be defined without negotiation (see
   Section 9), use of an error code in an unexpected context or receipt
   of an unknown error code MUST be treated as equivalent to
   H3_NO_ERROR.  However, closing a stream can have other effects
   regardless of the error code; for example, see Section 4.1.
-/

/-- The result of checking one frame's payload by its type alone: its decoded meaning
when its layout is valid, the errors required (`must`) and the errors permitted
(`may`) (§7.1, §7.2, §8). -/
structure PayloadCheck where
  frame : Option Frame
  must : List Err := []
  may : List Err := []
  deriving DecidableEq, Repr

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/- RFC 9114 §7.2.4, verbatim:

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types of the format 0x1f * N + 0x21 for non-negative integer
   values of N are reserved to exercise the requirement that unknown
   types be ignored (Section 9).  These frames have no semantics, and
   they MAY be sent on any stream where frames are allowed to be sent.
   This enables their use for application-layer padding.  Endpoints MUST
   NOT consider these frames to have any meaning upon receipt.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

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

/- RFC 9114 §7.2.4.2, verbatim:

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.
-/

/- RFC 9204 §5, verbatim:

   QPACK defines two settings for the HTTP/3 SETTINGS frame:
-/

/-- The settings this spec understands, as the receiver applies them. "All settings
begin at an initial value" (§7.2.4.2); SETTINGS_MAX_FIELD_SECTION_SIZE defaults to
unlimited (`none`) (§7.2.4.1). The two QPACK settings are HTTP/3 settings as well
("QPACK defines two settings for the HTTP/3 SETTINGS frame", RFC 9204 §5), each with
default zero. What they mean for field compression is in the QPACK spec; their
values are here because the 0-RTT rules of §7.2.4.2 cover every setting. -/
structure SettingsValues where
  maxFieldSectionSize : Option Nat := none
  qpackMaxTableCapacity : Nat := 0
  qpackBlockedStreams : Nat := 0
  deriving DecidableEq, Repr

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

/-- The value of identifier `id` in a parameter list, if present. A list with a repeated
identifier is only accepted by a receiver that chose not to reject it (§7.2.4); this
takes the first occurrence. -/
def lookupSetting (ps : List Setting) (id : Nat) : Option Nat :=
  (ps.find? (fun s => s.id == id)).map (·.value)

/- RFC 9114 §7.2.4, verbatim:

   An implementation MUST ignore any parameter with an identifier it
   does not understand.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers of the format 0x1f * N + 0x21 for non-negative
   integer values of N are reserved to exercise the requirement that
   unknown identifiers be ignored.  Such settings have no defined
   meaning.  Endpoints SHOULD include at least one such setting in their
   SETTINGS frame.  Endpoints MUST NOT consider such settings to have
   any meaning upon receipt.
-/

/- RFC 9114 §7.2.4.2, verbatim:

   All settings begin at an initial value.  Each endpoint SHOULD use
   these initial values to send messages before the peer's SETTINGS
   frame has arrived, as packets carrying the settings can be lost or
   delayed.  When the SETTINGS frame arrives, any settings are changed
   to their new values.
-/

/- RFC 9114 §9, verbatim:

   Implementations MUST ignore unknown or unsupported values in all
   extensible protocol elements.  Implementations MUST discard data or
   abort reading on unidirectional streams that have unknown or
   unsupported types.  This means that any of these extension points can
   be safely used by extensions without prior arrangement or
   negotiation.  However, where a known frame type is required to be in
   a specific location, such as the SETTINGS frame as the first frame of
   the control stream (see Section 6.2.1), an unknown frame type does
   not satisfy that requirement and SHOULD be treated as an error.
-/

/-- Applying a received SETTINGS frame: "When the SETTINGS frame arrives, any settings
are changed to their new values" (§7.2.4.2), a setting absent from the frame keeps
its default, and "An implementation MUST ignore any parameter with an identifier it
does not understand" (§7.2.4), which includes the reserved identifiers 0x1f * N +
0x21 (§7.2.4.1). -/
def SettingsValues.ofParams (ps : List Setting) : SettingsValues :=
  { maxFieldSectionSize := lookupSetting ps SettingId.maxFieldSectionSize
    qpackMaxTableCapacity := (lookupSetting ps SettingId.qpackMaxTableCapacity).getD 0
    qpackBlockedStreams := (lookupSetting ps SettingId.qpackBlockedStreams).getD 0 }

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

/-- A decompressed field list: (name, value) pairs in order, as QPACK yields them
(§7.2.2, §7.2.5). This must be the actual decompression of the accompanying encoded
field section; a caller cannot substitute unrelated fields. QPACK conformance is
the RFC 9204 boundary, not a second choice of HTTP/3 meaning. -/
abbrev FieldList := List (Bytes × Bytes)

/-- Byte-preserving projection into the shared HTTP meaning. QPACK metadata
(the N bit) stays with its `Qpack.FieldLine`; HTTP grammar sees these octets. -/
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

/- RFC 9114 §4.2.2, verbatim:

   An HTTP/3 implementation MAY impose a limit on the maximum size of
   the message header it will accept on an individual HTTP message.  A
   server that receives a larger header section than it is willing to
   handle can send an HTTP 431 (Request Header Fields Too Large) status
   code ([RFC6585]).  A client can discard responses that it cannot
   process.  The size of a field list is calculated based on the
   uncompressed size of fields, including the length of the name and
   value in bytes plus an overhead of 32 bytes for each field.
-/

/- RFC 9114 §4.2.2, verbatim:

   If an implementation wishes to advise its peer of this limit, it can
   be conveyed as a number of bytes in the
   SETTINGS_MAX_FIELD_SECTION_SIZE parameter.  An implementation that
   has received this parameter SHOULD NOT send an HTTP message header
   that exceeds the indicated size, as the peer will likely refuse to
   process it.  However, an HTTP message can traverse one or more
   intermediaries before reaching the origin server; see Section 3.7 of
   [HTTP].  Because this limit is applied separately by each
   implementation that processes the message, messages below this limit
   are not guaranteed to be accepted.
-/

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

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/-- The bytes of an ASCII string for field syntax (§4.2, §4.3; literals are ASCII). -/
abbrev lit := Qpack.ascii

/-- DIGIT (RFC 5234 Appendix B.1). -/
def isDigit (b : UInt8) : Bool := HttpSemantics.digit (semanticsByte b)

/-- ALPHA (RFC 5234 Appendix B.1). -/
def isAlpha (b : UInt8) : Bool := HttpSemantics.alpha (semanticsByte b)

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/-- An uppercase ASCII letter (§4.2). -/
def isUpper (b : UInt8) : Bool := HttpSemantics.upper (semanticsByte b)

/- RFC 3986 §2.1, verbatim:

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/

/-- HEXDIG (RFC 5234 Appendix B.1; case-insensitive as RFC 3986 §2.1 says). -/
def isHexDig (b : UInt8) : Bool := HttpSemantics.hexdig (semanticsByte b)

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- ASCII lowercase of one byte (§4.2; RFC 9110 §5.6.2). -/
def toLowerAscii (b : UInt8) : UInt8 := protocolByte (HttpSemantics.lowerByte (semanticsByte b))

/- RFC 3986 §3.1, verbatim:

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.

   When presented with a URI that violates one or more scheme-specific
   restrictions, the scheme-specific resolution process should flag the
   reference as an error rather than ignore the unused parts; doing so
   reduces the number of equivalent URIs and helps detect abuses of the
   generic syntax, which might indicate that the URI has been
   constructed to mislead the user (Section 7.6).
-/

/- RFC 9110 §10.1.4, verbatim:

   The "TE" header field describes capabilities of the client with
   regard to transfer codings and trailer sections.

   As described in Section 6.5, a TE field with a "trailers" member sent
   in a request indicates that the client will not discard trailer
   fields.

   TE is also used within HTTP/1.1 to advise servers about which
   transfer codings the client is able to accept in a response.  As of
   publication, only HTTP/1.1 uses transfer codings (see Section 7 of
   [HTTP/1.1]).

   The TE field value is a list of members, with each member (aside from
   "trailers") consisting of a transfer coding name token with an
   optional weight indicating the client's relative preference for that
   transfer coding (Section 12.4.2) and optional parameters for that
   transfer coding.

     TE                 = #t-codings
     t-codings          = "trailers" / ( transfer-coding [ weight ] )
     transfer-coding    = token *( OWS ";" OWS transfer-parameter )
     transfer-parameter = token BWS "=" BWS ( token / quoted-string )

   A sender of TE MUST also send a "TE" connection option within the
   Connection header field (Section 7.6.1) to inform intermediaries not
   to forward this field.
-/

/-- ASCII lowercase of a byte string, for the case-insensitive comparisons of schemes
(RFC 3986 §3.1) and of the TE value (RFC 9110 §10.1.4, §5.6.2: tokens compare
case-insensitively here). -/
def lower (bs : Bytes) : Bytes := protocolBytes (HttpSemantics.lower (semanticsBytes bs))

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- The value of decimal digits in Content-Length or status (RFC 9110 §8.6, §15). -/
def decimalValue (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- tchar (RFC 9110 §5.6.2): "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
"^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA. -/
def isTchar (b : UInt8) : Bool := HttpSemantics.tchar (semanticsByte b)

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- token = 1*tchar (RFC 9110 §5.6.2). -/
def isToken (bs : Bytes) : Bool := HttpSemantics.fieldName (semanticsBytes bs)

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/-- A pseudo-header field name begins with ":" (§4.3). -/
def isPseudo («name» : Bytes) : Bool := HttpSemantics.pseudo (semanticsBytes «name»)

/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   The interpretation of a field does not change between minor versions
   of the same major HTTP version, though the default behavior of a
   recipient in the absence of such a field can change.  Unless
   specified otherwise, fields are defined for all versions of HTTP.  In
   particular, the Host and Connection fields ought to be recognized by
   all HTTP implementations whether or not they advertise conformance
   with HTTP/1.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/-- Valid characters in a field name: a field name is a token (RFC 9110 §5.1), and a
pseudo-header field name is ":" followed by one (§4.3). Uppercase letters are tchars;
their ban is the separate rule of §4.2. -/
def validFieldName («name» : Bytes) : Bool :=
  match «name» with
  | [] => false
  | c :: rest => if c == 0x3a then isToken rest else isToken «name»

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/-- field-vchar = VCHAR / obs-text (RFC 9110 §5.5). -/
def isFieldVchar (b : UInt8) : Bool := HttpSemantics.fieldVchar (semanticsByte b)

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/- RFC 9114 §10.3, verbatim:

   Similarly, HTTP/3 can transport field values that are not valid.
   While most values that can be encoded will not alter field parsing,
   carriage return (ASCII 0x0d), line feed (ASCII 0x0a), and the null
   character (ASCII 0x00) might be exploited by an attacker if they are
   translated verbatim.  Any request or response that contains a
   character not permitted in a field value MUST be treated as
   malformed.  Valid characters are defined by the "field-content" ABNF
   rule in Section 5.5 of [HTTP].
-/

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

/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- Optional whitespace, OWS = *( SP / HTAB ) (RFC 9110 §5.6.3), removed from both ends. -/
def trimOws (bs : Bytes) : Bytes := protocolBytes (HttpSemantics.trim (semanticsBytes bs))

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/-- The value a receiver evaluates for a field line (RFC 9110 §5.5): the transmitted
value with leading and trailing SP and HTAB excluded. This applies to HTTP fields;
pseudo-header fields "are not HTTP fields" (§4.3), so their values are evaluated as
sent, and a value with surrounding whitespace is judged by the pseudo-header's own
grammar. -/
def fieldValue (f : Bytes × Bytes) : Bytes := protocolBytes (HttpSemantics.evaluated (semanticsField f))

/- RFC 9114 §4.2, verbatim:

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/-- A field line with invalid characters in its name or value, or an uppercase
character in its name (§4.1.2, §4.2: "A request or response containing uppercase
characters in field names MUST be treated as malformed"). -/
def badFieldLines (fs : FieldList) : Bool :=
  (semanticsFields fs).any (fun f => !HttpSemantics.receivedField .http3 f)

/- RFC 9114 §4.3, verbatim:

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/-- A pseudo-header field after a regular field: "Any request or response that contains
a pseudo-header field that appears in a header section after a regular header field
MUST be treated as malformed" (§4.3). -/
def pseudoAfterRegular (fs : FieldList) : Bool := !HttpSemantics.pseudoOrder false (semanticsFields fs)

/- RFC 9114 §4.1, verbatim:

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.
-/

/- RFC 9114 §4.2, verbatim:

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.
-/

/-- Connection-specific fields: Connection itself and the fields RFC 9110 §7.6.1 names
as connection-specific (Proxy-Connection, Keep-Alive, Transfer-Encoding, Upgrade; TE
is handled by `teBad`). "any message containing connection-specific fields MUST be
treated as malformed" (§4.2); "the Transfer-Encoding header field MUST NOT be used"
(§4.1); the Upgrade mechanism is not supported (§4.5). Names are compared in
lowercase, the only form a well-formed message carries (§4.2). -/
def isConnectionSpecific («name» : Bytes) : Bool :=
  HttpSemantics.connectionSpecific (semanticsBytes «name»)

/- RFC 9114 §4.2, verbatim:

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".
-/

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

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/- RFC 9114 §4.3, verbatim:

   Like HTTP/2, HTTP/3 employs a series of pseudo-header fields, where
   the field name begins with the : character (ASCII 0x3a).  These
   pseudo-header fields convey message control data; see Section 6.2 of
   [HTTP].

   Pseudo-header fields are not HTTP fields.  Endpoints MUST NOT
   generate pseudo-header fields other than those defined in this
   document.  However, an extension could negotiate a modification of
   this restriction; see Section 9.

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.

   All pseudo-header fields MUST appear in the header section before
   regular header fields.  Any request or response that contains a
   pseudo-header field that appears in a header section after a regular
   header field MUST be treated as malformed.
-/

/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/-- The evaluated values (`fieldValue`) of every field line with this (lowercase) name,
in order (§4.2, §4.3; RFC 9110 §5.5). -/
def valuesOf (fs : FieldList) («name» : String) : List Bytes :=
  (HttpSemantics.evaluatedValues (semanticsFields fs) (HttpSemantics.ascii «name»)).map protocolBytes

/-! URI components (RFC 3986), for the values of :scheme, :authority and :path. -/

/- RFC 3986 §2.3, verbatim:

   Characters that are allowed in a URI but do not have a reserved
   purpose are called unreserved.  These include uppercase and lowercase
   letters, decimal digits, hyphen, period, underscore, and tilde.

      unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"





Berners-Lee, et al.         Standards Track                    [Page 13]

RFC 3986                   URI Generic Syntax               January 2005


   URIs that differ in the replacement of an unreserved character with
   its corresponding percent-encoded US-ASCII octet are equivalent: they
   identify the same resource.  However, URI comparison implementations
   do not always perform normalization prior to comparison (see Section
   6).  For consistency, percent-encoded octets in the ranges of ALPHA
   (%41-%5A and %61-%7A), DIGIT (%30-%39), hyphen (%2D), period (%2E),
   underscore (%5F), or tilde (%7E) should not be created by URI
   producers and, when found in a URI, should be decoded to their
   corresponding unreserved characters by URI normalizers.
-/

/-- unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" (RFC 3986 §2.3). -/
def isUnreserved (b : UInt8) : Bool :=
  HttpSemantics.unreserved (semanticsByte b)

/- RFC 3986 §2.2, verbatim:

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.








Berners-Lee, et al.         Standards Track                    [Page 12]

RFC 3986                   URI Generic Syntax               January 2005


      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="

   The purpose of reserved characters is to provide a set of delimiting
   characters that are distinguishable from other data within a URI.
   URIs that differ in the replacement of a reserved character with its
   corresponding percent-encoded octet are not equivalent.  Percent-
   encoding a reserved character, or decoding a percent-encoded octet
   that corresponds to a reserved character, will change how the URI is
   interpreted by most applications.  Thus, characters in the reserved
   set are protected from normalization and are therefore safe to be
   used by scheme-specific and producer-specific algorithms for
   delimiting data subcomponents within a URI.

   A subset of the reserved characters (gen-delims) is used as
   delimiters of the generic URI components described in Section 3.  A
   component's ABNF syntax rule will not use the reserved or gen-delims
   rule names directly; instead, each syntax rule lists the characters
   allowed within that component (i.e., not delimiting it), and any of
   those characters that are also in the reserved set are "reserved" for
   use as subcomponent delimiters within the component.  Only the most
   common subcomponents are defined by this specification; other
   subcomponents may be defined by a URI scheme's specification, or by
   the implementation-specific syntax of a URI's dereferencing
   algorithm, provided that such subcomponents are delimited by
   characters in the reserved set allowed within that component.

   URI producing applications should percent-encode data octets that
   correspond to characters in the reserved set unless these characters
   are specifically allowed by the URI scheme to represent data in that
   component.  If a reserved character is found in a URI component and
   no delimiting role is known for that character, then it must be
   interpreted as representing the data octet corresponding to that
   character's encoding in US-ASCII.
-/

/-- sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="
(RFC 3986 §2.2). -/
def isSubDelim (b : UInt8) : Bool := HttpSemantics.subdelim (semanticsByte b)

/-- pchar = unreserved / pct-encoded / sub-delims / ":" / "@" (RFC 3986 §3.3), without
pct-encoded, which `pctOk` handles. -/
def isPchar (b : UInt8) : Bool := HttpSemantics.pchar (semanticsByte b)

/- RFC 3986 §2.1, verbatim:

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/

/-- A string of `allowed` characters and pct-encoded octets, pct-encoded = "%" HEXDIG
HEXDIG (RFC 3986 §2.1). -/
def pctOk (allowed : UInt8 → Bool) (bs : Bytes) : Bool :=
  HttpSemantics.uriChars (fun b => allowed (protocolByte b)) (semanticsBytes bs)

/- RFC 3986 §3.2, verbatim:

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.




Berners-Lee, et al.         Standards Track                    [Page 17]

RFC 3986                   URI Generic Syntax               January 2005


      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.
-/

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- Split URI and field components at `sep` ("" gives [""])
(RFC 3986 §3.2 to §3.4; RFC 9110 §8.6). -/
def splitOnByte (sep : UInt8) (bs : Bytes) : List Bytes :=
  ((semanticsBytes bs).splitOn (semanticsByte sep)).map protocolBytes

/- RFC 3986 §3.2, verbatim:

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.




Berners-Lee, et al.         Standards Track                    [Page 17]

RFC 3986                   URI Generic Syntax               January 2005


      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.
-/

/-- Split a URI component at its first delimiter (RFC 3986 §3.2 to §3.4). -/
def splitFirst (sep : UInt8) (bs : Bytes) : Bytes × Option Bytes :=
  let p := HttpSemantics.splitFirst (semanticsByte sep) (semanticsBytes bs)
  (protocolBytes p.1, p.2.map protocolBytes)

/- RFC 3986 §3.1, verbatim:

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.

   When presented with a URI that violates one or more scheme-specific
   restrictions, the scheme-specific resolution process should flag the
   reference as an error rather than ignore the unused parts; doing so
   reduces the number of equivalent URIs and helps detect abuses of the
   generic syntax, which might indicate that the URI has been
   constructed to mislead the user (Section 7.6).
-/

/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) (RFC 3986 §3.1). -/
def isScheme (s : Bytes) : Bool :=
  HttpSemantics.scheme (semanticsBytes s)

/-- dec-octet: 0 to 255 in decimal without leading zeros (RFC 3986 §3.2.2). -/
def isDecOctet (g : Bytes) : Bool :=
  HttpSemantics.decOctet (semanticsBytes g)

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet (RFC 3986 §3.2.2). -/
def isIPv4 (bs : Bytes) : Bool :=
  HttpSemantics.ipv4 (semanticsBytes bs)

/-- h16 = 1*4HEXDIG (RFC 3986 §3.2.2). -/
def isH16 (g : Bytes) : Bool := HttpSemantics.h16 (semanticsBytes g)

/-- The number of 16-bit pieces in one side of an IPv6 address (the part before or after
"::", or the whole address), each an h16 separated by ":", where the last piece of
the address may be an IPv4address standing for two pieces (ls32, RFC 3986 §3.2.2).
`none` if the side is not of that form. -/
def ipv6Pieces (side : Bytes) (endsAddress : Bool) : Option Nat :=
  HttpSemantics.ipv6Pieces (semanticsBytes side) endsAddress

/-- The bytes before and after the first "::", if any (RFC 3986 §3.2.2). -/
def splitDoubleColon (bs : Bytes) : Option (Bytes × Bytes) :=
  (HttpSemantics.doubleColon (semanticsBytes bs)).map
    (fun p => (protocolBytes p.1, protocolBytes p.2))

/-- IPv6address (RFC 3986 §3.2.2): eight pieces, or at most seven around a single "::"
that stands for one or more zero pieces; the nine ABNF alternatives are exactly these
cases. -/
def isIPv6 (bs : Bytes) : Bool :=
  HttpSemantics.ipv6 (semanticsBytes bs)

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) (RFC 3986 §3.2.2). -/
def isIPvFuture (bs : Bytes) : Bool :=
  HttpSemantics.ipvFuture (semanticsBytes bs)

/-- host = IP-literal / IPv4address / reg-name, IP-literal = "[" ( IPv6address /
IPvFuture ) "]", reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986
§3.2.2). Every IPv4address is also a reg-name. -/
def isHost (h : Bytes) : Bool :=
  HttpSemantics.host (semanticsBytes h)

/- RFC 3986 §3.2, verbatim:

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.




Berners-Lee, et al.         Standards Track                    [Page 17]

RFC 3986                   URI Generic Syntax               January 2005


      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.
-/

/-- Splitting host [ ":" port ]: an IP-literal ends at "]"; a reg-name or IPv4address
cannot contain ":", so the first ":" starts the port. `none` if an IP-literal is not
closed or is followed by something other than ":" (RFC 3986 §3.2). -/
def parseHostPort (hp : Bytes) : Option (Bytes × Option Bytes) :=
  (HttpSemantics.hostPort (semanticsBytes hp)).map
    (fun p => (protocolBytes p.1, p.2.map protocolBytes))

/- RFC 3986 §3.2.3, verbatim:

   The port subcomponent of authority is designated by an optional port
   number in decimal following the host and delimited from it by a
   single colon (":") character.

      port        = *DIGIT

   A scheme may define a default port.  For example, the "http" scheme
   defines a default port of "80", corresponding to its reserved TCP
   port number.  The type of port designated by the port number (e.g.,
   TCP, UDP, SCTP) is defined by the URI scheme.  URI producers and
   normalizers should omit the port component and its ":" delimiter if
   port is empty or if its value would be the same as that of the
   scheme's default.
-/

/-- port = *DIGIT (RFC 3986 §3.2.3). -/
def isPort (p : Bytes) : Bool := p.all isDigit

/- RFC 3986 §3.2, verbatim:

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.




Berners-Lee, et al.         Standards Track                    [Page 17]

RFC 3986                   URI Generic Syntax               January 2005


      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.
-/

/-- authority = [ userinfo "@" ] host [ ":" port ], userinfo = *( unreserved /
pct-encoded / sub-delims / ":" ) (RFC 3986 §3.2, §3.2.1). -/
def isAuthority (a : Bytes) : Bool :=
  HttpSemantics.authority (semanticsBytes a)

/- RFC 9110 §4.2.1, verbatim:

   The "http" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential HTTP origin
   server listening for TCP ([TCP]) connections on a given port.

     http-URI = "http" "://" authority path-abempty [ "?" query ]

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.
-/

/- RFC 9114 §4.2.2, verbatim:

   An HTTP/3 implementation MAY impose a limit on the maximum size of
   the message header it will accept on an individual HTTP message.  A
   server that receives a larger header section than it is willing to
   handle can send an HTTP 431 (Request Header Fields Too Large) status
   code ([RFC6585]).  A client can discard responses that it cannot
   process.  The size of a field list is calculated based on the
   uncompressed size of fields, including the length of the name and
   value in bytes plus an overhead of 32 bytes for each field.

   If an implementation wishes to advise its peer of this limit, it can
   be conveyed as a number of bytes in the
   SETTINGS_MAX_FIELD_SECTION_SIZE parameter.  An implementation that
   has received this parameter SHOULD NOT send an HTTP message header
   that exceeds the indicated size, as the peer will likely refuse to
   process it.  However, an HTTP message can traverse one or more
   intermediaries before reaching the origin server; see Section 3.7 of
   [HTTP].  Because this limit is applied separately by each
   implementation that processes the message, messages below this limit
   are not guaranteed to be accepted.
-/

/-- The host of an authority with no userinfo is empty. RFC 9110 §4.2.1 and §4.2.2:
an "http" or "https" URI with an empty host identifier is invalid. -/
def emptyHost (a : Bytes) : Bool :=
  match parseHostPort a with
  | some (h, _) => h.isEmpty
  | none => true

/- RFC 9110 §9.3.6, verbatim:

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,
-/

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/-- The :authority of a CONNECT request: "the host and port to connect to (equivalent to
the authority-form of the request-target of CONNECT requests; see Section 7.1 of
[HTTP])" (§4.4). authority-form = uri-host ":" port (RFC 9110 §7.1), with no userinfo;
"There is no default port; a client MUST send the port number" (RFC 9110 §9.3.6), so
the port is not empty; and a host to connect to is not empty. The old digit-only
port check also admitted numbers outside the TCP port range. The shared CONNECT
rule checks the actual port domain (RFC 9110 section 9.3.6). -/
def isAuthorityForm (a : Bytes) : Bool :=
  HttpSemantics.connectAuthority (semanticsBytes a)

/-- path-absolute = "/" [ segment-nz *( "/" segment ) ], segment = *pchar, segment-nz =
1*pchar (RFC 3986 §3.3): a "/" not followed by a second "/", then pchars and "/". -/
def isPathAbsolute (p : Bytes) : Bool :=
  match p with
  | [] => false
  | c :: rest => c == 0x2f && rest.head? != some 0x2f && pctOk (fun b => isPchar b || b == 0x2f) rest

/- RFC 3986 §3.4, verbatim:

   The query component contains non-hierarchical data that, along with
   data in the path component (Section 3.3), serves to identify a
   resource within the scope of the URI's scheme and naming authority
   (if any).  The query component is indicated by the first question
   mark ("?") character and terminated by a number sign ("#") character
   or by the end of the URI.



Berners-Lee, et al.         Standards Track                    [Page 23]

RFC 3986                   URI Generic Syntax               January 2005


      query       = *( pchar / "/" / "?" )

   The characters slash ("/") and question mark ("?") may represent data
   within the query component.  Beware that some older, erroneous
   implementations may not handle such data correctly when it is used as
   the base URI for relative references (Section 5.1), apparently
   because they fail to distinguish query data from path data when
   looking for hierarchical separators.  However, as query components
   are often used to carry identifying information in the form of
   "key=value" pairs and one frequently used value is a reference to
   another URI, it is sometimes better for usability to avoid percent-
   encoding those characters.
-/

/-- query = *( pchar / "/" / "?" ) (RFC 3986 §3.4). -/
def isQuery (q : Bytes) : Bool := pctOk (fun b => isPchar b || b == 0x2f || b == 0x3f) q

/- RFC 9114 §4.3.1, verbatim:

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of / (ASCII 0x2f).  An OPTIONS request that
      does not include a path component includes the value * (ASCII
      0x2a) for the :path pseudo-header field; see Section 7.1 of
      [HTTP].
-/

/-- A valid :path value (§4.3.1): "the path and query parts of the target URI (the
'path-absolute' production and optionally a ? character followed by the 'query'
production)"; it "MUST NOT be empty for 'http' or 'https' URIs"; "An OPTIONS request
that does not include a path component includes the value *" (the asterisk-form,
which RFC 9110 §7.1 allows only for OPTIONS). `http` says the scheme is http or
https. -/
def validPath (http : Bool) (method p : Bytes) : Bool :=
  HttpSemantics.requestPath .http3 http (semanticsBytes method) (semanticsBytes p)

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.
-/

/- RFC 9110 §16.2.1, verbatim:

   Values to be added to the HTTP status code namespace require IETF
   Review (see [RFC8126], Section 4.8).
-/

/-- A :status value: "the HTTP status code" (§4.3.2), a three-digit integer (RFC 9110
§15). -/
def parseStatus (v : Bytes) : Option Nat :=
  if v.length == 3 then HttpSemantics.decimal (semanticsBytes v) else none

/- RFC 9110 §15, verbatim:

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.
-/

/- RFC 9114 §4.5, verbatim:

   HTTP/3 does not support the HTTP Upgrade mechanism (Section 7.8 of
   [HTTP]) or the 101 (Switching Protocols) informational status code
   (Section 15.2.2 of [HTTP]).
-/

/-- A valid status code in HTTP/3: in 100 to 599 (RFC 9110 §15: "Values outside the range
100..599 are invalid"), and not 101, since "HTTP/3 does not support ... the 101
(Switching Protocols) informational status code" (§4.5). -/
def validStatus (n : Nat) : Bool := HttpSemantics.statusValid n && n != 101

/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).

   HTTP/3 does not define a way to carry the version or reason phrase
   that is included in an HTTP/1.1 status line.  HTTP/3 responses
   implicitly have a protocol version of "3.0".
-/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.

   For example, if a client receives an unrecognized status code of 471,
   it can see from the first digit that there was something wrong with
   its request and treat the response as if it had received a 400 (Bad
   Request) status code.  The response message will usually contain a
   representation that explains the status.

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

/-- The status of a response header section with exactly one valid-syntax :status
(§4.3.2; RFC 9110 §15). -/
def statusOf (fs : FieldList) : Option Nat :=
  match valuesOf fs ":status" with
  | [v] => parseStatus v
  | _ => none

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- Whether a field section is malformed: `must` when a MUST rule makes it malformed,
`may` when the RFC leaves the receiver a choice (§4.1.2). -/
structure Malformed where
  must : Bool := false
  may : Bool := false
  deriving DecidableEq, Repr

/- RFC 9114 §4.3.1, verbatim:

   ":authority":  Contains the authority portion of the target URI
      (Section 3.2 of [URI]).  The authority MUST NOT include the
      deprecated userinfo subcomponent for URIs of scheme "http" or
      "https".
-/

/-- The pseudo-header fields defined for requests (§4.3.1). -/
def requestPseudo : List Bytes := [lit ":method", lit ":scheme", lit ":authority", lit ":path"]

/- RFC 3986 §3.1, verbatim:

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.

   When presented with a URI that violates one or more scheme-specific
   restrictions, the scheme-specific resolution process should flag the
   reference as an error rather than ignore the unused parts; doing so
   reduces the number of equivalent URIs and helps detect abuses of the
   generic syntax, which might indicate that the URI has been
   constructed to mislead the user (Section 7.6).
-/

/- RFC 9114 §4.3.1, verbatim:

   ":authority":  Contains the authority portion of the target URI
      (Section 3.2 of [URI]).  The authority MUST NOT include the
      deprecated userinfo subcomponent for URIs of scheme "http" or
      "https".

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of / (ASCII 0x2f).  An OPTIONS request that
      does not include a path component includes the value * (ASCII
      0x2a) for the :path pseudo-header field; see Section 7.1 of
      [HTTP].

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/-- Whether a scheme is "http" or "https" (compared case-insensitively, RFC 3986 §3.1).
These are the schemes §4.3.1 names as having "a mandatory authority component". -/
def isHttpScheme (s : Bytes) : Bool := HttpSemantics.httpScheme (semanticsBytes s)

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- RFC 9114 §4.3.1, verbatim:

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.
-/

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/- RFC 9114 §4.4, verbatim:

   The request stream remains open at the end of the request to carry
   the data to be transferred.  A CONNECT request that does not conform
   to these restrictions is malformed.
-/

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
* A scheme with a mandatory authority requires nonempty :authority or Host and
  equal values if both occur. The shared rule fixes this for http and https.
  Other schemes supply their requirement through `otherMandatory`. It is not a
  receiver MAY. Absence in the actual target forbids both fields, through the
  separate contextual `HttpSemantics.TargetAuthorityOmitted` obligation.
  The old check inferred target absence from missing :authority. That was wrong:
  Host alone can convey an authority present in the actual target.
* A repeated :authority: §4.3.1 requires "exactly one value" only for :method, :scheme
  and :path, so a receiver may treat two :authority fields as an invalid value or
  not (`may`). -/
def requestHeaderCheckWith (extraConnection otherMandatory : Bytes → Bool)
    (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .request
      (fun b => extraConnection (protocolBytes b))
      (fun b => otherMandatory (protocolBytes b)) (semanticsFields fs)
    may := decide (1 < (valuesOf fs ":authority").length) }

/-- Base HTTP/3 field grammar with no additional scheme or connection-field
rules. Endpoints that support an extension scheme use `requestHeaderCheckWith`
with its semantics. Complete target duties are stated by the shared message
contract; this field-only check does not invent a target URI. -/
def requestHeaderCheck (fs : FieldList) : Malformed :=
  requestHeaderCheckWith (fun _ => false) (fun _ => false) fs

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).
-/

/-- A response header section, interim or final (§4.1.2, §4.2, §4.3, §4.3.2, §4.5):
field characters and uppercase names, pseudo-header fields after regular ones, any
pseudo-header field other than :status (undefined ones, and request pseudo-headers,
which "MUST NOT appear in responses", §4.3), connection-specific fields, and TE, which
is allowed only in a request header (§4.2). "a single ':status' pseudo-header field
... MUST be included in all responses; otherwise, the response is malformed"
(§4.3.2); its value must be a valid status (`validStatus`). -/
def responseHeaderCheckWith (extraConnection : Bytes → Bool) (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .response
      (fun b => extraConnection (protocolBytes b)) (fun _ => false) (semanticsFields fs) }

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/-- Base response field grammar. Extension-defined connection fields are
supplied to `responseHeaderCheckWith` (RFC 9114 section 4.2). -/
def responseHeaderCheck (fs : FieldList) : Malformed :=
  responseHeaderCheckWith (fun _ => false) fs

/- RFC 9114 §4.1, verbatim:

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.
-/

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/-- A trailer section (§4.1.2, §4.2, §4.3): field characters and uppercase names,
connection-specific fields and TE, and any pseudo-header field: "Pseudo-header fields
MUST NOT appear in trailer sections" (§4.3). A second request, or a response after a
final response, arrives as a HEADERS frame after the header section and so as a
trailer section with pseudo-header fields: "receipt of multiple requests or receipt of
an additional HTTP response following a final HTTP response MUST be treated as
malformed" (§4.1). -/
def trailersCheckWith (extraConnection : Bytes → Bool) (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .trailers
      (fun b => extraConnection (protocolBytes b)) (fun _ => false) (semanticsFields fs) }

/- RFC 9114 §4.3.1, verbatim:

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/-- Base trailer grammar. The full shared message contract also checks
trailer permissions and content semantics (RFC 9110 section 6.5). -/
def trailersCheck (fs : FieldList) : Malformed :=
  trailersCheckWith (fun _ => false) fs

/-- RFC 9114 section 4.3.1: field validation does not guess the original target.
The same fields may convey an existing authority, but cannot accompany a target
which has none. The target proposition comes from shared semantics. -/
example :
    let fs := [(lit ":method", lit "GET"), (lit ":scheme", lit "example"),
      (lit ":path", lit "/"), (lit "host", lit "example.test")]
    (requestHeaderCheck fs).must = false ∧ (requestHeaderCheck fs).may = false ∧
    HttpSemantics.TargetAuthorityOmitted .http3
      (some (HttpSemantics.ascii "example.test")) (semanticsFields fs) ∧
    ¬HttpSemantics.TargetAuthorityOmitted .http3 none (semanticsFields fs) := by
  unfold HttpSemantics.TargetAuthorityOmitted
  decide +kernel

/-- RFC 9114 section 4.3.1: extension policy is explicit, while http and https
always require authority. Repeated :authority remains a permitted rejection. -/
example :
    let fs := [(lit ":method", lit "GET"), (lit ":scheme", lit "example"),
      (lit ":path", lit "/")]
    (requestHeaderCheck fs).must = false ∧
    (requestHeaderCheckWith (fun _ => false) (fun s => s == lit "example") fs).must = true ∧
    (requestHeaderCheck [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
      (lit ":path", lit "/")]).must = true := by decide +kernel

/-- RFC 9114 section 4.4 and RFC 9110 section 9.3.6: CONNECT uses a TCP port,
not an arbitrary decimal URI port. HTTP/3 retains path-absolute, not HTTP/2's
absolute-path (RFC 9114 section 4.3.1). -/
example : isAuthorityForm (lit "example.test:443") = true ∧
    isAuthorityForm (lit "example.test:65536") = false ∧
    isAuthorityForm (lit "example.test:") = false ∧
    isAuthorityForm (lit "user@example.test:443") = false ∧
    validPath true (lit "GET") (lit "/a?b") = true ∧
    validPath true (lit "GET") (lit "//a") = false := by decide +kernel

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- What the Content-Length field lines of a header section declare (RFC 9110 §8.6,
Content-Length = 1*DIGIT): absent; one value; the same value repeated (in several
field lines or a comma-separated list), which "a recipient of a Content-Length
header field value consisting of the same decimal value repeated as a comma-separated
list ... MAY either reject the message as invalid or replace that invalid field value
with a single instance of the decimal value" (repeated field lines are combined into
such a list, RFC 9110 §5.3); or invalid (a non-number, or
different values). -/
abbrev ContentLength := HttpSemantics.ContentLength

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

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

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.

   Frames of unknown types (Section 9), including reserved frames
   (Section 7.2.8) MAY be sent on a request or push stream before,
   after, or interleaved with other frames described in this section.

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.

   A server can send a complete response prior to the client sending an
   entire request if the response does not depend on any portion of the
   request that has not been sent and received.  When the server does
   not need to receive the remainder of the request, it MAY abort
   reading the request stream, send a complete response, and cleanly
   close the sending part of the stream.  The error code H3_NO_ERROR
   SHOULD be used when requesting that the client stop sending on the
   request stream.  Clients MUST NOT discard complete responses as a
   result of having their request terminated abruptly, though clients
   can always discard responses at their discretion for other reasons.
   If the server sends a partial or complete response but does not abort
   reading the request, clients SHOULD continue sending the content of
   the request and close the stream normally.
-/

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/-- What a request or push stream carries (§4.1, §6.1, §6.2.2). -/
inductive MsgKind where
  /-- A request, on a request stream (§4.1). -/
  | request
  /-- A response, on a request stream (§4.1). -/
  | response
  /-- A pushed response, on a push stream (§4.1, §6.2.2). -/
  | push
  deriving DecidableEq, Repr

/- RFC 9110 §9.3.6, verbatim:

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,
-/

/- RFC 9110 §9.3.6, verbatim:

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.
-/

/- RFC 9114 §4.1.2, verbatim:

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.
-/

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

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

     Content-Length = 1*DIGIT
-/

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/- RFC 9114 §4.1.2, verbatim:

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.
-/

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

/- RFC 9114 §7.2.4, verbatim:

   The payload of a SETTINGS frame consists of zero or more parameters.
   Each parameter consists of a setting identifier and a value, both
   encoded as QUIC variable-length integers.
-/

/-- `SettingsEncoding ps bs`: `bs` is a SETTINGS payload for the parameters `ps`, in
order, each "a setting identifier and a value, both encoded as QUIC variable-length
integers" (§7.2.4, Figure 7). -/
inductive SettingsEncoding : List Setting → Bytes → Prop where
  | nil : SettingsEncoding [] []
  | cons {s : Setting} {ps : List Setting} {a b rest : Bytes} :
      VarintEncoding s.id a → VarintEncoding s.value b → SettingsEncoding ps rest →
      SettingsEncoding (s :: ps) (a ++ b ++ rest)

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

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

/- RFC 9114 §7.1, verbatim:

   Each frame's payload MUST contain exactly the fields identified in
   its description.  A frame payload that contains additional bytes
   after the identified fields or a frame payload that terminates before
   the end of the identified fields MUST be treated as a connection
   error of type H3_FRAME_ERROR.  In particular, redundant length
   encodings MUST be verified to be self-consistent; see Section 10.8.
-/

/- RFC 9114 §10.8, verbatim:

   Several protocol elements contain nested length elements, typically
   in the form of frames with an explicit length containing variable-
   length integers.  This could pose a security risk to an incautious
   implementer.  An implementation MUST ensure that the length of a
   frame exactly matches the length of the fields it contains.
-/

/-- `EncodesFrame f bs`: `bs` is an encoding of frame `f` (§7.1, Figure 3): Type (i),
Length (i), Frame Payload, where the Length field is exactly the payload length
(§7.1, §10.8: "the length of a frame exactly matches the length of the fields it
contains"). A frame whose payload length exceeds 2^62 - 1 has no encoding. -/
def EncodesFrame (f : Frame) (bs : Bytes) : Prop :=
  ∃ te le p, VarintEncoding f.type te ∧ PayloadEncoding f p ∧ VarintEncoding p.length le ∧
    bs = te ++ le ++ p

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

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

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

/- RFC 9114 §7.2.4, verbatim:

   The same setting identifier MUST NOT occur more than once in the
   SETTINGS frame.  A receiver MAY treat the presence of duplicate
   setting identifiers as a connection error of type H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.4.1, verbatim:

   Setting identifiers that were defined in [HTTP/2] where there is no
   corresponding HTTP/3 setting have also been reserved
   (Section 11.2.2).  These reserved settings MUST NOT be sent, and
   their receipt MUST be treated as a connection error of type
   H3_SETTINGS_ERROR.
-/

/- RFC 9114 §7.2.8, verbatim:

   Frame types that were used in HTTP/2 where there is no corresponding
   HTTP/3 frame have also been reserved (Section 11.2.1).  These frame
   types MUST NOT be sent, and their receipt MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.
-/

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

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- The DATA length of a frame (0 for other frames) (§7.2.1, §4.1.2). -/
def Frame.dataLen : Frame → Nat
  | .data d => d.length
  | _ => 0

/-! ## Reading a stream's octets (§6.2, §7.1)

A QUIC stream is an ordered byte stream (RFC 9000 Section 2). A peer's
unidirectional stream starts with its type, and a push stream then has its
push ID, each one variable-length integer (`decodeVarint`, §6.2, §6.2.2). The
rest of a control, request or push stream is frames: `splitFrame` takes one
frame off the front of the octets, or returns `none` while the octets end
inside it (§7.1), and `checkPayload` gives its meaning by type alone, with
the errors its layout requires (§7.1, §7.2). -/

/- RFC 9000 §2, verbatim:

   Streams in QUIC provide a lightweight, ordered byte-stream
   abstraction to an application.  Streams can be unidirectional or
   bidirectional.

   Streams can be created by sending data.  Other processes associated
   with stream management -- ending, canceling, and managing flow
   control -- are all designed to impose minimal overheads.  For
   instance, a single STREAM frame (Section 19.8) can open, carry data
   for, and close a stream.  Streams can also be long-lived and can last
   the entire duration of a connection.

   Streams can be created by either endpoint, can concurrently send data
   interleaved with other streams, and can be canceled.  QUIC does not
   provide any means of ensuring ordering between bytes on different
   streams.

   QUIC allows for an arbitrary number of streams to operate
   concurrently and for an arbitrary amount of data to be sent on any
   stream, subject to flow control constraints and stream limits; see
   Section 4.
-/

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

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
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

/-- A frame split from a stream leaves strictly fewer octets, so splitting
until `none` stops (§7.1). -/
theorem splitFrame_shorter {bs rest : Bytes} {r : RawFrame}
    (h : splitFrame bs = some (r, rest)) : rest.length < bs.length := by
  unfold splitFrame at h
  cases h1 : decodeVarint bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨t, r1⟩ := p
    have hr1 : r1.length < bs.length := Wire.Varint.decode_shorter h1
    cases h2 : decodeVarint r1 with
    | none => simp [h1, h2] at h
    | some q =>
      obtain ⟨len, r2⟩ := q
      have hr2 : r2.length ≤ r1.length := Nat.le_of_lt (Wire.Varint.decode_shorter h2)
      simp only [h1, h2] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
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

end Http3Spec
