import Std
import Admission
import Http3ProtoSpec
import Http3Writing
import Http3Fields
import Http3Message
import Http3MessageStream
import QpackProtoSpec
import Http3EngineSpec.QpackStreams
import Http3EngineSpec.ProtocolState
import Http3EngineSpec.QpackState
import Http3EngineSpec.StreamService
import Http3EngineSpec.Opening
import Http3EngineSpec.Receiving
import Http3EngineSpec.Sending
import Http3EngineSpec.Boundary
import Http3EngineSpec.BoundaryInvariant
import Http3EngineSpec.BoundaryPublication

/-!
HTTP/3 endpoint engine, RFC 9114, with the RFC 9204 interaction.

MUST and MUST NOT requirements

Unqualified sections are RFC 9114. Wire decoding obligations are discharged at
the imported protocol boundary named in the last rows, and are not restated as
engine parsers. The interface below identifies the external HTTP, TLS, QUIC,
cache, content-coding and CONNECT services; their algorithms are outside this
engine's scope. This table names specification rules, not implementation proofs.

| Section | Mandatory requirement | Definition |
| --- | --- | --- |
| 3.1 | Verify the origin certificate and do not use an unverified authority. | `NegotiatedValid`, `CanRequest`, `HttpServices.authoritative` |
| 3.1.2 | Check willingness before requesting a non-HTTPS scheme. | `CanRequest`, `HttpServices` |
| 3.2 | Support host indication and send SNI for a domain target unless an alternative is used. | `NegotiatedValid` |
| 3.2, 6.2.1, 7.2.4 | Start one control stream with SETTINGS as its first frame. | `startup`, `FreshUni`, `CoreStep.startup`, `Progress` |
| 3.3 | Revalidate each new origin and do not reuse an unacceptable authority. | `CanRequest`, `HttpServices.authoritative`, `CoreStep.originInvalid` |
| 4.1 | Send only one request per stream; reject extra requests or responses after a final response as malformed. | `CanRequest`, `sendHeaders`, `messageHeaders` |
| 4.1 | Reject invalid frame sequences with connection H3_FRAME_UNEXPECTED. | `placementError`, `messageData`, `messageHeaders`, `receiveFrame` |
| 4.1 | Never accept PUSH_PROMISE on a push stream. | `placementError`, `CanPromise` |
| 4.1 | Never generate Transfer-Encoding. | `Fields`, `CanRequest`, `ResponseSendFields`, `PushRequest` |
| 4.1 | Close sending after the request or final response, independently of receiving a response except for CONNECT. | `finishSending`, `CoreStep.finishSending`, `ClosesAfterTrailers`, `Conforms` |
| 4.1 | Do not discard a complete response because the request was abruptly terminated. | `receiveReset`, `receiveStop` |
| 4.1.1 | Do not send H3_REQUEST_REJECTED for a processed server request. | `CanCancelRequest`, `CanGoaway`, `cancelStream` |
| 4.1.1 | A client sends H3_REQUEST_REJECTED only when the server requested it. | `CanCancelRequest`, `receiveStop`, `receiveReset` |
| 4.1.2 | Detected malformed messages require stream H3_MESSAGE_ERROR; clients never accept malformed responses. | `messageHeaders`, `LengthComplete`, `processFinish`, `faultResult`, `Result` |
| 4.1.2, 4.2.2; RFC 9110 5.2, 8.6 | Optional error responses originate in a received message on the affected stream and pass the shared sender checks, including repeated-field and HEAD representation-length rules. | `MessageReceiveEvent`, `Result.errorResponse`, `Result.otherOversizedStatus`, `Http3Spec.Message.sendCheck` |
| 4.1.2 | A content-bearing message with Content-Length differing from its total DATA length is malformed, including when trailers end its content. | `LengthApplies`, `LengthComplete`, `messageData`, `messageHeaders`, `processFinish` |
| 4.2 | Encode lowercase names; uppercase names are malformed. | `Token`, `Fields`, `messageHeaders`, `sendHeaders`, `CanRequest` |
| 4.2 | Never generate connection-specific fields; reject them as malformed. | `Fields`, `messageHeaders`, `sendHeaders`, `CanRequest` |
| 4.2 | TE is allowed only in request headers with value trailers. | `Fields` |
| 4.2.1 | Join decoded cookie lines with semicolon and space before generic application delivery. | `applicationFields`, `messageHeaders` |
| 4.3 | Generate only defined pseudo-headers in their proper request or response context; none in trailers; reject violations as malformed. | `Fields`, `RequestFields`, `ResponseFields`, `messageHeaders`, `sendHeaders` |
| 4.3 | Pseudo-headers precede regular fields; reverse ordering is malformed. | `Fields`, `PseudoOrder`, `messageHeaders` |
| 4.3.1 | HTTP and HTTPS authority excludes userinfo. | `HttpSemantics.requestPseudo`, `RequestFields` |
| 4.3.1 | HTTP and HTTPS path is nonempty; a missing path is slash, except OPTIONS asterisk. | `HttpSemantics.requestPath`, `RequestFields` |
| 4.3.1 | Non-CONNECT requests contain exactly one method, scheme and path. | `RequestFields` |
| 4.3.1 | A mandatory-authority scheme requires authority or Host; present values are nonempty and agree. | `RequestFields`, `ConfigValid` |
| 4.3.1 | Omit authority and Host when the target has no authority and the scheme does not require it. | `TargetMatches`, `CanRequest` |
| 4.3.2 | Every response carries status. | `ResponseFields`, `messageHeaders`, `ResponseSendFields` |
| 4.4 | CONNECT uses method CONNECT, omits scheme and path, and supplies host and explicit port in authority. | `RequestFields`, `AuthorityForm` |
| 4.4; RFC 9110 9.3.6 | CONNECT requests have no content; their DATA is not compared with Content-Length. | `LengthApplies` |
| 4.4; RFC 9110 9.3.6 | Ignore Content-Length in a successful CONNECT response, including an invalid value. | `ReceivingResponseFields`, `ReceivedFieldLength`, `messageHeaders` |
| 4.4 | After CONNECT succeeds, reject other known frame types with connection H3_FRAME_UNEXPECTED. | `placementError`, `sendHeaders`, `CanPromise` |
| 4.4 | Stream or QUIC error, client reset, or aborted reading closes the owned TCP connection. | `receiveReset`, `receiveStop`, `closeNotifications`, `Upper.tunnelClosed` |
| 4.6 | A push stream without a permitted push ID requires connection H3_ID_ERROR. | `peerPushId` |
| 4.6, 7.2.5 | Reused promises have identical fields, order, names and values. | `CanPromise`, `promiseFields` |
| 4.6 | A server pushes only for an authority it serves. | `PushRequest`, `CanPromise` |
| 4.6, 7.2.5; RFC 9110 5.2, 7.1 | Locally promised requests satisfy the shared sender rules with no content or trailers. | `CanPromise`, `Http3Spec.Message.sendCheck` |
| 4.6 | Verify a pushed origin as for requests; failed verification cannot authorize it. | `promiseFields`, `PushRequest`, `HttpServices.authoritative` |
| 4.6 | Never use or cache pushed responses to unsafe, uncacheable, content-bearing or unauthorized requests. | `PushRequest`, `promiseFields`, `rejectPush`, `PushReady` |
| 4.6 | Uncacheable pushed responses cannot enter an HTTP cache. | `HttpServices.cacheableResponse`, `Upper.pushedResponse`, `messageHeaders` |
| 5.2 | Do not initiate requests or promise new pushes after peer GOAWAY. | `CanRequest`, `CanPromise` |
| 5.2 | Sent GOAWAY identifiers never increase; increasing receipt requires connection H3_ID_ERROR. | `CanGoaway`, `controlFrame` |
| 5.2 | GOAWAY cannot claim previously accepted work was rejected, even after retirement. | `acceptedIdentifier`, `acceptedFloor`, `CanGoaway` |
| 5.4 | Without GOAWAY, unfinished requests might have been processed. | `closeNotifications`, `RetrySafe` |
| 6.1 | A server-initiated bidirectional stream requires connection H3_STREAM_CREATION_ERROR. | `peerOpen` |
| RFC 9000 2.1; RFC 9204 4.4.1, 4.4.2 | Newly opened peer streams have 62-bit IDs, the peer initiator bit, and no existing row or retained push backlink; lifetime non-reuse remains a provider trace duty. Decoder feedback retains those IDs. | `ProviderStreamId`, `ProviderPeerStream`, `ProviderFreshStream`, `ProviderNoRetainedAlias`, `ProviderNames`, `CoreStep.peerOpen`, `LowerOperands`, `run_queue_encodable` |
| RFC 9000 19.4, 19.5, 19.8 | QUIC reports FIN and RESET only on a receiving direction and STOP_SENDING only on a sending direction; invalid wire directions are QUIC STREAM_STATE_ERROR, not HTTP events. | `ProviderReceiveDirection`, `ProviderSendDirection`, `CoreStep.finish`, `CoreStep.reset`, `CoreStep.stop` |
| 6.2, 6.2.2; RFC 9000 16 | Decoded stream types and push IDs are variable-length integers. | `CoreStep.prefix`, `CoreStep.pushId`, `Refinement.parsed_varint_admitted` |
| 6.1, 6.2, 7.1; RFC 9204 4.2, 4.5 | Dispatch bytes by the live receiving stream's grammar; derive frame and section values from their actual protocol parse. | `ParserSource`, `FramedSource`, `decodePeerFrame`, `completedPeerSection`, `Refinement.readNext_frame_admitted` |
| 6.2 | Permit at least three peer unidirectional streams. | `ConfigValid` |
| 6; RFC 9000 4.6 | Peer stream callbacks spend the MAX_STREAMS credit reserved for retained HTTP rows; retirement releases that reservation. | `PeerOpenCredit`, `CoreStep.peerOpen`, `retireStream` |
| 6.2; RFC 9204 4.2 | Create the decoder stream a non-zero advertised table capacity requires before spending a peer-granted unidirectional stream on application use. | `DecoderRequired`, `CanAllocate` |
| 6.2, 10.5 | Stop or discard unknown stream types; resource abuse may close with H3_EXCESSIVE_LOAD. | `peerPrefix`, `CoreStep.ignored`, `receiveUnknown` |
| 6.2, 9 | Do not use types that change existing semantics without negotiation. | `CanOpenUnknown`, `CanSendUnknown`, `UnknownFrame` |
| 6.2 | Tolerate closure or reset before a unidirectional stream header arrives. | `receiveFinish`, `processFinish`, `receiveReset` |
| 6.2.1 | A non-SETTINGS first control frame requires connection H3_MISSING_SETTINGS. | `controlFrame` |
| 6.2.1 | A second control stream requires connection H3_STREAM_CREATION_ERROR. | `peerPrefix` |
| 6.2.1 | Do not close control or request its closure; peer closure requires connection H3_CLOSED_CRITICAL_STREAM. | `finishSending`, `stopReading`, `processFinish`, `receiveReset`, `receiveStop`, `CoreStep` |
| 6.2.2 | A client-initiated push stream requires connection H3_STREAM_CREATION_ERROR. | `peerPrefix`, `CanOpenPush` |
| 6.2.2 | Use each push ID once in a push-stream header; duplicate receipt requires connection H3_ID_ERROR. | `CanOpenPush`, `peerPushId` |
| 6.2.3 | Reserved streams have no meaning on receipt. | `peerPrefix`, `CoreStep.ignored` |
| 7.2.1 | DATA belongs to a request or response; on control it requires connection H3_FRAME_UNEXPECTED. | `placementError`, `receiveFrame`, `sendData` |
| 7.2.2 | HEADERS on control requires connection H3_FRAME_UNEXPECTED. | `placementError`, `receiveFrame` |
| 7.2.3 | CANCEL_PUSH off control requires connection H3_FRAME_UNEXPECTED. | `placementError`, `CanCancelPush` |
| 7.2.3 | CANCEL_PUSH above the permitted maximum requires connection H3_ID_ERROR. | `controlFrame`, `CanCancelPush` |
| 7.2.3 | A server receiving CANCEL_PUSH for an unpromised ID requires connection H3_ID_ERROR. | `controlFrame`, `CanCancelPush` |
| 7.2.4 | Never send subsequent SETTINGS or send SETTINGS off control; receipt requires connection H3_FRAME_UNEXPECTED. | `startup`, `CoreStep`, `controlFrame`, `placementError` |
| 7.2.4 | Do not send duplicate setting identifiers; receiver rejection remains optional. | `LocalSettings`, `controlFrame` |
| 7.2.4, 7.2.4.1 | Ignore unknown and reserved grease settings. | `settingsValues` |
| 7.2.4.1 | Never send reserved HTTP/2 settings; receipt requires connection H3_SETTINGS_ERROR. | `LocalSettings`, `SettingsWellFormed`, `controlFrame` |
| 7.2.4.2 | All sends comply with the current peer settings. | `initial`, `controlFrame`, `EncodesFields`, `CanEncodeInstruction`, `WithinPeerFieldLimit` |
| 7.2.4.2 | Send SETTINGS at the first transport opportunity without requiring peer data. | `startup`, `CoreStep.startup`, `Step`, `Progress` |
| 7.2.4.2 | A 0-RTT client obeys remembered settings or defaults, then received settings. | `initial`, `controlFrame`, `earlyOutcome` |
| 7.2.4.2 | Do not accept 0-RTT unless remembered settings are known compatible. | `NegotiatedValid`, `EarlyCompatible` |
| 7.2.4.2 | Accepted 0-RTT forbids incompatible settings and requires every nondefault setting. | `NegotiatedValid`, `LocalSettings`, `EarlyCompatible`, `startup` |
| 7.2.4.2 | Incompatible settings or omitted understood nondefault settings after accepted 0-RTT require connection H3_SETTINGS_ERROR. | `controlFrame`, `EarlyCompatible` |
| 7.2.5 | Do not promise above the maximum; receipt requires connection H3_ID_ERROR. | `CanPromise`, `promiseFields` |
| 7.2.5 | A detected mismatch in repeated promises requires connection H3_GENERAL_PROTOCOL_ERROR. | `promiseFields` |
| 7.2.5 | PUSH_PROMISE on control, or received by a server, requires connection H3_FRAME_UNEXPECTED; clients never send it. | `placementError`, `CanPromise` |
| 7.2.6 | A server GOAWAY uses a client bidirectional stream ID; other types require connection H3_ID_ERROR. | `CanGoaway`, `controlFrame` |
| 7.2.6 | GOAWAY off control requires connection H3_FRAME_UNEXPECTED. | `placementError` |
| 7.2.7 | MAX_PUSH_ID off control requires connection H3_FRAME_UNEXPECTED. | `placementError` |
| 7.2.7 | Servers never send MAX_PUSH_ID; clients reject it with connection H3_FRAME_UNEXPECTED. | `CanIncreasePush`, `controlFrame` |
| 7.2.7 | Decreasing MAX_PUSH_ID requires connection H3_ID_ERROR. | `CanIncreasePush`, `controlFrame` |
| 7.2.8 | Reserved grease frames have no meaning. | `UnknownFrame`, `processFrame`, `controlFrame` |
| 7.2.8 | Never send reserved HTTP/2 frame types; receipt requires connection H3_FRAME_UNEXPECTED. | `UnknownFrame`, `CanSendUnknown`, `placementError` |
| 8 | Unknown error codes have H3_NO_ERROR semantics. | `peerCode`, `peerConnectionCode` |
| 9 | Ignore unknown extensible elements and stop or discard unknown streams. | `peerPrefix`, `settingsValues`, `UnknownFrame`, `peerCode`, `peerConnectionCode` |
| 10.3 | Invalid field names or values make messages malformed. | `Token`, `Http3Spec.validFieldValue`, `Fields`, `messageHeaders` |
| 10.4 | Do not permit a tenant to push resources beyond its authority. | `HttpServices.authoritative`, `PushRequest`, `CanPromise` |
| 10.9 | Apply replay mitigations to accepted early data. | `NegotiatedValid`, `HttpServices.replaySafe`, `CanRequest` |
| RFC 9204 2.1 | Emit representations in input field order. | `EncodesFields`, `decodeSection` |
| RFC 9204 2.1.1, 3.2.2, 4.3.1 | Insertions, duplicates and capacity changes cannot evict entries that are not evictable. | `Evictable`, `EvictionAllowed`, `CanEncodeInstruction` |
| RFC 9204 2.1.2 | Bound potentially blocked streams; excess blocked receipt requires connection QPACK_DECOMPRESSION_FAILED. | `EncodesFields`, `EncodingBlocked`, `BlockedLimitExceeded`, `receiveFrame` |
| RFC 9204 2.2 | Emit fields in representation order. | `decodeSection`, `decodeFrameSection`, `messageHeaders` |
| RFC 9204 2.2.1, 2.2.3 | Too-small Required Insert Count, evicted references, or references at or above it require connection QPACK_DECOMPRESSION_FAILED. | `resolveReference`, `decodeFrameSection` |
| RFC 9204 2.2.2.1 | Acknowledge completed sections with dynamic references. | `decodeFrameSection`, `flushFeedback`, `Progress` |
| RFC 9204 2.2.3, 3.1 | Invalid dynamic or static encoder references require connection QPACK_ENCODER_STREAM_ERROR. | `nameReference`, `applyEncoder`, `receiveEncoder` |
| RFC 9204 3.1 | Invalid static field indices require connection QPACK_DECOMPRESSION_FAILED. | `resolveReference`, `decodeFrameSection` |
| RFC 9204 3.2 | Duplicate dynamic entries are accepted. | `Table.insert`, `applyEncoder` |
| RFC 9204 3.2.2 | Oversized entries require connection QPACK_ENCODER_STREAM_ERROR. | `applyEncoder`, `receiveEncoder` |
| RFC 9204 3.2.3, 4.3.1 | Capacity stays within the maximum; excess receipt requires connection QPACK_ENCODER_STREAM_ERROR. | `applyEncoder`, `CanEncodeInstruction`, `receiveEncoder` |
| RFC 9204 3.2.3 | Repeat a nonzero remembered maximum in server SETTINGS. | `EarlyCompatible`, `NegotiatedValid`, `controlFrame` |
| RFC 9204 3.2.3 | Maximum zero forbids insertions and every encoder instruction. | `applyEncoder`, `Qpack.applyEncoderInstr`, `CanEncodeInstruction`, `Refinement.zero_capacity_encoder_rejected` |
| RFC 9204 4.2 | Initiate at most one encoder and one decoder stream; accept the first of each regardless of settings. | `startup`, `CoreStep.startup`, `peerPrefix` |
| RFC 9204 4.2 | Duplicate critical streams require connection H3_STREAM_CREATION_ERROR. | `peerPrefix` |
| RFC 9204 4.2 | Do not close critical streams or request their closure; closure requires connection H3_CLOSED_CRITICAL_STREAM. | `finishSending`, `stopReading`, `processFinish`, `receiveReset`, `receiveStop`, `CoreStep` |
| RFC 9204 4.4.1 | Acknowledging a stream without an unacknowledged nonzero section requires connection QPACK_DECODER_STREAM_ERROR. | `applyDecoder`, `receiveDecoder` |
| RFC 9204 4.4.3 | Zero increments or increments beyond sent insertions require connection QPACK_DECODER_STREAM_ERROR. | `applyDecoder`, `receiveDecoder` |
| RFC 9204 4.5.1.1 | An impossible encoded Required Insert Count requires connection QPACK_DECOMPRESSION_FAILED. | `reconstructRequired`, `PrefixValid`, `receiveFrame` |
| RFC 9204 4.5.1.2 | Base is nonnegative; reject Sign one with Required Insert Count at most Delta Base. | `prefixBase`, `PrefixValid`, `receiveFrame` |
| RFC 9204 4.5.4, 7.1.3 | Never-indexed occurrences remain literals with the N bit set and cannot authorize insertion. | `resolveLine`, `EncodesFields`, `CanEncodeInstruction` |
| 7.1, 10.8 | Exact payload fields, redundant lengths and clean-end truncation require H3_FRAME_ERROR at the wire boundary. | `Http3Spec.splitFrame`, `Http3Spec.checkPayload`, `Http3Spec.streamStep`, `ReceivingSource`, `CodecFault`, `faultResult` |
| RFC 9204 4.1.1, 7.4 | Decode integers through 62 bits; route over-limit request values to stream QPACK_DECOMPRESSION_FAILED and instruction values to their connection errors. | `Qpack.Limits`, `Qpack.sectionFail`, `Qpack.processEncoderStream`, `Qpack.processDecoderStream`, `ReceivingSource`, `CodecFault`, `faultResult` |

INTERFACE
Inputs: evidenced network or simulation setup, ordered decoded stream events, QPACK
instructions and field representations, HTTP application commands, send opportunities,
and monotone millisecond ticks. Outputs: queued QUIC stream commands and queued
HTTP application events. Ordinary transitions append; drain removes a prefix.
Startup places critical streams before commands accumulated before transport
readiness. Rejection discards the attempted early-data output before reissuing work.

The lower boundary is the multiplexed stream service plus the HTTP/3 and QPACK codecs.
Network HTTP/3 uses QUIC and proves setup provenance from TLS and origin checks.
Simulation supplies explicit model assumptions; it does not claim network authentication.
Frame corresponds to Http3Spec.Frame in protocols/http3/verification/spec:
HEADERS and PUSH_PROMISE payload Bytes are represented here by Section after
Qpack prefix and representation parsing. EncoderInstr corresponds exactly
to Qpack.EncoderInstr, DecoderInstr to Qpack.DecoderInstr, Rep to Qpack.Rep,
FieldRef to Qpack.FieldRef, InsRef to Qpack.InsRef, and FieldLine to Qpack.FieldLine.
The lower codecs validate byte lengths, varints, Huffman coding and prefix
reconstruction under their protocol specs; malformed input is an explicit event.
This engine validates placement, message state, settings, dynamic table lifetime,
blocking, promises, cancellation and application delivery. No wire layout is
redefined here. A stream event is supplied once, in QUIC order, and a complete
frame is never supplied after a reported truncated frame.

The upper boundary supplies HTTP origin authorization, method/cache semantics,
content coding and replay policy, and owns any TCP connection behind CONNECT.
TLS authenticates origins; these are not untrusted peer booleans.
Origin authorization is checked before requests and pushed content are used.
The endpoint is not an intermediary: translation, cache implementation, TCP
proxy policy and extensions that change existing meanings are outside its scope.
Both client and server roles, push, CONNECT, informational responses, trailers,
dynamic QPACK and early data are included. SHOULD requirements are obligations
of this specification. Explicit MAY choices are transition alternatives.
Startup and decoder feedback are serviced at send opportunities, independently
of receipt. Progress is conditional on actual driver opportunities and outlet
room. No engine can force the world or stream provider to poll an outlet.

Lower.encoder and Lower.decoder transfer complete typed instructions to the
QPACK codec. It selects bytes satisfying Qpack.EncoderInstrOctets or
Qpack.DecoderInstrOctets for that instruction. Before beginning those bytes,
it requires stream and connection send credit for their actual encoded length
(RFC 9204 section 2.1.3). No application-supplied length is trusted. Encoded
sections and following blocked frames remain charged to QUIC receive windows
until processed or abandoned; moving them into pending returns no credit
(RFC 9204 section 2.2.1). QUIC reports activity even for packets without HTTP
data, enforces its negotiated idle timeout, and supplies only legal stream events.

The upper layer implements RFC 9110 method and URI-scheme semantics, RFC 9111
cache eligibility, certificate verification for each new origin and scheme
willingness (sections 3.1.2 and 3.3), and RFC 8470 replay mitigation. Service
predicates below mean those checks on the actual supplied fields, not policy
flags supplied by the peer. It never caches a pushed response marked uncacheable.
Content coding is outside this engine: that layer MUST determine data provenance
and MUST use separate contexts for confidential and attacker-controlled sources,
or leave that content uncompressed (section 10.6). A CONNECT owner translates
tunnelClosed(false) to TCP half-close, tunnelClosed(true) to close/reset when
supported, and TCP failure to tunnelFailure (section 4.4).
-/

noncomputable section

namespace Http3Engine

/-- RFC 9114 sections 4.2 and 7.1: uninterpreted octets. -/
abbrev Bytes := List UInt8

/-- RFC 9114 section 4.2: ASCII field and pseudo-header names. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

/-- RFC 9114 sections 6 and 7: QUIC variable integer domain. -/
def VarInt (n : Nat) : Prop := n ≤ Http3Spec.varintMax

/-- RFC 9000 section 2.1: QUIC supplies stream identifiers in its
sixty-two-bit domain, including implicitly opened peer streams. -/
def ProviderStreamId (id : Nat) : Prop := VarInt id

/-- RFC 9114 sections 6.1 and 6.2: endpoint roles, from the protocol specification. -/
abbrev Role := Http3Spec.Role

/-- RFC 9000 sections 2.1, 19.4 and 19.8: a FIN or RESET callback
belongs to a bidirectional stream or a peer-initiated unidirectional stream.
QUIC handles a frame naming a send-only stream as STREAM_STATE_ERROR. -/
def ProviderReceiveDirection (role : Role) (id : Nat) : Prop :=
  id % 4 < 2 ∨ id % 4 = if role = .client then 3 else 2

/-- RFC 9000 sections 2.1 and 19.5: STOP_SENDING requests closure of
our sending direction. A receive-only stream never supplies this callback;
the QUIC provider handles the corresponding transport error. -/
def ProviderSendDirection (role : Role) (id : Nat) : Prop :=
  id % 4 < 2 ∨ id % 4 = if role = .client then 2 else 3

/-- RFC 9114 section 8.1 and RFC 9204 section 6: semantic error codes. -/
inductive Error where
  | noError | general | internal | streamCreation | closedCritical | frameUnexpected
  | frame | excessiveLoad | id | settings | missingSettings | requestRejected
  | requestCancelled | requestIncomplete | message | connect | versionFallback
  | decompression | encoderStream | decoderStream
  | unknown (code : Nat)
  deriving DecidableEq, Repr

/-- RFC 9114 section 8.1 and RFC 9204 section 6: only application closure
uses this mapping. Transport errors never pass through it. -/
def Error.code : Error → Nat
  | .noError => Http3Spec.H3Error.noError.code
  | .general => Http3Spec.H3Error.generalProtocolError.code
  | .internal => Http3Spec.H3Error.internalError.code
  | .streamCreation => Http3Spec.H3Error.streamCreationError.code
  | .closedCritical => Http3Spec.H3Error.closedCriticalStream.code
  | .frameUnexpected => Http3Spec.H3Error.frameUnexpected.code
  | .frame => Http3Spec.H3Error.frameError.code
  | .excessiveLoad => Http3Spec.H3Error.excessiveLoad.code
  | .id => Http3Spec.H3Error.idError.code
  | .settings => Http3Spec.H3Error.settingsError.code
  | .missingSettings => Http3Spec.H3Error.missingSettings.code
  | .requestRejected => Http3Spec.H3Error.requestRejected.code
  | .requestCancelled => Http3Spec.H3Error.requestCancelled.code
  | .requestIncomplete => Http3Spec.H3Error.requestIncomplete.code
  | .message => Http3Spec.H3Error.messageError.code
  | .connect => Http3Spec.H3Error.connectError.code
  | .versionFallback => Http3Spec.H3Error.versionFallback.code
  | .decompression => 0x200
  | .encoderStream => 0x201
  | .decoderStream => 0x202
  | .unknown code => code

/-- The shared HTTP error vocabulary embedded in the endpoint's HTTP and QPACK
error vocabulary. Incoming codes are interpreted by their numeric value. -/
def Error.ofHttpError : Http3Spec.H3Error → Error
  | .noError => .noError
  | .generalProtocolError => .general
  | .internalError => .internal
  | .streamCreationError => .streamCreation
  | .closedCriticalStream => .closedCritical
  | .frameUnexpected => .frameUnexpected
  | .frameError => .frame
  | .excessiveLoad => .excessiveLoad
  | .idError => .id
  | .settingsError => .settings
  | .missingSettings => .missingSettings
  | .requestRejected => .requestRejected
  | .requestCancelled => .requestCancelled
  | .requestIncomplete => .requestIncomplete
  | .messageError => .message
  | .connectError => .connect
  | .versionFallback => .versionFallback

/-- RFC 9000 sections 19.4 and 19.5: the stream provider reports a QUIC
application error code, whose wire domain is a variable-length integer.
Unknown HTTP error meanings do not enlarge that transport domain. -/
def ProviderApplicationError (error : Error) : Prop := VarInt error.code

/-- RFC 9114 section 8: stream faults can be escalated to connection faults. -/
inductive Scope where
  | stream | connection
  deriving DecidableEq, Repr

/-- RFC 9114 section 8: fault together with its minimum scope. -/
structure Fault where
  error : Error
  scope : Scope
  deriving DecidableEq, Repr

/- RFC 9114 sections 4.2.2 and 10.5.1: decompressed size includes overhead. -/
def fieldSize (fs : List FieldLine) : Nat :=
  (fs.map fun f => f.«name».length + f.value.length + 32).sum

/- RFC 9114 section 4.1.2, referencing HTTP token syntax. -/
def TokenChar (b : UInt8) (lowercase : Bool) : Prop :=
  (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
  (lowercase = false ∧ 65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b ∈ ascii "!#$%&'*+-.^_`|~"

/- RFC 9114 sections 4.1.2 and 4.2: nonempty field-name token. -/
def Token (bs : Bytes) (lowercase : Bool) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, TokenChar b lowercase

/- RFC 9110 section 5.5 applied to every field line of a decoded section:
   SP and HTAB are removed at both ends of each HTTP field value, and
   pseudo-header values are evaluated as sent (`Http3Spec.fieldValue`). -/
def normalize (fs : List FieldLine) : List FieldLine :=
  Http3Spec.Fields.normalize fs

/- RFC 9114 section 4.1.2: Content-Length is a nonnegative decimal number. -/
def decimal (bs : Bytes) : Option Nat :=
  HttpSemantics.decimal (Http3Spec.semanticsBytes bs)

/- RFC 9114 sections 4.3.1, 4.3.2: at most one value for each pseudo-header. -/
def values (fs : List FieldLine) («name» : String) : List Bytes :=
  (fs.filter fun f => f.«name» == ascii «name»).map Qpack.FieldLine.value

/-- RFC 9114 section 4.3: repair never hides a pseudo-header after a regular field. -/
def PseudoOrder (fs : List FieldLine) : Prop :=
  HttpSemantics.pseudoOrder false (Http3Spec.Fields.projectFields fs) = true

/-- RFC 9110 section 8.6 and RFC 9114 section 4.3.1: a receiver may repair
identical decimal Content-Length values and interpret repeated identical
authority values as one. Use the shared repeated-length rule and retain the
first decimal spelling. The old empty-member filter incorrectly repaired
invalid HTTP/3 lists such as "42,,42"; its decimal serializer also needlessly
required unbounded arithmetic. QPACK protection survives both replacements. -/
def repairFields (fs : List FieldLine) : List FieldLine := by
  classical
  exact if ¬ PseudoOrder fs then fs else
    let fs := Http3Spec.Fields.repairContentLength fs
    match (values fs ":authority").head? with
    | none => fs
    | some a => if (values fs ":authority").all (fun v => v == a) then
        Http3Spec.Fields.replaceRepeated fs (ascii ":authority") a else fs

example : repairFields [⟨ascii "content-length", ascii "042, 42", true⟩] =
    [⟨ascii "content-length", ascii "042", true⟩] := by
  have ordered : PseudoOrder [⟨ascii "content-length", ascii "042, 42", true⟩] := by
    unfold PseudoOrder
    decide +kernel
  simp only [repairFields, ordered, not_true_eq_false, ite_false]
  decide +kernel

example : repairFields [⟨ascii "content-length", ascii "42,,42", false⟩] =
    [⟨ascii "content-length", ascii "42,,42", false⟩] := by
  have ordered : PseudoOrder [⟨ascii "content-length", ascii "42,,42", false⟩] := by
    unfold PseudoOrder
    decide +kernel
  simp only [repairFields, ordered, not_true_eq_false, ite_false]
  decide +kernel

/-- RFC 9114 sections 4.2 and 4.3 use the shared field grammar. This engine
chooses to reject unrepaired repeated pseudo-headers and Content-Length;
repairFields supplies the explicit permitted receiver alternative. Trailer
Content-Length stays a trailer and never participates in framing (RFC 9110
sections 6.5.1 and 8.6). Neither policy is a duplicated grammar. -/
def Fields (fs : List FieldLine) (response trailers : Bool) : Prop :=
  HttpSemantics.sectionFields .http3
    (if trailers then .trailers else if response then .response else .request)
    (fun _ => false) (Http3Spec.Fields.projectFields fs) = true ∧
  HttpSemantics.pseudoUnique (Http3Spec.Fields.projectFields fs) = true ∧
  (trailers = false →
    HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fs) = .absent ∨
    ∃ value, HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fs) = .value value)

/-- RFC 3986 section 3.1: scheme names compare case-insensitively. -/
def HttpScheme (scheme : Bytes) : Prop := Http3Spec.isHttpScheme scheme = true

/-- RFC 9110 section 9.3.6 and RFC 9114 section 4.4: shared CONNECT
authority syntax includes an explicit valid TCP port, including zero. -/
def AuthorityForm (authority : Bytes) : Prop :=
  Http3Spec.isAuthorityForm authority = true

example : AuthorityForm (ascii "example.com:443") := by unfold AuthorityForm; decide +kernel
example : AuthorityForm (ascii "example.com:0") := by unfold AuthorityForm; decide +kernel
example : ¬ AuthorityForm (ascii "example.com:65536") := by unfold AuthorityForm; decide +kernel
example : ¬ AuthorityForm (ascii "example.com") := by unfold AuthorityForm; decide +kernel

example : Http3Spec.teBad true (ascii "te", ascii "trailers, TRAILERS") = false := by decide +kernel
example : Http3Spec.teBad true (ascii "te", ascii "trailers, gzip") = true := by decide +kernel
example : Http3Spec.teBad false (ascii "te", ascii "trailers") = true := by decide +kernel
example : HttpSemantics.teSendValid (Http3Spec.Fields.projectFields
    [⟨ascii "te", ascii "trailers,,trailers", false⟩]) = false := by decide +kernel

/-- RFC 9114 sections 4.3.1 and 4.4; RFC 3986 sections 3.1 through 3.4:
request control grammar has one shared definition. The old second grammar
queried extension-scheme requirements using the raw scheme's case; scheme
semantics must use the canonical case. HTTP and HTTPS authority requirements
cannot be waived by the extension callback. -/
def RequestFields (fs : List FieldLine) (requiresAuthority : Bytes → Prop) : Prop := by
  classical
  exact Fields fs false false ∧
    HttpSemantics.requestPseudo .http3
      (fun scheme => decide (requiresAuthority (Http3Spec.protocolBytes scheme)))
      (Http3Spec.Fields.projectFields fs) = true

/-- RFC 9114 sections 4.3.2 and 4.5: one valid shared status grammar, with
the numeric status tied to the actual pseudo-header value. -/
def ResponseFields (fs : List FieldLine) (status : Nat) : Prop :=
  Fields fs true false ∧ HttpSemantics.responsePseudo (Http3Spec.Fields.projectFields fs) = true ∧
  ∃ raw, HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fs) (HttpSemantics.ascii ":status") = [raw] ∧
    HttpSemantics.parseStatus raw = some status

/-- RFC 9114 sections 4.1.2 and 4.3: receiving retains the common field
grammar independently of whether Content-Length defines message content. -/
def ReceivingFields (fs : List FieldLine) (response : Bool) : Prop :=
  HttpSemantics.sectionFields .http3 (if response then .response else .request)
    (fun _ => false) (Http3Spec.Fields.projectFields fs) = true ∧
  HttpSemantics.pseudoUnique (Http3Spec.Fields.projectFields fs) = true

/-- RFC 9114 section 4.1.2 and RFC 9110 section 9.3.6: the receiver chooses
to reject optional malformed length declarations, but ignores declarations
for messages with no content. In particular, successful CONNECT responses
MUST ignore every Content-Length field, including an invalid value. -/
def ReceivedFieldLength (kind : Http3Spec.MsgKind) (method : Option Bytes)
    (status : Option Nat) (fs : List FieldLine) : Prop :=
  let checked := Http3Spec.contentLengthRule (Http3Spec.definedWithContent kind method status)
    (HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fs))
  checked.1.must = false ∧ checked.1.may = false

def ReceivingRequestFields (fs : List FieldLine) (requiresAuthority : Bytes → Prop) : Prop := by
  classical
  exact ReceivingFields fs false ∧
    HttpSemantics.requestPseudo .http3
      (fun scheme => decide (requiresAuthority (Http3Spec.protocolBytes scheme)))
      (Http3Spec.Fields.projectFields fs) = true ∧
    ReceivedFieldLength .request (values fs ":method").head? none fs

def ReceivingResponseFields (method : Option Bytes) (fs : List FieldLine) (status : Nat) : Prop :=
  ReceivingFields fs true ∧ HttpSemantics.responsePseudo (Http3Spec.Fields.projectFields fs) = true ∧
  (∃ raw, HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fs) (HttpSemantics.ascii ":status") = [raw] ∧
    HttpSemantics.parseStatus raw = some status) ∧
  ReceivedFieldLength .response method (some status) fs

def grammarGet : List FieldLine :=
  [⟨ascii ":method", ascii "GET", false⟩, ⟨ascii ":scheme", ascii "https", false⟩,
    ⟨ascii ":authority", ascii "[::1]:443", false⟩, ⟨ascii ":path", ascii "/p?q=%20", false⟩]

example : RequestFields grammarGet (fun _ => False) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, fun _ => Or.inl (by decide +kernel)⟩, ?_⟩
  simp only [decide_false]
  decide +kernel

example : ¬ RequestFields (grammarGet ++ [⟨ascii ":authority", ascii "[::1]:443", false⟩])
    (fun _ => False) := by
  intro accepted
  have unique := accepted.1.2.1
  revert unique
  decide +kernel

example : ¬ Fields (grammarGet ++ [⟨ascii "connection", ascii "close", false⟩]) false false := by
  intro accepted
  have grammar := accepted.1
  revert grammar
  decide +kernel

example : ¬ Fields (grammarGet ++ [⟨ascii "content-length", ascii "2,2", false⟩]) false false := by
  intro accepted
  have length := accepted.2.2 rfl
  have computed : HttpSemantics.contentLength .http3
      (Http3Spec.Fields.projectFields (grammarGet ++ [⟨ascii "content-length", ascii "2,2", false⟩])) =
      .repeated 2 := by decide +kernel
  rw [computed] at length
  simp at length

example : ResponseFields [⟨ascii ":status", ascii "200", false⟩] 200 := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ => Or.inl (by decide +kernel)⟩,
    by decide +kernel, HttpSemantics.ascii "200", by decide +kernel, by decide +kernel⟩

example : ¬ ResponseFields [⟨ascii ":status", ascii "101", false⟩] 101 := by
  intro accepted
  have status := accepted.2.1
  revert status
  decide +kernel

/-- RFC 9114 section 4.1.2, RFC 9110 section 8.6: retain the declaration
classified by the shared field grammar. `Fields` admits only absent or
single-value declarations; permitted repeated-value repair happens first. -/
def contentLength (fs : List FieldLine) : Option Nat :=
  match HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fs) with
  | .value amount | .repeated amount => some amount
  | .absent | .invalid => none

/-- RFC 9114 section 4.2.1: generic HTTP applications receive joined cookies;
never-index protection survives joining. -/
def applicationFields (fs : List FieldLine) : List FieldLine :=
  let cookies := fs.filter fun f => f.«name» == ascii "cookie"
  if cookies.length ≤ 1 then fs else
    fs.filter (fun f => f.«name» != ascii "cookie") ++
      [{ «name» := ascii "cookie", value := (ascii "; ").intercalate (cookies.map Qpack.FieldLine.value), neverIndex := cookies.any Qpack.FieldLine.neverIndex }]

/-! RFC 9204 section 3.2: the dynamic table (`Entry`, `Table`, `fitEntries`,
`Table.resize`, `Table.insert`, `Table.dynamicField`) is in
`Http3EngineSpec.QpackTable`. -/

/-! RFC 9204 sections 3.2.4, 4.3, 4.4 and 4.5: instructions, references and
representations, from the QPACK specification. -/
abbrev InsRef := Qpack.InsRef
abbrev EncoderInstr := Qpack.EncoderInstr
abbrev DecoderInstr := Qpack.DecoderInstr
abbrev FieldRef := Qpack.FieldRef
abbrev Rep := Qpack.Rep

/-- RFC 9204 section 4.5.1: decoded prefix and ordered representations.
The protocol codec reconstructs RIC using this direction's maximum capacity
and insertion count at prefix arrival, and validates Delta Base. -/
structure Section where
  required : Nat
  base : Nat
  encodedRequired : Nat
  sign : Bool
  delta : Nat
  lines : List Rep
  deriving DecidableEq, Repr

/-- RFC 9114 sections 4.2.2 and 10.5.1: every representation contributes
one field's overhead, and literal octets are already a lower bound on that
field's uncompressed size. Dynamic names and indexed values can only add to
it. This lower bound is available before a blocked section can be decoded. -/
def representationMinimum : Rep → Nat
  | .indexed _ => 32
  | .literalRef _ _ value => value.length + 32
  | .literal _ «name» value => «name».length + value.length + 32

def Section.minimumSize (sec : Section) : Nat :=
  (sec.lines.map representationMinimum).sum

/-- RFC 9204 sections 2.1 and 2.2: independent live encoder and decoder state. -/
structure QpackState where
  encoding : Table := {}
  decoding : Table := {}
  knownReceived : Nat := 0
  reportedReceived : Nat := 0
  outstanding : List Outstanding := []
  feedback : List (DecoderInstr × Nat) := []
  deriving DecidableEq, Repr

/-- RFC 9204 Appendix A: the codec's fixed dictionary, without an N annotation. -/
def normativeStaticTable : List FieldLine :=
  Qpack.staticTable.map fun e => ⟨e.«name», e.value, false⟩

/-- RFC 9204 section 3.1: the codec dictionary is fixed, not configurable. -/
def StaticTable (table : List FieldLine) : Prop := table = normativeStaticTable

/-- RFC 9204 sections 3.1, 3.2.4 and 3.2.6: absolute resolution is checked
against the declared RIC and the live dynamic table, never saturating an
underflowing relative reference. -/
def resolveReference (staticTable : List FieldLine) (t : Table) (s : Section) :
    FieldRef → Option (FieldLine × Option Nat)
  | .static i => (staticTable[i]?).map fun f => ({ f with neverIndex := false }, none)
  | .relative i =>
    if i < s.base then
      let a := s.base - 1 - i
      if a < s.required then
        (t.dynamicField a).map fun field => (field, some a)
      else none
    else none
  | .postBase i =>
    let a := s.base + i
    if a < s.required then
      (t.dynamicField a).map fun field => (field, some a)
    else none

/-- RFC 9204 sections 4.5 and 7.1.3: names, values, order and the N bit are
derived from the actual representations. -/
def resolveLine (staticTable : List FieldLine) (t : Table) (s : Section) :
    Rep → Option (FieldLine × Option Nat)
  | .indexed r => resolveReference staticTable t s r
  | .literalRef never r value =>
    (resolveReference staticTable t s r).map fun p =>
      ({ «name» := p.1.«name», value, neverIndex := never }, p.2)
  | .literal never «name» value => some (⟨«name», value, never⟩, none)

/-- RFC 9204 sections 2.2 and 4.5: a section decodes all representations in order. -/
def decodeSection (staticTable : List FieldLine) (t : Table) (s : Section) :
    Option (List FieldLine × List Nat) := do
  let decoded ← s.lines.mapM (resolveLine staticTable t s)
  pure (decoded.map Prod.fst, decoded.filterMap Prod.snd)

/-- RFC 9114 sections 4.2.2 and 10.5.1: size refusal is distinct from an
invalid QPACK reference. It abandons decoding before retaining the excessive
field or constructing a complete oversized field list. -/
inductive SectionDecoded where
  | complete (fields : List FieldLine) (references : List Nat)
  | invalid
  | oversized
  deriving DecidableEq, Repr

/-- One pass with a decreasing uncompressed-size allowance. A field's spans
are borrowed for resolution; only an in-budget field is retained. Each accepted
field consumes at least thirty-two bytes of allowance. -/
def decodeWithin (resolve : Rep → Option (FieldLine × Option Nat)) (remaining : Nat) :
    List Rep → SectionDecoded
  | [] => .complete [] []
  | rep :: rest =>
    match resolve rep with
    | none => .invalid
    | some (field, reference) =>
      let cost := field.name.length + field.value.length + 32
      if remaining < cost then .oversized else
      match decodeWithin resolve (remaining - cost) rest with
      | .complete fields refs => .complete (field :: fields) (reference.toList ++ refs)
      | .invalid => .invalid
      | .oversized => .oversized

def decodeWithMaximum (staticTable : List FieldLine) (t : Table) (sec : Section)
    (maximum : Option Nat) : SectionDecoded :=
  match maximum with
  | some limit => decodeWithin (resolveLine staticTable t sec) limit sec.lines
  | none => match decodeSection staticTable t sec with
    | none => .invalid
    | some (fields, refs) => .complete fields refs

/-- RFC 9204 section 2.1.2: exact Required Insert Count for an encoder. -/
abbrev requiredCount := Qpack.requiredInsertCount

/-- RFC 9204 section 2.1.1: an entry may be evicted only after insertion
acknowledgement and the release of every outstanding section reference. -/
def Evictable (q : QpackState) (a : Nat) : Prop :=
  evictableWith q.knownReceived q.outstanding a

/-- RFC 9204 section 2.1.1: every removed entry must be evictable. -/
def EvictionAllowed (q : QpackState) (next : Table) : Prop :=
  ∀ e ∈ q.encoding.entries, e ∉ next.entries → Evictable q e.absolute

/-- RFC 9204 section 3.2.4: encoder-stream dynamic references are relative
to the most recently inserted entry and never pin entries. -/
def nameReference (staticTable : List FieldLine) (t : Table) : InsRef → Option FieldLine
  | .static i => staticTable[i]?
  | .dynamic i => (t.entries.reverse[i]?).map Entry.field

/-- RFC 9204 sections 3.2.2 and 4.3: capacity violations, oversized insertions
and unavailable references are encoder-stream errors. Maximum zero forbids
every instruction, including setting capacity to zero. -/
def applyEncoder (staticTable : List FieldLine) (maximum : Nat) (t : Table)
    (i : EncoderInstr) : Option Table := do
  if maximum = 0 then none else
  match i with
  | .setCapacity n => if n ≤ maximum then some (t.resize n) else none
  | .insertNameRef r value =>
    let f ← nameReference staticTable t r
    let e : FieldLine := ⟨f.«name», value, false⟩
    if e.«name».length + e.value.length + 32 ≤ t.capacity then some (t.insert e) else none
  | .insertLiteral «name» value =>
    let e : FieldLine := ⟨«name», value, false⟩
    if «name».length + value.length + 32 ≤ t.capacity then some (t.insert e) else none
  | .duplicate r =>
    let e ← nameReference staticTable t (.dynamic r)
    if e.«name».length + e.value.length + 32 ≤ t.capacity then some (t.insert e) else none

/-- RFC 9204 sections 2.1.4 and 4.4: feedback updates only the corresponding
outstanding section or insertion acknowledgement. A cancellation is not an ACK. -/
def applyDecoder (q : QpackState) : DecoderInstr → Option QpackState
  | .sectionAck sid => do
    let first ← q.outstanding.find? fun o => o.stream == sid
    pure { q with knownReceived := max q.knownReceived first.required, outstanding := q.outstanding.erase first }
  | .streamCancel sid => some { q with
      outstanding := q.outstanding.map fun o => if o.stream == sid then o.cancel else o }
  | .insertCountIncrement n =>
    if 0 < n ∧ q.knownReceived + n ≤ q.encoding.insertCount then
      some { q with knownReceived := q.knownReceived + n }
    else none

/-- Peer feedback never allocates sender section metadata. In particular,
cancellation releases references without pretending its late ACK already
arrived. A local section quota therefore cannot refuse valid peer feedback. -/
theorem applyDecoder_storage {before after : QpackState} {instruction : DecoderInstr}
    (accepted : applyDecoder before instruction = some after) :
    outstandingStorage after.outstanding ≤ outstandingStorage before.outstanding := by
  cases instruction with
  | sectionAck stream =>
    simp only [applyDecoder] at accepted
    cases found : before.outstanding.find? (fun o => o.stream == stream) with
    | none => simp [found] at accepted
    | some entry =>
      simp [found] at accepted
      subst after
      exact erase_storage _ _
  | streamCancel stream =>
    simp only [applyDecoder, Option.some.injEq] at accepted
    subst after
    exact cancel_storage _ _
  | insertCountIncrement increment =>
    simp only [applyDecoder] at accepted
    split at accepted
    · cases accepted
      exact Nat.le_refl _
    · cases accepted

/-- RFC 9114 section 7.2.4: decoded setting parameters, from the protocol specification. -/
abbrev Setting := Http3Spec.Setting

/-- RFC 9114 section 7.2.4.1 and RFC 9204 section 5: absent limits default
to unlimited field size and zero table capacity or blocked streams. -/
structure Settings where
  fields : Option Nat := none
  table : Nat := 0
  blocked : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 9114 sections 7.2.4 and 7.2.4.1: unknown settings are ignored;
senders never duplicate. Receipt of duplicates may be accepted or rejected.
Values reserved by HTTP/2 are forbidden. -/
def SettingsWellFormed (ss : List Setting) : Prop :=
  ∀ s ∈ ss, VarInt s.id ∧ VarInt s.value ∧ Http3Spec.isReservedH2Setting s.id = false

/-- RFC 9114 section 7.2.4: recognized values, choosing the first occurrence
when the permitted duplicate-acceptance alternative is used. -/
def settingsValues (ss : List Setting) : Settings :=
  { fields := (ss.find? fun s => s.id == 6).map Http3Spec.Setting.value, table := ((ss.find? fun s => s.id == 1).map Http3Spec.Setting.value).getD 0, blocked := ((ss.find? fun s => s.id == 7).map Http3Spec.Setting.value).getD 0 }

/-- RFC 9114 sections 7.2.4.1 and 7.2.4.2: send settings exactly once,
with a grease parameter as recommended. -/
def LocalSettings (ss : List Setting) : Prop :=
  SettingsWellFormed ss ∧ (ss.map Http3Spec.Setting.id).Nodup ∧
  ∃ s ∈ ss, Http3Spec.isGrease s.id = true

/-- RFC 9114 sections 7.1 and 7.2.4.2; RFC 9000 section 16: individual
setting integers can all fit while the complete SETTINGS payload exceeds the
frame-length domain. This checks the actual frame encoding, including its
length. It is a local setup refusal, not a new limit advertised to the peer. -/
def SettingsEncodable (settings : List Setting) : Bool :=
  (Http3Spec.Writing.writeFrame (.settings settings)).isSome

theorem settings_encodable_iff (settings : List Setting) :
    SettingsEncodable settings = true ↔ ∃ bytes, Http3Spec.EncodesFrame (.settings settings) bytes := by
  constructor
  · intro ready
    cases written : Http3Spec.Writing.writeFrame (.settings settings) with
    | none => simp [SettingsEncodable, written] at ready
    | some bytes => exact ⟨bytes, Http3Spec.Writing.writeFrame_sound written⟩
  · rintro ⟨bytes, encoded⟩
    obtain ⟨actual, written⟩ := Http3Spec.Writing.writeFrame_complete encoded
    simp [SettingsEncodable, written]

/-- RFC 9114 section 7.2.4.2: accepted early data forbids reducing limits
or omitting previously nondefault values. QPACK's nonzero maximum must be
unchanged, as RFC 9204 section 3.2.3 additionally requires. -/
def EarlyCompatible (old fresh : Settings) : Prop :=
  (match old.fields, fresh.fields with
   | none, none => True
   | some n, some m => n ≤ m
   | _, _ => False) ∧
  old.blocked ≤ fresh.blocked ∧ (old.table ≠ 0 → fresh.table = old.table)

/-- RFC 9114 section 7.2: frame meanings after codec parsing. -/
inductive Frame where
  | data (bytes : Bytes)
  | headers (sec : Section)
  | cancelPush (push : Nat)
  | settings (entries : List Setting)
  | pushPromise (push : Nat) (sec : Section)
  | goaway (id : Nat)
  | maxPushId (push : Nat)
  | unknown (type : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-- RFC 9114 sections 7.2.8 and 9: only unassigned frame types are unknown;
reserved HTTP/2 types remain prohibited. -/
def UnknownFrame (n : Nat) : Prop :=
  VarInt n ∧ Http3Spec.isDefinedFrameType n = false ∧ Http3Spec.isReservedH2FrameType n = false

/-- RFC 9114 section 4.1: independent message directions. -/
inductive Phase where
  | initial | body | trailers | finished | abandoned
  deriving DecidableEq, Repr

/-- RFC 9114 sections 4.1, 4.1.2 and 4.4: message framing and body accounting. -/
structure Message where
  phase : Phase := .initial
  fields : List FieldLine := []
  length : Option Nat := none
  content : Nat := 0
  status : Option Nat := none
  complete : Bool := false
  deriving DecidableEq, Repr

/-- RFC 9114 sections 6.1, 6.2 and RFC 9204 section 4.2: stream kinds. -/
inductive Kind where
  | prefix | request | control | encoder | decoder | pushPrefix
  | push (id : Nat)
  | ignored
  deriving DecidableEq, Repr

/-- RFC 9204 section 4.5.1: fixed-size metadata for the section begun on
this stream. The provider retains the body while its dependencies are absent. -/
structure RequiredSection where
  encoded : Nat
  required : Nat
  arrival : Nat
  push : Option Nat
  deriving DecidableEq, Repr

structure StartedSection where
  wire : Qpack.Interface.Prefix
  required : Nat
  base : Nat
  arrival : Nat
  push : Option Nat
  deriving DecidableEq, Repr

def StartedSection.section (head : StartedSection) (lines : List Rep) : Section :=
  ⟨head.required, head.base, head.wire.encodedRequired, head.wire.sign, head.wire.delta, lines⟩

def StartedSection.frame (head : StartedSection) (sec : Section) : Frame :=
  match head.push with
  | none => .headers sec
  | some push => .pushPromise push sec

/-- RFC 9114 sections 4.1 and 6: ordered retained state includes FIN and
the fixed metadata of a section whose bytes still belong to the provider. -/
inductive Pending where
  | frame (value : Frame)
  | finish
  /-- One fixed-size prefix while the provider retains the unread body.
  Arrival-time reconstruction survives later encoder-stream insertions. -/
  | started (head : StartedSection)
  /-- RIC is already reconstructed even when Delta Base has not arrived. -/
  | required (count : RequiredSection)
  deriving DecidableEq, Repr

/-- RFC 9114 sections 4.1 and 6: send and receive halves are independent.
Processing is an upper-layer observation used to prohibit false rejection. -/
structure Stream where
  kind : Kind
  isLocal : Bool
  receiving : Message := {}
  sending : Message := {}
  /-- RFC 9110 sections 6.4.1 and 8.6: the live sender retains fields,
  cached decisions and a bounded count, never a body or frame history. -/
  sender : Http3Spec.MessageStream.Sender := {}
  requestFields : List FieldLine := []
  /-- The actual URI-owner input for a locally generated request. It is not
  reconstructed from the fields later in a completion proof. -/
  requestTarget : Option HttpSemantics.TargetControl := none
  processed : Bool := false
  peerAskedRejected : Bool := false
  cancellationNotified : Bool := false
  decodingAbandoned : Bool := false
  tunnel : Bool := false
  pending : List Pending := []
  settingsSeen : Bool := false
  receivingOpen : Bool := true
  sendingOpen : Bool := true
  deriving DecidableEq, Repr

/-- RFC 9114 sections 4.6 and 6.2.2: promises and streams may arrive in either
order. Parent associations are emitted as Upper.promised events. Section 4.6
says those associations do not affect protocol operation; the old parents list
duplicated application observations and grew with every referencing request. -/
structure Push where
  fields : Option (List FieldLine) := none
  /-- Preserve the accepted receiver choice without retaining a second field
  list. Raw fields still support exact duplicate-promise comparison. -/
  repaired : Bool := false
  stream : Option Nat := none
  cancelled : Bool := false
  usable : Bool := false
  delivered : Bool := false
  firstSeen : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 9114 sections 3.1, 3.3, 4.6 and 10.9: upper-layer origin/method
semantics, fixed by authenticated configuration rather than peer assertions. -/
structure HttpServices where
  /-- Sections 3.1.2 and 3.3: authenticated origin and willingness to serve its scheme. -/
  authoritative : List FieldLine → Prop
  /-- RFC 9110 section 9.2.1: known safe semantics, including extension methods. -/
  safe : List FieldLine → Prop
  /-- RFC 9110 section 9.2.3: the actual promised request permits caching. -/
  cacheableRequest : List FieldLine → Prop
  /-- RFC 9110 section 9.2.2: actual request semantics, including known extensions. -/
  idempotent : List FieldLine → Prop
  /-- RFC 8470: this request may be replayed under the installed mitigation. -/
  replaySafe : List FieldLine → Prop
  /-- RFC 9111 section 3: the actual response may be stored. -/
  cacheableResponse : List FieldLine → List FieldLine → Prop
  /-- RFC 9114 section 4.3.1: scheme definitions decide mandatory authority. -/
  mandatoryAuthority : Bytes → Prop
  /-- Shared sending policy supplied by the HTTP owner for the actual request.
  The engine installs the actual target and HTTP/3 version context below. -/
  sending : List FieldLine → HttpSemantics.SendContext
  /-- RFC 9110 section 8.6: the hypothetical GET/200 representation length
  for HEAD/304 is application knowledge, not the response's declared value. -/
  representation : List FieldLine → List FieldLine → Option Nat

/-- RFC 9114 sections 3.2, 6 and 10: integration configuration.
The static dictionary is the exact RFC 9204 Appendix A dictionary supplied
by the protocol codec; the table value is not an application choice. -/
structure Config where
  role : Role
  localSettings : List Setting
  staticTable : List FieldLine
  http : HttpServices
  maxBidirectional : Nat
  bidirectionalCredit : Nat
  maxUnidirectional : Nat
  unidirectionalCredit : Nat
  pushWaitMilliseconds : Nat
  idleTimeoutMilliseconds : Nat
  maximumRememberedPushes : Nat
  maximumUnknownBytes : Nat
  /-- Trusted application row admission may report busy. The three local
  critical streams have separate reserved slots and do not spend this limit. -/
  maximumLocalStreams : Nat := 1024
  /-- Local API storage bounds trusted submissions. Incoming fields use the
  advertised setting instead. The shared sender reports capacity refusal. -/
  senderLimits : Http3Spec.MessageStream.Limits := ⟨Http3Spec.varintMax, Http3Spec.varintMax⟩

/-- RFC 9114 sections 6.1, 6.2, 7.2.4.1 and 10.5: SHOULD-level transport
and resource provisions are part of conformance.

The local SETTINGS must carry SETTINGS_MAX_FIELD_SECTION_SIZE. Its absence
means "unlimited" (section 7.2.4.1), which would leave every peer field
section, every retained request field list and the QPACK string workspace
unbounded. Sections 4.2.2 and 10.5.1 name this setting as the mechanism that
bounds field sections; the approved capacity mechanism bounds them only by
what we advertise, so the advertisement is required here. Any value is
allowed, so no RFC rule is narrowed. The whole local SETTINGS frame must also
have an encoding. The former per-setting checks alone could admit a setup whose
mandatory first control frame could never be written (sections 7.1 and 7.2.4.2). -/
def ConfigValid (c : Config) : Prop :=
  LocalSettings c.localSettings ∧ StaticTable c.staticTable ∧
  3 ≤ c.maxUnidirectional ∧ 1024 ≤ c.unidirectionalCredit ∧
  (c.role = .server → 100 ≤ c.maxBidirectional ∧ 0 < c.bidirectionalCredit) ∧
  (∀ scheme, HttpScheme scheme → c.http.mandatoryAuthority scheme) ∧
  0 < c.pushWaitMilliseconds ∧ 0 < c.idleTimeoutMilliseconds ∧
  0 < c.maximumRememberedPushes ∧ 0 < c.maximumUnknownBytes ∧
  (settingsValues c.localSettings).fields ≠ none ∧ SettingsEncodable c.localSettings = true

theorem config_settings_encodable {c : Config} (valid : ConfigValid c) :
    ∃ bytes, Http3Spec.EncodesFrame (.settings c.localSettings) bytes := by
  rcases valid with ⟨_, _, _, _, _, _, _, _, _, _, _, ready⟩
  exact (settings_encodable_iff _).1 ready

/-- The advertised SETTINGS_MAX_FIELD_SECTION_SIZE. `ConfigValid` requires
it to be present, so the default is never used for a valid configuration. -/
def Config.fieldMax (c : Config) : Nat := (settingsValues c.localSettings).fields.getD 0

inductive Critical where
  | control | encoder | decoder
  deriving DecidableEq, Repr

def Critical.ticket : Critical → Nat
  | .control => 0
  | .encoder => 1
  | .decoder => 2

def Critical.type : Critical → Nat
  | .control => 0
  | .encoder => 2
  | .decoder => 3

/-- RFC 9114 sections 6 and 8: lower-layer command queue. -/
inductive Lower where
  | requestOpen (request : Http3Stream.OpenRequest)
  | prefix (stream type : Nat)
  | pushHeader (stream push : Nat)
  | frame (stream : Nat) (value : Frame)
  | encoder (stream : Nat) (value : EncoderInstr)
  | decoder (stream : Nat) (value : DecoderInstr)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | stop (stream : Nat) (error : Error)
  | close (error : Error)
  | shutdown (cause : Http3Stream.CloseCause)
  | keepalive
  | discardEarly (oldEpoch newEpoch : Nat)
  | raw (stream : Nat) (bytes : Bytes)
  deriving DecidableEq, Repr

def Lower.epochBarrier : Lower → Bool
  | .discardEarly _ _ => true
  | _ => false

/-- RFC 9114 sections 3 through 5: upper-layer event queue. Incomplete
responses are never emitted as complete; retry certainty is explicit. -/
inductive Upper where
  | allocated (request : Http3Stream.OpenRequest) (stream : Nat)
  | allocationFailed (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure)
  | request (stream : Nat) (fields : List FieldLine)
  | informational (stream status : Nat) (fields : List FieldLine)
  | response (stream status : Nat) (fields : List FieldLine)
  | pushedResponse (stream push status : Nat) (fields : List FieldLine) (cacheable : Bool)
  | data (stream : Nat) (bytes : Bytes)
  | trailers (stream : Nat) (fields : List FieldLine)
  | complete (stream : Nat)
  | promised (parent push : Nat) (fields : List FieldLine)
  | cancelled (stream : Nat) (error : Error) (safeToRetry : Bool)
  | requestAborted (stream : Nat)
  | tunnel (stream : Nat)
  | tunnelClosed (stream : Nat) (reset : Bool)
  | goaway (id : Nat)
  | closed (cause : Http3Stream.CloseCause)
  | fallback
  | newConnection
  deriving DecidableEq, Repr

/-- RFC 9114 sections 3.1 through 3.3: facts supplied by the network setup
owner. `binding` identifies its connection evidence, not a peer field. These
values alone do not prove authentication: `SetupEvidence` binds them to that
owner's actual handshake and certificate verification result. -/
structure NetworkSetup where
  binding : Nat
  alpn : Bytes
  tlsVersion : Nat
  domainTarget : Bool
  sniSent : Bool
  alternativeHostIndication : Bool
  certificateVerified : Bool
  deriving DecidableEq, Repr

/-- Simulation is explicit. A world supplies a stream-service model and origin
policy under this binding. It does not manufacture TLS or certificate facts. -/
structure SimulationSetup where
  binding : Nat
  earlyDataSupported : Bool := false
  deriving DecidableEq, Repr

inductive SetupOrigin where
  | network (facts : NetworkSetup)
  | simulation (assumptions : SimulationSetup)
  deriving DecidableEq, Repr

/-- RFC 9114 sections 3 and 7.2.4.2: common service setup and separate network
provenance. The server decides early acceptance before exposing HTTP input.
The client receives its verdict through an epoch-qualified provider event. -/
structure Negotiated where
  origin : SetupOrigin
  earlyAttempted : Bool
  earlyAccepted : Bool
  remembered : Option Settings
  replayMitigationsApplied : Bool
  deriving DecidableEq, Repr

/-- These predicates belong to the actual setup provider or simulation world.
The network fit proves `network` from its authenticated handshake trace and
origin checks. The simulation fit proves `simulation` from its model setup.
Neither predicate can be discharged by parsing peer-supplied booleans.
Replay evidence is also attached to that same setup binding. The full Config
argument binds endpoint role and the installed origin/replay policy to this
connection. `CanRequest` and push validation still check the actual fields
against that bound policy for every origin. -/
structure SetupTrust where
  network : Config → NetworkSetup → Bool → Bool → Option Settings → Prop
  simulation : Config → SimulationSetup → Bool → Bool → Option Settings → Prop
  replay : Config → SetupOrigin → Prop

def SetupEvidence (trust : SetupTrust) (c : Config) (n : Negotiated) : Prop :=
  (match n.origin with
    | .network facts => trust.network c facts n.earlyAttempted n.earlyAccepted n.remembered
    | .simulation assumptions => trust.simulation c assumptions n.earlyAttempted n.earlyAccepted n.remembered) ∧
  (n.earlyAttempted = true → trust.replay c n.origin)

/-- An established-only provider does not implement early data. It can prove
this profile without weakening the full optional early-data contract. -/
def EstablishedOnly (n : Negotiated) : Prop :=
  n.earlyAttempted = false ∧ n.earlyAccepted = false

/-- RFC 9114 sections 3.1, 3.2 and 10.9: structural admission checks.
Network use retains TLS, h3, host indication and certificate requirements.
Simulation has its own explicit assumptions. All real starts additionally
require `SetupEvidence`; a valid-looking value is not authentication evidence. -/
def NegotiatedValid (c : Config) (n : Negotiated) : Prop :=
  (match n.origin with
   | .network facts =>
     facts.binding < Http3Stream.counterBound ∧
     facts.alpn = ascii "h3" ∧ 0x0304 ≤ facts.tlsVersion ∧ facts.tlsVersion < 65536 ∧
     (c.role = .client → facts.certificateVerified = true ∧
       (facts.domainTarget = true → facts.sniSent = true ∨ facts.alternativeHostIndication = true))
   | .simulation assumptions =>
     assumptions.binding < Http3Stream.counterBound ∧
     (n.earlyAttempted = true → assumptions.earlyDataSupported = true)) ∧
  (∀ old, n.remembered = some old → VarInt old.table ∧ VarInt old.blocked ∧
    ∀ limit, old.fields = some limit → VarInt limit) ∧
  (n.earlyAttempted = true → n.replayMitigationsApplied = true) ∧
  (n.earlyAccepted = true → n.earlyAttempted = true) ∧
  (c.role = .server → n.earlyAccepted = true →
    ∃ old, n.remembered = some old ∧ EarlyCompatible old (settingsValues c.localSettings))

/-- RFC 9114 sections 4 through 7 and RFC 9204 section 2: connection state. -/
structure Connection where
  negotiated : Negotiated
  epoch : Nat := 0
  opening : Option Http3Stream.OpenRequest := none
  applicationBidi : Option Http3Stream.OpenRequest := none
  applicationUni : Option Http3Stream.OpenRequest := none
  availableBidi : Option Nat := none
  availableUni : Option Nat := none
  nextOpenTicket : Nat := 3
  streamIds : List Nat := []
  pushIds : List Nat := []
  pushPermissions : List Nat := []
  streams : Nat → Option Stream := fun _ => none
  pushes : Nat → Option Push := fun _ => none
  peerSettings : Settings := {}
  settingsReceived : Bool := false
  localControl : Option Nat := none
  localEncoder : Option Nat := none
  localDecoder : Option Nat := none
  peerControl : Option Nat := none
  peerEncoder : Option Nat := none
  peerDecoder : Option Nat := none
  sentGoaway : Option Nat := none
  /-- RFC 9114 section 5.2: one past every request/push exposed for
  processing in this connection. Retirement must not erase acceptance. -/
  goawayFloor : Nat := 0
  peerGoaway : Option Nat := none
  earlyPending : Bool := false
  restartPending : Option Nat := none
  deferredControl : List Frame := []
  originUsable : Bool := true
  sentMaximumPush : Option Nat := none
  peerMaximumPush : Option Nat := none
  qpack : QpackState := {}
  now : Nat := 0
  lastActivity : Nat := 0
  unknownBytes : Nat := 0
  pushCount : Nat := 0
  closed : Bool := false
  lower : List Lower := []
  upper : List Upper := []

/-- RFC 9114 sections 6 and 7.2.4.2: early sends use remembered settings,
otherwise limits begin at their protocol defaults. -/
def initial (c : Config) (n : Negotiated) : Connection :=
  { negotiated := n, earlyPending := c.role == .client && n.earlyAttempted && !n.earlyAccepted,
    peerSettings := if c.role = .client ∧ n.earlyAttempted then n.remembered.getD {} else {} }

/-- RFC 9114 section 6: update one stream without changing other streams. -/
def putStream (s : Connection) (id : Nat) (v : Stream) : Connection :=
  { s with streams := fun x => if x = id then some v else s.streams x, streamIds := if id ∈ s.streamIds then s.streamIds else s.streamIds ++ [id] }

/-- RFC 9000 section 2.1: endpoint ownership is encoded in the stream ID. -/
def localStreamId (c : Config) (id : Nat) : Bool :=
  id % 2 == (if c.role = .client then 0 else 1)

/-- Retained peer rows of one direction, including closed rows that have not
yet retired. Returning transport credit before retirement would overbook HTTP
storage even though QUIC has already closed the stream (RFC 9000 section 4.6). -/
def peerRowCount (c : Config) (s : Connection) (bidi : Bool) : Nat :=
  s.streamIds.countP fun id => !localStreamId c id && (decide (id % 4 < 2) == bidi)

/-- An explicit stream-provider duty, not an HTTP error or a new peer limit.
The provider exposes a new peer stream only against previously granted credit.
It must not renew that credit merely because QUIC closed a retained HTTP row.
The counters are per direction, as MAX_STREAMS requires (RFC 9000 section 4.6). -/
def PeerOpenCredit (c : Config) (s : Connection) (id : Nat) : Prop :=
  peerRowCount c s (decide (id % 4 < 2)) <
    if id % 4 < 2 then c.maxBidirectional else c.maxUnidirectional

/-- Local critical identities reserve their row before the provider allocates
them. An application cannot take that slot while the callback is pending. -/
def localRowSlots (c : Config) (s : Connection) : Nat :=
  s.streamIds.countP (localStreamId c) +
    [s.localControl, s.localEncoder, s.localDecoder].countP Option.isNone

/-- API-level busy refusal applies only to trusted local requests, pushes and
unknown streams. Peer admission uses its separately granted stream credit.
Unclaimed allocations live in two fixed result slots, not in the row table. -/
def LocalRowRoom (c : Config) (s : Connection) : Prop :=
  localRowSlots c s < c.maximumLocalStreams + 3

instance (c : Config) (s : Connection) (id : Nat) : Decidable (PeerOpenCredit c s id) :=
  inferInstanceAs (Decidable (_ < _))

instance (c : Config) (s : Connection) : Decidable (LocalRowRoom c s) :=
  inferInstanceAs (Decidable (_ < _))

/-- RFC 9114 sections 4.1, 4.4 and 6: once both halves are terminal and
all deferred frames are resolved, only already-owned output notifications can
remain. Critical streams remain until connection disposal. Client cancellation
must have been reported, or its response completed, before forgetting its row.
Provider ID non-reuse is a trace duty, not a lifetime HTTP allocation bitmap. -/
def Retirable (c : Config) (s : Connection) (id : Nat) : Prop :=
  ∃ r, s.streams id = some r ∧ r.receivingOpen = false ∧ r.sendingOpen = false ∧
    r.pending = [] ∧ r.kind ≠ .control ∧ r.kind ≠ .encoder ∧ r.kind ≠ .decoder ∧
    (c.role = .server ∨ r.receiving.complete = true ∨ r.cancellationNotified = true ∨ r.kind = .ignored) ∧
    id ∈ s.streamIds

/-- Erase the row and its live index entry (core's `Admission.clearAt` and
`Admission.eraseKey`). Everything else, the output queues included, stays. -/
def retireStream (s : Connection) (id : Nat) : Connection :=
  { s with
    streams := Admission.clearAt none s.streams id
    streamIds := Admission.eraseKey _root_.id id s.streamIds }

theorem retireStream_absent (s : Connection) (id : Nat) :
    (retireStream s id).streams id = none ∧ id ∉ (retireStream s id).streamIds :=
  ⟨Admission.clearAt_self none s.streams id, Admission.not_mem_eraseKey_self id s.streamIds⟩

theorem retireStream_other (s : Connection) (id other : Nat) (different : other ≠ id) :
    (retireStream s id).streams other = s.streams other :=
  Admission.clearAt_of_ne none s.streams different

theorem retireStream_outputs (s : Connection) (id : Nat) :
    (retireStream s id).lower = s.lower ∧ (retireStream s id).upper = s.upper := ⟨rfl, rfl⟩

/-- RFC 9114 section 4.6: push identities survive every update. -/
def putPush (s : Connection) (id : Nat) (v : Push) : Connection :=
  { s with pushes := fun x => if x = id then some v else s.pushes x, pushIds := if id ∈ s.pushIds then s.pushIds else s.pushIds ++ [id] }

/-- The client keeps only live or unused granted permissions. Every lower
permitted ID absent from this set denotes a consumed, discarded push, not an
unknown identity. This complement summary preserves duplicate-stream detection
without storing one tombstone per completed push (RFC 9114 section 6.2.2). -/
def grantedPushes (s : Connection) : Nat :=
  match s.sentMaximumPush with | none => 0 | some maximum => maximum + 1

def DiscardedPush (s : Connection) (push : Nat) : Prop :=
  push < grantedPushes s ∧ push ∉ s.pushPermissions

/-- RFC 9114 section 7.2.5 permits discarding a received, consumed push.
Client cancellation alone does not prove consumption; its permission remains
reserved. Servers can discard finished or cancelled local pushes because their
monotone allocation count records which IDs they have promised. Completion
notifications own their values in the output queue and do not borrow the push
row, so they do not delay retirement. -/
def PushRetirable (c : Config) (s : Connection) (push : Nat) : Prop :=
  ∃ p, s.pushes push = some p ∧
    (if c.role = .client then
      p.delivered = true ∧ ∃ id, p.stream = some id ∧ s.streams id = none
    else (p.delivered = true ∨ p.cancelled = true) ∧
      ∀ id, p.stream = some id → s.streams id = none) ∧ push ∈ s.pushIds

/-- Erase the push row, its live index entry and its permission (core's
`Admission.clearAt` and `Admission.eraseKey`). The grant bound stays, so the
identity still reads as consumed (`DiscardedPush`). -/
def retirePush (s : Connection) (push : Nat) : Connection :=
  { s with
    pushes := Admission.clearAt none s.pushes push
    pushIds := Admission.eraseKey id push s.pushIds
    pushPermissions := Admission.eraseKey id push s.pushPermissions }

theorem retirePush_absent (s : Connection) (push : Nat) :
    (retirePush s push).pushes push = none ∧ push ∉ (retirePush s push).pushIds ∧
    push ∉ (retirePush s push).pushPermissions :=
  ⟨Admission.clearAt_self none s.pushes push, Admission.not_mem_eraseKey_self push s.pushIds,
    Admission.not_mem_eraseKey_self push s.pushPermissions⟩

theorem retirePush_permission_bound (s : Connection) (push : Nat) :
    (retirePush s push).pushPermissions.length ≤ s.pushPermissions.length :=
  Admission.length_eraseKey_le id push s.pushPermissions

theorem retirePush_outputs (s : Connection) (push : Nat) :
    (retirePush s push).lower = s.lower ∧ (retirePush s push).upper = s.upper := ⟨rfl, rfl⟩

/-- RFC 9114 section 5.2: upper-layer delivery is acceptance for the
GOAWAY boundary. Informational pushed responses also expose that push to
the application, even before its final response headers arrive. -/
def acceptedIdentifier (s : Connection) : Upper → Option Nat
  | .request id _ => some id
  | .pushedResponse _ push _ _ _ => some push
  | .informational id _ _ =>
    match s.streams id with
    | some r => match r.kind with | .push push => some push | _ => none
    | none => none
  | _ => none

def acceptedFloor (s : Connection) (upper : List Upper) : Nat :=
  (upper.filterMap (acceptedIdentifier s)).foldl (fun floor id => max floor (id + 1)) s.goawayFloor

/-- RFC 9114 sections 4 and 6: ordered append-only output production.
The section 5.2 acceptance floor persists after output draining and row
retirement; `initial` starts a fresh connection at zero. -/
def emit (s : Connection) (lower : List Lower := []) (upper : List Upper := []) : Connection :=
  { s with
    lower := s.lower ++ lower
    upper := s.upper ++ upper
    goawayFloor := acceptedFloor s upper }

/-- RFC 9114 sections 6.2.1 and 7.2: a control frame waits for the actual
control stream and always follows its initial SETTINGS. -/
def emitControl (s : Connection) (frame : Frame) : Connection :=
  match s.localControl with
  | some id => emit s [.frame id frame] []
  | none => { s with deferredControl := s.deferredControl ++ [frame] }

/-- RFC 9114 section 8: a connection error closes every stream implicitly. -/
def connectionError (s : Connection) (error : Error) : Connection :=
  emit { s with closed := true } [.close error] [.closed (.application error.code)]

/-- RFC 9114 sections 6.2, 7.2.8 and 10.5: unknown input has no HTTP
meaning, but its resource cost is accounted at receipt. The input crossing
the configured abuse threshold closes immediately, without retaining that
input or overflowing the counter. A later voluntary service turn cannot be
the enforcement point: more peer input could arrive before that turn. -/
def receiveUnknown (c : Config) (s : Connection) (count : Nat) : Connection :=
  if s.unknownBytes + count ≤ c.maximumUnknownBytes then
    { s with unknownBytes := s.unknownBytes + count }
  else connectionError s .excessiveLoad

/-- RFC 9114 sections 4.1.1 and 5.2: automatic retry requires idempotence
or affirmative knowledge that the request was not applied. -/
def RetrySafe (c : Config) (r : Stream) (knownUnprocessed : Bool) : Prop :=
  knownUnprocessed = true ∨ c.http.idempotent r.requestFields

/-- RFC 9204 sections 2.2.2.2 and 4.4.2: abandoned decoding retains owed
section ACKs while queuing one cancellation when dynamic state is possible.
The deduplication flag belongs to the live stream. The old connection-wide
list retained every cancelled stream forever, although cancellation requires
no such lifetime log. The stream provider rejects callbacks after retirement. -/
def abandon (c : Config) (s : Connection) (id : Nat) : Connection :=
  match s.streams id with
  | none => s
  | some r =>
    if (settingsValues c.localSettings).table = 0 ∨ r.decodingAbandoned then s else
    let next := putStream s id { r with decodingAbandoned := true }
    { next with qpack := { s.qpack with feedback := s.qpack.feedback ++ [(.streamCancel id, 0)] } }

theorem abandon_idempotent (c : Config) (s : Connection) (id : Nat) :
    abandon c (abandon c s id) id = abandon c s id := by
  cases found : s.streams id with
  | none => simp [abandon, found]
  | some r =>
    by_cases omitted : (settingsValues c.localSettings).table = 0 ∨ r.decodingAbandoned = true
    · simp [abandon, found, omitted]
    · simp [abandon, found, omitted, putStream]

/-- RFC 9114 sections 4.1.1 and 8: cancellation terminates open directions
and never retracts a complete response. -/
def cancelStream (c : Config) (s : Connection) (id : Nat) (error : Error)
    (knownUnprocessed : Bool := false) : Connection := by
  classical
  exact match s.streams id with
  | none => s
  | some r =>
    let wire := if c.role = .client ∧ error = .requestRejected ∧
      r.peerAskedRejected = false then .requestCancelled else error
    let lower : List Lower := (if r.sendingOpen then [.reset id wire] else []) ++
      (if r.receivingOpen then [.stop id wire] else [])
    let retry := decide (RetrySafe c r knownUnprocessed)
    let upper : List Upper := (if r.tunnel then [.tunnelClosed id true] else []) ++
      (if (c.role = .client ∧ r.receiving.complete) ∨ r.cancellationNotified then []
       else [.cancelled id error retry])
    let r' := { r with receivingOpen := false, sendingOpen := false, pending := [], cancellationNotified := true, peerAskedRejected := r.peerAskedRejected || (c.role == .server && wire == .requestRejected) }
    let next := abandon c (putStream s id r') id
    let next := match r.kind with
      | .push push => match next.pushes push with
        | none => next
        | some p => putPush next push { p with cancelled := true }
      | _ => next
    emit next lower upper

/-- RFC 9114 section 8: stream errors may be escalated, never downgraded. -/
def faultResult (c : Config) (s : Connection) (id : Nat) (f : Fault) (escalate : Bool) : Connection :=
  if f.scope = .connection ∨ escalate then connectionError s f.error
  else cancelStream c s id f.error


/-- RFC 9204 section 4.5.1.1: reconstruct the prefix against the insertion
count at arrival, not a later count after blocking. -/
abbrev reconstructRequired := Qpack.decodeRequiredInsertCount

/-- RFC 9204 section 4.5.1.2: sign and delta cannot produce a negative Base. -/
abbrev prefixBase := Qpack.decodeBase

def StartedSection.arrive (maximum inserts : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) : StartedSection :=
  let required := (reconstructRequired maximum inserts pfx.encodedRequired).getD 0
  ⟨pfx, required, (prefixBase required pfx.sign pfx.delta).getD 0, inserts, push⟩

/-- RFC 9204 section 4.5.1: state-dependent prefix admission at codec arrival. -/
def PrefixValid (maximum inserts : Nat) (sec : Section) : Prop :=
  reconstructRequired maximum inserts sec.encodedRequired = some sec.required ∧
  prefixBase sec.required sec.sign sec.delta = some sec.base

/-- RFC 9204 section 4.5.1: an encoder uses the exact count, but is free to
choose any nonnegative Base. -/
def SendPrefixValid (maximum : Nat) (sec : Section) : Prop :=
  (sec.required = 0 → sec.encodedRequired = 0) ∧
  (sec.required ≠ 0 → 0 < maximum / 32 ∧
    sec.encodedRequired = sec.required % (2 * (maximum / 32)) + 1) ∧
  prefixBase sec.required sec.sign sec.delta = some sec.base

/-- RFC 9114 sections 4.1 and 7.2.5: the compressed section contained in a frame. -/
def Frame.sec : Frame → Option Section
  | .headers sec => some sec
  | .pushPromise _ sec => some sec
  | _ => none

/-- Dependencies of the batch reference's retained complete sections.
Started streaming prefixes have the separate check immediately below. -/
def DependenciesPresent (s : Connection) (r : Stream) : Prop :=
  ∀ p ∈ r.pending, ∀ f sec, p = .frame f → f.sec = some sec →
    sec.required ≤ s.qpack.decoding.insertCount

/-- RFC 9204 sections 2.2.1 and 4.5.1.1: blockage starts at the prefix,
before any representations need to be retained or decoded. -/
def PrefixDependenciesPresent (s : Connection) (r : Stream) : Prop :=
  ∀ p ∈ r.pending, match p with
    | .started head => head.required ≤ s.qpack.decoding.insertCount
    | .required count => count.required ≤ s.qpack.decoding.insertCount
    | _ => True

/-- RFC 9204 section 2.2.1: a stream with any unavailable started section is blocked. -/
def Blocked (s : Connection) (id : Nat) : Prop :=
  ∃ r, s.streams id = some r ∧ (¬ DependenciesPresent s r ∨ ¬ PrefixDependenciesPresent s r)

/-- RFC 9204 section 2.1.2: count distinct identities, not sections. A finite
witness of too many simultaneously blocked streams triggers the limit. -/
def BlockedLimitExceeded (maximum : Nat) (blocked : Nat → Prop) : Prop :=
  ∃ ids : List Nat, ids.Nodup ∧ maximum < ids.length ∧ ∀ id ∈ ids, blocked id

/-- RFC 9204 section 2.1.2: potentially blocked encoder streams are counted
over every outstanding uncancelled section. -/
def EncodingBlocked (q : QpackState) (id : Nat) : Prop :=
  ∃ o ∈ q.outstanding, o.stream = id ∧ o.cancelled = false ∧ q.knownReceived < o.required

/-- RFC 9114 section 4.6: a promised request has no content or trailers,
is safe and cacheable, and names an authority the server serves. -/
def PushRequest (c : Config) (fields : List FieldLine) : Prop :=
  RequestFields fields c.http.mandatoryAuthority ∧ values fields ":authority" ≠ [] ∧
  c.http.safe fields ∧ c.http.cacheableRequest fields ∧ c.http.authoritative fields ∧
  (contentLength fields = none ∨ contentLength fields = some 0)

/-- RFC 9114 sections 4.1.2 and 4.4, RFC 9110 section 9.3.6: HEAD, 304,
CONNECT requests and established tunnels do not compare DATA lengths
against the descriptive Content-Length value. -/
def LengthApplies (r : Stream) (m : Message) : Prop :=
  r.tunnel = false ∧
    Http3Spec.definedWithContent (if m.status = none then .request else .response)
      (values r.requestFields ":method").head? m.status ≠ some false

/-- RFC 9114 section 4.1.2: an actual content-bearing message must match its
declared length at end of stream. -/
def LengthComplete (r : Stream) (m : Message) : Prop :=
  LengthApplies r m → m.length = none ∨ m.length = some m.content

/-- RFC 9114 sections 4.3.2 and 4.4: only a final successful CONNECT switches
the stream into a tunnel. -/
def SuccessfulConnect (r : Stream) (status : Nat) : Prop :=
  r.kind = .request ∧ (values r.requestFields ":method").head? = some (ascii "CONNECT") ∧
    200 ≤ status ∧ status < 300

/-- RFC 9114 sections 4.1 and 4.6: response versus request receiving direction. -/
def ReceivingResponse (c : Config) (r : Stream) : Prop :=
  c.role = .client ∨ ∃ id, r.kind = .push id

/-- RFC 9114 sections 4.1 and 4.6: the upper layer sees pushed response
frames only after a corresponding usable, authenticated promise. -/
def PushReady (s : Connection) (r : Stream) : Prop :=
  ∀ id, r.kind = .push id → ∃ p, s.pushes id = some p ∧ p.fields ≠ none ∧
    p.usable = true ∧ p.cancelled = false

/-- RFC 9204 section 4.5: a literal section needs no dynamic table state. -/
def literalSection (fields : List FieldLine) : Section :=
  { required := 0, base := 0, encodedRequired := 0, sign := false, delta := 0, lines := fields.map fun f => .literal f.neverIndex f.«name» f.value }

/-- RFC 9114 section 4.3.2: an HTTP status control section. -/
def statusFields (status : Nat) : List FieldLine :=
  [⟨ascii ":status", ascii (toString status), false⟩]

/-- RFC 9110 section 10.1.1: Continue is immediate when the request carries
that expectation and framing permits content. A final response is also allowed. -/
def ExpectsContinue (fields : List FieldLine) : Prop :=
  contentLength fields ≠ some 0 ∧ ∃ value ∈ values fields "expect",
    ascii "100-continue" ∈ (Http3Spec.splitOnByte 44 value).map (fun v => Http3Spec.lower (Http3Spec.trimOws v))

/-- RFC 9114 sections 4.2.2 and 10.5.1, RFC 9110 section 5.4: a server
rejecting an initial request field section sends a 4xx response; an oversized
response or later field section is discarded as a message error. -/
def oversizedHeaders (c : Config) (s : Connection) (id : Nat) (r : Stream) : Connection :=
  if c.role = .server ∧ r.kind = .request ∧ r.receiving.phase = .initial ∧
    r.sending.phase = .initial then
    let next := abandon c (putStream s id { r with receivingOpen := false, sendingOpen := false, pending := [], sending := { phase := .finished, complete := true } }) id
    emit next ([.frame id (.headers (literalSection (statusFields 431))), .finish id] ++
      if r.receivingOpen then [.stop id .noError] else []) []
  else cancelStream c s id .message

/-- RFC 9114 section 4.1: unknown extension frames have no message effect. -/
def messageData (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (bytes : Bytes) : Connection := by
  classical
  -- RFC 9114 section 4.4: once CONNECT succeeds, DATA carries tunnel
  -- bytes rather than HTTP message content, regardless of the old phase.
  exact if r.tunnel then emit s [] [.data id bytes]
  else if r.receiving.phase ≠ .body then connectionError s .frameUnexpected
  else
    let next := { r.receiving with content := r.receiving.content + bytes.length }
    if LengthApplies r next ∧ ∃ n, next.length = some n ∧ n < next.content then
      cancelStream c s id .message
    else emit (putStream s id { r with receiving := next }) [] [.data id bytes]

/-- RFC 9114 sections 4.1 through 4.4: ordered decoded HEADERS drive the
message state; informational responses leave the final response pending.
The receive threshold is the advertised field-section size, not a second
private cap. Sections 4.2.2 and 10.5.1 make that setting advisory and permit
the oversized-message handling below; exceeding it is not automatically a
connection error. The old independent receive limit could refuse sections
within the allowance we told the peer to use. -/
def messageHeaders (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : List FieldLine) (repair : Bool) : Connection := by
  classical
  let fs := if repair then repairFields (normalize raw) else normalize raw
  exact if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw then
    oversizedHeaders c s id r
  else if r.tunnel then connectionError s .frameUnexpected
  else match r.receiving.phase with
  | .initial =>
    if ReceivingResponse c r then
      match (values fs ":status").head?.bind decimal with
      | none => cancelStream c s id .message
      | some status =>
        if ¬ ReceivingResponseFields (values r.requestFields ":method").head? fs status then
          cancelStream c s id .message
        else if status < 200 then
          emit s [] [.informational id status (applicationFields fs)]
        else
          let m : Message := { phase := .body, fields := fs, length := contentLength fs, status := some status }
          let tunnel := decide (SuccessfulConnect r status)
          let delivery := match r.kind with
            | .push push => [.pushedResponse id push status (applicationFields fs)
                (decide (c.http.cacheableResponse r.requestFields fs))]
            | _ => [.response id status (applicationFields fs)]
          emit (putStream s id { r with receiving := m, tunnel := tunnel }) []
            (delivery ++ if tunnel then [.tunnel id] else [])
    else if ReceivingRequestFields fs c.http.mandatoryAuthority then
      let m : Message := { phase := .body, fields := fs, length := contentLength fs }
      emit (putStream s id { r with receiving := m, requestFields := fs, processed := true })
        (if ExpectsContinue fs ∧ r.sending.phase = .initial then
          [.frame id (.headers (literalSection (statusFields 100)))] else [])
        [.request id (applicationFields fs)]
    else cancelStream c s id .message
  | .body =>
    -- RFC 9114 sections 4.1 and 4.1.2: trailers end the content, so a
    -- declared length must already match before the trailers are delivered.
    if Fields fs (decide (ReceivingResponse c r)) true ∧ LengthComplete r r.receiving then
      emit (putStream s id { r with receiving := { r.receiving with phase := .trailers } })
        [] [.trailers id (applicationFields fs)]
    else cancelStream c s id .message
  | _ => connectionError s .frameUnexpected

/-- RFC 9114 sections 4.6 and 7.2.5: exact duplicate promises are accepted;
a new promise authenticates a previously arrived push stream. Sections 4.2.2
and 10.5.1 require checking the advertised size before retaining raw fields.
The old unusable-promise path retained an oversized field list after cancelling
the push, outside the field-section bound. -/
def promiseFields (c : Config) (s : Connection) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) : Connection := by
  classical
  let fs := if repair then repairFields (normalize raw) else normalize raw
  let previous := (s.pushes push).getD { firstSeen := s.now }
  exact if c.role = .client ∧ DiscardedPush s push then s
  else if ∃ old, previous.fields = some old ∧
    old.map (fun f => (f.«name», f.value)) ≠ raw.map (fun f => (f.«name», f.value)) then connectionError s .general
  else if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < fieldSize raw then
    cancelStream c s parent .message
  else if ¬ ReceivingRequestFields fs c.http.mandatoryAuthority then cancelStream c s parent .message
  else
    let usable := decide (PushRequest c fs ∧
      (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
      ∀ bound, s.sentGoaway = some bound → push < bound)
    let p := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
    let s' := putPush s push p
    let s' := { s' with pushCount := s.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
    let s' := match p.stream with
      | none => s'
      | some sid => match s'.streams sid with
        | none => s'
        | some r => putStream s' sid { r with requestFields := fs }
    if usable && !previous.cancelled then
      emit s' [] [.promised parent push (applicationFields fs)]
    else
      match p.stream with
      | none => emitControl s' (.cancelPush push)
      | some sid => cancelStream c s' sid .requestCancelled

theorem discarded_promise_ignored (c : Config) (s : Connection) (parent push : Nat)
    (fields : List FieldLine) (repair : Bool) (client : c.role = .client)
    (discarded : DiscardedPush s push) : promiseFields c s parent push fields repair = s := by
  simp [promiseFields, client, discarded]

/-- RFC 9204 sections 2.2.1, 2.2.2.1 and 4.5: each decoded dynamic section
owes an ACK even when an excess Required Insert Count is accepted. RFC 9114
sections 4.2.2 and 10.5.1 permit abandoning an excessive section; RFC 9204
sections 2.2.2.2 and 4.4.2 then use Stream Cancellation. The old mapM path
retained all decoded fields before checking the threshold. The bounded path
checks each field before retaining it; only full completion earns an ACK. -/
def decodeFrameSection (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (frame : Frame) (sec : Section) (rejectExcess repair : Bool) : Connection := by
  classical
  exact match decodeWithMaximum c.staticTable s.qpack.decoding sec (settingsValues c.localSettings).fields with
  | .invalid => connectionError s .decompression
  | .oversized => oversizedHeaders c s id r
  | .complete fields refs =>
    if rejectExcess ∧ requiredCount refs < sec.required then connectionError s .decompression
    else
      let s' := if sec.required = 0 then s else
        { s with qpack := { s.qpack with feedback := s.qpack.feedback ++ [(.sectionAck id, sec.required)] } }
      match frame with
      | .headers _ => messageHeaders c s' id r fields repair
      | .pushPromise push _ => promiseFields c s' id push fields repair
      | _ => connectionError s .internal

/-- RFC 9114 sections 5.2 and 7.2.6: existing work at or above GOAWAY's
bound is explicitly cancelled; client requests above it are known unapplied. -/
def goawayStream (c : Config) (s : Connection) (bound id : Nat) : Connection :=
  match s.streams id with
  | none => s
  | some r =>
    match r.kind with
    | .request => if c.role = .client ∧ bound ≤ id then cancelStream c s id .requestCancelled true else s
    | .push push => if c.role = .server ∧ bound ≤ push then cancelStream c s id .requestCancelled else s
    | _ => s

/-- RFC 9114 sections 5.2 and 7.2.3: rejecting a promised push cancels its
promise even when no stream has arrived or been created. -/
def rejectPush (c : Config) (s : Connection) (push : Nat) : Connection :=
  match s.pushes push with
  | none => s
  | some p =>
    if p.cancelled then s else
    let next := putPush s push { p with cancelled := true }
    let next := if c.role = .server ∨ p.stream = none then emitControl next (.cancelPush push) else next
    match p.stream with
    | none => next
    | some id => cancelStream c next id .requestCancelled

/-- RFC 9114 sections 6.2.1 and 7.2: control frame state and role checks. -/
def controlFrame (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (rejectDuplicateSettings : Bool) : Connection := by
  classical
  exact if r.settingsSeen = false ∧ (match f with | .settings _ => false | _ => true) then
    connectionError s .missingSettings
  else match f with
  | .settings ss =>
    if r.settingsSeen then connectionError s .frameUnexpected
    else if ¬ SettingsWellFormed ss ∨
      (rejectDuplicateSettings = true ∧ ¬ (ss.map Http3Spec.Setting.id).Nodup) then connectionError s .settings
    else
      let fresh := settingsValues ss
      -- RFC 9204 section 3.2.3: the active nonzero maximum is either the
      -- remembered early-data maximum or the already received setting.
      -- SETTINGS cannot change that maximum after encoding has used it.
      if s.peerSettings.table ≠ 0 ∧ fresh.table ≠ s.peerSettings.table then
        connectionError s .decoderStream
      else if c.role = .client ∧ s.negotiated.earlyAccepted = true ∧
        ¬ EarlyCompatible (s.negotiated.remembered.getD {}) fresh then
        connectionError s .settings
      else { putStream s id { r with settingsSeen := true } with
        settingsReceived := true, peerSettings := fresh }
  | .goaway n =>
    if ¬ VarInt n ∨ (c.role = .client ∧ n % 4 ≠ 0) ∨
      (∃ old, s.peerGoaway = some old ∧ old < n) then connectionError s .id
    else
      let next := s.streamIds.foldl (fun next sid => goawayStream c next n sid)
        { s with peerGoaway := some n }
      let next := if c.role = .server then s.pushIds.foldl
        (fun next push => if n ≤ push then rejectPush c next push else next) next else next
      emit next [] [.goaway n]
  | .maxPushId push =>
    if c.role = .client then connectionError s .frameUnexpected
    else if ¬ VarInt push ∨ ∃ old, s.peerMaximumPush = some old ∧ push < old then connectionError s .id
    else { s with peerMaximumPush := some push }
  | .cancelPush push =>
    let maximum := if c.role = .server then s.peerMaximumPush else s.sentMaximumPush
    if ¬ VarInt push ∨ ¬ (∃ n, maximum = some n ∧ push ≤ n) then connectionError s .id
    else if c.role = .server ∧ s.pushCount ≤ push then connectionError s .id
    else if (c.role = .server ∧ s.pushes push = none) ∨
      (c.role = .client ∧ DiscardedPush s push) then s
    else
      let p := (s.pushes push).getD { firstSeen := s.now }
      let next := putPush s push { p with cancelled := true }
      match p.stream with
      | none => next
      | some sid => cancelStream c next sid .requestCancelled
  | .unknown kind bytes =>
    if UnknownFrame kind then receiveUnknown c s bytes.length
    else connectionError s .frameUnexpected
  | _ => connectionError s .frameUnexpected

/-- RFC 9114 sections 4.1, 6.1, 6.2 and 7.2.5: frame placement precedes
message interpretation. PUSH_PROMISE is allowed at any point on a request,
but never on a push or a successful CONNECT tunnel. -/
def processFrame (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (rejectDuplicates rejectExcess repair : Bool) : Connection := by
  classical
  exact match r.kind with
  | .control => controlFrame c s id r f rejectDuplicates
  | .request | .push _ =>
    match f with
    | .unknown kind bytes =>
      if UnknownFrame kind then receiveUnknown c s bytes.length
      else connectionError s .frameUnexpected
    | .data bytes => messageData c s id r bytes
    | .headers sec => decodeFrameSection c s id r f sec rejectExcess repair
    | .pushPromise push sec =>
      if c.role ≠ .client ∨ r.kind ≠ .request ∨ r.tunnel then connectionError s .frameUnexpected
      else if ¬ VarInt push ∨ ¬ (∃ n, s.sentMaximumPush = some n ∧ push ≤ n) then connectionError s .id
      else decodeFrameSection c s id r f sec rejectExcess repair
    | _ => connectionError s .frameUnexpected
  | _ => connectionError s .frameUnexpected

/-- RFC 9114 sections 4.1, 4.4, 6.2.1 and 7.2: placement, ordering and role
errors precede QPACK blockage. The old HEADERS branch checked only tunnels,
allowing another HEADERS after trailers to wait on an irrelevant future RIC
instead of reporting the already-known H3_FRAME_UNEXPECTED. -/
def placementError (c : Config) (s : Connection) (r : Stream) (f : Frame) : Option Error := by
  classical
  exact match r.kind with
  | .control =>
    if r.settingsSeen = false ∧ (match f with | .settings _ => false | _ => true) then some .missingSettings
    else match f with
      | .settings _ | .cancelPush _ | .goaway _ | .maxPushId _ => none
      | .unknown kind _ => if UnknownFrame kind then none else some .frameUnexpected
      | _ => some .frameUnexpected
  | .request | .push _ => match f with
    | .headers _ =>
      if r.tunnel || r.receiving.phase == .trailers || r.receiving.phase == .finished ||
        r.receiving.phase == .abandoned then some .frameUnexpected else none
    | .data _ => none
    | .unknown kind _ => if UnknownFrame kind then none else some .frameUnexpected
    | .pushPromise push _ =>
      if c.role ≠ .client ∨ r.kind ≠ .request ∨ r.tunnel then some .frameUnexpected
      else if ¬ VarInt push ∨ ¬ (∃ n, s.sentMaximumPush = some n ∧ push ≤ n) then some .id
      else none
    | _ => some .frameUnexpected
  | .ignored => none
  | _ => some .frameUnexpected

/-- RFC 9114 section 7.2.8: an unknown frame has no semantics, so its order
relative to blocked frames is not observable. -/
def Frame.unknownType : Frame → Bool
  | .unknown _ _ => true
  | _ => false

/-- RFC 9114 section 4.1 and RFC 9204 section 2.2.1: append a blocked field
section before checking dependencies, preserving all following frames and FIN.
Only the first frame can be consumed; later frames cannot bypass blockage.

Only HEADERS and PUSH_PROMISE are retained. DATA reaches this point only when
`FrameReady` holds, so it is never appended: a blocked stream leaves its DATA
with the provider, which withholds credit (RFC 9000 section 4). An unknown
frame is counted at once and never retained (sections 7.2.8 and 10.5): the
old form appended DATA and unknown payloads of any size to `Stream.pending`,
outside every charge, and unknown bytes held there escaped `Excessive`.

An excess blocked section closes from the prior state: it is never retained
by a terminal connection. RFC 9204 section 2.2.1 requires the connection error,
not storage of the section that exceeds the advertised limit.

Before retaining a field section, test the literal and per-field overhead
lower bound against the advertised maximum (sections 4.2.2 and 10.5.1).
The former blocked path could retain arbitrarily many representations without
waiting for QPACK decoding to discover that the section was already too big. -/
def receiveFrame (c : Config) (s : Connection) (id : Nat) (f : Frame)
    (rejectDuplicates rejectExcess repair : Bool) : Connection := by
  classical
  exact match s.streams id with
  | none => connectionError s .streamCreation
  | some r =>
    if ¬ r.receivingOpen then s
    else if r.kind = .ignored then s
    else if ∃ error, placementError c s r f = some error then
      connectionError s ((placementError c s r f).getD .frameUnexpected)
    else if ∃ sec, f.sec = some sec ∧
      ¬ PrefixValid (settingsValues c.localSettings).table s.qpack.decoding.insertCount sec then
      connectionError s .decompression
    else if ∃ sec maximum, f.sec = some sec ∧
      (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
      oversizedHeaders c s id r
    else if f.unknownType = false ∧ (r.pending ≠ [] ∨ ¬ PushReady s r ∨
      ∃ sec, f.sec = some sec ∧ s.qpack.decoding.insertCount < sec.required) ∧
      (r.kind = .request ∨ ∃ push, r.kind = .push push) then
      let next := putStream s id { r with pending := r.pending ++ [.frame f] }
      if BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked next) then
        connectionError s .decompression
      else next
    else processFrame c s id r f rejectDuplicates rejectExcess repair

/-- Incremental DATA waits behind blocked HEADERS or an unauthenticated push.
The provider retains the offered bytes and their flow-control charge. This is
backpressure, not a peer refusal and not another queue of complete DATA frames
(RFC 9114 sections 4.1 and 4.6; RFC 9204 section 2.2.1). -/
def DataReady (s : Connection) (id : Nat) : Prop :=
  ∀ r, s.streams id = some r → r.pending = [] ∧ PushReady s r

/-- A new field section starts only after the preceding section or FIN has
been consumed. The first section may itself block on QPACK or a push promise;
following sections stay with the provider. Counting blocked streams alone
does not bound a list of later sections (RFC 9204 section 2.2.1; RFC 9114
sections 4.1 and 4.6; RFC 9000 section 4). This is backpressure, not refusal
of a field section within the advertised size limit. -/
def SectionReady (s : Connection) (id : Nat) : Prop :=
  ∀ r, s.streams id = some r → r.pending = []

/-- RIC processing freezes its value against the insertion count when its
own integer is available, before Delta Base is read. The blocked-stream limit
is tested now, not after a potentially enormous field-section body. No
representations are retained at this transition. An excess prefix is rejected
without retaining its metadata in the terminal state.
RFC 9204 sections 2.2.1 and 4.5.1.1; RFC 9114 sections 4.1 and 7.1. -/
def receiveSectionRequired (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (encoded : Nat) : Connection := by
  classical
  let frame := match push with
    | none => Frame.headers ⟨0, 0, 0, false, 0, []⟩
    | some p => Frame.pushPromise p ⟨0, 0, 0, false, 0, []⟩
  exact match s.streams id with
  | none => connectionError s .streamCreation
  | some row =>
    if !row.receivingOpen || row.kind == .ignored then s
    else match placementError c s row frame with
    | some error => connectionError s error
    | none =>
      match reconstructRequired (settingsValues c.localSettings).table s.qpack.decoding.insertCount encoded with
      | none => connectionError s .decompression
      | some required =>
        let count : RequiredSection := ⟨encoded, required, s.qpack.decoding.insertCount, push⟩
        let next := putStream s id { row with pending := [.required count] }
        if BlockedLimitExceeded (settingsValues c.localSettings).blocked (Blocked next) then
          connectionError s .decompression
        else next

def PrefixReady (s : Connection) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix) : Prop :=
  ∃ row count, s.streams id = some row ∧ row.receivingOpen = true ∧ row.pending = [.required count] ∧
    count.push = push ∧ count.encoded = pfx.encodedRequired ∧
    count.required ≤ s.qpack.decoding.insertCount ∧ PushReady s row

/-- RIC becomes fixed as soon as its own integer is available. In particular,
encoder updates between RIC and Delta Base cannot change it. Checking the
saved count uses its saved arrival snapshot, never the current insertion count.
RFC 9204 sections 2.2.1, 4.5.1.1 and 4.5.1.2. -/
def receiveSectionPrefix (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    (pfx : Qpack.Interface.Prefix) : Connection := by
  classical
  exact match s.streams id with
  | none => s
  | some row => match row.pending with
    | [.required count] =>
      if ¬ PrefixReady s id push pfx then s
      else if reconstructRequired (settingsValues c.localSettings).table count.arrival count.encoded ≠ some count.required then
        connectionError s .decompression
      else match prefixBase count.required pfx.sign pfx.delta with
        | none => connectionError s .decompression
        | some base => putStream s id { row with pending :=
            [.started ⟨pfx, count.required, base, count.arrival, push⟩] }
    | _ => s

def SectionCompleteReady (s : Connection) (id : Nat) (sec : Section) : Prop :=
  ∃ row head, s.streams id = some row ∧ row.receivingOpen = true ∧
    row.pending = [.started head] ∧ sec = head.section sec.lines ∧
    head.required ≤ s.qpack.decoding.insertCount ∧ PushReady s row

/-- A completing section uses the previously admitted prefix. Reconstructing
it at completion can select a different wrap of RIC after insertions, rejecting
a valid section or interpreting it against the wrong entries (RFC 9204 section
4.5.1.1). Completion is still atomic with ACK, delivery and all error effects. -/
def receiveSectionComplete (c : Config) (s : Connection) (id : Nat) (sec : Section)
    (duplicates excess repair : Bool) : Connection := by
  classical
  exact match s.streams id with
  | none => s
  | some row => match row.pending with
    | [.started head] =>
      if ¬ SectionCompleteReady s id sec then s
      else
        let cleared := { row with pending := [] }
        let next := putStream s id cleared
        if ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧ maximum < sec.minimumSize then
          oversizedHeaders c next id cleared
        else processFrame c next id cleared (head.frame sec) duplicates excess repair
    | _ => s

/-- RFC 9114 sections 4.2.2 and 10.5.1: a parser can establish that a
section exceeds the advertised field maximum before its frame ends. That
prefix is sufficient for oversized-message handling; requiring a fabricated
complete section would either retain the oversized suffix or misstate its
wire meaning. The byte reader proves the prefix's necessary decoded size.
Abandonment retains owed ACKs and queues cancellation under RFC 9204 section
2.2.2.2. No ACK is manufactured for an incomplete section. -/
def SectionTooLargeReady (c : Config) (s : Connection) (id minimum : Nat) : Prop :=
  c.fieldMax < minimum ∧ ∃ row head, s.streams id = some row ∧ row.receivingOpen = true ∧
    row.pending = [.started head]

def receiveSectionTooLarge (c : Config) (s : Connection) (id : Nat) : Connection :=
  match s.streams id with
  | none => s
  | some row => oversizedHeaders c s id row

/-- Only batch reference frames and FIN are resumed as retained semantic
values. A started byte section resumes through its actual reader instead. -/
def BatchPending (row : Stream) : Prop :=
  match row.pending with
  | .frame _ :: _ | .finish :: _ => True
  | _ => False

/-- Whole DATA and field-section events obey the same ordered readiness as
their streaming counterparts. Unknown frames are counted without retention. -/
def FrameReady (s : Connection) (id : Nat) : Frame → Prop
  | .data _ => DataReady s id
  | .headers _ | .pushPromise _ _ => SectionReady s id
  | _ => True

theorem section_ready_empty {s : Connection} {id : Nat} {frame : Frame} {sec : Section}
    {row : Stream} (ready : FrameReady s id frame) (hasSection : frame.sec = some sec)
    (found : s.streams id = some row) : row.pending = [] := by
  cases frame <;> try cases hasSection
  all_goals exact ready row found

/-- A DATA frame, whole or chunked, is never added to a stream's pending list. -/
theorem receiveFrame_data_not_pending {c : Config} {s : Connection} {id : Nat} {bytes : Bytes}
    {duplicates excess repair : Bool} {r : Stream} (ready : DataReady s id)
    (found : s.streams id = some r)
    (open_ : r.receivingOpen = true) (live : r.kind ≠ .ignored)
    (placed : placementError c s r (.data bytes) = none) :
    receiveFrame c s id (.data bytes) duplicates excess repair =
      processFrame c s id r (.data bytes) duplicates excess repair := by
  have ⟨empty, pushReady⟩ := ready r found
  simp [receiveFrame, found, open_, live, placed, empty, pushReady, Frame.sec]

/-- An unknown frame is counted against H3_EXCESSIVE_LOAD at once, even
behind a blocked field section. -/
theorem receiveFrame_unknown_counted {c : Config} {s : Connection} {id kind : Nat}
    {bytes : Bytes} {duplicates excess repair : Bool} {r : Stream}
    (found : s.streams id = some r) (open_ : r.receivingOpen = true)
    (message : r.kind = .request) (known : UnknownFrame kind) :
    receiveFrame c s id (.unknown kind bytes) duplicates excess repair =
      receiveUnknown c s bytes.length := by
  simp [receiveFrame, found, open_, message, placementError, known, Frame.sec,
    Frame.unknownType, processFrame]

/-- RFC 9114 sections 4.1 and 4.1.2: normal FIN completes exactly one
message direction; a tunnel FIN is an upper-layer half-close. -/
def processFinish (c : Config) (s : Connection) (id : Nat) (r : Stream) : Connection := by
  classical
  exact match r.kind with
  | .control | .encoder | .decoder => connectionError s .closedCritical
  | .prefix | .pushPrefix | .ignored => putStream s id { r with receivingOpen := false }
  | .request | .push _ =>
    if r.receivingOpen = false then s
    else if r.receiving.phase = .initial then cancelStream c (putStream s id
      { r with receivingOpen := false }) id
      (if ReceivingResponse c r then .message else .requestIncomplete)
    -- RFC 9114 sections 4.1 and 4.1.2: FIN ends a body only if trailers
    -- have not already ended it. Trailer arrival performs its own length
    -- check in messageHeaders; do not revalidate ended content here.
    else if r.receiving.phase = .body ∧ ¬ LengthComplete r r.receiving then
      cancelStream c (putStream s id { r with receivingOpen := false }) id .message
    else
      let next := putStream s id { r with receivingOpen := false, receiving := { r.receiving with phase := .finished, complete := true } }
      let next := match r.kind with
        | .push push => match next.pushes push with
          | none => next
          | some p => putPush next push { p with delivered := true }
        | _ => next
      emit next [] (if r.tunnel then [.tunnelClosed id false] else [.complete id])

/-- RFC 9114 section 4.1 and RFC 9204 section 2.2.1: FIN waits behind the
one blocked section; pre-type closure remains harmless. A repeated terminal
observation cannot append another retained FIN. The provider fit supplies
exactly-once terminal delivery, but HTTP need not retain duplicates even on
an arbitrary semantic call schedule. -/
def receiveFinish (c : Config) (s : Connection) (id : Nat) : Connection :=
  match s.streams id with
  | none => s
  | some r =>
    if r.receivingOpen = false then s
    else if r.pending.any (fun p => match p with | .started _ | .required _ => true | _ => false) then
      connectionError (putStream s id { r with receivingOpen := false, pending := [] }) .frame
    else if r.pending.isEmpty then processFinish c s id r
    else if .finish ∈ r.pending then s
    else putStream s id { r with pending := r.pending ++ [.finish] }

theorem blocked_finish_idempotent (c : Config) (s : Connection) (id : Nat) (row : Stream)
    (found : s.streams id = some row) (open_ : row.receivingOpen = true)
    (pending : row.pending ≠ []) :
    receiveFinish c (receiveFinish c s id) id = receiveFinish c s id := by
  have occupied : row.pending.isEmpty = false := by
    cases held : row.pending with
    | nil => exact False.elim (pending held)
    | cons first rest => rfl
  by_cases started : row.pending.any (fun p => match p with | .started _ | .required _ => true | _ => false) = true
  · simp [receiveFinish, found, open_, started, connectionError, emit, putStream]
  · by_cases ended : Pending.finish ∈ row.pending
    · simp [receiveFinish, found, open_, started, occupied, ended]
    · simp [receiveFinish, found, open_, started, occupied, ended, putStream]

/-- RFC 9204 section 2.2.1: resumed processing removes exactly the oldest
queued input; its saved RIC is not reconstructed a second time. -/
def resume (c : Config) (s : Connection) (id : Nat)
    (rejectDuplicates rejectExcess repair : Bool) : Connection := by
  classical
  exact match s.streams id with
  | none => s
  | some r =>
    if ¬ DependenciesPresent s r ∨ ¬ PushReady s r then s else
    match r.pending with
    | [] => s
    | p :: rest =>
      let r' := { r with pending := rest }
      let s' := putStream s id r'
      match p with
      | .frame f => processFrame c s' id r' f rejectDuplicates rejectExcess repair
      | .finish => processFinish c s' id r'
      | .started _ => s
      | .required _ => s

/-- RFC 9114 sections 6.1 and 6.2: the transport opens only peer streams;
local streams are opened by constrained engine actions. -/
def peerOpen (c : Config) (s : Connection) (id : Nat) : Connection := by
  classical
  exact if s.streams id ≠ none ∨ ¬ VarInt id ∨
    id % 2 = (if c.role = .client then 0 else 1) then connectionError s .streamCreation
  else if id % 4 = 1 then connectionError s .streamCreation
  else
    if id % 4 = 0 then
      if ∃ n, s.sentGoaway = some n ∧ n ≤ id then
        cancelStream c (putStream s id { kind := .request, isLocal := false }) id .requestRejected true
      else putStream s id { kind := .request, isLocal := false }
    else putStream s id { kind := .prefix, isLocal := false, sendingOpen := false }

/-- RFC 9114 section 6.2 and RFC 9204 section 4.2: critical stream identities
are never replaced; unknown types are drained or stopped, never fatal. -/
def peerPrefix (c : Config) (s : Connection) (id kind : Nat) (stopUnknown : Bool) : Connection :=
  match s.streams id with
  | none => connectionError s .streamCreation
  | some r =>
    if r.kind ≠ .prefix then connectionError s .streamCreation
    else match kind with
    | 0 =>
      if s.peerControl ≠ none then connectionError s .streamCreation
      else { putStream s id { r with kind := .control } with peerControl := some id }
    | 1 =>
      if c.role = .server then connectionError s .streamCreation
      else putStream s id { r with kind := .pushPrefix }
    | 2 =>
      if s.peerEncoder ≠ none then connectionError s .streamCreation
      else { putStream s id { r with kind := .encoder } with peerEncoder := some id }
    | 3 =>
      if s.peerDecoder ≠ none then connectionError s .streamCreation
      else { putStream s id { r with kind := .decoder } with peerDecoder := some id }
    | _ => emit (putStream s id { r with kind := .ignored })
        (if stopUnknown then [.stop id .streamCreation] else []) []

/-- RFC 9114 sections 6.2.2 and 5.2: every push stream has a unique permitted
push ID. Cancel arrivals at or above our GOAWAY bound promptly, including
when their promises have not yet arrived. -/
def peerPushId (c : Config) (s : Connection) (id push : Nat) : Connection := by
  classical
  exact match s.streams id with
  | none => connectionError s .streamCreation
  | some r =>
    if r.kind ≠ .pushPrefix ∨ c.role ≠ .client then connectionError s .streamCreation
    else if ¬ VarInt push ∨ ¬ (∃ n, s.sentMaximumPush = some n ∧ push ≤ n) ∨
      DiscardedPush s push then connectionError s .id
    else
      let p := (s.pushes push).getD { firstSeen := s.now }
      if p.stream ≠ none then connectionError s .id
      else
        let next := putPush s push { p with stream := some id }
        let request := (p.fields.getD []).map fun f => f
        let request := if p.repaired then repairFields (normalize request) else normalize request
        let next := putStream next id { r with kind := .push push, requestFields := request }
        let next := { next with pushCount := s.pushCount + if p.fields = none then 1 else 0 }
        if p.cancelled = true ∨ ∃ bound, s.sentGoaway = some bound ∧ bound ≤ push then
          cancelStream c next id .requestCancelled else next

/-- RFC 9204 sections 3.2.2 and 4.3: peer encoder instructions update the
decoder's table and allow held sections to resume. -/
def receiveEncoder (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr) : Connection :=
  if s.peerEncoder ≠ some id then connectionError s .frameUnexpected
  else match applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i with
  | none => connectionError s .encoderStream
  | some t => { s with qpack := { s.qpack with decoding := t } }

/-- RFC 9204 sections 2.1.4 and 4.4: peer feedback is applied to the local
encoder only, on the peer's unique decoder stream. -/
def receiveDecoder (s : Connection) (id : Nat) (i : DecoderInstr) : Connection :=
  if s.peerDecoder ≠ some id then connectionError s .frameUnexpected
  else match applyDecoder s.qpack i with
  | none => connectionError s .decoderStream
  | some q => { s with qpack := q }

/-- RFC 9114 sections 4.1.1 and 8: unknown or contextually unexpected peer
codes have H3_NO_ERROR semantics. The client's rejected echo is permitted. -/
def peerCode (c : Config) (r : Stream) (error : Error) : Error :=
  if error.code = 0x200 then .decompression
  else
    let kind := if r.kind = .request then Http3Spec.AbortStream.request else .push
    let meaning := (Http3Spec.codeMeanings c.role (.resetStream kind)
      r.peerAskedRejected error.code
      (some ((values r.requestFields ":method").head? == some (ascii "CONNECT")))).headD .noError
    Error.ofHttpError meaning

/-- RFC 9114 section 4.1: a reset request body does not abort a complete
response, or the server's independently writable response direction. -/
def receiveReset (c : Config) (s : Connection) (id : Nat) (error : Error) : Connection :=
  match s.streams id with
  | none => s
  | some r =>
    match r.kind with
    | .control | .encoder | .decoder => connectionError s .closedCritical
    | .prefix | .pushPrefix | .ignored => putStream s id { r with receivingOpen := false }
    | .request | .push _ =>
      if r.receivingOpen = false then s else
      let code := peerCode c r error
      let r' := { r with receivingOpen := false, pending := [], receiving := if r.receiving.complete then r.receiving else { r.receiving with phase := .abandoned } }
      let next := abandon c (putStream s id r') id
      if r.tunnel then cancelStream c next id .connect
      else if c.role = .server then emit next [] [.requestAborted id]
      else if r.receiving.complete then next
      else
        let next := cancelStream c next id code (code == .requestRejected)
        if code = .versionFallback then emit next [] [.fallback] else next

/-- RFC 9114 sections 8 and 8.1: unknown and request-only connection-close
codes have no error semantics. Version fallback is meaningful from a server. -/
def peerConnectionCode (c : Config) (error : Error) : Error :=
  if error.code = 0x200 then .decompression
  else if error.code = 0x201 then .encoderStream
  else if error.code = 0x202 then .decoderStream
  else Error.ofHttpError
    ((Http3Spec.codeMeanings c.role .connClose false error.code).headD .noError)

/-- RFC 9114 sections 4.1 and 4.1.1: STOP_SENDING terminates only the sending
direction; a rejected echo is remembered and complete responses survive. -/
def receiveStop (c : Config) (s : Connection) (id : Nat) (error : Error) : Connection :=
  match s.streams id with
  | none => s
  | some r =>
    match r.kind with
    | .control | .encoder | .decoder => connectionError s .closedCritical
    | .prefix | .pushPrefix | .ignored => s
    | .request | .push _ =>
      let code := peerCode c r error
      let next := putStream s id { r with sendingOpen := false, peerAskedRejected := r.peerAskedRejected || code == .requestRejected }
      let next := emit next (if r.sendingOpen then [.reset id code] else []) []
      if r.tunnel then cancelStream c next id .connect
      else if c.role = .client ∧ (code = .requestRejected ∨ code = .requestCancelled) then
        cancelStream c next id .requestCancelled (code == .requestRejected)
      else match r.kind with
        | .push push => if c.role = .server ∧ r.sendingOpen = true then
            rejectPush c next push else next
        | _ => next

/-- RFC 9114 section 10.5 permits refusal of push and unknown-input abuse.
RFC 9204 sections 3.2.2 and 5 already bound the dynamic table. The former
lifetime instruction counter incorrectly made a sequence of legal insertions
an excessive-load trigger even when every insertion fit advertised capacity.
There is no additional instruction-count cap. -/
def Excessive (c : Config) (s : Connection) : Prop :=
  (c.role = .client ∧ c.maximumRememberedPushes < s.pushIds.length) ∨
    c.maximumUnknownBytes < s.unknownBytes

/-- A valid peer insertion is accepted independently of how many previous
instructions have been processed. Backpressure belongs before this transition,
while its source bytes remain owned by the stream provider. -/
theorem receiveEncoder_accepted (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr)
    (next : Table) (stream : s.peerEncoder = some id)
    (accepted : applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i = some next) :
    receiveEncoder c s id i = { s with qpack := { s.qpack with decoding := next } } := by
  simp [receiveEncoder, stream, accepted]

theorem receiveEncoder_preserves_abuse (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr)
    (next : Table) (stream : s.peerEncoder = some id)
    (accepted : applyEncoder c.staticTable (settingsValues c.localSettings).table s.qpack.decoding i = some next) :
    Excessive c (receiveEncoder c s id i) ↔ Excessive c s := by
  rw [receiveEncoder_accepted c s id i next stream accepted]
  rfl

/-- RFC 9204 sections 2.1.4, 2.2.2 and 4.4: owed section ACKs and
cancellations transfer their existing storage to the outlet first. ACKs update
the reported count; cancellation does not. Remaining insert credit is reported
on a later service call. The old unconditional increment prefix could require
an extra slot even when the pending feedback already filled its reservation,
preventing that feedback from draining. Section 2.2.2.3 permits this coalescing.
The lower layer sends whole instructions only when both connection and stream
flow-control credit can carry the entire encoded instruction. -/
def flushFeedback (s : Connection) : Connection :=
  match s.localDecoder with
  | none => s
  | some id =>
    if s.qpack.feedback.isEmpty then
      let increment := s.qpack.decoding.insertCount - s.qpack.reportedReceived
      if increment = 0 then s else
        emit { s with qpack := { s.qpack with reportedReceived := s.qpack.decoding.insertCount } }
          [.decoder id (.insertCountIncrement increment)] []
    else
      let reported := s.qpack.feedback.foldl (fun count item => match item.1 with
        | .sectionAck _ => max count item.2
        | _ => count) s.qpack.reportedReceived
      emit { s with qpack := { s.qpack with feedback := [], reportedReceived := reported } }
        (s.qpack.feedback.map fun item => .decoder id item.1) []

/-- RFC 9204 sections 2.1.4, 2.2.2 and 4.4: an owed ACK or cancellation
can be sent without first emitting an increment. The decoder may also send
any positive increment bounded by the insertions actually received. -/
def feedbackOne (s : Connection) (instruction : DecoderInstr) : Option Connection := do
  let id ← s.localDecoder
  match instruction with
  | .insertCountIncrement amount =>
    if amount = 0 ∨ s.qpack.decoding.insertCount < s.qpack.reportedReceived + amount then none
    else some (emit { s with qpack := { s.qpack with
      reportedReceived := s.qpack.reportedReceived + amount } } [.decoder id instruction] [])
  | _ => do
    let (owed, required) ← s.qpack.feedback.find? (fun item => item.1 == instruction)
    if owed ≠ instruction then none else
    let reported := match instruction with
      | .sectionAck _ => max s.qpack.reportedReceived required
      | _ => s.qpack.reportedReceived
    some (emit { s with qpack := { s.qpack with feedback := s.qpack.feedback.erase (owed, required), reportedReceived := reported } } [.decoder id instruction] [])

/-- Control admission precedes optional QPACK admission and application
opening. It is never contingent on all three streams opening together. -/
def nextCritical (s : Connection) : Option Critical :=
  if s.localControl = none then some .control
  else if s.localDecoder = none && (!s.qpack.feedback.isEmpty ||
    s.qpack.reportedReceived < s.qpack.decoding.insertCount) then some .decoder
  else none

def criticalRequest (s : Connection) (kind : Critical) : Http3Stream.OpenRequest :=
  ⟨s.epoch, kind.ticket, .uni⟩

def missingCritical (s : Connection) : Critical → Bool
  | .control => s.localControl.isNone
  | .encoder => s.localEncoder.isNone
  | .decoder => s.localDecoder.isNone

def requestCritical (s : Connection) (kind : Critical) : Connection :=
  let request := criticalRequest s kind
  { s with
    opening := some request
    lower := s.lower.filter Lower.epochBarrier ++
      [.requestOpen request] ++ s.lower.filter (fun out => !out.epochBarrier) }

/-- RFC 9204 section 4.2 permits either QPACK stream to remain unopened when
unused. The encoder is requested before issuing its first instruction. -/
def CanRequestQpack (s : Connection) (kind : Critical) : Prop :=
  kind ≠ .control ∧ s.localControl ≠ none ∧ missingCritical s kind = true ∧
  s.opening = none ∧ s.applicationUni = none

/-- RFC 9114 section 7.2.4.2: ask for a control stream without waiting for
peer data. Requests carry bounded correlation tags, not chosen stream IDs. -/
def requestStartup (s : Connection) : Connection :=
  if s.opening.isSome || s.applicationUni.isSome then s else
  match nextCritical s with
  | none => s
  | some kind => requestCritical s kind

/-- RFC 9114 sections 6.2.1 and 7.2.4.2: a real control-open completion
immediately queues its prefix and SETTINGS. QPACK completion only writes its
own prefix. No transport allocation is hidden inside a prefix write. -/
def startup (c : Config) (s : Connection) (kind : Critical) (id : Nat) : Connection :=
  let s' := { s with opening := none }
  match kind with
  | .control =>
    let s' := putStream { s' with localControl := some id } id
      { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true }
    { s' with
      deferredControl := []
      lower := s.lower.filter Lower.epochBarrier ++
        [.prefix id 0, .frame id (.settings c.localSettings)] ++
        s.lower.filter (fun out => !out.epochBarrier) ++
        s.deferredControl.map (fun f => .frame id f) }
  | .encoder =>
    emit (putStream { s' with localEncoder := some id } id
      { kind := .encoder, isLocal := true, receivingOpen := false }) [.prefix id 2] []
  | .decoder =>
    emit (putStream { s' with localDecoder := some id } id
      { kind := .decoder, isLocal := true, receivingOpen := false }) [.prefix id 3] []

/-- RFC 9114 sections 5.3 and 5.4: local name exhaustion ends this connection
without blaming the peer. A closed provider needs only upper notification. -/
def startupFailed (s : Connection) : Http3Stream.OpenFailure → Connection
  | .exhausted => connectionError { s with opening := none } .noError
  | .closed => emit { s with opening := none, closed := true } [] [.closed .providerClosed]

/-- Before the control stream opens, only allocation, epoch barriers,
closure, and the QUIC stream frames RESET_STREAM and STOP_SENDING may cross
the lower boundary (RFC 9000 sections 19.4 and 19.5: they carry no HTTP/3
frame, so SETTINGS stays the first frame on the control stream, RFC 9114
section 6.2.1). Application bytes remain queued. Held back, resets and stops
filled the mandatory budget the control stream's type and SETTINGS need,
and the control stream's completion then waited forever (RFC 9114 sections
6.2 and 6.2.1: a stream of unknown type may be stopped at any time). -/
def StartupOutput : Lower → Prop
  | .requestOpen _ | .discardEarly _ _ | .shutdown _ | .close _ | .reset _ _ | .stop _ _ => True
  | _ => False

/-- RFC 9114 section 6.2: local unidirectional identities are fresh and
initiated by the correct endpoint, including each of the three startup streams. -/
def FreshUni (c : Config) (s : Connection) (id : Nat) : Prop :=
  VarInt id ∧ s.streams id = none ∧ s.availableUni ≠ some id ∧
    id % 4 = if c.role = .client then 2 else 3

/-- Each direction has one pending allocation and one unclaimed result.
The application supplies no stream ID and retains its message until the actual
allocation completes. RFC 9000 sections 2.1 and 4.6 keep the two name spaces
independent; a QPACK uni request must not hold up a usable bidi request. -/
def applicationPending (s : Connection) : Http3Stream.Direction → Option Http3Stream.OpenRequest
  | .bidi => s.applicationBidi
  | .uni => s.applicationUni

def availableStream (s : Connection) : Http3Stream.Direction → Option Nat
  | .bidi => s.availableBidi
  | .uni => s.availableUni

def applicationRequest (s : Connection) (dir : Http3Stream.Direction) : Http3Stream.OpenRequest :=
  ⟨s.epoch, s.nextOpenTicket, dir⟩

/-- RFC 9204 section 4.2: the decoder stream may be omitted only by a decoder
that sets its maximum dynamic table capacity to zero. Any other advertisement
entitles the peer to insert entries and reference them, and each such section
owes a Section Acknowledgment on the decoder stream (section 4.4.1). -/
def DecoderRequired (c : Config) : Prop := (settingsValues c.localSettings).table ≠ 0

instance (c : Config) : Decidable (DecoderRequired c) := by unfold DecoderRequired; infer_instance

/-- RFC 9114 section 6.2: the peer must allow at least three unidirectional
streams, and may allow exactly three. The control stream and the streams of
mandatory extensions are created first; other streams are created "as allowed
by their peer". The former guard let a trusted-world push or unknown stream
take the last peer-granted stream before the decoder stream existed. Feedback
the peer is then entitled to (RFC 9204 sections 2.2.2.1 and 4.4.1) could wait
on stream credit the peer never has to grant. A unidirectional application
allocation is therefore refused as busy until the required decoder stream has
its identity. The world opens it with `openQpack .decoder`. The encoder stream
stays optional (RFC 9204 section 4.2): static-only encoding is always legal. -/
def CanAllocate (c : Config) (s : Connection) (dir : Http3Stream.Direction) : Prop :=
  s.localControl ≠ none ∧ s.nextOpenTicket < Http3Stream.counterBound ∧
  applicationPending s dir = none ∧ availableStream s dir = none ∧
  (dir = .uni → s.opening = none ∧ (DecoderRequired c → s.localDecoder ≠ none)) ∧
  (dir = .bidi → c.role = .client ∧ s.peerGoaway = none ∧ s.originUsable = true)

def allocate (s : Connection) (dir : Http3Stream.Direction) : Connection :=
  let request := applicationRequest s dir
  let next := match dir with
    | .bidi => { s with applicationBidi := some request }
    | .uni => { s with applicationUni := some request }
  emit { next with nextOpenTicket := s.nextOpenTicket + 1 } [.requestOpen request] []

def allocationComplete (s : Connection) (request : Http3Stream.OpenRequest) (id : Nat) : Connection :=
  let next := match request.direction with
    | .bidi => { s with applicationBidi := none, availableBidi := some id }
    | .uni => { s with applicationUni := none, availableUni := some id }
  emit next [] [.allocated request id]

def allocationFailed (s : Connection) (request : Http3Stream.OpenRequest)
    (reason : Http3Stream.OpenFailure) : Connection :=
  let next := match request.direction with
    | .bidi => { s with applicationBidi := none }
    | .uni => { s with applicationUni := none }
  emit next [] [.allocationFailed request reason]

def FreshLocal (c : Config) (s : Connection) (dir : Http3Stream.Direction) (id : Nat) : Prop :=
  VarInt id ∧ s.streams id = none ∧ availableStream s dir ≠ some id ∧
  id % 4 = (if c.role = .client then 0 else 1) + (if dir = .uni then 2 else 0)

/-- Only a completed, unclaimed allocation can become an HTTP stream.
Claiming consumes the result slot; another message cannot reuse that result. -/
def Allocated (s : Connection) (dir : Http3Stream.Direction) (id : Nat) : Prop :=
  availableStream s dir = some id ∧ s.streams id = none

/-- An unused allocation can be returned without manufacturing an empty HTTP
request. Reset consumes the allocated name but frees the bounded result slot. -/
def abandonAllocation (s : Connection) (dir : Http3Stream.Direction) (id : Nat) : Connection :=
  let next := match dir with
    | .bidi => { s with availableBidi := none }
    | .uni => { s with availableUni := none }
  emit next [.reset id .noError] []

/-- RFC 9114 section 7.1 and RFC 9000 section 16: the Length of a HEADERS or
PUSH_PROMISE frame is a variable-length integer. A section is admitted only if
some encoding of it under the peer's table capacity, after `extra` leading
payload octets (the Push ID of a PUSH_PROMISE), fits that integer. The old
admission checked only DATA and unknown frames, so a field section with no
frame encoding could be queued and the writer could never send it. A refused
section is the world's to split or shorten; this is not a peer limit. -/
def SectionFits (maximum : Nat) (sec : Section) (extra : Nat) : Prop :=
  ∃ bytes, Qpack.Interface.SectionOctets maximum sec.required sec.base sec.lines bytes ∧
    VarInt (extra + bytes.length)

/-- RFC 9204 sections 2.1.2 and 4.5: field order and field occurrence
protection derive from the actual representations; setting N voluntarily is allowed. -/
def EncodesFields (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) : Prop :=
  SendPrefixValid s.peerSettings.table sec ∧ SectionFits s.peerSettings.table sec 0 ∧
  ∃ actual refs, decodeSection c.staticTable s.qpack.encoding sec = some (actual, refs) ∧
    (actual.map fun f => (f.«name», f.value)) = (fields.map fun f => (f.«name», f.value)) ∧
    actual.length = fields.length ∧
    (∀ pair ∈ actual.zip fields, pair.2.neverIndex = true → pair.1.neverIndex = true) ∧
    sec.required = requiredCount refs ∧
    ¬ BlockedLimitExceeded s.peerSettings.blocked
      (EncodingBlocked { s.qpack with outstanding := s.qpack.outstanding ++
        if sec.required = 0 then [] else [⟨id, sec.required, refs, false⟩] }) ∧
    HttpSemantics.teSendValid (Http3Spec.Fields.projectFields fields) = true

/-- RFC 9204 sections 2.1.1 and 2.1.2: successful section sending retains
its actual dynamic references until acknowledgment or cancellation. -/
def afterSendSection (c : Config) (s : Connection) (id : Nat) (sec : Section) : Connection :=
  match decodeSection c.staticTable s.qpack.encoding sec with
  | none => s
  | some (_, refs) =>
    if sec.required = 0 then s else
      { s with qpack := { s.qpack with outstanding := s.qpack.outstanding ++
        [⟨id, sec.required, refs, false⟩] } }

/-- RFC 9114 section 4.2.2: "An implementation that has received this
parameter SHOULD NOT send an HTTP message header that exceeds the indicated
size". SHOULD requirements are obligations of this specification, so every
field section the endpoint sends is within the peer's limit. -/
def WithinPeerFieldLimit (s : Connection) (fs : List FieldLine) : Prop :=
  ∀ n, s.peerSettings.fields = some n → fieldSize fs ≤ n

/-- RFC 9110 sections 6.2 and 7.1: source control data belongs to the URI
owner. Use the shared representation, including method and the original
path/query, rather than another tuple of already-spelled pseudo-headers. -/
abbrev Target := HttpSemantics.TargetControl

/-- RFC 9114 section 4.3.1: direct request generation follows the shared
target rule. The old equality to an optional path rejected the required slash
or OPTIONS asterisk when the original URI path was empty. This endpoint keeps
its normal choice to send :authority when the actual target supplies it. -/
def TargetMatches (requiresAuthority : Bytes → Prop) (target : Target)
    (fields : List FieldLine) : Prop := by
  classical
  exact target.source = .direct ∧
    Http3Spec.Message.targetCheck
      (fun scheme => decide (requiresAuthority (Http3Spec.protocolBytes scheme)))
      target (Http3Spec.Fields.projectFields fields) = true ∧
    HttpSemantics.evaluatedValues (Http3Spec.Fields.projectFields fields) (HttpSemantics.ascii ":authority") =
      target.authority.toList

theorem targetMatches_shared {requiresAuthority : Bytes → Prop} {target : Target}
    {fields : List FieldLine} (accepted : TargetMatches requiresAuthority target fields) :
    HttpSemantics.RequestControlSent .http3
      (fun scheme => @decide (requiresAuthority (Http3Spec.protocolBytes scheme)) (Classical.propDecidable _))
      target (Http3Spec.Fields.projectFields fields) :=
  (Http3Spec.Message.targetCheck_meaning _ _ _).mp accepted.2.1

def emptyPathTarget (method : String) : Target :=
  ⟨HttpSemantics.ascii method, HttpSemantics.ascii "https", some (HttpSemantics.ascii "example.com"), [], .direct⟩

def targetFields (method path : String) : List FieldLine :=
  [⟨ascii ":method", ascii method, false⟩, ⟨ascii ":scheme", ascii "https", false⟩,
    ⟨ascii ":authority", ascii "example.com", false⟩, ⟨ascii ":path", ascii path, false⟩]

example : TargetMatches (fun _ => False) (emptyPathTarget "GET") (targetFields "GET" "/") := by
  refine ⟨rfl, ?_, by decide +kernel⟩
  simp only [decide_false]
  decide +kernel

example : TargetMatches (fun _ => False) (emptyPathTarget "OPTIONS") (targetFields "OPTIONS" "*") := by
  refine ⟨rfl, ?_, by decide +kernel⟩
  simp only [decide_false]
  decide +kernel

example : ¬ TargetMatches (fun _ => False) (emptyPathTarget "GET") (targetFields "GET" "") := by
  intro accepted
  have spelling := accepted.2.1
  simp only [decide_false] at spelling
  revert spelling
  decide +kernel

/-- RFC 9110 sections 6 and 9: the HTTP owner supplies sending policy for
this request. A local request installs its actual URI-owner target; HTTP/1.0
peer framing is inapplicable to HTTP/3. -/
def sendContext (c : Config) (request : List FieldLine) (target : Option Target) :
    HttpSemantics.SendContext :=
  let supplied := c.http.sending request
  { supplied with target := target.getD supplied.target, peerHttp10 := false }

def requestSender (c : Config) (target : Target) (fields : List FieldLine) :=
  Http3Spec.MessageStream.send c.senderLimits (sendContext c fields (some target))
    (.request target.method) none {} (.headers fields)

def requestMethod (r : Stream) : HttpSemantics.Bytes :=
  Http3Spec.semanticsBytes ((values r.requestFields ":method").headD [])

def senderKind (c : Config) (r : Stream) : HttpSemantics.MessageKind :=
  if c.role == .server then .response (requestMethod r) (r.sending.status.getD 0)
  else .request (requestMethod r)

def advanceSender (c : Config) (r : Stream) (input : Http3Spec.MessageStream.Input) :=
  Http3Spec.MessageStream.send c.senderLimits (sendContext c r.requestFields r.requestTarget)
    (senderKind c r) (c.http.representation r.requestFields r.sender.headers) r.sender input

/-- RFC 9110 sections 6.4.1 and 8.6: complete output is checked against the
shared HTTP predicate. The old frame-local checks missed method restrictions,
trailer policy, and the representation length required for HEAD and 304. -/
def SenderComplete (c : Config) (r : Stream) : Bool :=
  Http3Spec.Message.sendCheck (sendContext c r.requestFields r.requestTarget)
    (senderKind c r) (c.http.representation r.requestFields r.sender.headers)
    (Http3Spec.Fields.projectFields r.sender.headers) r.sender.count
    (Http3Spec.Fields.projectFields r.sender.trailers)

/-- RFC 9114 sections 3.1, 3.3, 4.1, 5.2 and 10.9: clients open exactly
one authenticated request per fresh stream, use known peer limits, and apply
the replay gate to early requests. Shared sender admission checks the actual
method and target before emitting the first HEADERS. -/
def CanRequest (c : Config) (s : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) : Prop :=
  c.role = .client ∧ s.localControl ≠ none ∧ s.originUsable = true ∧ s.peerGoaway = none ∧
  VarInt id ∧ id % 4 = 0 ∧ Allocated s .bidi id ∧
  RequestFields fields c.http.mandatoryAuthority ∧ TargetMatches c.http.mandatoryAuthority target fields ∧
  (target.authority = none → values fields "host" = []) ∧ c.http.authoritative fields ∧
  (s.earlyPending = true → c.http.replaySafe fields) ∧
  EncodesFields c s id fields sec ∧ WithinPeerFieldLimit s fields ∧
  (requestSender c target fields).1 = .emitted (.headers fields)

/-- RFC 9114 section 4.1: a local request starts the sending direction
without waiting for any response bytes. -/
def sendRequest (c : Config) (s : Connection) (id : Nat) (target : Target) (fields : List FieldLine)
    (sec : Section) : Connection :=
  let m : Message := { phase := .body }
  let s' := { s with availableBidi := none }
  let s' := putStream s' id
    { kind := .request, isLocal := true, sending := m, sender := (requestSender c target fields).2,
      requestFields := fields, requestTarget := some target }
  emit (afterSendSection c s' id sec) [.frame id (.headers sec)] []

/-- RFC 9114 sections 4.1 and 4.6: the sending direction is a response
only on a server's request or push streams. -/
def SendingResponse (c : Config) (r : Stream) : Prop :=
  c.role = .server ∧ (r.kind = .request ∨ ∃ push, r.kind = .push push)

/-- RFC 9114 sections 4.1, 4.1.2, 4.3.2 and 4.4, with RFC 9110 section
8.6: valid local response fields and body length restrictions. -/
def ResponseSendFields (r : Stream) (fields : List FieldLine) (status : Nat) : Prop :=
  ResponseFields fields status ∧
  (status < 200 ∨ status = 204 → contentLength fields = none) ∧
  (SuccessfulConnect r status → contentLength fields = none)

/-- RFC 9114 sections 4.1 through 4.4: initial and trailer field sections
use the same HEADERS frame but distinct state-dependent validation. -/
def sendHeaders (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) : Option Connection := by
  classical
  exact do
    let r ← s.streams id
    if s.localControl = none ∨ r.sendingOpen = false ∨ r.tunnel = true ∨
      ¬ EncodesFields c s id fields sec ∨ ¬ WithinPeerFieldLimit s fields then none
    else
      match r.sending.phase with
      | .initial =>
        if ¬ SendingResponse c r ∨ r.requestFields.isEmpty then none else
        let status ← (values fields ":status").head?.bind decimal
        if ¬ ResponseSendFields r fields status then none else
        let final := 200 ≤ status
        let tunnel := decide (SuccessfulConnect r status)
        let shared := Http3Spec.MessageStream.send c.senderLimits
          (sendContext c r.requestFields r.requestTarget) (.response (requestMethod r) status)
          (c.http.representation r.requestFields fields) {} (.headers fields)
        if shared.1 ≠ .emitted (.headers fields) then none else
        let m := if final then
          { r.sending with phase := .body, status := some status }
          else r.sending
        let next := putStream s id { r with sending := m, sender := if final then shared.2 else r.sender, tunnel := r.tunnel || tunnel }
        some (emit (afterSendSection c next id sec) [.frame id (.headers sec)]
          (if tunnel then [.tunnel id] else []))
      | .body =>
        if ¬ Fields fields (decide (SendingResponse c r)) true then none
        else
          let shared := advanceSender c r (.headers fields)
          if shared.1 ≠ .emitted (.headers fields) then none else
          let next := putStream s id { r with sending := { r.sending with phase := .trailers }, sender := shared.2 }
          some (emit (afterSendSection c next id sec) [.frame id (.headers sec)] [])
      | _ => none

/-- RFC 9114 section 4.1 with RFC 9110 section 6.4.1: local response
content is forbidden for HEAD, 1xx, 204 and 304; CONNECT bytes are tunnel data. -/
def MaySendContent (c : Config) (r : Stream) : Prop :=
  r.tunnel = true ∨ ¬ SendingResponse c r ∨
    (values r.requestFields ":method" ≠ [ascii "HEAD"] ∧
      ∀ status, r.sending.status = some status → 200 ≤ status ∧
        status ≠ 204 ∧ status ≠ 205 ∧ status ≠ 304)

/-- RFC 9114 sections 4.1, 4.1.2 and 7.1: only content-phase DATA can be
sent; declared lengths cannot be overrun. An individual DATA frame must have
an encodable length. The old unchecked length admitted outputs which the
writer could never encode. Local callers retain a refused input and can submit
smaller chunks; this is not a new receive-side limit. The cumulative content
counter, including tunnel bytes, stays in the stream offset domain (RFC 9000
sections 4.1 and 16); the former tunnel branch had an unbounded natural count. -/
def sendData (c : Config) (s : Connection) (id : Nat) (bytes : Bytes) : Option Connection := by
  classical
  exact if ¬ VarInt bytes.length then none else do
    let r ← s.streams id
    if r.sendingOpen = false ∨ r.sending.phase ≠ .body ∨
      (bytes ≠ [] ∧ ¬ MaySendContent c r) ∨
      ¬ VarInt (r.sending.content + bytes.length) then none
    else
      let m := { r.sending with content := r.sending.content + bytes.length }
      let shared := advanceSender c r (.data bytes)
      if r.tunnel = false ∧ shared.1 ≠ .emitted (.data bytes) then none else
      some (emit (putStream s id { r with sending := m, sender := if r.tunnel then r.sender else shared.2 }) [.frame id (.data bytes)] [])

theorem sendData_length {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) : VarInt bytes.length := by
  by_contra oversized
  simp [sendData, oversized] at accepted

theorem sendData_unencodable (c : Config) (s : Connection) (id : Nat) (bytes : Bytes)
    (oversized : Http3Spec.varintMax < bytes.length) : sendData c s id bytes = none := by
  simp [sendData, VarInt, Nat.not_le_of_lt oversized]

/-- RFC 9114 sections 4.1 and 4.4: sending FIN is independent of receipt.
A CONNECT half-close is deferred while the upper layer still expects data. -/
def finishSending (c : Config) (s : Connection) (id : Nat) (tunnelDataExpected : Bool) : Option Connection := by
  classical
  exact do
    let r ← s.streams id
    if r.sendingOpen = false ∨ r.sending.phase = .initial ∨
      (r.tunnel = true ∧ tunnelDataExpected = true) ∨
      SenderComplete c r = false ∨
      (advanceSender c r .finish).1 ≠ .emitted .finish then none
    else
      let next := putStream s id { r with sendingOpen := false, sender := (advanceSender c r .finish).2, sending := { r.sending with phase := .finished, complete := true } }
      let next := match r.kind with
        | .push push => match next.pushes push with
          | none => next
          | some p => putPush next push { p with delivered := true }
        | _ => next
      some (emit next [.finish id] [])

/-- Every actual accepted FIN has passed the shared complete-message check.
This conclusion uses the transition, not a premise asserting a good cache or
an already valid message. The body's bytes are a ghost witness of its count. -/
theorem finishSending_checked {c : Config} {s next : Connection} {id : Nat} {expected : Bool}
    (accepted : finishSending c s id expected = some next) :
    ∃ r, s.streams id = some r ∧ SenderComplete c r = true := by
  classical
  cases found : s.streams id with
  | none => simp [finishSending, found] at accepted
  | some r =>
    refine ⟨r, rfl, ?_⟩
    by_contra incomplete
    have bad : SenderComplete c r = false := Bool.eq_false_iff.mpr incomplete
    simp [finishSending, found, bad] at accepted

theorem senderComplete_shared {c : Config} {r : Stream} (checked : SenderComplete c r = true)
    (content : HttpSemantics.Bytes) (count : content.length = r.sender.count) :
    HttpSemantics.SentMessageValid .http3 (sendContext c r.requestFields r.requestTarget)
      (senderKind c r) (c.http.representation r.requestFields r.sender.headers)
      ⟨Http3Spec.Fields.projectFields r.sender.headers, content,
        Http3Spec.Fields.projectFields r.sender.trailers⟩ := by
  apply (Http3Spec.Message.sendCheck_meaning _ _ _ _ _ _).1
  simpa only [count, SenderComplete] using checked

theorem finishSending_shared {c : Config} {s next : Connection} {id : Nat} {expected : Bool}
    (accepted : finishSending c s id expected = some next) :
    ∃ r, s.streams id = some r ∧ ∀ content : HttpSemantics.Bytes,
      content.length = r.sender.count →
      HttpSemantics.SentMessageValid .http3 (sendContext c r.requestFields r.requestTarget)
        (senderKind c r) (c.http.representation r.requestFields r.sender.headers)
        ⟨Http3Spec.Fields.projectFields r.sender.headers, content,
          Http3Spec.Fields.projectFields r.sender.trailers⟩ := by
  obtain ⟨r, found, checked⟩ := finishSending_checked accepted
  exact ⟨r, found, fun content count => senderComplete_shared checked content count⟩

/-- RFC 9114 sections 4.6 and 7.2.5: promises are server-only, bounded,
identical on reuse, and cease entirely after peer GOAWAY. A promised request
has no body or trailers; its fields pass the shared sender's complete-message
check, including repeated-field and request-target rules (RFC 9110 sections
5.2 and 7.1). Receiving field grammar alone does not establish those rules. -/
def CanPromise (c : Config) (s : Connection) (parent push : Nat)
    (fields : List FieldLine) (sec : Section) : Prop :=
  c.role = .server ∧ s.localControl ≠ none ∧ s.originUsable = true ∧ s.peerGoaway = none ∧
  (∃ r, s.streams parent = some r ∧ r.kind = .request ∧ r.sendingOpen = true ∧ r.tunnel = false) ∧
  VarInt push ∧ (∃ n, s.peerMaximumPush = some n ∧ push ≤ n) ∧
  PushRequest c fields ∧
  (∀ p, s.pushes push = some p → p.cancelled = false ∧ ∀ old, p.fields = some old →
    old.map (fun f => (f.«name», f.value)) = fields.map (fun f => (f.«name», f.value))) ∧
  EncodesFields c s parent fields sec ∧ WithinPeerFieldLimit s fields ∧
  SectionFits s.peerSettings.table sec (Http3Spec.Writing.integer push).length ∧
  (s.pushes push = none → push = s.pushCount) ∧
  Http3Spec.Message.sendCheck (sendContext c fields none)
    (.request (Http3Spec.semanticsBytes ((values fields ":method").headD []))) none
    (Http3Spec.Fields.projectFields fields) 0 [] = true

/-- RFC 9114 sections 4.6 and 7.2.5: exact ordered promises are retained. -/
def sendPromise (c : Config) (s : Connection) (parent push : Nat)
    (fields : List FieldLine) (sec : Section) : Connection :=
  let old := (s.pushes push).getD { firstSeen := s.now }
  let next := putPush s push { old with fields := some fields, usable := true }
  let next := { next with pushCount := s.pushCount + if s.pushes push = none then 1 else 0 }
  emit (afterSendSection c next parent sec) [.frame parent (.pushPromise push sec)] []

/-- RFC 9114 sections 4.6 and 6.2.2: only a previously promised uncancelled
push can be opened, once, on a server-initiated unidirectional stream. -/
def CanOpenPush (c : Config) (s : Connection) (id push : Nat) : Prop :=
  c.role = .server ∧ Allocated s .uni id ∧ VarInt id ∧ id % 4 = 3 ∧
  (∀ bound, s.peerGoaway = some bound → push < bound) ∧
  ∃ p, s.pushes push = some p ∧ p.fields ≠ none ∧ p.stream = none ∧ p.cancelled = false

/-- RFC 9114 sections 4.6 and 6.2.2: pushing a response uses its promised
request method for HEAD and content-length rules. -/
def openPush (s : Connection) (id push : Nat) : Connection :=
  let p := (s.pushes push).getD {}
  let next := putPush s push { p with stream := some id }
  let next := { next with availableUni := none }
  emit (putStream next id { kind := .push push, isLocal := true, receivingOpen := false, requestFields := p.fields.getD [] })
    [.prefix id 1, .pushHeader id push] []

/-- RFC 9114 sections 7.2.7 and 10.5: MAX_PUSH_ID is client-only,
nondecreasing, and reserves every new permission before advertising it. A
cancelled, unseen push cannot silently free a slot while a delayed first stream
may still arrive. The RFC does not require renewing MAX_PUSH_ID. -/
def CanIncreasePush (c : Config) (s : Connection) (push : Nat) : Prop :=
  c.role = .client ∧ s.localControl ≠ none ∧ VarInt push ∧
  s.pushPermissions.length + (push + 1 - grantedPushes s) ≤ c.maximumRememberedPushes ∧
  ∀ old, s.sentMaximumPush = some old → old ≤ push

/-- RFC 9114 section 7.2.7: the sent maximum is updated with the queued frame. -/
def increasePush (s : Connection) (push : Nat) : Connection :=
  emit { s with
    sentMaximumPush := some push
    pushPermissions := s.pushPermissions ++ List.range' (grantedPushes s) (push + 1 - grantedPushes s) }
    [.frame (s.localControl.getD 0) (.maxPushId push)] []

theorem increasePush_permission_bound {c : Config} {s : Connection} {push : Nat}
    (admitted : CanIncreasePush c s push) :
    (increasePush s push).pushPermissions.length ≤ c.maximumRememberedPushes := by
  simpa [increasePush, emit] using admitted.2.2.2.1

/-- RFC 9114 sections 4.6 and 7.2.3: cancellation before a push stream
exists prevents fulfillment; open streams are reset or stopped as appropriate. -/
def CanCancelPush (c : Config) (s : Connection) (push : Nat) : Prop :=
  s.localControl ≠ none ∧ ∃ p, s.pushes push = some p ∧ p.fields ≠ none ∧ p.cancelled = false ∧
    (c.role = .server ∨ p.stream = none)

/-- RFC 9114 sections 4.6 and 7.2.3: notify the peer even if the push
stream was not created; do not fulfill a cancelled unopened push. -/
def cancelPush (c : Config) (s : Connection) (push : Nat) : Connection :=
  let p := (s.pushes push).getD {}
  let next := putPush s push { p with cancelled := true }
  let next := emit next [.frame (s.localControl.getD 0) (.cancelPush push)] []
  match p.stream with
  | none => next
  | some id => cancelStream c next id .requestCancelled

/-- RFC 9114 sections 5.2 and 7.2.6: GOAWAY bounds only decrease and
must exceed every accepted identifier, including retired requests/pushes.
The live request check remains explicit at this admission boundary. -/
def CanGoaway (c : Config) (s : Connection) (bound : Nat) : Prop :=
  s.localControl ≠ none ∧ VarInt bound ∧
  (c.role = .server → bound % 4 = 0) ∧
  (∀ old, s.sentGoaway = some old → bound ≤ old) ∧
  (c.role = .server → ∀ id r, s.streams id = some r → r.kind = .request →
    r.processed = true → id < bound) ∧ s.goawayFloor ≤ bound

/-- RFC 9114 section 5.2: queue GOAWAY before closing and retain its bound. -/
def sendGoaway (c : Config) (s : Connection) (bound : Nat) : Connection :=
  let next := emitControl { s with sentGoaway := some bound } (.goaway bound)
  if c.role = .client then s.pushIds.foldl
    (fun next push => if bound ≤ push then rejectPush c next push else next) next
  else s.streamIds.foldl (fun next id =>
    match next.streams id with
    | some r => if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
        cancelStream c next id .requestRejected true else next
    | none => next) next

/-- RFC 9114 sections 4.1 and 4.1.1: a server may stop reading the request
without aborting its response; H3_NO_ERROR is the required SHOULD choice. -/
def stopReading (c : Config) (s : Connection) (id : Nat) : Option Connection := do
  let r ← s.streams id
  if c.role ≠ .server ∨ r.kind ≠ .request ∨ r.receivingOpen = false then none
  else
    let next := putStream s id { r with receivingOpen := false, pending := [] }
    some (emit (abandon c next id) [.stop id .noError] [])

/-- RFC 9114 sections 4.1.1 and 8: use H3_REQUEST_REJECTED only before
application processing, and H3_REQUEST_CANCELLED otherwise. -/
def CanCancelRequest (c : Config) (r : Stream) (error : Error) : Prop :=
  r.kind = .request ∧
  (if c.role = .server then
    if r.processed then error = .requestCancelled else error = .requestRejected
   else error = .requestCancelled ∨ (r.peerAskedRejected = true ∧ error = .requestRejected))

/-- RFC 9204 sections 2.1.1 and 4.3: a local insertion must not evict held
references. Never-index application occurrences cannot authorize insertion. -/
def CanEncodeInstruction (c : Config) (s : Connection) (i : EncoderInstr)
    (source : Option FieldLine) (next : Table) : Prop :=
  s.localEncoder ≠ none ∧ applyEncoder c.staticTable s.peerSettings.table s.qpack.encoding i = some next ∧
  EvictionAllowed s.qpack next ∧
  (∀ f, source = some f → f.neverIndex = false ∧
    match i with
    | .insertLiteral «name» value => «name» = f.«name» ∧ value = f.value
    | .insertNameRef ref value => value = f.value ∧
      ∃ old, nameReference c.staticTable s.qpack.encoding ref = some old ∧ old.«name» = f.«name»
    | _ => False)

/-- RFC 9204 section 4.3: write the complete accepted instruction and keep
the local encoder table consistent with exactly what was queued. -/
def encodeInstruction (s : Connection) (i : EncoderInstr) (next : Table) : Connection :=
  emit { s with qpack := { s.qpack with encoding := next } }
    [.encoder (s.localEncoder.getD 0) i] []

/-- RFC 9114 sections 6.2.3, 7.2.8 and 9: the only undefined frame types the
engine sends are the reserved (grease) ones, at frame-bearing streams.
Section 9: "Extensions that could change the semantics of existing protocol
components MUST be negotiated before being used." The engine negotiates no
extension, and whether an unassigned type changes existing components is a
fact about its extension that the number does not show, so no unassigned
extension type is sent. Reserved types "do not have semantics" and "MAY be
sent on any stream where frames are allowed to be sent" (section 7.2.8),
which includes a stream whose CONNECT completed (section 4.4). -/
def CanSendUnknown (s : Connection) (id kind : Nat) (bytes : Bytes) : Prop :=
  VarInt bytes.length ∧ UnknownFrame kind ∧ ∃ r, s.streams id = some r ∧ r.sendingOpen = true ∧
    (r.kind = .request ∨ r.kind = .control ∨ ∃ push, r.kind = .push push) ∧
    Http3Spec.isGrease kind = true

/-- RFC 9114 section 6.2.3: reserved error codes have no error semantics. -/
def ReservedError (error : Error) : Prop :=
  ∃ n, error = .unknown n ∧ VarInt n ∧ Http3Spec.isGrease n = true

/-- RFC 9114 sections 6.2, 6.2.3 and 9: the only stream types the engine
opens beyond control, push and QPACK are the reserved ones, which carry
opaque bytes and can finish or reset. Section 6.2: "stream types that could
modify the state or semantics of existing protocol components, including
QPACK or other extensions, MUST NOT be sent until the peer is known to
support them." The engine negotiates no extension, so the peer is never known
to support one, and whether an unassigned type modifies existing components
is a fact about its extension that the number does not show. Reserved types
"do not have semantics" (section 6.2.3), so they cannot. -/
def CanOpenUnknown (c : Config) (s : Connection) (id kind : Nat) (error : Option Error) : Prop :=
  s.localControl ≠ none ∧ Allocated s .uni id ∧ VarInt id ∧
  id % 4 = (if c.role = .client then 2 else 3) ∧ VarInt kind ∧ Http3Spec.isGrease kind = true ∧
  ∀ e, error = some e → e = .noError ∨ ReservedError e

/-- RFC 9114 section 3.3: "When either endpoint chooses to close the HTTP/3
connection, the terminating endpoint SHOULD first send a GOAWAY frame".
Section 5.3 lets an implementation "immediately close the QUIC connection at
any time"; the application's choice to do so (`abortConnection`) still comes
after a GOAWAY whenever one can be sent. A GOAWAY cannot be sent before the
control stream exists (section 7.2.6) or while rejected early data is being
restarted, when only the restart, a transport close or this abort is taken.
A connection error (section 8) and the idle timeout (section 5.1) are not a
choice to close. -/
def CloseAnnounced (s : Connection) : Prop :=
  s.sentGoaway ≠ none ∨ s.localControl = none ∨ s.restartPending ≠ none

/-- RFC 9114 section 6.2.3: padding stream lifetime does not affect HTTP messages. -/
def openUnknown (s : Connection) (id kind : Nat) (bytes : Bytes) (error : Option Error) : Connection :=
  let next := putStream { s with availableUni := none } id
    { kind := .ignored, isLocal := true, receivingOpen := false, sendingOpen := false }
  emit next ([.prefix id kind, .raw id bytes] ++
    match error with | none => [.finish id] | some e => [.reset id e]) []

/-- RFC 9001 section 4.6.2, RFC 9114 section 7.2.4.2 and RFC 9204 section
3.2.3: rejection first asks the provider to retire the old attempt. No fresh
HTTP work is enabled until its barrier completion. The old immediate reset
could reuse stream IDs while old callbacks or grants were still actionable.
Epoch exhaustion closes locally; it never wraps or fabricates an HTTP error. -/
def earlyOutcome (_c : Config) (s : Connection) (accepted : Bool) : Connection :=
  if accepted then { s with earlyPending := false, negotiated := { s.negotiated with earlyAccepted := true } }
  else if Http3Stream.counterBound ≤ s.epoch + 1 then
    { s with
      closed := true
      earlyPending := false
      lower := [.shutdown .localExhaustion]
      upper := s.upper ++ [.closed .localExhaustion] }
  else
    { s with
      earlyPending := false
      restartPending := some (s.epoch + 1)
      lower := [.discardEarly s.epoch (s.epoch + 1)] }

/-- Only an actual provider barrier completion reaches this transition.
Rejected QPACK state, startup and stream names are reset together. Exposed
buffer leases belong to the provider ledger and remain releasable; this reset
does not return their storage or renew new-epoch credit. -/
def earlyRestarted (c : Config) (s : Connection) (epoch : Nat) : Connection :=
  let fresh := initial c { s.negotiated with earlyAttempted := false, earlyAccepted := false }
  let notifications := s.streamIds.filterMap fun id =>
    match s.streams id with
    | some r => if r.kind = .request then some (.cancelled id .requestRejected true) else none
    | none => none
  { fresh with
    epoch
    goawayFloor := s.goawayFloor
    now := s.now
    lastActivity := s.lastActivity
    originUsable := s.originUsable
    upper := s.upper ++ notifications }

/-- RFC 9114 sections 5.4 and 8: preserve the original closure domain. Only
an application H3_VERSION_FALLBACK code received by a client requests fallback.
Transport failure, a TLS alert, and idle expiry do not become H3_NO_ERROR. -/
def providerClosed (c : Config) (s : Connection) (cause : Http3Stream.CloseCause) : Connection :=
  let fallback : Bool := match cause with
    | .application code => c.role == .client && code == Error.versionFallback.code
    | _ => false
  emit { s with closed := true } []
    ([.closed cause] ++ if fallback = true then [.fallback] else [])

/-- RFC 9114 sections 3 through 8: external and application events. The receiver
booleans select duplicate-SETTINGS rejection, excess-RIC rejection and permitted
field repair; neither changes wire validity or required error scope. -/
inductive Event where
  | sendOpportunity
  | openQpack (kind : Critical)
  | allocate (direction : Http3Stream.Direction)
  | abandonAllocation (direction : Http3Stream.Direction) (stream : Nat)
  | retireStream (stream : Nat)
  | retirePush (push : Nat)
  | opened (request : Http3Stream.OpenRequest) (stream : Nat)
  | openFailed (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure)
  | peerOpen (stream : Nat)
  /-- A DATA frame header is observed as an empty chunk, then its payload as
  ordered chunks. These are not additional wire frame boundaries. The byte
  reader proves their declared extent and reports truncated FIN separately. -/
  | dataChunk (stream : Nat) (bytes : Bytes)
  | prefix (stream type : Nat) (stopUnknown : Bool)
  | pushId (stream push : Nat)
  | frame (stream : Nat) (value : Frame) (rejectDuplicates rejectExcess repair : Bool)
  | sectionPrefix (stream : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix)
  | sectionRequired (stream : Nat) (push : Option Nat) (encoded : Nat)
  | sectionComplete (stream : Nat) (value : Section) (rejectDuplicates rejectExcess repair : Bool)
  | sectionTooLarge (stream minimum : Nat)
  | encoder (stream : Nat) (instruction : EncoderInstr)
  | decoder (stream : Nat) (instruction : DecoderInstr)
  | malformed (stream : Nat) (fault : Fault)
  | finish (stream : Nat)
  | reset (stream : Nat) (error : Error)
  | stop (stream : Nat) (error : Error)
  | unknownData (stream : Nat) (bytes : Bytes)
  | resume (stream : Nat) (rejectDuplicates rejectExcess repair : Bool)
  | request (stream : Nat) (target : Target) (fields : List FieldLine) (sec : Section)
  | headers (stream : Nat) (fields : List FieldLine) (sec : Section)
  | data (stream : Nat) (bytes : Bytes)
  | finishSending (stream : Nat) (tunnelDataExpected : Bool)
  | promise (parent push : Nat) (fields : List FieldLine) (sec : Section)
  | openPush (stream push : Nat)
  | increasePush (push : Nat)
  | cancelPush (push : Nat)
  | cancelReceivedPush (push : Nat)
  | cancelRequest (stream : Nat) (error : Error)
  | stopReading (stream : Nat)
  | sendGoaway (bound : Nat)
  | encode (instruction : EncoderInstr) (source : Option FieldLine)
  | feedback (instruction : DecoderInstr)
  | sendUnknown (stream type : Nat) (bytes : Bytes)
  | openUnknown (stream type : Nat) (bytes : Bytes) (error : Option Error)
  | tick (milliseconds : Nat)
  | transportActivity
  | earlyOutcome (epoch : Nat) (accepted : Bool)
  | earlyRestarted (oldEpoch newEpoch : Nat)
  | expirePush (push : Nat)
  | excessive
  | keepalive
  | idleClose
  | gracefulClose
  | abortConnection
  | transportClosed (cause : Http3Stream.CloseCause)
  | tunnelFailure (stream : Nat)
  | originInvalid
  | serviceUnavailable
  | drain (lowerCount upperCount : Nat)
  deriving Repr

/-- RFC 9000 sections 2.1 and 4.6, required from either stream provider:
an identity is reported opened exactly once in an epoch. This is a predicate
on the ghost service trace. It is not a set retained by HTTP. The old `used`
function demanded a lifetime bitmap even after a stream could be retired.
QUIC's fit must establish this from actual correlated provider completions,
including implicit peer streams; deleting HTTP history does not waive it. -/
def openedIdentity : Event → Option Nat
  | .opened _ id | .peerOpen id => some id
  | _ => none

def ProviderNames (states : Nat → Connection) (events : Nat → Event) : Prop :=
  ∀ earlier later id, earlier < later → (states earlier).epoch = (states later).epoch →
    openedIdentity (events earlier) = some id → openedIdentity (events later) ≠ some id

/-- RFC 9114 section 8 and RFC 9204 sections 6 and 7.4: malformed-codec
inputs are tied to the affected semantic boundary, not arbitrary error codes.
Competing codec faults may be detected in either order. -/
def CodecFault (s : Connection) (id : Nat) (fault : Fault) : Prop :=
  ∃ r, s.streams id = some r ∧
    ((fault.error = .frame ∧ fault.scope = .connection ∧
      (r.kind = .control ∨ r.kind = .request ∨ ∃ p, r.kind = .push p)) ∨
     (fault.error = .encoderStream ∧ fault.scope = .connection ∧ r.kind = .encoder) ∨
     (fault.error = .decoderStream ∧ fault.scope = .connection ∧ r.kind = .decoder) ∨
     (fault.error = .decompression ∧
       (r.kind = .request ∨ ∃ p, r.kind = .push p)))

/-- The byte driver reports codec input only for a receiving half it still
reads. After cancellation it discards remaining octets rather than parsing
another HTTP/QPACK error (RFC 9000 section 3.5; RFC 9114 section 4.1.1).
This does not recheck placement of an already admitted partial field section. -/
def ReceivingSource (s : Connection) (id : Nat) : Prop :=
  ∃ row, s.streams id = some row ∧ row.receivingOpen = true

/-- RFC 9114 sections 4.1 and 5.2: graceful closure waits until admitted
exchanges are complete, cancelled, or excluded by GOAWAY. -/
def Drained (s : Connection) : Prop :=
  (∀ id r, s.streams id = some r → r.kind = .request ∨ (∃ p, r.kind = .push p) →
    r.sendingOpen = false ∧ r.receivingOpen = false) ∧
  (∀ push p, s.pushes push = some p → p.fields ≠ none →
    p.cancelled = true ∨ p.delivered = true)

/-- The frame with its field section replaced. -/
def Frame.withSection : Frame → Section → Frame
  | .headers _, sec => .headers sec
  | .pushPromise push _, sec => .pushPromise push sec
  | f, _ => f

/-- Decode a field section only where the receiver will interpret it.
The reconstructed count and base are computed from the actual prefix at
arrival, including the invalid-prefix values that require decompression
failure. They are not supplied by a caller (RFC 9204 section 4.5.1). -/
def decodePeerFields (limits : Qpack.Limits) (c : Config) (s : Connection) (row : Stream)
    (frame : Frame) (bytes : Bytes) : Except Fault Frame :=
  if (match row.kind with | .request | .push _ => true | _ => false) &&
      row.receivingOpen && (placementError c s row frame).isNone then
    match Qpack.Interface.readSection limits bytes with
    | .error _ => .error ⟨.decompression, .connection⟩
    | .ok (pfx, lines) => .ok (frame.withSection
        ((StartedSection.arrive (settingsValues c.localSettings).table
          s.qpack.decoding.insertCount none pfx).section lines))
  else .ok frame

/-- The complete-frame semantic input is computed by the protocol parsers.
Previously `CoreStep.frame` accepted an arbitrary `Frame`, including a known
type disguised as unknown and invented field-section count/base metadata.
Raw type and payload length have separate framing bounds at admission;
payload errors retain their specified error instead of being filtered out.
RFC 9114 sections 7.1, 7.2 and 7.2.8; RFC 9204 section 4.5. -/
def decodePeerFrame (limits : Qpack.Limits) (c : Config) (s : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) : Except Fault Frame :=
  if Http3Spec.isReservedH2FrameType raw.type then .ok (.unknown raw.type raw.payload)
  else match (Http3Spec.checkPayload raw).frame with
  | none => .error ⟨.frame, .connection⟩
  | some (.data bytes) => .ok (.data bytes)
  | some (.headers bytes) => decodePeerFields limits c s row (.headers ⟨0, 0, 0, false, 0, []⟩) bytes
  | some (.cancelPush push) => .ok (.cancelPush push)
  | some (.settings settings) => .ok (.settings settings)
  | some (.pushPromise push bytes) =>
      decodePeerFields limits c s row (.pushPromise push ⟨0, 0, 0, false, 0, []⟩) bytes
  | some (.goaway bound) => .ok (.goaway bound)
  | some (.maxPushId push) => .ok (.maxPushId push)
  | some (.unknown kind bytes) => .ok (.unknown kind bytes)

/-- Successful complete-frame decoding supplies this value. The fallback
is unreachable at `CoreStep.frame` admission. -/
def decodedPeerFrame (limits : Qpack.Limits) (c : Config) (s : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) : Frame :=
  (decodePeerFrame limits c s row raw).toOption.getD (.data [])

/-- The byte adapter dispatches an element only from a live receiving
stream of its grammar. These are internal parser conditions, not new peer
restrictions. QUIC announces the stream before supplying its bytes.
RFC 9114 sections 6.1 and 6.2; RFC 9204 section 4.2. -/
def ParserSource (s : Connection) (id : Nat) (kind : Kind) : Prop :=
  ∃ row, s.streams id = some row ∧ row.receivingOpen = true ∧ row.kind = kind

/-- RFC 9000 section 2.1: a peer-open notification names a stream initiated
by the peer, including implicit openings. This is QUIC callback provenance;
server-initiated bidirectional streams still reach HTTP's rejection rule. -/
def ProviderPeerStream (c : Config) (id : Nat) : Prop :=
  ProviderStreamId id ∧ id % 2 = (if c.role = .client then 1 else 0)

/-- RFC 9000 section 2.1: an opened identity cannot reuse a stream still
named by retained push state, even after its HTTP stream row was retired.
This is a bounded consequence of the provider's lifetime non-reuse duty. -/
def ProviderNoRetainedAlias (s : Connection) (id : Nat) : Prop :=
  ∀ push previous, s.pushes push = some previous → previous.stream ≠ some id

/-- A newly opened stream has no existing row or retained push backlink.
Lifetime non-reuse remains the separate ProviderNames trace duty; HTTP does
not keep an unbounded set of previously opened identities. -/
def ProviderFreshStream (s : Connection) (id : Nat) : Prop :=
  s.streams id = none ∧ ProviderNoRetainedAlias s id

def FramedSource (row : Stream) : Prop :=
  row.receivingOpen = true ∧
    (row.kind = .control ∨ row.kind = .request ∨ ∃ push, row.kind = .push push)

/-- The source octets are ghost input, not retained state. Completion uses
the count and base frozen at prefix arrival and the representations actually
read from the remaining payload (RFC 9204 sections 4.5.1 through 4.5.6). -/
def completedPeerSection (head : StartedSection) (limits : Qpack.Limits) (bytes : Bytes) : Section :=
  head.section ((Qpack.Interface.readReps limits bytes).toOption.getD [])

/-- RFC 9114 sections 4.1, 5.2 and 6: stateful transitions. Local commands
have no transition when they would violate sender requirements. -/
inductive CoreStep (c : Config) : Connection → Event → Connection → Prop where
  | startup (s : Connection) :
      CoreStep c s .sendOpportunity (flushFeedback (requestStartup s))
  | openQpack (s : Connection) (kind : Critical) (valid : CanRequestQpack s kind) :
      CoreStep c s (.openQpack kind) (requestCritical s kind)
  | allocate (s : Connection) (dir : Http3Stream.Direction) (valid : CanAllocate c s dir) :
      CoreStep c s (.allocate dir) (allocate s dir)
  | abandonAllocation (s : Connection) (dir : Http3Stream.Direction) (id : Nat)
      (valid : Allocated s dir id) :
      CoreStep c s (.abandonAllocation dir id) (abandonAllocation s dir id)
  | retireStream (s : Connection) (id : Nat) (ready : Retirable c s id) :
      CoreStep c s (.retireStream id) (retireStream s id)
  | retirePush (s : Connection) (push : Nat) (ready : PushRetirable c s push) :
      CoreStep c s (.retirePush push) (retirePush s push)
  | allocated (s : Connection) (request : Http3Stream.OpenRequest) (id : Nat)
      (pending : applicationPending s request.direction = some request)
      (current : request.epoch = s.epoch) (application : 3 ≤ request.ticket)
      (dispatched : .requestOpen request ∉ s.lower)
      (empty : availableStream s request.direction = none)
      (fresh : FreshLocal c s request.direction id) :
      CoreStep c s (.opened request id) (allocationComplete s request id)
  | allocationFailed (s : Connection) (request : Http3Stream.OpenRequest)
      (reason : Http3Stream.OpenFailure)
      (pending : applicationPending s request.direction = some request)
      (current : request.epoch = s.epoch) (application : 3 ≤ request.ticket)
      (dispatched : .requestOpen request ∉ s.lower) :
      CoreStep c s (.openFailed request reason) (allocationFailed s request reason)
  | opened (s : Connection) (request : Http3Stream.OpenRequest) (kind : Critical) (id : Nat)
      (pending : s.opening = some request) (correlated : request = criticalRequest s kind)
      (dispatched : .requestOpen request ∉ s.lower)
      (needed : missingCritical s kind = true) (fresh : FreshUni c s id) :
      CoreStep c s (.opened request id) (flushFeedback (startup c s kind id))
  | openFailed (s : Connection) (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure)
      (pending : s.opening = some request) (current : request.epoch = s.epoch)
      (dispatched : .requestOpen request ∉ s.lower) :
      CoreStep c s (.openFailed request reason) (startupFailed s reason)
  | peerOpen (s : Connection) (id : Nat) (provider : ProviderPeerStream c id)
      (fresh : ProviderFreshStream s id) (credit : PeerOpenCredit c s id) :
      CoreStep c s (.peerOpen id) (peerOpen c s id)
  | prefix (s : Connection) (id kind : Nat) (stop : Bool) (wire : VarInt kind)
      (source : ParserSource s id .prefix) :
      CoreStep c s (.prefix id kind stop) (peerPrefix c s id kind stop)
  | pushId (s : Connection) (id push : Nat) (wire : VarInt push)
      (source : ParserSource s id .pushPrefix) :
      CoreStep c s (.pushId id push) (peerPushId c s id push)
  | frame (s : Connection) (id : Nat) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits)
      (row : Stream) (duplicates excess repair : Bool) (found : s.streams id = some row)
      (source : FramedSource row)
      (typeBound : VarInt raw.type) (lengthBound : VarInt raw.payload.length)
      (decoded : (decodePeerFrame limits c s row raw).toOption.isSome = true)
      (ready : FrameReady s id (decodedPeerFrame limits c s row raw)) :
      CoreStep c s (.frame id (decodedPeerFrame limits c s row raw) duplicates excess repair)
        (receiveFrame c s id (decodedPeerFrame limits c s row raw) duplicates excess repair)
  | sectionPrefix (s : Connection) (id : Nat) (push : Option Nat) (pfx : Qpack.Interface.Prefix)
      (pushBound : ∀ value, push = some value → VarInt value)
      (ready : PrefixReady s id push pfx) :
      CoreStep c s (.sectionPrefix id push pfx) (receiveSectionPrefix c s id push pfx)
  | sectionRequired (s : Connection) (id : Nat) (push : Option Nat) (encoded : Nat)
      (pushBound : ∀ value, push = some value → VarInt value)
      (source : ∃ row, s.streams id = some row ∧ FramedSource row)
      (ready : SectionReady s id) :
      CoreStep c s (.sectionRequired id push encoded) (receiveSectionRequired c s id push encoded)
  | sectionComplete (s : Connection) (id : Nat) (head : StartedSection)
      (limits : Qpack.Limits) (bytes : Bytes) (duplicates excess repair : Bool)
      (lengthBound : VarInt bytes.length)
      (decoded : (Qpack.Interface.readReps limits bytes).toOption.isSome = true)
      (ready : SectionCompleteReady s id (completedPeerSection head limits bytes)) :
      CoreStep c s (.sectionComplete id (completedPeerSection head limits bytes) duplicates excess repair)
        (receiveSectionComplete c s id (completedPeerSection head limits bytes) duplicates excess repair)
  /-- Refusal is justified by an actually parsed representation prefix.
  These source octets are ghost evidence and are not retained. RFC 9114
  sections 4.2.2 and 10.5.1; RFC 9204 sections 4.5 and 7.3. -/
  | sectionTooLarge (s : Connection) (id : Nat) (limits : Qpack.Limits)
      (bytes : Bytes) (lines : List Rep) (lengthBound : VarInt bytes.length)
      (parsed : Qpack.Interface.readReps limits bytes = .ok lines)
      (ready : SectionTooLargeReady c s id (lines.map representationMinimum).sum) :
      CoreStep c s (.sectionTooLarge id (lines.map representationMinimum).sum)
        (receiveSectionTooLarge c s id)
  | dataChunk (s : Connection) (id : Nat) (bytes : Bytes) (lengthBound : VarInt bytes.length)
      (source : ∃ row, s.streams id = some row ∧ FramedSource row) (ready : DataReady s id) :
      CoreStep c s (.dataChunk id bytes) (receiveFrame c s id (.data bytes) false false false)
  | encoder (s : Connection) (id : Nat) (i : EncoderInstr) (source : ParserSource s id .encoder) :
      CoreStep c s (.encoder id i) (receiveEncoder c s id i)
  | decoder (s : Connection) (id : Nat) (i : DecoderInstr) (source : ParserSource s id .decoder) :
      CoreStep c s (.decoder id i) (receiveDecoder s id i)
  | malformed (s : Connection) (id : Nat) (fault : Fault)
      (valid : CodecFault s id fault) (escalate : Bool) (source : ReceivingSource s id) :
      CoreStep c s (.malformed id fault) (faultResult c s id fault escalate)
  | finish (s : Connection) (id : Nat) (provider : ProviderStreamId id)
      (direction : ProviderReceiveDirection c.role id) :
      CoreStep c s (.finish id) (receiveFinish c s id)
  | reset (s : Connection) (id : Nat) (error : Error)
      (provider : ProviderStreamId id) (wire : ProviderApplicationError error)
      (direction : ProviderReceiveDirection c.role id) :
      CoreStep c s (.reset id error) (receiveReset c s id error)
  | stop (s : Connection) (id : Nat) (error : Error)
      (provider : ProviderStreamId id) (wire : ProviderApplicationError error)
      (direction : ProviderSendDirection c.role id) :
      CoreStep c s (.stop id error) (receiveStop c s id error)
  /-- A chunk of one stream is shorter than any stream offset, a
  variable-length integer (RFC 9000 section 16). -/
  | ignored (s : Connection) (id : Nat) (bytes : Bytes)
      (valid : ∃ r, s.streams id = some r ∧ r.kind = .ignored)
      (lengthBound : VarInt bytes.length) :
      CoreStep c s (.unknownData id bytes) (receiveUnknown c s bytes.length)
  | resume (s : Connection) (id : Nat) (duplicates excess repair : Bool) :
      CoreStep c s (.resume id duplicates excess repair) (resume c s id duplicates excess repair)
  | request (s : Connection) (id : Nat) (target : Target) (fields : List FieldLine)
      (sec : Section)
      (valid : CanRequest c s id target fields sec) (room : LocalRowRoom c s) :
      CoreStep c s (.request id target fields sec) (sendRequest c s id target fields sec)
  | headers (s next : Connection) (id : Nat) (fields : List FieldLine) (sec : Section)
      (valid : sendHeaders c s id fields sec = some next) :
      CoreStep c s (.headers id fields sec) next
  | data (s next : Connection) (id : Nat) (bytes : Bytes)
      (valid : sendData c s id bytes = some next) :
      CoreStep c s (.data id bytes) next
  | finishSending (s next : Connection) (id : Nat) (expected : Bool)
      (valid : finishSending c s id expected = some next) :
      CoreStep c s (.finishSending id expected) next
  | promise (s : Connection) (parent push : Nat) (fields : List FieldLine) (sec : Section)
      (valid : CanPromise c s parent push fields sec) :
      CoreStep c s (.promise parent push fields sec) (sendPromise c s parent push fields sec)
  | openPush (s : Connection) (id push : Nat) (valid : CanOpenPush c s id push)
      (room : LocalRowRoom c s) :
      CoreStep c s (.openPush id push) (openPush s id push)
  | increasePush (s : Connection) (push : Nat) (valid : CanIncreasePush c s push) :
      CoreStep c s (.increasePush push) (increasePush s push)
  | cancelPush (s : Connection) (push : Nat) (valid : CanCancelPush c s push) :
      CoreStep c s (.cancelPush push) (cancelPush c s push)
  | cancelReceivedPush (s : Connection) (push : Nat)
      (valid : c.role = .client ∧ ∃ p id,
        s.pushes push = some p ∧ p.stream = some id) :
      CoreStep c s (.cancelReceivedPush push) (rejectPush c s push)
  | cancelRequest (s : Connection) (id : Nat) (error : Error)
      (valid : ∃ r, s.streams id = some r ∧ CanCancelRequest c r error) :
      CoreStep c s (.cancelRequest id error) (cancelStream c s id error (error == .requestRejected))
  | stopReading (s next : Connection) (id : Nat) (valid : stopReading c s id = some next) :
      CoreStep c s (.stopReading id) next
  | goaway (s : Connection) (bound : Nat) (valid : CanGoaway c s bound) :
      CoreStep c s (.sendGoaway bound) (sendGoaway c s bound)
  | encode (s : Connection) (i : EncoderInstr) (source : Option FieldLine) (next : Table)
      (valid : CanEncodeInstruction c s i source next) :
      CoreStep c s (.encode i source) (encodeInstruction s i next)
  | feedbackOne (s next : Connection) (i : DecoderInstr)
      (valid : feedbackOne s i = some next) :
      CoreStep c s (.feedback i) next
  | unknownFrame (s : Connection) (id kind : Nat) (bytes : Bytes)
      (valid : CanSendUnknown s id kind bytes) :
      CoreStep c s (.sendUnknown id kind bytes) (emit s [.frame id (.unknown kind bytes)] [])
  | unknownStream (s : Connection) (id kind : Nat) (bytes : Bytes) (error : Option Error)
      (valid : CanOpenUnknown c s id kind error) (room : LocalRowRoom c s) :
      CoreStep c s (.openUnknown id kind bytes error) (openUnknown s id kind bytes error)
  | tick (s : Connection) (now : Nat) (monotone : s.now ≤ now) :
      CoreStep c s (.tick now) { s with now := now }
  | activity (s : Connection) :
      CoreStep c s .transportActivity { s with lastActivity := s.now }
  | earlyOutcome (s : Connection) (epoch : Nat) (accepted : Bool)
      (pending : c.role = .client ∧ s.earlyPending = true)
      (current : epoch = s.epoch) :
      CoreStep c s (.earlyOutcome epoch accepted) (earlyOutcome c s accepted)
  | earlyRestarted (s : Connection) (oldEpoch newEpoch : Nat)
      (current : oldEpoch = s.epoch)
      (pending : s.restartPending = some newEpoch)
      (fresh : newEpoch = oldEpoch + 1 ∧ newEpoch < Http3Stream.counterBound)
      (dispatched : Lower.discardEarly oldEpoch newEpoch ∉ s.lower) :
      CoreStep c s (.earlyRestarted oldEpoch newEpoch) (earlyRestarted c s newEpoch)
  | expirePush (s : Connection) (push : Nat) (p : Push)
      (found : s.pushes push = some p) (unknown : p.fields = none)
      (hasStream : p.stream ≠ none)
      (due : p.firstSeen + c.pushWaitMilliseconds ≤ s.now) :
      CoreStep c s (.expirePush push)
        (match p.stream with
         | none => s
         | some id => cancelStream c (putPush s push { p with cancelled := true }) id .requestCancelled)
  | excessive (s : Connection) (valid : Excessive c s) :
      CoreStep c s .excessive (connectionError s .excessiveLoad)
  | keepalive (s : Connection)
      (needed : c.role = .client ∧ ∃ id r, s.streams id = some r ∧ (r.kind = .request ∨ ∃ push, r.kind = .push push) ∧
        r.receiving.complete = false ∧ r.receivingOpen = true)
      (nearIdle : s.lastActivity + c.idleTimeoutMilliseconds / 2 ≤ s.now) :
      CoreStep c s .keepalive (emit s [.keepalive] [])
  | idleClose (s : Connection)
      (due : s.lastActivity + c.idleTimeoutMilliseconds ≤ s.now)
      (drained : Drained s) :
      CoreStep c s .idleClose
        (emit { s with closed := true } []
          ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []))
  | gracefulClose (s : Connection) (goawaySent : s.sentGoaway ≠ none) (drained : Drained s) :
      CoreStep c s .gracefulClose (connectionError s .noError)
  | abortConnection (s : Connection) (announced : CloseAnnounced s) :
      CoreStep c s .abortConnection (connectionError s .noError)
  | transportClosed (s : Connection) (cause : Http3Stream.CloseCause)
      (valid : cause.Valid) :
      CoreStep c s (.transportClosed cause) (providerClosed c s cause)
  | tunnelFailure (s : Connection) (id : Nat)
      (valid : c.role = .server ∧ ∃ r, s.streams id = some r ∧ r.tunnel = true) :
      CoreStep c s (.tunnelFailure id) (cancelStream c s id .connect)
  | originInvalid (s : Connection) :
      CoreStep c s .originInvalid (emit
        (s.pushIds.foldl (rejectPush c) { s with originUsable := false }) [] [.newConnection])
  | fallback (s : Connection) :
      CoreStep c s .serviceUnavailable (emit s [] [.fallback])
  | drain (s : Connection) (lowerCount upperCount : Nat)
      (lowerBound : lowerCount ≤ s.lower.length) (upperBound : upperCount ≤ s.upper.length)
      (started : s.localControl = none → ∀ out ∈ s.lower.take lowerCount, StartupOutput out) :
      CoreStep c s (.drain lowerCount upperCount)
        { s with lower := s.lower.drop lowerCount, upper := s.upper.drop upperCount }

/-- RFC 9114 sections 4.1.2 and 8: an optional outcome must be tied to a
stream fault actually produced by this input, in newly appended outputs. -/
def DetectedStreamError (before result : Connection) (id : Nat) (error : Error) : Prop :=
  ∃ added, result.lower = before.lower ++ added ∧
    (.reset id error ∈ added ∨ .stop id error ∈ added)

/-- RFC 9114 sections 4.1.2 and 4.2.2 permit a replacement error response
for a received message. An application send or a peer STOP_SENDING is not
such a message, even when it happens to produce the same command or code. -/
def MessageReceiveEvent (event : Event) (id : Nat) : Prop :=
  match event with
  | .frame stream _ _ _ _ | .dataChunk stream _
  | .sectionComplete stream _ _ _ _ | .sectionTooLarge stream _
  | .finish stream | .resume stream _ _ _ => stream = id
  | _ => False

/-- RFC 9114 sections 4.1 and 4.1.2: an atomic complete response uses the
same checked HEADERS, DATA and FIN transitions as a streaming response. -/
def completeResponse (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (body : Bytes) : Option Connection := do
  let headers ← sendHeaders c s id fields sec
  let r ← headers.streams id
  if r.sending.phase ≠ .body then none else
  let sent ← if body.isEmpty then some headers else sendData c headers id body
  finishSending c sent id false

theorem completeResponse_finish {c : Config} {s next : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : completeResponse c s id fields sec body = some next) :
    ∃ before, finishSending c before id false = some next := by
  unfold completeResponse at accepted
  cases headers : sendHeaders c s id fields sec with
  | none => simp [headers] at accepted
  | some h =>
    simp only [headers, bind, Option.bind] at accepted
    cases stream : h.streams id with
    | none => simp [stream] at accepted
    | some r =>
      simp only [stream] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact ⟨h, accepted⟩
        · cases data : sendData c h id body with
          | none => simp [data] at accepted
          | some sent => exact ⟨sent, by simpa only [data, Option.bind_some] using accepted⟩

theorem completeResponse_shared {c : Config} {s next : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : completeResponse c s id fields sec body = some next) :
    ∃ (before : Connection) (r : Stream), before.streams id = some r ∧ ∀ content : HttpSemantics.Bytes,
      content.length = r.sender.count →
      HttpSemantics.SentMessageValid .http3 (sendContext c r.requestFields r.requestTarget)
        (senderKind c r) (c.http.representation r.requestFields r.sender.headers)
        ⟨Http3Spec.Fields.projectFields r.sender.headers, content,
          Http3Spec.Fields.projectFields r.sender.trailers⟩ := by
  obtain ⟨before, finished⟩ := completeResponse_finish accepted
  obtain ⟨r, found, valid⟩ := finishSending_shared finished
  exact ⟨before, r, found, valid⟩

/-- RFC 9114 sections 4.1.1, 4.1.2, 4.2.2 and 8; RFC 9110 section
10.1.1: permitted alternatives preserve the detected cause and checked output.
No alternative invents a field list, changes an unrelated stream, or demotes
a mandatory connection error to a stream error. A replacement response is
checked against the encoder state after the triggering input: that is the
state which will write its section (RFC 9204 sections 2.1.1 and 4.5). -/
inductive Result (c : Config) (before : Connection) (event : Event) : Connection → Prop where
  | core (next : Connection) (valid : CoreStep c before event next) : Result c before event next
  | escalate (next : Connection) (id : Nat) (error : Error)
      (valid : CoreStep c before event next) (live : next.closed = false)
      (detected : DetectedStreamError before next id error)
      (kind : error ∈ [.message, .requestIncomplete, .decompression, .connect, .internal]) :
      Result c before event (connectionError before error)
  | errorResponse (next : Connection) (id : Nat) (r : Stream) (status : Nat)
      (fields : List FieldLine) (sec : Section) (clean : Bool)
      (valid : CoreStep c before event next) (live : next.closed = false)
      (detected : DetectedStreamError before next id .message)
      (server : c.role = .server) (found : before.streams id = some r)
      (request : r.kind = .request) (notStarted : r.sending.phase = .initial)
      (outputValid : ResponseSendFields r fields status)
      (errorStatus : 400 ≤ status ∧ status ≤ 499)
      (emptyLength : contentLength fields = none ∨ contentLength fields = some 0)
      (encoding : EncodesFields c next id fields sec)
      (shared : Http3Spec.Message.sendCheck (sendContext c r.requestFields r.requestTarget)
        (.response (requestMethod r) status) (c.http.representation r.requestFields fields)
        (Http3Spec.Fields.projectFields fields) 0 [] = true)
      (incoming : MessageReceiveEvent event id) :
      Result c before event
        (emit (afterSendSection c { next with lower := before.lower } id sec)
          ([.frame id (.headers sec)] ++
            (if clean then [.finish id] else [.reset id .message]) ++
            (if .stop id .message ∈ next.lower.drop before.lower.length then
              [.stop id .message] else [])) [])
  | finalInsteadOfContinue (next base response : Connection) (id : Nat) (fields : List FieldLine)
      (sec : Section) (body : Bytes)
      (valid : CoreStep c before event next)
      (continued : next.lower = before.lower ++
        [.frame id (.headers (literalSection (statusFields 100)))])
      (baseState : base = { next with lower := before.lower })
      (responseValid : completeResponse c base id fields sec body = some response) :
      Result c before event response
  | otherOversizedStatus (next : Connection) (id : Nat) (r : Stream) (status : Nat)
      (fields : List FieldLine) (sec : Section) (added : List Lower)
      (valid : CoreStep c before event next) (found : before.streams id = some r)
      (produced : next.lower = before.lower ++ added)
      (oversized : .frame id (.headers (literalSection (statusFields 431))) ∈ added)
      (outputValid : ResponseSendFields r fields status)
      (errorStatus : 400 ≤ status ∧ status ≤ 499)
      (emptyLength : contentLength fields = none ∨ contentLength fields = some 0)
      (encoding : EncodesFields c next id fields sec)
      (shared : Http3Spec.Message.sendCheck (sendContext c r.requestFields r.requestTarget)
        (.response (requestMethod r) status) (c.http.representation r.requestFields fields)
        (Http3Spec.Fields.projectFields fields) 0 [] = true)
      (incoming : MessageReceiveEvent event id) :
      Result c before event
        (afterSendSection c { next with lower := before.lower ++ added.map (fun out =>
          if out = .frame id (.headers (literalSection (statusFields 431))) then
            .frame id (.headers sec) else out) } id sec)
  | cancelAfterReset (id : Nat) (r : Stream) (error : Error)
      (input : event = .reset id error) (server : c.role = .server)
      (found : before.streams id = some r) (request : r.kind = .request)
      (openHalf : r.receivingOpen = true) (provider : ProviderStreamId id)
      (wire : ProviderApplicationError error) (direction : ProviderReceiveDirection c.role id) :
      Result c before event
        (cancelStream c (receiveReset c before id error) id
          (if r.processed then .requestCancelled else .requestRejected) (!r.processed))

/-- RFC 9114 sections 8.1 and 6.2.3: reserved no-error codes and the
general protocol error are genuine wire choices, retaining error scope. -/
def ErrorChoice (required chosen : Error) : Prop :=
  chosen = required ∨ (required = .noError ∧ ReservedError chosen) ∨
  (required ∈ [.streamCreation, .closedCritical, .frameUnexpected, .frame,
    .id, .settings, .missingSettings, .message] ∧ chosen = .general)

/-- RFC 9114 section 8.1: only error codes of otherwise identical commands change. -/
inductive LowerChoice : Lower → Lower → Prop where
  | same (out : Lower) : LowerChoice out out
  | reset (id : Nat) (required chosen : Error) (valid : ErrorChoice required chosen) :
      LowerChoice (.reset id required) (.reset id chosen)
  | stop (id : Nat) (required chosen : Error) (valid : ErrorChoice required chosen) :
      LowerChoice (.stop id required) (.stop id chosen)
  | close (required chosen : Error) (valid : ErrorChoice required chosen) :
      LowerChoice (.close required) (.close chosen)

/-- RFC 9114 section 8.1: previously queued output is immutable. -/
def WireChoices (before result chosen : Connection) : Prop :=
  chosen = result ∨ ∃ old fresh, result.lower = before.lower ++ old ∧
    old.length = fresh.length ∧ (∀ pair ∈ old.zip fresh, LowerChoice pair.1 pair.2) ∧
    chosen = { result with lower := before.lower ++ fresh }

/-- RFC 9114 sections 4.1.1, 5.2 and 5.4: connection loss makes every
unfinished client request potentially processed unless GOAWAY proves otherwise.
Tunnel termination is always reported to its upper owner. -/
def closeNotifications (c : Config) (before after : Connection) : Connection := by
  classical
  exact if before.closed = false ∧ after.closed = true then
    after.streamIds.foldl (fun s id =>
      match s.streams id with
      | none => s
      | some r =>
        let upper : List Upper := (if r.tunnel then [.tunnelClosed id true] else []) ++
          (if c.role = .client ∧ r.kind = .request ∧ r.receiving.complete = false ∧
            r.cancellationNotified = false then
            [.cancelled id .general (decide (RetrySafe c r
              (decide (∃ bound, s.peerGoaway = some bound ∧ bound ≤ id))))] else [])
        emit s [] upper) after
  else after

/-- RFC 9114 sections 4 through 8: live connections accept ordinary steps;
closed connections may only drain already queued terminal notifications. -/
def InputReady (c : Config) (s : Connection) (event : Event) : Prop :=
  match s.restartPending with
  | some _ => match event with
    | .earlyRestarted _ _ | .transportClosed _ | .drain _ _ | .abortConnection => True
    | _ => False
  | none => match event with
    | .peerOpen _ | .prefix _ _ _ | .pushId _ _ | .frame _ _ _ _ _ | .dataChunk _ _
    | .sectionRequired _ _ _ | .sectionPrefix _ _ _ | .sectionComplete _ _ _ _ _ | .sectionTooLarge _ _
    | .encoder _ _ | .decoder _ _ | .malformed _ _ | .finish _ | .reset _ _ | .stop _ _ =>
      c.role = .server ∨ s.earlyPending = false
    | _ => True

/-- RFC 9114 sections 4 through 8: the lower layer resolves client early
data before delivering server stream events. A rejected attempt restarts only
after the provider barrier, under a fresh nonwrapping epoch. -/
def Step (c : Config) (before : Connection) (event : Event) (after : Connection) : Prop :=
  (before.closed = false ∧ InputReady c before event ∧ ∃ intermediate chosen,
    Result c before event intermediate ∧ WireChoices before intermediate chosen ∧
    after = closeNotifications c before chosen) ∨
  (∃ lowerCount upperCount, event = .drain lowerCount upperCount ∧
    lowerCount ≤ before.lower.length ∧ upperCount ≤ before.upper.length ∧
    (before.closed = false → before.localControl = none →
      ∀ out ∈ before.lower.take lowerCount, StartupOutput out) ∧
    after = { before with lower := before.lower.drop lowerCount, upper := before.upper.drop upperCount })

/-- RFC 9114 sections 3 and 7.2.4.2: a finite execution prefix; Conforms
additionally fixes authenticated initial state and immutable configuration. -/
theorem step_frame_ready {c : Config} {before after : Connection} {id : Nat} {frame : Frame}
    {duplicates excess repair : Bool}
    (step : Step c before (.frame id frame duplicates excess repair) after) : FrameReady before id frame := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; assumption
    | escalate next _ _ core => cases core; assumption
    | errorResponse next _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

inductive Run (c : Config) : Connection → List Event → Connection → Prop where
  | nil (s : Connection) : Run c s [] s
  | cons (s next final : Connection) (event : Event) (rest : List Event)
      (step : Step c s event next) (tail : Run c next rest final) :
      Run c s (event :: rest) final

/-- A call opportunity supplied by the surrounding driver. Lower room is an
actual provider acceptance opportunity; upper room is an actual world poll.
Service opportunities reserve room for that call's mandatory effects before
being offered. A blocked receive source stays with the provider, which owns
flow-control credit. Selecting which ready stream to service is a scheduler
duty, independent of network delivery, peer credit, and application polling. -/
inductive Opportunity where
  | lower (room : Nat)
  | upper (room : Nat)
  | service
  | resume (stream : Nat) (duplicates excess repair : Bool)
  | expire (push : Nat)

/-- RFC 9114 sections 4.1, 4.6 and 7.2.5; RFC 9000 section 4.6: a finished
row the engine itself finds. The driver does not name it. The old
`Opportunity.retire id` and `Opportunity.retirePush push` made retirement
happen only when an outside scheduler guessed a retirable identity, so a
correct driver could keep every finished row forever. -/
noncomputable def retireCandidate (c : Config) (s : Connection) : Option Nat := by
  classical
  exact s.streamIds.find? fun id => decide (Retirable c s id)

noncomputable def retirePushCandidate (c : Config) (s : Connection) : Option Nat := by
  classical
  exact s.pushIds.find? fun push => decide (PushRetirable c s push)

theorem retireCandidate_some {c : Config} {s : Connection} {id : Nat}
    (chosen : retireCandidate c s = some id) : Retirable c s id := by
  classical
  have matched : decide (Retirable c s id) = true :=
    List.find?_some (p := fun key => decide (Retirable c s key)) chosen
  exact of_decide_eq_true matched

theorem retireCandidate_none {c : Config} {s : Connection}
    (none_ : retireCandidate c s = none) (id : Nat) : ¬ Retirable c s id := by
  classical
  rw [retireCandidate, List.find?_eq_none] at none_
  intro ready
  have member : id ∈ s.streamIds := by
    obtain ⟨_, _, _, _, _, _, _, _, _, member⟩ := ready
    exact member
  exact none_ id member (decide_eq_true ready)

theorem retirePushCandidate_some {c : Config} {s : Connection} {push : Nat}
    (chosen : retirePushCandidate c s = some push) : PushRetirable c s push := by
  classical
  have matched : decide (PushRetirable c s push) = true :=
    List.find?_some (p := fun key => decide (PushRetirable c s key)) chosen
  exact of_decide_eq_true matched

theorem retirePushCandidate_none {c : Config} {s : Connection}
    (none_ : retirePushCandidate c s = none) (push : Nat) : ¬ PushRetirable c s push := by
  classical
  rw [retirePushCandidate, List.find?_eq_none] at none_
  intro ready
  have member : push ∈ s.pushIds := by
    obtain ⟨_, _, _, member⟩ := ready
    exact member
  exact none_ push member (decide_eq_true ready)

/-- Only the live index is scanned. Every selected retirement strictly
reduces its physical row bound, including when the queues are full. This is
not a lifetime identity history (RFC 9114 sections 4.1 and 4.6). -/
def liveRows (s : Connection) : Nat := s.streamIds.length + s.pushIds.length

theorem retireCandidate_decreases {c : Config} {s : Connection} {id : Nat}
    (chosen : retireCandidate c s = some id) : liveRows (retireStream s id) < liveRows s := by
  classical
  have member : id ∈ s.streamIds := List.mem_of_find?_eq_some chosen
  have decrease := Admission.length_eraseKey_lt (key := _root_.id) (k := id) member rfl
  simp only [liveRows, retireStream]
  omega

theorem retirePushCandidate_decreases {c : Config} {s : Connection} {push : Nat}
    (chosen : retirePushCandidate c s = some push) : liveRows (retirePush s push) < liveRows s := by
  classical
  have member : push ∈ s.pushIds := List.mem_of_find?_eq_some chosen
  have decrease := Admission.length_eraseKey_lt (key := id) (k := push) member rfl
  simp only [liveRows, retirePush]
  omega

/-- Only the permitted prefix is offered during startup. Testing the whole
outlet would incorrectly hide an open request behind a later application write. -/
noncomputable def startupPrefix : List Lower → Nat := by
  classical
  exact fun outputs => match outputs with
  | [] => 0
  | out :: rest => if StartupOutput out then 1 + startupPrefix rest else 0

theorem startupPrefix_length (outputs : List Lower) : startupPrefix outputs ≤ outputs.length := by
  induction outputs with
  | nil => simp [startupPrefix]
  | cons out rest ih =>
    simp only [startupPrefix, List.length_cons]
    split <;> omega

theorem startupPrefix_permitted (outputs : List Lower) (count : Nat) (fits : count ≤ startupPrefix outputs) :
    ∀ out ∈ outputs.take count, StartupOutput out := by
  induction outputs generalizing count with
  | nil => simp
  | cons head rest ih =>
    cases count with
    | zero => simp
    | succ count =>
      simp only [startupPrefix] at fits
      split at fits
      next permitted =>
        intro out member
        simp only [List.take_succ_cons, List.mem_cons] at member
        rcases member with rfl | member
        · exact permitted
        · exact ih count (by omega) out member
      next => omega

noncomputable def lowerAllowance (s : Connection) : Nat :=
  if s.closed = false ∧ s.localControl = none then startupPrefix s.lower else s.lower.length

theorem lowerAllowance_length (s : Connection) : lowerAllowance s ≤ s.lower.length := by
  unfold lowerAllowance
  split
  · exact startupPrefix_length s.lower
  · exact Nat.le_refl _

/-- RFC 9114 sections 4.6, 6.2.1 and 7.2.4.2; RFC 9204 sections 2.2.1
and 2.2.2. This is the reference decision for one offered service turn.
It never waits for peer HTTP traffic before starting control or feedback.
No opportunity means no scheduling promise, including after connection close.
The old unconditional drain clauses were unsatisfiable when a consumer
stopped polling; none of these RFC sections requires a consumer to poll. -/
noncomputable def dispatch (c : Config) (s : Connection) : Opportunity → Option Event := by
  classical
  exact fun opportunity => match opportunity with
  | .lower room =>
    let count := min room (lowerAllowance s)
    if 0 < count then some (.drain count 0) else none
  | .upper room =>
    let count := min room s.upper.length
    if 0 < count then some (.drain 0 count) else none
  | .service =>
    if s.closed = false ∧ InputReady c s .sendOpportunity ∧
      ((s.opening = none ∧ nextCritical s ≠ none) ∨
        (s.localDecoder ≠ none ∧ (s.qpack.feedback ≠ [] ∨ s.qpack.reportedReceived < s.qpack.decoding.insertCount)))
    then some .sendOpportunity
    else if s.closed = false ∧ s.restartPending = none then
      match retireCandidate c s, retirePushCandidate c s with
      | some id, _ => some (.retireStream id)
      | none, some push => some (.retirePush push)
      | none, none => none
    else none
  | .resume id duplicates excess repair =>
    if s.closed = false ∧ InputReady c s (.resume id duplicates excess repair) ∧
      ∃ r, s.streams id = some r ∧ r.receivingOpen = true ∧ BatchPending r ∧
        DependenciesPresent s r ∧ PushReady s r
    then some (.resume id duplicates excess repair) else none
  | .expire push =>
    if s.closed = false ∧ InputReady c s (.expirePush push) ∧
      ∃ p, s.pushes push = some p ∧ p.fields = none ∧ p.stream ≠ none ∧
        p.firstSeen + c.pushWaitMilliseconds ≤ s.now
    then some (.expirePush push) else none

/-- Progress constrains the driver at real opportunities. It does not assume
future network progress or consumer room. Eventual service additionally needs
a fair scheduler that offers persistent ready work. Safety of finite Runs is
independent of that external fairness premise. -/
def Progress (c : Config) (states : Nat → Connection) (events : Nat → Event)
    (opportunities : Nat → Option Opportunity) : Prop :=
  ∀ n opportunity event, opportunities n = some opportunity →
    dispatch c (states n) opportunity = some event → events n = event

/-- RFC 9114 section 4.1: "After sending a request, a client MUST close the
stream for sending. ... After sending a final response, the server MUST
close the stream for sending."

A message is complete on the wire once its trailer section is sent: no
HEADERS or DATA frame may follow it (section 4.1). The sender then ends the
stream at once. After the HEADERS event that sends a trailer section (the
row was in its content phase), the driver takes only output drains, which
make room, until an event leaves that sending part closed (`finishSending`,
or a reset of the stream) or the connection closed.

A message without a trailer section is complete when the upper layer ends
its content, and it says so with `finishSending` itself, which sends the
FIN in the same step. So no state holds a complete message with its sending
part still open and other work taken first. Section 4.1 also requires that
the closure not wait for the response: `finishSending` has no receive-side
condition. -/
def ClosesAfterTrailers (states : Nat → Connection) (events : Nat → Event) : Prop :=
  ∀ n id fields sec r, events n = .headers id fields sec →
    (states n).streams id = some r → r.sending.phase = .body →
    ∃ m, n < m ∧ (∀ k, n < k → k < m → ∃ lower upper, events k = .drain lower upper) ∧
      ((states (m + 1)).closed = true ∨
        ∀ after, (states (m + 1)).streams id = some after → after.sendingOpen = false)

/-- Every actual output poll chosen by dispatch is a legal drain even when
the connection is closed or an early-data barrier is pending. -/
theorem dispatch_lower_step (c : Config) (s : Connection) (room : Nat) (event : Event)
    (chosen : dispatch c s (.lower room) = some event) :
    ∃ after, Step c s event after := by
  classical
  simp only [dispatch] at chosen
  split at chosen
  next ready =>
    cases chosen
    refine ⟨_, Or.inr ⟨min room (lowerAllowance s), 0, rfl,
      Nat.le_trans (Nat.min_le_right _ _) (lowerAllowance_length s), Nat.zero_le _, ?_, rfl⟩⟩
    intro live starting
    apply startupPrefix_permitted
    simp [lowerAllowance, live, starting]
  next => cases chosen

theorem dispatch_upper_step (c : Config) (s : Connection) (room : Nat) (event : Event)
    (chosen : dispatch c s (.upper room) = some event) :
    ∃ after, Step c s event after := by
  classical
  simp only [dispatch] at chosen
  split at chosen
  · cases chosen
    exact ⟨_, Or.inr ⟨0, min room s.upper.length, rfl, Nat.zero_le _,
      Nat.min_le_right _ _, by simp, rfl⟩⟩
  · cases chosen

/-- The reference driver never proposes an impossible semantic step. Capacity
and source ownership are supplied by the real opportunity at the engine join. -/
theorem dispatch_step (c : Config) (s : Connection) (opportunity : Opportunity) (event : Event)
    (chosen : dispatch c s opportunity = some event) : ∃ after, Step c s event after := by
  classical
  cases opportunity with
  | lower room => exact dispatch_lower_step c s room event chosen
  | upper room => exact dispatch_upper_step c s room event chosen
  | service =>
    simp only [dispatch] at chosen
    split at chosen
    next ready =>
      cases chosen
      exact ⟨_, Or.inl ⟨ready.1, ready.2.1, _, _, .core _ (.startup s), .inl rfl, rfl⟩⟩
    next =>
      split at chosen
      next live =>
        cases stream : retireCandidate c s with
        | some id =>
          simp only [stream] at chosen
          cases chosen
          exact ⟨_, Or.inl ⟨live.1, by simp [InputReady, live.2], _, _,
            .core _ (.retireStream s id (retireCandidate_some stream)), .inl rfl, rfl⟩⟩
        | none =>
          cases push : retirePushCandidate c s with
          | some p =>
            simp only [stream, push] at chosen
            cases chosen
            exact ⟨_, Or.inl ⟨live.1, by simp [InputReady, live.2], _, _,
              .core _ (.retirePush s p (retirePushCandidate_some push)), .inl rfl, rfl⟩⟩
          | none => simp [stream, push] at chosen
      next => cases chosen
  | resume id duplicates excess repair =>
    simp only [dispatch] at chosen
    split at chosen
    next ready =>
      cases chosen
      exact ⟨_, Or.inl ⟨ready.1, ready.2.1, _, _, .core _ (.resume s id duplicates excess repair), .inl rfl, rfl⟩⟩
    next => cases chosen
  | expire push =>
    simp only [dispatch] at chosen
    split at chosen
    next ready =>
      cases chosen
      obtain ⟨p, found, unknown, stream, due⟩ := ready.2.2
      exact ⟨_, Or.inl ⟨ready.1, ready.2.1, _, _,
        .core _ (.expirePush s push p found unknown stream due), .inl rfl, rfl⟩⟩
    next => cases chosen

/-- A live service turn whose decision is none leaves no finished stream or
push: retirement is the engine's own duty at every service turn, not a
guess by the driver (RFC 9114 sections 4.1, 4.6 and 7.2.5). -/
theorem service_idle_retired (c : Config) (s : Connection) (live : s.closed = false)
    (current : s.restartPending = none) (idle : dispatch c s .service = none) :
    (∀ id, ¬ Retirable c s id) ∧ ∀ push, ¬ PushRetirable c s push := by
  classical
  simp only [dispatch] at idle
  split at idle
  · cases idle
  · simp only [live, current, and_self, ite_true] at idle
    cases stream : retireCandidate c s with
    | some id => simp [stream] at idle
    | none =>
      cases push : retirePushCandidate c s with
      | some p => simp [stream, push] at idle
      | none => exact ⟨retireCandidate_none stream, retirePushCandidate_none push⟩

/-- RFC 9114 sections 3 through 10 and RFC 9204: the engine contract is
its valid initial state, stateful transitions and scheduling obligations. -/
def Conforms (trust : SetupTrust) (c : Config) (states : Nat → Connection) (events : Nat → Event)
    (opportunities : Nat → Option Opportunity) : Prop :=
  ConfigValid c ∧ NegotiatedValid c (states 0).negotiated ∧
  SetupEvidence trust c (states 0).negotiated ∧
  states 0 = initial c (states 0).negotiated ∧
  ProviderNames states events ∧
  (∀ n, Step c (states n) (events n) (states (n + 1))) ∧ Progress c states events opportunities ∧
  ClosesAfterTrailers states events

/-! RFC examples at the typed codec boundary. Byte-level versions of all five
RFC 9204 Appendix B exchanges are checked in the imported QPACK specification.
These checks exercise the engine's own table and representation semantics. -/

namespace Examples

def authority : FieldLine := ⟨ascii ":authority", ascii "www.example.com", false⟩
def path : FieldLine := ⟨ascii ":path", ascii "/sample/path", false⟩
def custom : FieldLine := ⟨ascii "custom-key", ascii "custom-value", false⟩
def customNext : FieldLine := ⟨ascii "custom-key", ascii "custom-value2", false⟩

def dynamicTable : Table := ⟨220, 2, [⟨0, authority⟩, ⟨1, path⟩]⟩
def insertedTable : Table := ⟨220, 3, [⟨0, authority⟩, ⟨1, path⟩, ⟨2, custom⟩]⟩
def duplicatedTable : Table :=
  ⟨220, 4, [⟨0, authority⟩, ⟨1, path⟩, ⟨2, custom⟩, ⟨3, authority⟩]⟩
def evictedTable : Table :=
  ⟨220, 5, [⟨1, path⟩, ⟨2, custom⟩, ⟨3, authority⟩, ⟨4, customNext⟩]⟩

/-- RFC 9204 Appendix B.1: a literal with static name index one. -/
example : decodeSection normativeStaticTable {}
    ⟨0, 0, 0, false, 0, [.literalRef false (.static 1) (ascii "/index.html")]⟩ =
      some ([⟨ascii ":path", ascii "/index.html", false⟩], []) := by decide +kernel

/-- RFC 9204 Appendix B.2: capacity 220, two inserts, post-Base references,
and Section Acknowledgment on stream four. -/
example : applyEncoder normativeStaticTable 220 {} (.setCapacity 220) =
    some ⟨220, 0, []⟩ ∧
    applyEncoder normativeStaticTable 220 ⟨220, 0, []⟩
      (.insertNameRef (.static 0) authority.value) = some ⟨220, 1, [⟨0, authority⟩]⟩ ∧
    applyEncoder normativeStaticTable 220 ⟨220, 1, [⟨0, authority⟩]⟩
      (.insertNameRef (.static 1) path.value) = some dynamicTable ∧
    dynamicTable.size = 106 := by decide +kernel

example : decodeSection normativeStaticTable dynamicTable
    ⟨2, 0, 3, true, 1, [.indexed (.postBase 0), .indexed (.postBase 1)]⟩ =
      some ([authority, path], [0, 1]) ∧
    applyDecoder { encoding := dynamicTable, outstanding := [⟨4, 2, [0, 1], false⟩] }
      (.sectionAck 4) = some { encoding := dynamicTable, knownReceived := 2 } := by decide +kernel

/-- RFC 9204 Appendix B.3: a speculative insertion followed by an increment. -/
example : applyEncoder normativeStaticTable 220 dynamicTable
    (.insertLiteral custom.«name» custom.value) = some insertedTable ∧
    insertedTable.size = 160 ∧
    applyDecoder { encoding := insertedTable, knownReceived := 2 }
      (.insertCountIncrement 1) = some { encoding := insertedTable, knownReceived := 3 } := by decide +kernel

/-- RFC 9204 Appendix B.4: duplicate absolute entry zero, resolve the section
on stream eight, then cancel its references without advancing acknowledgments. -/
example : applyEncoder normativeStaticTable 220 insertedTable (.duplicate 2) =
    some duplicatedTable ∧ duplicatedTable.size = 217 ∧
    decodeSection normativeStaticTable duplicatedTable
      ⟨4, 4, 5, false, 0,
        [.indexed (.relative 0), .indexed (.static 1), .indexed (.relative 1)]⟩ =
      some ([authority, ⟨ascii ":path", ascii "/", false⟩, custom], [3, 2]) ∧
    applyDecoder { encoding := duplicatedTable, knownReceived := 3, outstanding := [⟨8, 4, [3, 2], false⟩] }
      (.streamCancel 8) =
      some { encoding := duplicatedTable, knownReceived := 3, outstanding := [⟨8, 4, [], true⟩] } := by
  decide +kernel

/-- RFC 9204 Appendix B.5: dynamic name reference one resolves before FIFO
eviction; the remaining entries occupy 215 bytes. -/
example : applyEncoder normativeStaticTable 220 duplicatedTable
    (.insertNameRef (.dynamic 1) customNext.value) = some evictedTable ∧
    evictedTable.size = 215 := by decide +kernel

/-- RFC 9204 Sections 4.5.1.1 and 4.5.1.2: the RFC's examples reconstruct
Required Insert Count nine from encoded four, then Base six from Sign one
and Delta Base two. -/
example : reconstructRequired 100 10 4 = some 9 ∧ prefixBase 9 true 2 = some 6 := by decide

/-- Reject a negative Base, an impossible count, an evicted reference, an
oversized insertion, and zero or excessive feedback increments. -/
example : prefixBase 2 true 2 = none ∧ reconstructRequired 100 10 7 = none ∧
    resolveReference normativeStaticTable evictedTable
      ⟨5, 0, 6, true, 4, []⟩ (.postBase 0) = none ∧
    applyEncoder normativeStaticTable 100 {} (.setCapacity 220) = none ∧
    applyDecoder { encoding := insertedTable, knownReceived := 2 }
      (.insertCountIncrement 0) = none ∧
    applyDecoder { encoding := insertedTable, knownReceived := 2 }
      (.insertCountIncrement 2) = none := by decide +kernel

/-- A concrete client configuration with no authorized origins. Startup does
not require a request, a peer SETTINGS frame, or peer application data. -/
def config : Config where
  role := .client
  localSettings := [⟨0x21, 0⟩, ⟨6, 16384⟩]
  staticTable := normativeStaticTable
  http := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ _ => False, HttpScheme,
    fun _ => Http3Spec.Message.Examples.context "GET", fun _ _ => none⟩
  maxBidirectional := 0
  bidirectionalCredit := 0
  maxUnidirectional := 3
  unidirectionalCredit := 1024
  pushWaitMilliseconds := 1
  idleTimeoutMilliseconds := 1000
  maximumRememberedPushes := 1
  maximumUnknownBytes := 1024

def negotiated : Negotiated := ⟨.simulation ⟨0, false⟩, false, false, none, false⟩

/-- A concrete simulation setup authority. This admits exactly this world and
its established profile. It cannot authenticate any network connection. -/
def setupTrust : SetupTrust where
  network := fun _ _ _ _ _ => False
  simulation := fun config assumptions attempted accepted remembered =>
    config.role = .client ∧ assumptions = ⟨0, false⟩ ∧ attempted = false ∧ accepted = false ∧ remembered = none
  replay := fun _ _ => False

example : SetupEvidence setupTrust config negotiated ∧ EstablishedOnly negotiated := by
  simp [SetupEvidence, setupTrust, config, negotiated, EstablishedOnly]

/-- Satisfiable structural network checks are separate from evidence that
the actual provider performed them. This simulation authority supplies none. -/
def networkNegotiated : Negotiated :=
  { negotiated with origin := .network ⟨1, ascii "h3", 0x0304, true, true, false, true⟩ }

example : NegotiatedValid config networkNegotiated ∧
    ¬SetupEvidence setupTrust config networkNegotiated := by
  simp [NegotiatedValid, config, networkNegotiated, negotiated,
    Http3Stream.counterBound, SetupEvidence, setupTrust]

example :
    ¬NegotiatedValid config { negotiated with
      origin := .network ⟨1, ascii "h2", 0x0304, true, true, false, true⟩ } ∧
    ¬NegotiatedValid config { negotiated with
      origin := .network ⟨1, ascii "h3", 0x0304, true, true, false, false⟩ } ∧
    ¬NegotiatedValid config { negotiated with earlyAttempted := true } := by
  simp [NegotiatedValid, config, negotiated, Http3Stream.counterBound, ascii]
  decide +kernel
def fresh : Connection := initial config negotiated

def finishedRow : Stream :=
  { kind := .request, isLocal := true, receivingOpen := false, sendingOpen := false,
    receiving := { phase := .finished, complete := true },
    sending := { phase := .finished, complete := true } }

def awaitingRetirement : Connection := putStream { fresh with upper := [.complete 0] } 0 finishedRow

theorem finished_retirable : Retirable config awaitingRetirement 0 := by
  refine ⟨finishedRow, ?_⟩
  decide +kernel

example : retireCandidate config awaitingRetirement = some 0 := by
  simp [awaitingRetirement, putStream, fresh, initial, retireCandidate, Retirable, finishedRow]

example : liveRows (retireStream awaitingRetirement 0) < liveRows awaitingRetirement := by
  decide +kernel

/-- A stale function row absent from the live index is not a traversable
retirement candidate. Actual insertion uses putStream and maintains the index. -/
example : retireCandidate config { fresh with streams := fun _ => some finishedRow } = none := by
  simp [retireCandidate, fresh, initial]

example : Run config awaitingRetirement [.retireStream 0] (retireStream awaitingRetirement 0) := by
  refine .cons _ _ _ _ _ ?_ (.nil _)
  refine Or.inl ⟨rfl, ?_, _, _, .core _ (.retireStream _ _ finished_retirable), .inl rfl, ?_⟩
  · simp [InputReady, awaitingRetirement, putStream, fresh, initial]
  · simp [closeNotifications, retireStream, awaitingRetirement, putStream, fresh, initial]

example : (retireStream awaitingRetirement 0).streamIds = [] ∧
    (retireStream awaitingRetirement 0).streams 0 = none ∧
    (retireStream awaitingRetirement 0).upper = [.complete 0] := by decide +kernel

example : ¬ Retirable config (putStream fresh 0 { kind := .request, isLocal := true }) 0 := by
  simp [Retirable, putStream]

example : ¬ Retirable config (putStream fresh 2 { finishedRow with kind := .control }) 2 := by
  simp [Retirable, putStream]

example : ProviderNames (fun _ => fresh) (fun n => if n = 0 then .peerOpen 0 else .tick n) := by
  intro earlier later id before _ first second
  by_cases zero : earlier = 0
  · subst earlier
    have nonzero : later ≠ 0 := by omega
    simp [nonzero, openedIdentity] at second
  · simp [zero, openedIdentity] at first

example : ¬ ProviderNames (fun _ => fresh) (fun _ => .peerOpen 0) := by
  intro names
  exact names 0 1 0 (by decide) rfl rfl rfl

example : dispatch config fresh .service = some .sendOpportunity := by
  simp [dispatch, fresh, initial, InputReady, nextCritical]

example : dispatch config
    { fresh with lower := [.requestOpen ⟨0, 0, .uni⟩, .raw 0 [1]] } (.lower 2) =
    some (.drain 1 0) := by
  simp [dispatch, lowerAllowance, fresh, initial, startupPrefix, StartupOutput]

/-- Withheld consumer room permits an undrained terminal notification. -/
example : dispatch config { fresh with closed := true, upper := [.closed .idleTimeout] } (.upper 0) = none := by
  simp [dispatch]

example : dispatch config { fresh with closed := true, upper := [.closed .idleTimeout] } (.upper 1) =
    some (.drain 0 1) := by simp [dispatch]

example : Progress config (fun _ => fresh) (fun _ => .tick 0) (fun _ => none) := by
  intro _ _ _ impossible
  cases impossible

/-- Ignoring an offered poll with room is a driver violation. -/
example : ¬ Progress config
    (fun _ => { fresh with closed := true, upper := [.closed .idleTimeout] })
    (fun _ => .tick 0) (fun _ => some (.upper 1)) := by
  intro violated
  have impossible := violated 0 (.upper 1) (.drain 0 1) rfl (by simp [dispatch])
  cases impossible

/-- RFC 9114 section 4.1: a trailer section followed at once by the FIN meets
the closure obligation. -/
example (sec : Section) (start finished : Connection)
    (ended : ∀ row, finished.streams 0 = some row → row.sendingOpen = false) :
    ClosesAfterTrailers (fun n => if n ≤ 1 then start else finished)
      (fun n => if n = 0 then .headers 0 [] sec else .finishSending 0 false) := by
  intro n id _ _ _ sent _ _
  by_cases first : n = 0
  · subst first
    simp at sent
    obtain ⟨rfl, -⟩ := sent
    exact ⟨1, by omega, fun k after before => by omega, Or.inr (by simpa using ended)⟩
  · simp [first] at sent

/-- Taking other work after a trailer section, with the sending part left
open, is a driver violation. -/
example (sec : Section) : ¬ ClosesAfterTrailers
    (fun _ => putStream fresh 0 { kind := .request, isLocal := true, sending := { phase := .body } })
    (fun n => if n = 0 then .headers 0 [] sec else .tick 0) := by
  intro closes
  have found : (putStream fresh 0
      { kind := .request, isLocal := true, sending := { phase := .body } }).streams 0 =
      some { kind := .request, isLocal := true, sending := { phase := .body } } := by
    simp [putStream]
  obtain ⟨m, _, _, ended⟩ := closes 0 0 [] sec _ rfl found rfl
  rcases ended with closed | finished
  · exact absurd closed (by simp [putStream, fresh, initial])
  · have opened := finished _ found
    simp at opened

def tableConfig : Config := { config with localSettings := [⟨1, 34⟩] }
def tableReady : Connection := { fresh with peerEncoder := some 3 }
def tableSized : Connection := receiveEncoder tableConfig tableReady 3 (.setCapacity 34)
def tableInserted : Connection := receiveEncoder tableConfig tableSized 3 (.insertLiteral [120] [121])
def tableReplaced : Connection := receiveEncoder tableConfig tableInserted 3 (.insertLiteral [97] [98])

def cancelReady : Connection := putStream tableReady 0 { kind := .request, isLocal := false }
def abandoned : Connection := abandon tableConfig cancelReady 0

example : abandoned.qpack.feedback = [(.streamCancel 0, 0)] ∧
    (abandoned.streams 0).map Stream.decodingAbandoned = some true := by decide +kernel

example : (abandon tableConfig abandoned 0).qpack.feedback = [(.streamCancel 0, 0)] := by decide +kernel

example : (abandon tableConfig { abandoned with qpack := {} } 0).qpack.feedback = [] := by decide +kernel

example : (abandon tableConfig tableReady 0).qpack.feedback = [] := by decide +kernel

example : tableInserted.qpack.decoding.size = 34 ∧ tableReplaced.qpack.decoding.size = 34 ∧
    tableReplaced.qpack.decoding.insertCount = 2 ∧ tableReplaced.closed = false := by decide +kernel

example : (receiveEncoder tableConfig tableReady 3 (.setCapacity 35)).closed = true ∧
    (receiveEncoder tableConfig tableSized 3 (.insertLiteral [120] [121, 122])).closed = true := by decide +kernel

example : ¬ Excessive tableConfig tableReplaced := by
  unfold Excessive
  decide +kernel

def controlWaiting : Connection := flushFeedback (requestStartup fresh)
def controlReady : Connection := { controlWaiting with lower := [] }
def controlStarted : Connection := flushFeedback (startup config controlReady .control 2)
def encoderWaiting : Connection := requestCritical controlStarted .encoder
def encoderReady : Connection := { encoderWaiting with lower := controlStarted.lower }
def encoderStarted : Connection := flushFeedback (startup config encoderReady .encoder 6)
def decoderWaiting : Connection := requestCritical encoderStarted .decoder
def decoderReady : Connection := { decoderWaiting with lower := encoderStarted.lower }
def started : Connection := flushFeedback (startup config decoderReady .decoder 10)
def startupRun : List Event :=
  [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2,
    .openQpack .encoder, .drain 1 0, .opened ⟨0, 1, .uni⟩ 6,
    .openQpack .decoder, .drain 1 0, .opened ⟨0, 2, .uni⟩ 10]

/-- A configuration that does not advertise SETTINGS_MAX_FIELD_SECTION_SIZE
is rejected: it would leave peer field sections unbounded. -/
example : ¬ ConfigValid { config with localSettings := [⟨0x21, 0⟩] } := by
  intro valid
  exact valid.2.2.2.2.2.2.2.2.2.2.1 rfl

/-- A whole DATA frame behind a blocked field section is not an input the
engine takes; the provider keeps it, as for chunked DATA. -/
def blockedRow : Stream :=
  { kind := .request, isLocal := false, pending := [.frame (.headers (literalSection []))] }

example : ¬ FrameReady (putStream fresh 0 blockedRow) 0 (.data [1]) := by
  intro ready
  have empty := (ready blockedRow (by simp [putStream])).1
  simp [blockedRow] at empty

example : ¬ FrameReady (putStream fresh 0 blockedRow) 0 (.headers (literalSection [])) := by
  intro ready
  have empty := ready blockedRow (by simp [putStream])
  simp [blockedRow] at empty

example : ¬ FrameReady (putStream fresh 0 blockedRow) 0 (.pushPromise 0 (literalSection [])) := by
  intro ready
  have empty := ready blockedRow (by simp [putStream])
  simp [blockedRow] at empty

example : FrameReady (putStream fresh 0 { kind := .request, isLocal := false }) 0
    (.headers (literalSection [])) := by
  intro row found
  simp [putStream] at found
  cases found
  rfl

def blockedFinished : Connection := receiveFinish config (putStream fresh 0 blockedRow) 0

example : (blockedFinished.streams 0).map Stream.pending =
    some [.frame (.headers (literalSection [])), .finish] := by decide +kernel

example : (receiveFinish config blockedFinished 0).streams 0 = blockedFinished.streams 0 := by decide +kernel

example : FrameReady (putStream fresh 0 { kind := .request, isLocal := false }) 0 (.data [1]) := by
  intro r found
  simp [putStream] at found
  cases found
  exact ⟨rfl, by simp [PushReady]⟩

example : ConfigValid config ∧ NegotiatedValid config negotiated := by
  constructor
  · refine ⟨?_, rfl, by decide, by decide, ?_, ?_, by decide, by decide,
      by decide, by decide, by decide, by decide +kernel⟩
    · refine ⟨?_, by decide, ⟨⟨0x21, 0⟩, by simp [config], rfl⟩⟩
      intro setting member
      have same : setting = ⟨0x21, 0⟩ ∨ setting = ⟨6, 16384⟩ := by simpa [config] using member
      rcases same with same | same <;> subst setting <;> unfold VarInt <;> decide
    · intro server
      cases server
    · intro scheme h
      exact h
  · simp [NegotiatedValid, config, negotiated, Http3Stream.counterBound]

private theorem startup_edge {before after : Connection} {event : Event}
    (live : before.closed = false) (stays : after.closed = false)
    (ready : InputReady config before event) (core : CoreStep config before event after) :
    Step config before event after := by
  refine Or.inl ⟨live, ready, after, after, .core after core, Or.inl rfl, ?_⟩
  simp [closeNotifications, stays]

/-- A consumed response releases its permission after its terminal stream
row retires. Already queued completion notifications own their values. -/
def consumedPush : Connection := putPush (increasePush started 0) 0
  { fields := some [⟨ascii ":method", ascii "GET", false⟩,
      ⟨ascii ":scheme", ascii "https", false⟩, authority, path],
    stream := some 3, usable := true, delivered := true }

theorem consumed_push_retirable : PushRetirable config consumedPush 0 := by
  refine ⟨_, rfl, ?_, by decide +kernel⟩
  simp only [config, ite_true]
  exact ⟨trivial, 3, rfl, rfl⟩

example : Run config consumedPush [.retirePush 0, .increasePush 1]
    (increasePush (retirePush consumedPush 0) 1) := by
  refine .cons _ _ _ _ _ (startup_edge rfl rfl ?_ (.retirePush _ _ consumed_push_retirable)) ?_
  · change True
    trivial
  refine .cons _ _ _ _ _ (startup_edge rfl rfl ?_ (.increasePush _ _ ?_)) (.nil _)
  · change True
    trivial
  · refine ⟨rfl, by decide +kernel, by unfold VarInt; decide, by decide +kernel, ?_⟩
    intro old was
    have same : old = 0 := by simpa [retirePush, consumedPush, putPush, increasePush, emit] using was.symm
    subst old
    decide

example : (increasePush (retirePush consumedPush 0) 1).pushPermissions = [1] ∧
    (retirePush consumedPush 0).pushes 0 = none ∧
    DiscardedPush (retirePush consumedPush 0) 0 := by
  unfold DiscardedPush grantedPushes
  decide +kernel

/-- A duplicate stream for an already consumed push is still H3_ID_ERROR;
discarding a row must not permit that identity to be used again. -/
example : (peerPushId config (putStream (retirePush consumedPush 0) 7
    { kind := .pushPrefix, isLocal := false, sendingOpen := false }) 7 0).closed = true := by
  have discarded : DiscardedPush (putStream (retirePush consumedPush 0) 7
      { kind := .pushPrefix, isLocal := false, sendingOpen := false }) 0 := by
    unfold DiscardedPush grantedPushes
    decide +kernel
  have found : (putStream (retirePush consumedPush 0) 7
      { kind := .pushPrefix, isLocal := false, sendingOpen := false }).streams 7 =
      some { kind := .pushPrefix, isLocal := false, sendingOpen := false } := by
    simp [putStream]
  simp only [peerPushId, found, config, ne_eq, not_true_eq_false,
    or_self, ite_false, discarded, or_true, ite_true, connectionError, emit]

example : promiseFields config (retirePush consumedPush 0) 4 0 [] false =
    retirePush consumedPush 0 :=
  discarded_promise_ignored _ _ _ _ _ _ rfl (by unfold DiscardedPush grantedPushes; decide +kernel)

def cancelledUnseenPush : Connection := putPush (increasePush started 0) 0
  { cancelled := true }

example : ¬ PushRetirable config cancelledUnseenPush 0 := by
  simp [PushRetirable, config, cancelledUnseenPush, putPush]

example : ¬ CanIncreasePush config cancelledUnseenPush 1 := by
  intro admitted
  have impossible := admitted.2.2.2.1
  contradiction

/-- Legal prior pushes do not accumulate into a lifetime load error. -/
example : ¬ Excessive config { consumedPush with pushCount := 1000 } := by
  unfold Excessive
  decide +kernel

def earlyNegotiated : Negotiated :=
  ⟨.simulation ⟨1, true⟩, true, false, some ⟨some 4096, 220, 1⟩, true⟩

def earlyTrust : SetupTrust where
  network := fun _ _ _ _ _ => False
  simulation := fun config assumptions attempted accepted remembered =>
    config.role = .client ∧ assumptions = ⟨1, true⟩ ∧ attempted = true ∧ accepted = false ∧
    remembered = some ⟨some 4096, 220, 1⟩
  replay := fun _ origin => origin = .simulation ⟨1, true⟩

example : NegotiatedValid config earlyNegotiated ∧ SetupEvidence earlyTrust config earlyNegotiated := by
  simp [NegotiatedValid, config, earlyNegotiated, SetupEvidence, earlyTrust,
    Http3Stream.counterBound, VarInt, Http3Spec.varintMax, Wire.Varint.max]

/-- Acceptance cannot be invented by changing a boolean in an otherwise valid
setup object. The provider evidence covers the actual verdict and settings. -/
example : ¬SetupEvidence earlyTrust config { earlyNegotiated with earlyAccepted := true } := by
  simp [SetupEvidence, earlyTrust, earlyNegotiated]

def earlyFresh : Connection := initial config earlyNegotiated
def earlyRejected : Connection := earlyOutcome config earlyFresh false
def earlyDispatched : Connection := { earlyRejected with lower := [] }
def restarted : Connection := earlyRestarted config earlyDispatched 1

/-- A real semantic call sequence: rejection, dispatch of the epoch barrier,
then its completion. Fresh startup and QPACK state appear only at the last step.
The provider fit must construct the completion from its own retirement trace. -/
example : Run config earlyFresh
    [.earlyOutcome 0 false, .drain 1 0, .earlyRestarted 0 1] restarted := by
  apply Run.cons (next := earlyRejected)
  · exact startup_edge rfl rfl trivial (.earlyOutcome _ _ _ ⟨rfl, rfl⟩ rfl)
  apply Run.cons (next := earlyDispatched)
  · apply Or.inr
    refine ⟨1, 0, rfl, by decide, by decide, ?_, rfl⟩
    intro _ _ out member
    have same : out = .discardEarly 0 1 := by
      simpa [earlyRejected, earlyOutcome, earlyFresh, initial, Http3Stream.counterBound] using member
    subst out
    trivial
  apply Run.cons (next := restarted)
  · exact startup_edge rfl rfl trivial
      (.earlyRestarted _ _ _ rfl rfl ⟨rfl, by decide⟩ (by decide))
  exact .nil _

example : earlyRejected.epoch = 0 ∧ earlyRejected.restartPending = some 1 ∧
    ¬InputReady config earlyRejected .sendOpportunity ∧
    InputReady config earlyRejected .abortConnection ∧
    restarted.epoch = 1 ∧ restarted.restartPending = none ∧
    restarted.peerSettings = {} ∧ restarted.qpack = {} := by
  simp [earlyRejected, earlyOutcome, earlyFresh, initial, Http3Stream.counterBound,
    InputReady, restarted, earlyRestarted, earlyDispatched]

example (after : Connection) :
    ¬CoreStep config earlyFresh (.earlyOutcome 1 false) after := by
  intro h
  cases h with
  | earlyOutcome _ _ _ current => cases current

/-- A callback cannot complete a barrier that has not been dispatched. -/
example (after : Connection) :
    ¬CoreStep config earlyRejected (.earlyRestarted 0 1) after := by
  intro h
  cases h with
  | earlyRestarted _ _ _ _ _ dispatched => exact dispatched (by decide)

example :
    (earlyOutcome config { earlyFresh with epoch := Http3Stream.counterBound - 1 } false).closed = true ∧
    (earlyOutcome config { earlyFresh with epoch := Http3Stream.counterBound - 1 } false).lower =
      [.shutdown .localExhaustion] := by decide +kernel

/-- RFC 9114 sections 5.4 and 8: the same number in a transport error is
not an application fallback request. Both causes remain visible to the owner. -/
example :
    (providerClosed config fresh (.transport 0x110)).upper = [.closed (.transport 0x110)] ∧
    (providerClosed config fresh (.application 0x110)).upper =
      [.closed (.application 0x110), .fallback] ∧
    (providerClosed config fresh (.tls 42)).upper = [.closed (.tls 42)] := by decide +kernel

/-- RFC 9114 sections 6.2.1 and 7.2.4.2: actual open completions drive
startup. SETTINGS is ready before either QPACK stream has opened. -/
example : Run config fresh startupRun started := by
  apply Run.cons (next := controlWaiting)
  · exact startup_edge rfl rfl trivial (.startup fresh)
  apply Run.cons (next := controlReady)
  · apply Or.inr
    refine ⟨1, 0, rfl, by decide, by decide, ?_, rfl⟩
    intro _ _ out h
    have : out = .requestOpen ⟨0, 0, .uni⟩ := by simpa [controlWaiting, requestStartup,
      requestCritical, nextCritical, criticalRequest, Critical.ticket, fresh, initial, flushFeedback] using h
    subst out
    trivial
  apply Run.cons (next := controlStarted)
  · refine startup_edge rfl rfl (by trivial) ?_
    apply CoreStep.opened (kind := .control) <;> try rfl
    · decide
    unfold FreshUni VarInt
    dsimp [controlReady, controlWaiting, requestStartup, requestCritical, nextCritical, criticalRequest,
      fresh, initial, flushFeedback, config]
    decide
  apply Run.cons (next := encoderWaiting)
  · exact startup_edge rfl rfl trivial (.openQpack controlStarted .encoder
      ⟨by decide, by decide, rfl, rfl, rfl⟩)
  apply Run.cons (next := encoderReady)
  · exact Or.inr ⟨1, 0, rfl, by decide, by decide, (by intro _ h; cases h), rfl⟩
  apply Run.cons (next := encoderStarted)
  · refine startup_edge rfl rfl (by trivial) ?_
    apply CoreStep.opened (kind := .encoder) <;> try rfl
    · decide
    unfold FreshUni VarInt
    dsimp [encoderReady, encoderWaiting, controlStarted, controlReady, controlWaiting,
      requestStartup, requestCritical, nextCritical, criticalRequest, fresh, initial, flushFeedback, startup,
      putStream, emit, config]
    decide
  apply Run.cons (next := decoderWaiting)
  · exact startup_edge rfl rfl trivial (.openQpack encoderStarted .decoder
      ⟨by decide, by decide, rfl, rfl, rfl⟩)
  apply Run.cons (next := decoderReady)
  · exact Or.inr ⟨1, 0, rfl, by decide, by decide, (by intro _ h; cases h), rfl⟩
  apply Run.cons (next := started)
  · refine startup_edge rfl rfl (by trivial) ?_
    apply CoreStep.opened (kind := .decoder) <;> try rfl
    · decide
    unfold FreshUni VarInt
    dsimp [decoderReady, decoderWaiting, encoderStarted, encoderReady, encoderWaiting,
      controlStarted, controlReady, controlWaiting, requestStartup, requestCritical, nextCritical,
      criticalRequest, fresh, initial, flushFeedback, startup, putStream, emit, config]
    decide
  exact Run.nil _

/-- The startup output carries the control header and SETTINGS before the
two QPACK streams, as required by RFC 9114 Section 6.2.1. -/
example : started.lower = [.prefix 2 0, .frame 2 (.settings [⟨0x21, 0⟩, ⟨6, 16384⟩]),
    .prefix 6 2, .prefix 10 3] := by rfl

example : controlStarted.localEncoder = none ∧ controlStarted.localDecoder = none ∧
    controlStarted.lower = [.prefix 2 0, .frame 2 (.settings [⟨0x21, 0⟩, ⟨6, 16384⟩])] := by decide

/-- Static-only traffic does not demand a QPACK stream. -/
example : nextCritical controlStarted = none := by decide

def bidiWaiting : Connection := allocate encoderReady .bidi
def bidiDispatched : Connection := { bidiWaiting with lower := [] }
def bidiAllocated : Connection := allocationComplete bidiDispatched ⟨0, 3, .bidi⟩ 0
def bidiAbandoned : Connection := abandonAllocation bidiAllocated .bidi 0

/-- The encoder allocation remains pending throughout a real application
allocation and cancellation. Its missing uni credit does not occupy bidi space. -/
example : Run config encoderReady
    [.allocate .bidi, .drain 3 0, .opened ⟨0, 3, .bidi⟩ 0,
      .abandonAllocation .bidi 0] bidiAbandoned := by
  apply Run.cons (next := bidiWaiting)
  · exact startup_edge rfl rfl trivial (.allocate encoderReady .bidi
      (by unfold CanAllocate; decide))
  apply Run.cons (next := bidiDispatched)
  · exact Or.inr ⟨3, 0, rfl, by decide, by decide,
      (by intro _ h; cases h), rfl⟩
  apply Run.cons (next := bidiAllocated)
  · refine startup_edge rfl rfl (by trivial) ?_
    apply CoreStep.allocated
    · rfl
    · rfl
    · decide
    · simp [bidiDispatched]
    · rfl
    · exact ⟨by unfold VarInt; decide, rfl, by decide, rfl⟩
  apply Run.cons (next := bidiAbandoned)
  · exact startup_edge rfl rfl trivial (.abandonAllocation _ _ _ ⟨rfl, rfl⟩)
  exact Run.nil _

example : bidiAbandoned.opening = some ⟨0, 1, .uni⟩ ∧
    bidiAbandoned.availableBidi = none ∧ ¬ Allocated bidiAbandoned .bidi 0 ∧
    bidiAbandoned.lower = [.reset 0 .noError] ∧
    bidiAbandoned.upper = [.allocated ⟨0, 3, .bidi⟩ 0] := by unfold Allocated; decide

example : ¬ CanAllocate config bidiAllocated .bidi := by
  rintro ⟨_, _, _, vacant, _⟩
  cases vacant

example : ¬ CanAllocate config { encoderReady with nextOpenTicket := Http3Stream.counterBound } .bidi := by
  rintro ⟨_, room, _⟩
  exact Nat.lt_irrefl _ room

example : ¬ Allocated encoderReady .bidi 0 := by
  rintro ⟨available, _⟩
  cases available

/-- The same setup advertising a sixty-four octet dynamic table. -/
def decoderTableConfig : Config := { config with localSettings := [⟨0x21, 0⟩, ⟨6, 16384⟩, ⟨1, 64⟩] }

theorem allocation_keeps_decoder {c : Config} {s : Connection}
    (valid : CanAllocate c s .uni) (required : DecoderRequired c) : s.localDecoder ≠ none :=
  (valid.2.2.2.2.1 rfl).2 required

/-- Every accepted unidirectional application allocation of a decoder that
advertised table capacity happens after the decoder stream has its identity. -/
theorem allocate_step_keeps_decoder {c : Config} {s next : Connection}
    (step : CoreStep c s (.allocate .uni) next) (required : DecoderRequired c) :
    s.localDecoder ≠ none := by
  cases step with
  | allocate _ valid => exact allocation_keeps_decoder valid required

/-- With table capacity advertised and only the control stream open, a
unidirectional application allocation is refused: the peer may have granted
exactly three streams, and one is owed to the decoder stream. -/
example : DecoderRequired decoderTableConfig ∧ controlStarted.localDecoder = none ∧
    ¬ CanAllocate decoderTableConfig controlStarted .uni := by
  refine ⟨by decide, rfl, ?_⟩
  intro valid
  exact allocation_keeps_decoder valid (by decide) rfl

/-- The refusal is not a private cap: the same state admits the allocation
when no table capacity is advertised, and once the decoder stream exists. -/
example : ¬ DecoderRequired config ∧ CanAllocate config controlStarted .uni := by
  unfold CanAllocate; decide

example : CanAllocate decoderTableConfig started .uni := by unfold CanAllocate; decide

/-- The world can always ask for the decoder stream first. -/
example : CanRequestQpack controlStarted .decoder := by unfold CanRequestQpack; decide

example (after : Connection) :
    ¬ CoreStep config bidiWaiting (.opened ⟨0, 3, .bidi⟩ 0) after := by
  intro h
  cases h with
  | allocated _ _ _ _ _ dispatched _ _ =>
    exact dispatched (by decide)
  | opened _ kind _ _ correlated _ _ _ =>
    cases kind <;> cases correlated

example : CoreStep config controlReady (.openFailed ⟨0, 0, .uni⟩ .exhausted)
    (startupFailed controlReady .exhausted) := .openFailed _ _ _ rfl rfl (by decide)

/-- A completion cannot manufacture an allocation before its command has
crossed the provider boundary. -/
example (after : Connection) :
    ¬ CoreStep config controlWaiting (.opened ⟨0, 0, .uni⟩ 2) after := by
  intro h
  cases h with
  | allocated _ _ _ _ application _ _ _ => simp at application
  | opened _ _ _ _ _ dispatched _ _ =>
    exact dispatched (by decide)

example (after : Connection) :
    ¬ CoreStep config controlReady (.opened ⟨1, 0, .uni⟩ 2) after := by
  intro h
  cases h with
  | allocated _ _ _ _ application _ _ _ => simp at application
  | opened _ _ _ pending _ _ _ _ => cases pending

def duplicateStreamRun : List Event := [.opened ⟨0, 2, .uni⟩ 6]

/-- RFC 9114 Section 6.2.1 and RFC 9204 Section 4.2: a bad startup history
reuses one stream for both QPACK directions. No final state makes it a run. -/
example (final : Connection) : ¬ Run config decoderReady duplicateStreamRun final := by
  have impossible : ∀ next, ¬ CoreStep config decoderReady (.opened ⟨0, 2, .uni⟩ 6) next := by
    intro next h
    cases h with
    | allocated _ _ _ _ application _ _ _ => simp at application
    | opened _ _ _ _ _ _ _ fresh =>
      have alreadyUsed : (decoderReady.streams 6).isSome = true := rfl
      unfold FreshUni at fresh
      rw [fresh.2.1] at alreadyUsed
      cases alreadyUsed
  intro history
  cases history with
  | cons _ _ _ _ _ hstep _ =>
    rcases hstep with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, event, _⟩
    · cases result <;> first | exact impossible _ (by assumption) | contradiction
    · cases event

end Examples

/-! ## Interface in Lean

The INTERFACE section at the top, as predicates. The engine API is the
existing relation:

* Configuration: `Config` with `ConfigValid`; the service setup `Negotiated`
  with `NegotiatedValid` and provider-bound `SetupEvidence`; and the adapter's QPACK read
  limits and receiver choices, `Adapter`.
* Inputs: `Event`. Outputs: the `Lower` queue (QUIC stream commands) and
  the `Upper` queue (HTTP application events), which `Event.drain` removes
  a prefix of.
* Transitions: `Step`, with the alternatives `Result` and `WireChoices`
  permit.

Between QUIC and the engine sits an adapter, part of the engine
implementation. It uses the HTTP/3 codec (`Http3Spec.Interface`) and the
QPACK codec (`Qpack.Interface`). It delivers `peerOpen` for a stream before
any of its octets.

* Receive: `readNext` turns the front of one stream's buffered octets into
  the next `Event`, by the stream's kind in the engine state, and
  `finishInput` turns a clean end into one. Each fault it reports is one
  the engine accepts (`readNext_malformed_admitted` and
  `finishInput_malformed_admitted` in `MalformedAdmission`, combining codec
  classification and live-source provenance).
* Send: `StreamBytes` gives the octets a drained `Lower` command writes on
  its stream. Field sections are written for the peer's maximum table
  capacity, which `EncodesFields` also uses.

`Progress` is a property of the driver at supplied opportunities.
`Obligations.drive` requires its actual decision to agree with `dispatch`.
Fair offering of persistent ready work remains a separate scheduler premise.
`Obligations`, at the end, is what an implementation proves. -/

namespace Interface

open Qpack.Interface (Prefix)

/-- Receiver choices the adapter attaches to inputs. Rust: engine
configuration.

* `stopUnknown`: stop reading a unidirectional stream of unknown type
  rather than discard its data (RFC 9114 section 6.2).
* `rejectDuplicates`: reject duplicate setting identifiers (section 7.2.4, MAY).
* `rejectExcess`: reject a Required Insert Count larger than needed
  (RFC 9204 section 2.2.1, MAY).
* `repair`: the permitted Content-Length and authority repair
  (`repairFields`; RFC 9110 section 8.6). -/
structure Policy where
  stopUnknown : Bool
  rejectDuplicates : Bool
  rejectExcess : Bool
  repair : Bool
  deriving DecidableEq, Repr

/-- The adapter's configuration: QPACK read limits (RFC 9204 section 7.4)
and the receiver choices. -/
structure Adapter where
  limits : Qpack.Limits
  policy : Policy

/-- The encoder-stream reader's Set Dynamic Table Capacity and Duplicate
integers stop at 2^64 - 1 (RFC 9204 sections 4.1.1 and 7.4, as for
`Adapter.decoderLimits`). Neither loses an instruction an encoder may send:
a capacity past the advertised maximum (below 2^62) and an index past the
table's entries are QPACK_ENCODER_STREAM_ERROR either way (`applyEncoder`).
`encoder_limits_read` (`Http3EngineSpec/EncoderLimits.lean`) states it: on
the peer's encoder stream, the capped reader's fault gives the connection
that `receiveEncoder` gives for the uncapped reader's instruction. On
octets that end inside such an integer, where the capped reader already
fails and the uncapped one asks for more, `encoder_limits_truncated_read`
gives the same for every instruction the octets complete to, and
`encoder_limits_truncated_cases` lists the uncapped reader's other outcomes.
The one difference: where the stream ends inside such an integer, the
uncapped reader would give H3_CLOSED_CRITICAL_STREAM (`encoder_limits_end`)
and the capped one has already given QPACK_ENCODER_STREAM_ERROR (RFC 7541
section 5.1 permits the earlier decoding error).
String lengths and name indices keep the budget a fitting insertion needs. -/
def encoderCap (m : Qpack.IntUse → Nat) : Qpack.IntUse → Nat
  | .capacity => min (m .capacity) (2 ^ 64 - 1)
  | .duplicateIndex => min (m .duplicateIndex) (2 ^ 64 - 1)
  | use => m use

/-- RFC 9204 sections 3.2.1, 3.2.2 and 4.1.2: the decoder must not reject a
fitting table insertion because of a smaller private string limit. Include the
proved Huffman allowance, and reserve this workspace before reading an element.
The table still checks decoded entry size, including the thirty-two-byte cost.
The former direct use of Adapter.limits contradicted our advertised capacity. -/
def Adapter.encoderLimits (a : Adapter) (c : Config) : Qpack.Limits :=
  let l := a.limits.withStringBudget (30 * (settingsValues c.localSettings).table + 7)
  { l with
    maxValue := encoderCap l.maxValue
    value_floor := fun use => by
      cases use <;> simp only [encoderCap] <;>
        first | exact Nat.le_min.mpr ⟨l.value_floor _, by decide⟩ | exact l.value_floor _ }

/-- The decoder-stream reader's integers stop at 2^64 - 1. RFC 9204 section
4.1.1 requires decoding integers of up to 62 bits, and RFC 7541 section 5.1
makes an integer beyond an implementation's limit a decoding error; on the
decoder stream that error is QPACK_DECODER_STREAM_ERROR (RFC 9204 section
6). So an instruction whose integer is 2^64 or more is read as
`.malformed id ⟨.decoderStream, .connection⟩` (`readNext_inDomain`,
`decoder_limits_read`), and every decoder instruction the reader delivers is
in the machine domain (`InDomain`). -/
def Adapter.decoderLimits (a : Adapter) : Qpack.Limits where
  maxValue := fun use => min (a.limits.maxValue use) (2 ^ 64 - 1)
  maxOctets := a.limits.maxOctets
  maxStringLength := a.limits.maxStringLength
  value_floor := fun use => Nat.le_min.mpr ⟨a.limits.value_floor use, by decide⟩
  octets_floor := a.limits.octets_floor

/-- A continued prefixed integer is at most its use's limit. -/
theorem readIntCont_le (lim : Qpack.Limits) (u : Qpack.IntUse) :
    ∀ (bs : Bytes) (acc m count v : Nat) (rest : Bytes),
      Qpack.readIntCont lim u acc m count bs = .ok (v, rest) → v ≤ lim.maxValue u := by
  intro bs
  induction bs with
  | nil => intro acc m count v rest h; simp [Qpack.readIntCont_nil] at h
  | cons b bs ih =>
    intro acc m count v rest h
    rw [Qpack.readIntCont_cons] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i within
      split at h
      · exact ih _ _ _ _ _ h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        omega

/-- A prefixed integer with a prefix of at most eight bits is at most its
use's limit. -/
theorem readInt_le (lim : Qpack.Limits) (u : Qpack.IntUse) {n : Nat} (wide : n ≤ 8) (b0 : UInt8)
    (rest : Bytes) {v : Nat} {r : Bytes} (h : Qpack.readInt lim u n b0 rest = .ok (v, r)) :
    v ≤ lim.maxValue u := by
  unfold Qpack.readInt at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    have power : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) wide
    have floor := lim.value_floor u
    omega
  · exact readIntCont_le lim u _ _ _ _ _ _ h

/-- The number a decoder instruction carries. -/
def decoderValue : DecoderInstr → Nat
  | .sectionAck s | .streamCancel s => s
  | .insertCountIncrement k => k

/-- Every decoder instruction read with `decoderLimits` carries an integer
below 2^64. -/
theorem decoder_limits_value (a : Adapter) {bytes rest : Bytes} {i : DecoderInstr}
    (h : Qpack.parseDecoderInstr a.decoderLimits bytes = .ok (i, rest)) : decoderValue i < 2 ^ 64 := by
  cases bytes with
  | nil => simp [Qpack.parseDecoderInstr] at h
  | cons b bs =>
    unfold Qpack.parseDecoderInstr at h
    dsimp only at h
    have cap : ∀ u, a.decoderLimits.maxValue u ≤ 2 ^ 64 - 1 := fun u => Nat.min_le_right _ _
    split at h
    · split at h
      · cases h
      · rename_i v r hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have := readInt_le _ _ (by decide) _ _ hr
        have := cap .streamId
        simp only [decoderValue]; omega
    · split at h
      · split at h
        · cases h
        · rename_i v r hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have := readInt_le _ _ (by decide) _ _ hr
          have := cap .streamId
          simp only [decoderValue]; omega
      · split at h
        · cases h
        · rename_i v r hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have := readInt_le _ _ (by decide) _ _ hr
          have := cap .increment
          simp only [decoderValue]; omega

/-- The machine domain of an encoder-stream instruction: Set Dynamic Table
Capacity and Duplicate carry an integer below 2^64. -/
def EncoderInDomain : EncoderInstr → Prop
  | .setCapacity n => n < 2 ^ 64
  | .duplicate r => r < 2 ^ 64
  | _ => True

/-- Every encoder instruction read with `encoderLimits` is in the machine
domain. -/
theorem encoder_limits_value (a : Adapter) (c : Config) {bytes rest : Bytes} {i : EncoderInstr}
    (h : Qpack.parseEncoderInstr (a.encoderLimits c) bytes = .ok (i, rest)) : EncoderInDomain i := by
  cases bytes with
  | nil => simp [Qpack.parseEncoderInstr] at h
  | cons b bs =>
    unfold Qpack.parseEncoderInstr at h
    dsimp only at h
    split at h
    · repeat' split at h
      all_goals first | (cases h; done) | (cases h; simp [EncoderInDomain])
    · split at h
      · repeat' split at h
        all_goals first | (cases h; done) | (cases h; simp [EncoderInDomain])
      · split at h
        · split at h
          · cases h
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have := readInt_le _ _ (by decide) _ _ hr
            have : (a.encoderLimits c).maxValue .capacity ≤ 2 ^ 64 - 1 := Nat.min_le_right _ _
            simp only [EncoderInDomain]; omega
        · split at h
          · cases h
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have := readInt_le _ _ (by decide) _ _ hr
            have : (a.encoderLimits c).maxValue .duplicateIndex ≤ 2 ^ 64 - 1 := Nat.min_le_right _ _
            simp only [EncoderInDomain]; omega

/-- RFC 9204 section 7.4: a decoder sets a limit on string literal length,
large enough for "the largest individual field the HTTP implementation can be
configured to accept", and a longer string is QPACK_DECOMPRESSION_FAILED.
The largest field this endpoint accepts is bounded by the advertised
SETTINGS_MAX_FIELD_SECTION_SIZE (RFC 9114 section 4.2.2: each line costs its
name, value and thirty-two octets), so the string budget is that maximum with
the proved Huffman allowance (`accepted_field_parser_budget`).

The previous budget was the declared frame extent, up to 2^62: a decoder had
to retain any single string of an oversized section before it could refuse it.
The limits are fixed by configuration, so they are the same for every chunk. -/
def Adapter.sectionLimits (a : Adapter) (c : Config) : Qpack.Limits :=
  a.limits.withStringBudget (30 * c.fieldMax + 7)

/-- Each string of an accepted literal insertion fits the advertised decoded
table allowance, hence its Huffman form fits the actual encoder parser budget.
The table capacity premise is the established table invariant, not a new cap.
This connects admission to parser storage rather than merely comparing two
unrelated configuration numbers. -/
theorem admitted_literal_parser_budget (a : Adapter) (c : Config) (table next : Table)
    (nameBytes valueBytes : Bytes)
    (capacity : table.capacity ≤ (settingsValues c.localSettings).table)
    (accepted : applyEncoder c.staticTable (settingsValues c.localSettings).table table
      (.insertLiteral nameBytes valueBytes) = some next) :
    (Qpack.huffmanEncode nameBytes).length ≤ (a.encoderLimits c).maxStringLength ∧
    (Qpack.huffmanEncode valueBytes).length ≤ (a.encoderLimits c).maxStringLength := by
  have entry : nameBytes.length + valueBytes.length + 32 ≤ table.capacity := by
    unfold applyEncoder at accepted
    split at accepted
    · cases accepted
    · dsimp only at accepted
      split at accepted
      · assumption
      · cases accepted
  exact ⟨a.limits.huffman_budget (by omega), a.limits.huffman_budget (by omega)⟩

/-- Every field line of a section within the advertised maximum has a name
and value whose Huffman forms fit the section string budget. The budget never
refuses a string of a field section the endpoint accepts (RFC 9204 section 7.4). -/
theorem accepted_field_parser_budget (a : Adapter) (c : Config) (fields : List FieldLine)
    (within : fieldSize fields ≤ c.fieldMax) (field : FieldLine) (member : field ∈ fields) :
    (Qpack.huffmanEncode field.«name»).length ≤ (a.sectionLimits c).maxStringLength ∧
    (Qpack.huffmanEncode field.value).length ≤ (a.sectionLimits c).maxStringLength := by
  have line : field.«name».length + field.value.length + 32 ≤ fieldSize fields := by
    unfold fieldSize
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨field, member, rfl⟩)
  exact ⟨a.limits.huffman_budget (by omega), a.limits.huffman_budget (by omega)⟩

/-- RFC 9114 sections 4.1, 6.1 and 6.2.2: kinds that carry HTTP messages. -/
def _root_.Http3Engine.Kind.message : Kind → Bool
  | .request | .push _ => true
  | _ => false

/-- RFC 9114 sections 6.2.1 and 7: kinds whose octets are frames. -/
def _root_.Http3Engine.Kind.framed : Kind → Bool
  | .control | .request | .push _ => true
  | _ => false

/-- RFC 9204 section 4.5.1: the engine's section for a read prefix and
representations, reconstructed against this direction's maximum table
capacity and the insert count when the section arrives. When reconstruction
or Base fails, the stored values fail `PrefixValid` (`prefixValid_sectionOf`),
and `receiveFrame` raises connection QPACK_DECOMPRESSION_FAILED. -/
def sectionOf (maximum inserts : Nat) (p : Prefix) (lines : List Rep) : Section :=
  (StartedSection.arrive maximum inserts none p).section lines

theorem prefixValid_sectionOf {maximum inserts : Nat} {p : Prefix} {lines : List Rep} :
    PrefixValid maximum inserts (sectionOf maximum inserts p lines) ↔
      ∃ required base, reconstructRequired maximum inserts p.encodedRequired = some required ∧
        prefixBase required p.sign p.delta = some base := by
  unfold PrefixValid sectionOf StartedSection.arrive StartedSection.section
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h1, h2⟩
  · rintro ⟨r, b, h1, h2⟩
    simp only [h1, Option.getD_some, h2, and_self]

/-- A section the adapter does not read. A frame carries it only where the
engine never decodes it: `placementError` rejects the frame, the stream is
no longer read, or the stream kind carries no messages. -/
def unread : Section := ⟨0, 0, 0, false, 0, []⟩

/-- Placement does not look at a field section, so the adapter can decide
whether to read one before reading it (RFC 9114 sections 4.4, 6.2.1, 7.2). -/
theorem placementError_withSection (c : Config) (s : Connection) (r : Stream) (f : Frame)
    (sec : Section) : placementError c s r (f.withSection sec) = placementError c s r f := by
  cases f <;> rfl

/-- RFC 9114 sections 4.1, 7.2.2 and 7.2.5, and RFC 9204 sections 4.5, 6
and 7.4: a HEADERS or PUSH_PROMISE frame `f` (carrying `unread`) whose
encoded field section is `bytes`. The section is read only where the engine
decodes it: on a message stream it still reads, with no placement error.
A section that does not read is QPACK_DECOMPRESSION_FAILED. The adapter
reports it as a connection error, which RFC 9114 section 8 permits in place
of the stream error RFC 9204 section 7.4 names. The engine's `Section`
holds read representations, so reading happens when the frame arrives,
before the engine checks what the same section might also break with a
required connection error (its prefix, the blocked-stream limit, a static
index); a stream error reported first would demote that scope. -/
def fieldInput (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream) (f : Frame)
    (bytes : Bytes) : Event :=
  if r.kind.message && r.receivingOpen && (placementError c s r f).isNone then
    match Qpack.Interface.readSection (a.sectionLimits c) bytes with
    | .error _ => .malformed id ⟨.decompression, .connection⟩
    | .ok (p, lines) =>
      .frame id (f.withSection (sectionOf (settingsValues c.localSettings).table
        s.qpack.decoding.insertCount p lines))
        a.policy.rejectDuplicates a.policy.rejectExcess a.policy.repair
  else .frame id f a.policy.rejectDuplicates a.policy.rejectExcess a.policy.repair

/-- RFC 9114 sections 7.1, 7.2 and 7.2.8: the input for one complete frame
split from stream `id`, whose state is `r`.

* A layout error is a connection error of type H3_FRAME_ERROR
  (`Http3Spec.checkPayload`).
* A reserved HTTP/2 frame type is passed on as an unknown frame, which
  `placementError` rejects with H3_FRAME_UNEXPECTED (section 7.2.8). A
  reserved HTTP/2 setting is passed on in SETTINGS, which `controlFrame`
  rejects with H3_SETTINGS_ERROR (section 7.2.4.1).
* Field sections are read by `fieldInput`. -/
def frameInput (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : Http3Spec.RawFrame) : Event :=
  let deliver (f : Frame) : Event :=
    .frame id f a.policy.rejectDuplicates a.policy.rejectExcess a.policy.repair
  if Http3Spec.isReservedH2FrameType raw.type then deliver (.unknown raw.type raw.payload)
  else match (Http3Spec.checkPayload raw).frame with
  | none => .malformed id ⟨.frame, .connection⟩
  | some (.data d) => deliver (.data d)
  | some (.headers bytes) => fieldInput a c s id r (.headers unread) bytes
  | some (.cancelPush push) => deliver (.cancelPush push)
  | some (.settings ps) => deliver (.settings ps)
  | some (.pushPromise push bytes) => fieldInput a c s id r (.pushPromise push unread) bytes
  | some (.goaway n) => deliver (.goaway n)
  | some (.maxPushId push) => deliver (.maxPushId push)
  | some (.unknown t d) => deliver (.unknown t d)

/-- What the adapter does next with a stream's buffered octets. -/
inductive Read where
  /-- The octets end inside the next element: wait for more. -/
  | more
  /-- Deliver this input; `rest` is the octets after what it used. -/
  | input (event : Event) (rest : Bytes)
  /-- The engine no longer reads this stream: drop the octets (RFC 9000
  section 3.5). -/
  | discard

/-- RFC 9114 sections 6.1, 6.2, 6.2.2 and 7.1, and RFC 9204 sections 4.2
and 7.4: the next input from the front of stream `id`'s buffered octets, by
the stream's kind in the engine state.

* The type of a peer's unidirectional stream, then a push stream's push ID:
  one variable-length integer each (`Http3Spec.decodeVarint`).
* Control, request and push streams: one frame (`Http3Spec.splitFrame`,
  `frameInput`).
* Encoder and decoder streams: one instruction. Octets that end inside it
  wait; any other read failure is a connection error of the stream's type.
* A stream of unknown type: its data, which the engine ignores. -/
def readNext (a : Adapter) (c : Config) (s : Connection) (id : Nat) (bytes : Bytes) : Read :=
  match s.streams id with
  | none => .more
  | some r =>
    if !r.receivingOpen then .discard
    else match bytes with
    | [] => .more
    | b :: bs =>
      match r.kind with
      | .prefix =>
        match Http3Spec.decodeVarint (b :: bs) with
        | none => .more
        | some (t, rest) => .input (.prefix id t a.policy.stopUnknown) rest
      | .pushPrefix =>
        match Http3Spec.decodeVarint (b :: bs) with
        | none => .more
        | some (push, rest) => .input (.pushId id push) rest
      | .control | .request | .push _ =>
        match Http3Spec.splitFrame (b :: bs) with
        | none => .more
        | some (raw, rest) => .input (frameInput a c s id r raw) rest
      | .encoder =>
        match Qpack.parseEncoderInstr (a.encoderLimits c) (b :: bs) with
        | .ok (i, rest) => .input (.encoder id i) rest
        | .error .truncated => .more
        | .error _ => .input (.malformed id ⟨.encoderStream, .connection⟩) []
      | .decoder =>
        match Qpack.parseDecoderInstr a.decoderLimits (b :: bs) with
        | .ok (i, rest) => .input (.decoder id i) rest
        | .error .truncated => .more
        | .error _ => .input (.malformed id ⟨.decoderStream, .connection⟩) []
      | .ignored => .input (.unknownData id (b :: bs)) []

/-- RFC 9114 sections 6.2 and 7.1: the clean end of stream `id`, with
`left` octets unread. On a frame stream still being read, octets left
inside a truncated frame are a connection error of type H3_FRAME_ERROR.
Otherwise the engine gets the end (`receiveFinish`): an unread stream type
is harmless, and a critical stream's end is H3_CLOSED_CRITICAL_STREAM. -/
def finishInput (s : Connection) (id : Nat) (left : Bytes) : Event :=
  match s.streams id with
  | some r =>
    if r.kind.framed && r.receivingOpen && !left.isEmpty then .malformed id ⟨.frame, .connection⟩
    else .finish id
  | none => .finish id

private theorem framedFault {s : Connection} {id : Nat} {r : Stream}
    (hs : s.streams id = some r) (hk : r.kind.framed = true) :
    CodecFault s id ⟨.frame, .connection⟩ := by
  refine ⟨r, hs, Or.inl ⟨rfl, rfl, ?_⟩⟩
  cases h : r.kind <;> simp_all [Kind.framed]

private theorem messageFault {s : Connection} {id : Nat} {r : Stream} {scope : Scope}
    (hs : s.streams id = some r) (hk : r.kind.message = true) :
    CodecFault s id ⟨.decompression, scope⟩ := by
  refine ⟨r, hs, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩
  cases h : r.kind <;> simp_all [Kind.message]

private theorem fieldInput_fault {a : Adapter} {c : Config} {s : Connection} {id id' : Nat}
    {r : Stream} {f : Frame} {bytes : Bytes} {fault : Fault}
    (hs : s.streams id = some r) (h : fieldInput a c s id r f bytes = .malformed id' fault) :
    id' = id ∧ CodecFault s id fault := by
  unfold fieldInput at h
  split at h
  · rename_i hm
    split at h
    · cases h
      simp only [Bool.and_eq_true] at hm
      exact ⟨rfl, messageFault hs hm.1.1⟩
    · cases h
  · cases h

/-- Every frame-adapter fault has the engine's codec classification.
Admission through `CoreStep.malformed` additionally requires a live receiving source. -/
theorem frameInput_codecFault {a : Adapter} {c : Config} {s : Connection} {id id' : Nat}
    {r : Stream} {raw : Http3Spec.RawFrame} {fault : Fault}
    (hs : s.streams id = some r) (hk : r.kind.framed = true)
    (h : frameInput a c s id r raw = .malformed id' fault) :
    id' = id ∧ CodecFault s id fault := by
  unfold frameInput at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, framedFault hs hk⟩
    all_goals first
      | cases h
      | exact fieldInput_fault hs h

/-- Codec classification of every `readNext` fault. The live-source proof
and combined admission theorem are in `MalformedAdmission`. -/
theorem readNext_codecFault {a : Adapter} {c : Config} {s : Connection} {id id' : Nat}
    {bytes rest : Bytes} {fault : Fault}
    (h : readNext a c s id bytes = .input (.malformed id' fault) rest) :
    id' = id ∧ CodecFault s id fault := by
  unfold readNext at h
  split at h
  · cases h
  · rename_i r hs
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        all_goals (repeat' split at h) <;> (try cases h)
        all_goals first
          | exact ⟨rfl, ⟨r, hs, Or.inr (Or.inl ⟨rfl, rfl, by assumption⟩)⟩⟩
          | exact ⟨rfl, ⟨r, hs, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by assumption⟩))⟩⟩
          | exact frameInput_codecFault hs (by simp_all [Kind.framed]) (Read.input.inj h).1

/-- Codec classification of every `finishInput` fault; `MalformedAdmission`
combines it with live-source provenance to prove core admission. -/
theorem finishInput_codecFault {s : Connection} {id id' : Nat} {left : Bytes} {fault : Fault}
    (h : finishInput s id left = .malformed id' fault) : id' = id ∧ CodecFault s id fault := by
  unfold finishInput at h
  split at h
  · rename_i r hs
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, framedFault hs hc.1.1⟩
    · cases h
  · cases h

/-- RFC 9114 section 7.2 and RFC 9204 section 4.5: the frame an engine
frame is sent as, with its field section encoded for the peer's maximum
table capacity `maximum`. -/
def WireFrame (maximum : Nat) : Frame → Http3Spec.Frame → Prop
  | .data d, w => w = .data d
  | .headers sec, w => ∃ bytes, Qpack.Interface.SectionOctets maximum sec.required sec.base
      sec.lines bytes ∧ w = .headers bytes
  | .cancelPush push, w => w = .cancelPush push
  | .settings ps, w => w = .settings ps
  | .pushPromise push sec, w => ∃ bytes, Qpack.Interface.SectionOctets maximum sec.required
      sec.base sec.lines bytes ∧ w = .pushPromise push bytes
  | .goaway n, w => w = .goaway n
  | .maxPushId push, w => w = .maxPushId push
  | .unknown t d, w => w = .unknown t d

/-- RFC 9114 sections 6.2, 6.2.2 and 7.1, and RFC 9204 sections 4.2 to
4.4: the octets a lower command writes on its stream, as (stream, octets);
`none` for commands that write no stream octets (they are QUIC stream and
connection operations). A stream header is its type, then for a push stream
the push ID (`Http3Spec.EncodesUniHeader`), written by `prefix` and
`pushHeader`. -/
def StreamBytes (maximum : Nat) : Lower → Option (Nat × Bytes) → Prop
  | .prefix id t, out => ∃ bytes, Http3Spec.VarintEncoding t bytes ∧ out = some (id, bytes)
  | .pushHeader id push, out =>
    ∃ bytes, Http3Spec.VarintEncoding push bytes ∧ out = some (id, bytes)
  | .frame id f, out =>
    ∃ w bytes, WireFrame maximum f w ∧ Http3Spec.EncodesFrame w bytes ∧ out = some (id, bytes)
  | .encoder id i, out => ∃ bytes, Qpack.EncoderInstrOctets i bytes ∧ out = some (id, bytes)
  | .decoder id i, out => ∃ bytes, Qpack.DecoderInstrOctets i bytes ∧ out = some (id, bytes)
  | .raw id bytes, out => out = some (id, bytes)
  | _, out => out = none

/-- Valid setup admits the whole mandatory SETTINGS frame, not just each
integer parameter separately. Its writer cannot legitimately refuse it. -/
theorem admitted_settings_encodable {c : Config} (valid : ConfigValid c) (id maximum : Nat) :
    ∃ wire, StreamBytes maximum (.frame id (.settings c.localSettings)) (some (id, wire)) := by
  obtain ⟨wire, encoded⟩ := config_settings_encodable valid
  exact ⟨wire, .settings c.localSettings, wire, rfl, encoded, rfl⟩

/-- The actual sender's DATA admission provides a constructive wire witness;
the writer cannot legitimately refuse a DATA command admitted by sendData. -/
theorem admitted_data_encodable {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) (maximum : Nat) :
    ∃ wire, StreamBytes maximum (.frame id (.data bytes)) (some (id, wire)) := by
  have bound := sendData_length accepted
  have lengthFits : bytes.length < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at bound
    omega
  let wire := Http3Spec.Writing.integer 0 ++ Http3Spec.Writing.integer bytes.length ++ bytes
  refine ⟨wire, .data bytes, wire, rfl, ?_, rfl⟩
  exact ⟨Http3Spec.Writing.integer 0, Http3Spec.Writing.integer bytes.length, bytes,
    Http3Spec.Writing.integer_encoding 0 (by decide), rfl,
    Http3Spec.Writing.integer_encoding bytes.length lengthFits, rfl⟩

theorem admitted_unknown_encodable {s : Connection} {id kind : Nat} {bytes : Bytes}
    (accepted : CanSendUnknown s id kind bytes) (maximum : Nat) :
    ∃ wire, StreamBytes maximum (.frame id (.unknown kind bytes)) (some (id, wire)) := by
  obtain ⟨lengthBound, ⟨typeBound, undefined, unreserved⟩, _⟩ := accepted
  have lengthFits : bytes.length < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at lengthBound
    omega
  have typeFits : kind < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at typeBound
    omega
  let wire := Http3Spec.Writing.integer kind ++ Http3Spec.Writing.integer bytes.length ++ bytes
  refine ⟨wire, .unknown kind bytes, wire, rfl, ?_, rfl⟩
  exact ⟨Http3Spec.Writing.integer kind, Http3Spec.Writing.integer bytes.length, bytes,
    Http3Spec.Writing.integer_encoding kind typeFits, ⟨undefined, unreserved, rfl⟩,
    Http3Spec.Writing.integer_encoding bytes.length lengthFits, rfl⟩

/-- A fitting section has a HEADERS frame encoding. -/
theorem fitting_headers_encodable {maximum id : Nat} {sec : Section}
    (fits : SectionFits maximum sec 0) :
    ∃ wire, StreamBytes maximum (.frame id (.headers sec)) (some (id, wire)) := by
  obtain ⟨bytes, octets, bound⟩ := fits
  have lengthFits : bytes.length < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at bound
    omega
  let wire := Http3Spec.Writing.integer 1 ++ Http3Spec.Writing.integer bytes.length ++ bytes
  refine ⟨wire, .headers bytes, wire, ⟨bytes, octets, rfl⟩, ?_, rfl⟩
  exact ⟨Http3Spec.Writing.integer 1, Http3Spec.Writing.integer bytes.length, bytes,
    Http3Spec.Writing.integer_encoding 1 (by decide), rfl,
    Http3Spec.Writing.integer_encoding bytes.length lengthFits, rfl⟩

/-- Every HEADERS frame a local transition admits (`EncodesFields`, used by
`CanRequest`, `sendHeaders` and the permitted error responses) has an
encoding, so the writer cannot refuse it (RFC 9114 section 7.1). -/
theorem admitted_headers_encodable {c : Config} {s : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} (accepted : EncodesFields c s id fields sec) :
    ∃ wire, StreamBytes s.peerSettings.table (.frame id (.headers sec)) (some (id, wire)) :=
  fitting_headers_encodable accepted.2.1

/-- Every admitted PUSH_PROMISE has an encoding: its Push ID is a variable
integer and the whole payload fits the frame length (RFC 9114 sections 7.1
and 7.2.5). -/
theorem admitted_promise_encodable {c : Config} {s : Connection} {parent push : Nat}
    {fields : List FieldLine} {sec : Section}
    (accepted : CanPromise c s parent push fields sec) :
    ∃ wire, StreamBytes s.peerSettings.table (.frame parent (.pushPromise push sec))
      (some (parent, wire)) := by
  obtain ⟨_, _, _, _, _, pushBound, _, _, _, _, _, ⟨bytes, octets, bound⟩, _⟩ := accepted
  have pushFits : push < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at pushBound
    omega
  let payload := Http3Spec.Writing.integer push ++ bytes
  have payloadFits : payload.length < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at bound
    simp only [payload, List.length_append]
    omega
  let wire := Http3Spec.Writing.integer 5 ++ Http3Spec.Writing.integer payload.length ++ payload
  refine ⟨wire, .pushPromise push bytes, wire, ⟨bytes, octets, rfl⟩, ?_, rfl⟩
  exact ⟨Http3Spec.Writing.integer 5, Http3Spec.Writing.integer payload.length, payload,
    Http3Spec.Writing.integer_encoding 5 (by decide),
    ⟨Http3Spec.Writing.integer push, Http3Spec.Writing.integer_encoding push pushFits, rfl⟩,
    Http3Spec.Writing.integer_encoding payload.length payloadFits, rfl⟩

/-- An empty literal section fits: its two prefix octets are its encoding. -/
example : SectionFits 0 (literalSection []) 0 := by
  refine ⟨[0x00, 0x00], ⟨[0x00, 0x00], [], ⟨Qpack.floorLimits, 0x00, [0x00], 0, [0x00], 0x00, [], 0,
    rfl, by decide, by decide, rfl, by decide, by decide⟩, Qpack.Interface.RepsOctets.nil, rfl⟩, ?_⟩
  unfold VarInt Http3Spec.varintMax Wire.Varint.max
  decide

/-- With no room left in the frame length, no section fits, not even the
empty one: such a PUSH_PROMISE is refused instead of queued. -/
example : ¬ SectionFits 0 (literalSection []) Http3Spec.varintMax := by
  rintro ⟨bytes, ⟨_, _, ⟨_, _, _, _, _, _, _, _, prefixBytes, _⟩, _, rfl⟩, bound⟩
  subst prefixBytes
  unfold VarInt at bound
  simp at bound

def dataStream : Stream :=
  { kind := .request, isLocal := true, sending := { phase := .body },
    requestFields := targetFields "GET" "/", requestTarget := some (emptyPathTarget "GET"),
    sender := (requestSender Examples.config (emptyPathTarget "GET") (targetFields "GET" "/")).2 }

def dataExample : Connection := putStream Examples.fresh 0 dataStream

theorem dataExample_sender (bytes : Bytes) (fits : bytes.length ≤ Http3Spec.varintMax) :
    (advanceSender Examples.config dataStream (.data bytes)).1 =
      .emitted (.data bytes) := by
  have cache : dataStream.sender.cache = ⟨true, true, .absent⟩ := by decide +kernel
  have phase : dataStream.sender.phase = .content := by decide +kernel
  have count : dataStream.sender.count = 0 := by decide +kernel
  simp [advanceSender, Http3Spec.MessageStream.send, cache, phase, count,
    Http3Spec.MessageStream.SendCache.permits, Http3Spec.MessageStream.Length.prefix, Nat.not_lt.mpr fits]

example : ∃ next, sendData Examples.config dataExample 0 [1, 2] = some next := by
  have shared := dataExample_sender [1, 2] (by decide)
  simp [dataStream, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at shared
  simp [sendData, dataExample, putStream, VarInt, Http3Spec.varintMax, Wire.Varint.max,
    MaySendContent, SendingResponse, Examples.config, dataStream, shared]

example : CanSendUnknown dataExample 0 0x21 [1, 2] := by
  refine ⟨by unfold VarInt; decide, ⟨by unfold VarInt; decide, by decide, by decide⟩, ?_⟩
  exact ⟨dataStream,
    by simp [dataExample, putStream], rfl, Or.inl rfl, by decide⟩

/-- RFC 9114 sections 4.4, 7.2.8 and 9: the unassigned type 0x41 is an
extension type, which the engine never sends, in a CONNECT tunnel or outside
one; the grease type 0x21 is still sent. -/
example : ¬ CanSendUnknown (putStream Examples.fresh 0 { dataStream with tunnel := true }) 0 0x41 [] := by
  rintro ⟨_, _, row, _, _, _, reserved⟩
  exact absurd reserved (by decide)

example : ¬ CanSendUnknown dataExample 0 0x41 [1, 2] := by
  rintro ⟨_, _, row, _, _, _, reserved⟩
  exact absurd reserved (by decide)

example : CanSendUnknown (putStream Examples.fresh 0 { dataStream with tunnel := true }) 0 0x21 [] := by
  refine ⟨by unfold VarInt; decide, ⟨by unfold VarInt; decide, by decide, by decide⟩, ?_⟩
  exact ⟨{ dataStream with tunnel := true }, by simp [putStream], rfl, Or.inl rfl, by decide⟩

example : sendData Examples.config Examples.fresh 0 (List.replicate (2 ^ 62) 0) = none := by
  have rejected (bytes : Bytes) (size : bytes.length = 2 ^ 62) :
      sendData Examples.config Examples.fresh 0 bytes = none := by
    apply sendData_unencodable
    rw [size]
    unfold Http3Spec.varintMax Wire.Varint.max
    omega
  exact rejected _ (List.length_replicate ..)

example : ¬ CanSendUnknown Examples.fresh 0 0x21 (List.replicate (2 ^ 62) 0) := by
  have rejected (bytes : Bytes) (size : bytes.length = 2 ^ 62) :
      ¬ CanSendUnknown Examples.fresh 0 0x21 bytes := by
    intro admitted
    have bound := admitted.1
    unfold VarInt at bound
    rw [size] at bound
    unfold Http3Spec.varintMax Wire.Varint.max at bound
    omega
  exact rejected _ (List.length_replicate ..)

/-! RFC 9114 sections 6.2 and 7.1 carry stream types and frame fields as QUIC
variable integers. RFC 9000 section 16 limits these values to sixty-two bits.
Requiring `StreamBytes` for every `Lower` was therefore unsatisfiable: `Lower`
contains arbitrary natural numbers, including a stream type equal to `2^62`.
The flat writer result distinguishes exact refusal of such input from an allowed
transport operation that writes no stream octets. It preserves completeness for
every input with an encoding. -/

/-- A byte writer distinguishes a transport operation that writes no octets
from an input for which no encoding exists. Numeric legality of stream and
connection operations belongs to the stream-service admission contract. -/
inductive WriteResult where
  | operation
  | bytes (stream : Nat) (value : Bytes)
  | unencodable
  deriving DecidableEq, Repr

/-- Exact byte-writer behavior on every input. Encoding choices remain those
permitted by the protocol. Refusal is allowed exactly when no encoding exists;
resource backpressure is a separate outcome of the bounded driver. -/
def WriteAllowed (maximum : Nat) (out : Lower) : WriteResult → Prop
  | .operation => StreamBytes maximum out none
  | .bytes id bytes => StreamBytes maximum out (some (id, bytes))
  | .unencodable => ¬ ∃ value, StreamBytes maximum out value

/-- The specification admits a result on every input, including inputs
outside the wire integer domain. This is a specification consistency theorem,
not an implementation of a serializer. -/
theorem writeAllowed_total (maximum : Nat) (out : Lower) :
    ∃ result, WriteAllowed maximum out result := by
  classical
  by_cases h : ∃ value, StreamBytes maximum out value
  · obtain ⟨value, h⟩ := h
    cases value with
    | none => exact ⟨.operation, h⟩
    | some pair => exact ⟨.bytes pair.1 pair.2, h⟩
  · exact ⟨.unencodable, h⟩

/-- A permitted encoding cannot be refused. -/
theorem writeAllowed_not_refused {maximum : Nat} {out : Lower}
    (encodable : ∃ value, StreamBytes maximum out value) :
    ¬ WriteAllowed maximum out .unencodable := fun h => h encodable

/-- A stream type outside the QUIC variable integer domain has no encoding;
it is not a no-byte transport operation. -/
theorem oversized_type_refused (maximum id type : Nat) (large : 2 ^ 62 ≤ type) :
    WriteAllowed maximum (.prefix id type) .unencodable := by
  rintro ⟨value, h⟩
  obtain ⟨bytes, encoded, _⟩ := h
  exact Http3Spec.varintEncoding_refuses large bytes encoded

example : WriteAllowed 0 (.prefix 2 0) (.bytes 2 [0]) :=
  ⟨[0], ⟨0, rfl, by decide, by decide⟩, rfl⟩

example : WriteAllowed 0 (.prefix 2 (2 ^ 62)) .unencodable :=
  oversized_type_refused 0 2 (2 ^ 62) (Nat.le_refl _)

example : ¬ WriteAllowed 0 (.prefix 2 (2 ^ 62)) .operation := by
  rintro ⟨bytes, _, impossible⟩
  cases impossible

example : WriteAllowed 0 (.reset 0 .requestCancelled) .operation := rfl

example : ¬ WriteAllowed 0 (.raw 0 [1, 2]) .unencodable :=
  writeAllowed_not_refused ⟨some (0, [1, 2]), rfl⟩

#print axioms writeAllowed_total
#print axioms oversized_type_refused

namespace Output

/-- Storage accounting includes an occupied descriptor even for an empty
payload. Byte spans are charged while owned by an output, whether copied or
borrowed. These are local queue reservations, not peer protocol limits. -/
def representation : Rep → Nat
  | .indexed _ => 1
  | .literalRef _ _ value => 1 + value.length
  | .literal _ «name» value => 1 + «name».length + value.length

def sectionStorage (sec : Section) : Nat := 1 + (sec.lines.map representation).sum

def frame : Frame → Nat
  | .data bytes | .unknown _ bytes => 1 + bytes.length
  | .headers sec | .pushPromise _ sec => 1 + sectionStorage sec
  | .settings values => 1 + values.length
  | _ => 1

def lower : Lower → Nat
  | .frame _ value => 1 + frame value
  | .encoder _ (.insertNameRef _ value) => 1 + value.length
  | .encoder _ (.insertLiteral «name» value) => 1 + «name».length + value.length
  | .raw _ bytes => 1 + bytes.length
  | _ => 1

def upper : Upper → Nat
  | .request _ fields | .informational _ _ fields | .response _ _ fields
  | .pushedResponse _ _ _ fields _ | .trailers _ fields | .promised _ _ fields =>
    1 + fieldSize fields
  | .data _ bytes => 1 + bytes.length
  | _ => 1

/-- Mandatory lower effects remain charged before a critical stream opens or
while its writer is blocked. Moving them to the visible lower queue transfers
ownership of the same reservation. Peer input waits when this budget is full;
the provider retains its bytes and withholds receive credit. -/
def deferred (state : Connection) : Nat :=
  (state.deferredControl.map (fun value => 1 + frame value)).sum + state.qpack.feedback.length

/-- Lower commands the engine owes on its own account: critical stream opens
and their type prefixes, control-stream frames, QPACK decoder feedback, and
stream or connection operations that carry no stream data. These are the
duties of RFC 9114 sections 6.2.1, 7.2.4.2 and 8 and RFC 9204 sections 2.2.2
and 4.4. Application frames, encoder instructions, application stream opens
and FIN carry data subject to the peer's stream flow control and sit in the
application budget. -/
def Mandatory : Lower → Bool
  | .requestOpen request => decide (request.ticket < 3)
  | .prefix _ type => type == 0 || type == 2 || type == 3
  | .frame _ (.settings _) | .frame _ (.goaway _) | .frame _ (.maxPushId _)
  | .frame _ (.cancelPush _) => true
  | .decoder _ _ | .reset _ _ | .stop _ _ | .close _ | .shutdown _ | .keepalive
  | .discardEarly _ _ => true
  | _ => false

def mandatoryCharge (outs : List Lower) : Nat := Admission.charge lower (outs.filter Mandatory)

def applicationCharge (outs : List Lower) : Nat :=
  Admission.charge lower (outs.filter fun out => !Mandatory out)

theorem mandatoryCharge_append (left right : List Lower) :
    mandatoryCharge (left ++ right) = mandatoryCharge left + mandatoryCharge right :=
  Admission.charge_filter_append lower Mandatory left right

theorem applicationCharge_append (left right : List Lower) :
    applicationCharge (left ++ right) = applicationCharge left + applicationCharge right :=
  Admission.charge_filter_append lower _ left right

/-- The application commands a queue holds: descriptors, counted apart from
the octets they name. -/
def applicationItems (outs : List Lower) : Nat := (outs.filter fun out => !Mandatory out).length

theorem applicationItems_append (left right : List Lower) :
    applicationItems (left ++ right) = applicationItems left + applicationItems right := by
  simp [applicationItems, List.filter_append]

/-- Two lower budgets. World DATA held back by the peer's flow control fills
only `lower`; it can never take the room that mandatory control frames and
QPACK feedback need. With one shared budget (the old form), queued DATA that
the peer was not yet reading could leave peer input that needs a Section
Acknowledgment or Stream Cancellation pending forever: a deadlock the
endpoint caused itself (RFC 9204 sections 2.1.3, 2.2.2.1 and 4.4; RFC 9114
section 6.2.1). -/
structure Capacity where
  lower : Nat
  upper : Nat
  /-- Local sender ownership, including pending ACK metadata after cancellation.
  This never limits the peer's decoding table or insertion rate. -/
  outstanding : Nat := 0
  /-- Mandatory lower commands and deferred control and decoder feedback. -/
  mandatory : Nat := 0
  /-- Application commands the lower queue holds at once (owner decision 6,
  2026-11-18). The charges above count descriptors with their octets; these
  count descriptors alone, so a queue of descriptors is sized by them while
  the octets live in buffers the descriptors name. Mandatory commands need
  no count of their own: each charges at least one unit of `mandatory`. -/
  lowerItems : Nat
  /-- Notifications the upper queue holds at once (owner decision 6). -/
  upperItems : Nat
  deriving DecidableEq, Repr

def Bounded (capacity : Capacity) (state : Connection) : Prop :=
  applicationCharge state.lower ≤ capacity.lower ∧
  mandatoryCharge state.lower + deferred state ≤ capacity.mandatory ∧
  (state.upper.map upper).sum ≤ capacity.upper ∧
  outstandingStorage state.qpack.outstanding ≤ capacity.outstanding ∧
  applicationItems state.lower ≤ capacity.lowerItems ∧
  state.upper.length ≤ capacity.upperItems

/-- RFC 9114 sections 6.2.1 and 7.2.4.2 and RFC 9204 section 4.2: the most
the startup duties queue at once: the three critical open requests, their
three type prefixes, and the SETTINGS frame with every local setting. -/
def startupCharge (c : Config) : Nat := 8 + c.localSettings.length

/-- RFC 9114 sections 4.2.2 and 7.2.4.1: an advertised field section must
fit one upper delivery, including a possible CONNECT tunnel notification
(section 4.4). Zero upper capacity made every such input permanently pending
even when the world polled. This is local provisioning, not another peer cap. -/
def receiveCharge (c : Config) : Nat := (settingsValues c.localSettings).fields.getD 0 + 2

/-- The same delivery in descriptors: the field notification and the tunnel
notification (owner decision 6). -/
def receiveItems : Nat := 2

/-- RFC 9114 sections 4.1 and 6.1: the least application command, one
request stream open (`lower (.requestOpen _) = 1`), in charge and in
descriptors. -/
def openCharge : Nat := 1

/-- The capacity lower bound. The mandatory budget holds the whole startup
queue plus one owed decoder instruction, the upper budget holds the
advertised field delivery and a possible tunnel notification, in charge and
in descriptors, and the application budget holds one request stream open.
Without it an engine with capacity
⟨0, 0, 0, 0, 0, 0⟩ met every obligation while never opening its control stream,
sending SETTINGS or acknowledging a section (RFC 9114 sections 6.2.1 and
7.2.4.2; RFC 9204 section 2.2.2.1): every input was legally pending. The
startup duties are all mandatory, so they need no application descriptor.
Without the application part an engine whose `lower` or `lowerItems` was 0
met the floor while `allocate` was busy in every state, so it never opened
a request stream (RFC 9114 section 4.1). -/
def Floor (c : Config) (capacity : Capacity) : Prop :=
  startupCharge c + 1 ≤ capacity.mandatory ∧ receiveCharge c ≤ capacity.upper ∧
    receiveItems ≤ capacity.upperItems ∧ openCharge ≤ capacity.lower ∧
    openCharge ≤ capacity.lowerItems

/-- Raise a chosen capacity to the floor of a configuration. -/
def Capacity.withFloor (capacity : Capacity) (c : Config) : Capacity :=
  { capacity with
    lower := max capacity.lower openCharge
    mandatory := max capacity.mandatory (startupCharge c + 1)
    upper := max capacity.upper (receiveCharge c)
    lowerItems := max capacity.lowerItems openCharge
    upperItems := max capacity.upperItems receiveItems }

theorem Capacity.withFloor_floor (capacity : Capacity) (c : Config) :
    Floor c (capacity.withFloor c) :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _⟩

theorem Capacity.withFloor_of_floor {capacity : Capacity} {c : Config} (floor : Floor c capacity) :
    capacity.withFloor c = capacity := by
  unfold withFloor
  rw [Nat.max_eq_left floor.1, Nat.max_eq_left floor.2.1, Nat.max_eq_left floor.2.2.1,
    Nat.max_eq_left floor.2.2.2.1, Nat.max_eq_left floor.2.2.2.2]

/-- Raising setup provision never invalidates the existing, stronger bounds
on a concrete execution's small queues. -/
theorem Capacity.withFloor_bounded {capacity : Capacity} {state : Connection}
    (bounded : Bounded capacity state) (c : Config) : Bounded (capacity.withFloor c) state :=
  ⟨bounded.1.trans (Nat.le_max_left _ _), bounded.2.1.trans (Nat.le_max_left _ _),
    bounded.2.2.1.trans (Nat.le_max_left _ _), bounded.2.2.2.1,
    bounded.2.2.2.2.1.trans (Nat.le_max_left _ _),
    bounded.2.2.2.2.2.trans (Nat.le_max_left _ _)⟩

/-- The preview records queue transfers, including all closure notifications.
It borrows input and existing state; it does not consume a provider lease or
perform a stream operation. The lists are its mathematical span view. An
implementation can count and traverse spans without copying their contents.
The commit obligation below verifies this plan against the actual transition.
RFC 9114 sections 4, 8 and 10.5 do not permit dropping mandatory effects merely
because the world has stopped polling. -/
structure Plan where
  lowerTaken : Nat := 0
  upperTaken : Nat := 0
  lowerAdded : List Lower := []
  upperAdded : List Upper := []
  sectionsReleased : Nat := 0
  sectionsAdded : Nat := 0
  deferredReleased : Nat := 0
  deferredAdded : Nat := 0
  deriving DecidableEq, Repr

def Plan.lowerQueue (plan : Plan) (state : Connection) : List Lower :=
  state.lower.drop plan.lowerTaken ++ plan.lowerAdded

def Plan.upperQueue (plan : Plan) (state : Connection) : List Upper :=
  state.upper.drop plan.upperTaken ++ plan.upperAdded

def Plan.Realizes (plan : Plan) (before after : Connection) : Prop :=
  plan.lowerTaken ≤ before.lower.length ∧ plan.upperTaken ≤ before.upper.length ∧
  after.lower = plan.lowerQueue before ∧ after.upper = plan.upperQueue before ∧
  plan.sectionsReleased ≤ outstandingStorage before.qpack.outstanding ∧
  outstandingStorage after.qpack.outstanding =
    outstandingStorage before.qpack.outstanding - plan.sectionsReleased + plan.sectionsAdded ∧
  plan.deferredReleased ≤ deferred before ∧
  deferred after = deferred before - plan.deferredReleased + plan.deferredAdded

/-- Reserve the retained queue plus the new descriptors and byte spans before
committing. A failed reservation has no state or source effect. In particular,
it is not H3_EXCESSIVE_LOAD or a QPACK error. The provider retains unconsumed
input and controls receive credit (RFC 9000 section 4); HTTP does not grant it.
The previous unconditional step completeness obligation was unsatisfiable for
a finite output queue when its consumer did not poll. -/
def reserve (capacity : Capacity) (state : Connection) (plan : Plan) : Bool :=
  decide (applicationCharge (state.lower.drop plan.lowerTaken) +
      applicationCharge plan.lowerAdded ≤ capacity.lower ∧
    mandatoryCharge (state.lower.drop plan.lowerTaken) + mandatoryCharge plan.lowerAdded +
      (deferred state - plan.deferredReleased + plan.deferredAdded) ≤ capacity.mandatory ∧
    (state.upper.drop plan.upperTaken |>.map upper).sum +
      (plan.upperAdded.map upper).sum ≤ capacity.upper ∧
    outstandingStorage state.qpack.outstanding - plan.sectionsReleased + plan.sectionsAdded ≤ capacity.outstanding ∧
    applicationItems (state.lower.drop plan.lowerTaken) + applicationItems plan.lowerAdded ≤ capacity.lowerItems ∧
    (state.upper.drop plan.upperTaken).length + plan.upperAdded.length ≤ capacity.upperItems)

/-- A plan's reservation is exactly the bound on the state it realizes.
Readiness of an input is therefore decided by its actual successor alone. -/
theorem reserve_iff_bounded {capacity : Capacity} {before after : Connection} {plan : Plan}
    (realizes : plan.Realizes before after) :
    reserve capacity before plan = true ↔ Bounded capacity after := by
  rcases realizes with ⟨_, _, lo, up, _, sections, _, pending⟩
  simp only [reserve, decide_eq_true_eq, Bounded, lo, up, sections, pending, Plan.lowerQueue,
    Plan.upperQueue, mandatoryCharge_append, applicationCharge_append, applicationItems_append,
    List.map_append, List.sum_append, List.length_append, Nat.add_assoc]

theorem reserve_bounded {capacity : Capacity} {before after : Connection} {plan : Plan}
    (reserved : reserve capacity before plan = true) (realizes : plan.Realizes before after) :
    Bounded capacity after :=
  (reserve_iff_bounded realizes).1 reserved

/-- After the world drains its outlet, one in-limit field delivery with its
possible tunnel notification has room. Existing lower pressure cannot make a
zero-sized upper outlet vacuously conforming. This isolates the upper side;
the complete semantic plan must also reserve its actual lower effects. -/
theorem advertised_delivery_fits {c : Config} {capacity : Capacity} {state : Connection}
    {maximum : Nat} (floor : Floor c capacity) (bounded : Bounded capacity state)
    (advertised : (settingsValues c.localSettings).fields = some maximum)
    (empty : state.upper = []) (id status : Nat) (fields : List FieldLine)
    (within : fieldSize fields ≤ maximum) :
    reserve capacity state { upperAdded := [.response id status fields, .tunnel id] } = true := by
  have room := floor.2.1
  have items := floor.2.2.1
  simp only [receiveCharge, advertised, Option.getD_some] at room
  have delivered : 1 + fieldSize fields + 1 ≤ capacity.upper := by omega
  simp only [reserve, List.drop_zero, applicationCharge, mandatoryCharge, Admission.charge,
    List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero,
    empty, List.map_cons, List.sum_cons, upper, decide_eq_true_eq, List.length_nil,
    List.length_cons, applicationItems, List.length_nil]
  exact ⟨bounded.1, bounded.2.1, by omega, bounded.2.2.2.1, by simpa [applicationItems] using bounded.2.2.2.2.1,
    by simp only [receiveItems] at items; omega⟩

def feedbackTransfer (state : Connection) (id : Nat) : Plan :=
  { lowerAdded := state.qpack.feedback.map fun item => .decoder id item.1,
    deferredReleased := state.qpack.feedback.length }

/-- The actual feedback flush transfers existing reservations. Even a full
lower budget can service its owed ACKs and cancellations without allocating
an extra Insert Count Increment descriptor. -/
theorem feedbackTransfer_realizes (state : Connection) (id : Nat)
    (decoder : state.localDecoder = some id) (owed : state.qpack.feedback ≠ []) :
    (feedbackTransfer state id).Realizes state (flushFeedback state) := by
  have nonempty : state.qpack.feedback.isEmpty = false := by
    cases found : state.qpack.feedback <;> simp_all
  simp [feedbackTransfer, Plan.Realizes, Plan.lowerQueue, Plan.upperQueue,
    flushFeedback, decoder, nonempty, emit, deferred]

theorem feedbackTransfer_fits (capacity : Capacity) (state : Connection) (id : Nat)
    (bounded : Bounded capacity state) :
    reserve capacity state (feedbackTransfer state id) = true := by
  have count (items : List (DecoderInstr × Nat)) :
      mandatoryCharge (items.map fun item => Lower.decoder id item.1) = items.length ∧
      applicationCharge (items.map fun item => Lower.decoder id item.1) = 0 ∧
      applicationItems (items.map fun item => Lower.decoder id item.1) = 0 := by
    induction items with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons item rest ih =>
      have keep : Mandatory (Lower.decoder id item.1) = true := rfl
      simp only [mandatoryCharge, applicationCharge, applicationItems, Admission.charge, List.map_cons,
        List.filter_cons, keep, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.sum_cons,
        List.length_cons] at ih ⊢
      simp only [lower]
      omega
  rcases bounded with ⟨app, man, up, sections, lowerItems, upperItems⟩
  simp only [reserve, feedbackTransfer, List.drop_zero, List.map_nil, List.sum_nil,
    Nat.add_zero, Nat.sub_zero, decide_eq_true_eq, List.length_nil]
  rw [(count _).1, (count _).2.1, (count _).2.2]
  unfold deferred at *
  exact ⟨by omega, by omega, up, sections, by omega, upperItems⟩

/-- Only trusted-world submissions receive busy. Peer and provider events
remain pending, with identical input ownership, until the reservation succeeds.
Local invalid commands are distinct from local temporary capacity failure. -/
def world : Event → Bool
  | .openQpack _ | .allocate _ | .abandonAllocation _ _ | .request _ _ _ _
  | .headers _ _ _ | .data _ _ | .finishSending _ _ | .promise _ _ _ _
  | .openPush _ _ | .increasePush _ | .cancelPush _ | .cancelReceivedPush _
  | .cancelRequest _ _ | .stopReading _ | .sendGoaway _ | .encode _ _
  | .feedback _ | .sendUnknown _ _ _ | .openUnknown _ _ _ _
  | .gracefulClose | .abortConnection | .tunnelFailure _ => true
  | _ => false

inductive Refusal where
  | invalid | busy | pending
  deriving DecidableEq, Repr

def refusal (event : Event) (plan : Option Plan) : Refusal :=
  if world event then if plan.isSome then .busy else .invalid else .pending

example : reserve ⟨0, 0, 0, 0, 1, 1⟩ Examples.tableSized {} = true := by decide
example : reserve ⟨0, 0, 0, 0, 1, 1⟩ Examples.fresh { upperAdded := [.data 0 [1]] } = false := by decide
example : reserve ⟨0, 2, 0, 0, 1, 1⟩ Examples.fresh { upperAdded := [.data 0 [1]] } = true := by decide
/-- Charge room is not descriptor room: with no notification slot the DATA
notice waits however many octets the budget has left. -/
example : reserve ⟨0, 2, 0, 0, 1, 0⟩ Examples.fresh { upperAdded := [.data 0 [1]] } = false := by decide
example : refusal (.encoder 3 (.insertLiteral [120] [121])) (some {}) = .pending := rfl
example : refusal (.data 0 [1]) (some {}) = .busy := rfl
example : refusal (.data 0 [1]) none = .invalid := rfl
example : reserve ⟨0, 1, 0, 0, 1, 1⟩ { Examples.fresh with upper := [.complete 0] }
    { upperTaken := 1, upperAdded := [.complete 4] } = true := by decide
/-- Two notification slots, so only the charge refuses the second notice;
one more unit of charge takes it. -/
example : reserve ⟨0, 1, 0, 0, 1, 2⟩ { Examples.fresh with upper := [.complete 0] }
    { upperAdded := [.complete 4] } = false := by decide
example : reserve ⟨0, 2, 0, 0, 1, 2⟩ { Examples.fresh with upper := [.complete 0] }
    { upperAdded := [.complete 4] } = true := by decide

def awaitingAck : Connection := { Examples.fresh with
  qpack := { encoding := Examples.dynamicTable, outstanding := [⟨4, 2, [0, 1], false⟩] } }

example : reserve { lower := 0, upper := 0, outstanding := 3, lowerItems := 0, upperItems := 0 } awaitingAck
    { sectionsAdded := 1 } = false := by decide

example : reserve { lower := 0, upper := 0, outstanding := 4, lowerItems := 0, upperItems := 0 } awaitingAck
    { sectionsAdded := 1 } = true := by decide

example : (applyDecoder awaitingAck.qpack (.streamCancel 4)).map
    (fun state => (outstandingStorage state.outstanding, state.knownReceived)) = some (1, 0) := by decide

/-- Cancellation followed by an ACK remains valid, and the ACK removes the
remaining live metadata and updates Known Received Count. A repeated ACK fails. -/
example : ((applyDecoder awaitingAck.qpack (.streamCancel 4)).bind
    (fun state => applyDecoder state (.sectionAck 4))).map
    (fun state => (state.outstanding, state.knownReceived)) = some ([], 2) := by decide

example : ((applyDecoder awaitingAck.qpack (.streamCancel 4)).bind
    (fun state => applyDecoder state (.sectionAck 4))).bind
    (fun state => applyDecoder state (.sectionAck 4)) = none := by decide

def feedbackFull : Connection := { Examples.fresh with
  localDecoder := some 10
  qpack := { decoding := Examples.dynamicTable, feedback := [(.sectionAck 4, 2)] } }

example : (flushFeedback feedbackFull).lower = [.decoder 10 (.sectionAck 4)] ∧
    (flushFeedback feedbackFull).qpack.feedback = [] ∧
    (flushFeedback feedbackFull).qpack.reportedReceived = 2 := by decide

example : reserve ⟨0, 0, 0, 1, 1, 1⟩ feedbackFull (feedbackTransfer feedbackFull 10) = true := by decide
example : reserve ⟨0, 0, 0, 1, 1, 1⟩ feedbackFull { deferredAdded := 1 } = false := by decide
example : refusal (.frame 0 (.headers unread) false false false) (some {}) = .pending := rfl

example : reserve ⟨0, 0, 0, 1, 1, 1⟩
    { Examples.fresh with deferredControl := [.goaway 0] } {} = false := by decide
example : reserve ⟨0, 0, 0, 2, 1, 1⟩
    { Examples.fresh with deferredControl := [.goaway 0] } {} = true := by decide

/-- World DATA the peer is not yet reading fills the application budget.
Further DATA is busy, yet the owed Section Acknowledgment still fits: the
self-inflicted deadlock of a shared budget is gone. -/
def dataQueued : Connection := { feedbackFull with lower := [.frame 0 (.data [1])] }

example : reserve ⟨3, 0, 0, 1, 2, 1⟩ dataQueued { lowerAdded := [.frame 0 (.data [2])] } = false := by
  decide
/-- Two application slots, so only the charge refused the second DATA above;
with room for both DATA charges it is taken. -/
example : reserve ⟨6, 0, 0, 1, 2, 1⟩ dataQueued { lowerAdded := [.frame 0 (.data [2])] } = true := by
  decide
example : reserve ⟨3, 0, 0, 1, 1, 1⟩ dataQueued (feedbackTransfer dataQueued 10) = true := by decide
/-- The same holds for descriptors: the one application slot holds the
queued DATA, and the owed Section Acknowledgment needs none of it. -/
example : reserve ⟨9, 0, 0, 1, 1, 1⟩ dataQueued { lowerAdded := [.frame 0 (.data [2])] } = false := by
  decide

/-- The old shared form: one budget of four covered the queued DATA and the
owed ACK together, so with three DATA octets queued the ACK had no room. -/
example : applicationCharge dataQueued.lower + deferred dataQueued = 4 := by decide

/-- Once the mandatory queue has drained, an owed Section Acknowledgment or
Stream Cancellation always fits under the floor, whatever the application
budget holds (RFC 9204 sections 2.2.2.1 and 4.4). -/
theorem drained_feedback_fits {c : Config} {capacity : Capacity} {state : Connection}
    (floor : Floor c capacity) (bounded : Bounded capacity state)
    (drained : mandatoryCharge state.lower + deferred state = 0) :
    reserve capacity state { deferredAdded := 1 } = true := by
  have floor := floor.1
  unfold startupCharge at floor
  rcases bounded with ⟨app, _, up, sections, lowerItems, upperItems⟩
  simp only [reserve, List.drop_zero, decide_eq_true_eq, Nat.sub_zero]
  refine ⟨by simpa [applicationCharge, Admission.charge] using app, by simp [mandatoryCharge, Admission.charge] at drained ⊢; omega,
    by simpa using up, by simpa using sections, by simpa [applicationItems] using lowerItems,
    by simpa using upperItems⟩

/-- Once the application commands have drained, one request stream open
always fits under the floor, whatever the mandatory and upper queues hold
(RFC 9114 section 4.1): a supported engine is never busy for every
allocation. -/
theorem request_open_fits {c : Config} {capacity : Capacity} {state : Connection}
    (floor : Floor c capacity) (bounded : Bounded capacity state)
    (drained : state.lower.filter (fun out => !Mandatory out) = [])
    (request : Http3Stream.OpenRequest) (application : 3 ≤ request.ticket) :
    reserve capacity state { lowerAdded := [.requestOpen request] } = true := by
  rcases floor with ⟨_, _, _, room, items⟩
  rcases bounded with ⟨_, mand, up, sections, _, upperItems⟩
  have m : Mandatory (.requestOpen request) = false := by
    simp only [Mandatory, decide_eq_false_iff_not]; omega
  simp only [openCharge] at room items
  simp only [reserve, List.drop_zero, decide_eq_true_eq, Nat.sub_zero, applicationCharge,
    mandatoryCharge, applicationItems, drained, List.filter_cons, m, Bool.not_false,
    ↓reduceIte, List.filter_nil, Admission.charge, List.map_nil, List.map_cons,
    List.sum_nil, List.sum_cons, lower, List.length_nil, List.length_cons]
  exact ⟨by omega, by simpa [mandatoryCharge, Admission.charge] using mand, by simpa using up,
    by simpa using sections, by omega, by simpa using upperItems⟩

/-- The example client needs eleven mandatory units, sixteen kilobytes plus
two of upper charge, two upper descriptors for its advertised field
delivery, and one unit and one descriptor of application room for a request
open. Sixteen kilobytes of descriptors are not needed. -/
example : ¬ Floor Examples.config ⟨0, 0, 0, 0, 0, 0⟩ := by unfold Floor startupCharge; decide
example : ¬ Floor Examples.config ⟨1, 16386, 0, 10, 1, 2⟩ := by
  unfold Floor startupCharge receiveCharge; decide
example : ¬ Floor Examples.config ⟨1, 0, 0, 11, 1, 2⟩ := by unfold Floor startupCharge receiveCharge; decide
example : ¬ Floor Examples.config ⟨1, 16385, 0, 11, 1, 2⟩ := by
  unfold Floor startupCharge receiveCharge; decide
example : ¬ Floor Examples.config ⟨1, 16386, 0, 11, 1, 1⟩ := by
  unfold Floor startupCharge receiveCharge receiveItems; decide
example : ¬ Floor Examples.config ⟨0, 16386, 0, 11, 1, 2⟩ := by
  unfold Floor startupCharge receiveCharge receiveItems openCharge; decide
example : ¬ Floor Examples.config ⟨1, 16386, 0, 11, 0, 2⟩ := by
  unfold Floor startupCharge receiveCharge receiveItems openCharge; decide
example : Floor Examples.config ⟨1, 16386, 0, 11, 1, 2⟩ := by
  unfold Floor startupCharge receiveCharge receiveItems openCharge; decide

end Output

/-- The semantic transition machine: start, admission, commit, output and
driver service. Byte input is the separate incremental contract in Streaming;
readNext and finishInput remain mathematical batch references. No runtime
method is required to retain and return an entire frame. -/
structure Engine (σ : Type) where
  start : Config → Negotiated → σ
  capacity : σ → Output.Capacity
  prepare : σ → Event → Option Output.Plan
  commit : σ → Event → σ
  write : σ → Lower → WriteResult
  drive : Config → σ → Opportunity → Option Event
  view : σ → Connection
  /-- The configurations this implementation starts (owner decision 1,
  2026-11-18). Only real machine limits belong here: a build of fixed size
  holds so many rows and queue items. Reachable states start from a
  supported configuration; `Obligations.supported` requires a valid one to
  exist, and `start`, `startBounded` and `startFloor` hold for every
  configuration, supported or not. -/
  supports : Config → Prop

/-- The input domain (owner decision 1, 2026-11-18): only real machine
limits. A clock reading is below 2^64 milliseconds, about 584 million years
of uptime. Every other natural number an input carries is already bounded by
the protocol (a varint, RFC 9000 section 16) or by the state it names. The
RFCs set no upper bound on time; this is an implementation limit, stated
here and not in the protocol spec. A QPACK decoder-stream instruction
carries a prefixed integer with no protocol bound; RFC 9204 section 4.1.1
requires decoding up to 62 bits, so a reader that stops at 64 bits loses
nothing an encoder must be able to send. The encoded Required Insert Count
of a field section prefix is such an integer too (RFC 9204 section
4.5.1.1); a valid one is at most twice the table's entry count, far below
2^64 (`sectionRequired_saturate`). The Delta Base after it (section
4.5.1.2) is the same kind of prefixed integer. A reader whose limit is
2^64 - 1 delivers only prefixes in the domain (`readPrefix_inDomain`), and
refuses a larger one with the error RFC 9204 section 7.4 names for a value
past an implementation's limit, an input in the domain with a core step
(`sectionPrefix_overLimit`). The size an oversized section needs is a sum
the reader keeps; one past 64 bits steps exactly as 2^64 - 1 does
(`sectionTooLarge_saturate`), so a reader that saturates loses nothing. The
integer of Set Dynamic Table Capacity and of Duplicate on the encoder stream
(RFC 9204 sections 4.3.1 and 4.3.4) is such an integer too; the reader stops
it at 2^64 - 1 (`Adapter.encoderLimits`, `encoder_limits_value`), and a
larger one is QPACK_ENCODER_STREAM_ERROR either way. -/
def InDomain : Event → Prop
  | .tick milliseconds => milliseconds < 2 ^ 64
  | .decoder _ (.sectionAck stream) | .decoder _ (.streamCancel stream) => stream < 2 ^ 64
  | .decoder _ (.insertCountIncrement increment) => increment < 2 ^ 64
  | .sectionRequired _ _ encoded => encoded < 2 ^ 64
  | .sectionPrefix _ _ pfx => pfx.delta < 2 ^ 64
  | .sectionTooLarge _ minimum => minimum < 2 ^ 64
  | .encoder _ i => EncoderInDomain i
  | _ => True

theorem decoder_inDomain {id : Nat} {i : DecoderInstr} (h : decoderValue i < 2 ^ 64) :
    InDomain (.decoder id i) := by
  cases i <;> exact h

/-- RFC 9204 section 4.5.1.1: a table of fewer than 2^62 octets holds fewer
than 2^57 entries, so an encoded Required Insert Count of 2^58 or more is
more than twice the entries, a value no encoder sends. -/
theorem reconstructRequired_beyond {table inserts encoded : Nat} (small : table < 2 ^ 62)
    (beyond : 2 ^ 58 ≤ encoded) : reconstructRequired table inserts encoded = none := by
  have h0 : encoded ≠ 0 := by omega
  have h1 : encoded > 2 * Qpack.maxEntries table := by unfold Qpack.maxEntries; omega
  simp [reconstructRequired, Qpack.decodeRequiredInsertCount, h0, h1]

/-- The reader's side of the `sectionRequired` clause of `InDomain`: an
encoded Required Insert Count of 2^64 or more steps exactly as 2^64 - 1
does, under a table capacity below 2^62. A reader whose prefixed integer
does not fit in 64 bits delivers `.sectionRequired id push (2 ^ 64 - 1)`,
which is in the domain, and loses nothing. -/
theorem receiveSectionRequired_saturate (c : Config) (s : Connection) (id : Nat) (push : Option Nat)
    {encoded : Nat} (small : (settingsValues c.localSettings).table < 2 ^ 62) (big : 2 ^ 64 ≤ encoded) :
    receiveSectionRequired c s id push encoded = receiveSectionRequired c s id push (2 ^ 64 - 1) := by
  unfold receiveSectionRequired
  simp only [reconstructRequired_beyond small (by omega : 2 ^ 58 ≤ encoded),
    reconstructRequired_beyond small (by omega : 2 ^ 58 ≤ 2 ^ 64 - 1)]

theorem sectionRequired_saturate (c : Config) (s s' : Connection) (id : Nat) (push : Option Nat)
    {encoded : Nat} (small : (settingsValues c.localSettings).table < 2 ^ 62) (big : 2 ^ 64 ≤ encoded) :
    CoreStep c s (.sectionRequired id push encoded) s' ↔ CoreStep c s (.sectionRequired id push (2 ^ 64 - 1)) s' := by
  constructor
  · intro h
    cases h with
    | sectionRequired _ _ _ pushBound source ready =>
      rw [receiveSectionRequired_saturate c s id push small big]
      exact .sectionRequired _ _ _ _ pushBound source ready
  · intro h
    cases h with
    | sectionRequired _ _ _ pushBound source ready =>
      rw [← receiveSectionRequired_saturate c s id push small big]
      exact .sectionRequired _ _ _ _ pushBound source ready

theorem sectionRequired_saturate_inDomain (id : Nat) (push : Option Nat) :
    InDomain (.sectionRequired id push (2 ^ 64 - 1)) := by
  show 2 ^ 64 - 1 < 2 ^ 64
  omega

/-- The reader's side of the `sectionPrefix` clause of `InDomain`, first
half: a field section prefix read with a Delta Base limit below 2^64 is in
the domain. Both counts are at most their uses' limits. -/
theorem readPrefix_le (lim : Qpack.Limits) {bytes rest : Bytes} {p : Qpack.Interface.Prefix}
    (h : Qpack.Interface.readPrefix lim bytes = .ok (p, rest)) :
    p.encodedRequired ≤ lim.maxValue .requiredInsertCount ∧ p.delta ≤ lim.maxValue .deltaBase := by
  cases bytes with
  | nil => simp [Qpack.Interface.readPrefix] at h
  | cons b0 r0 =>
    simp only [Qpack.Interface.readPrefix] at h
    cases first : Qpack.readInt lim .requiredInsertCount 8 b0 r0 with
    | error e => rw [first] at h; cases h
    | ok v =>
      obtain ⟨enc, r1⟩ := v
      rw [first] at h
      simp only at h
      cases r1 with
      | nil => cases h
      | cons b1 r2 =>
        simp only at h
        cases second : Qpack.readInt lim .deltaBase 7 b1 r2 with
        | error e => rw [second] at h; cases h
        | ok w =>
          obtain ⟨delta, r⟩ := w
          rw [second] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨readInt_le lim _ (by decide) b0 r0 first, readInt_le lim _ (by decide) b1 r2 second⟩

theorem readPrefix_inDomain (lim : Qpack.Limits) (cap : lim.maxValue .deltaBase < 2 ^ 64)
    {bytes rest : Bytes} {p : Qpack.Interface.Prefix}
    (h : Qpack.Interface.readPrefix lim bytes = .ok (p, rest)) (id : Nat) (push : Option Nat) :
    InDomain (.sectionPrefix id push p) := by
  show p.delta < 2 ^ 64
  have := (readPrefix_le lim h).2
  omega

/-- The reader's side of the `sectionPrefix` clause of `InDomain`, second
half. A Delta Base of 2^64 or more is past a reader whose limit is
2^64 - 1, which RFC 9204 section 4.1.1 permits (it requires 62 bits). RFC
9204 section 7.4 makes such a value a stream error of type
QPACK_DECOMPRESSION_FAILED, which RFC 9114 section 8 lets an endpoint treat
as a connection error; the section reader delivers it as `Sections.fault`,
`.malformed id ⟨.decompression, .connection⟩`, as `fieldInput` does for a
section that does not read. Wherever the spec could take the prefix on a
message row, that input is in the domain and has a core step, to the
connection closed with QPACK_DECOMPRESSION_FAILED. -/
theorem sectionPrefix_overLimit {c : Config} {s s' : Connection} {id : Nat} {push : Option Nat}
    {pfx : Qpack.Interface.Prefix} (step : CoreStep c s (.sectionPrefix id push pfx) s')
    (message : ∀ r, s.streams id = some r → r.kind = .request ∨ ∃ p, r.kind = .push p) :
    InDomain (.malformed id ⟨.decompression, .connection⟩) ∧
      CoreStep c s (.malformed id ⟨.decompression, .connection⟩) (connectionError s .decompression) := by
  refine ⟨trivial, ?_⟩
  cases step with
  | sectionPrefix _ _ _ _ ready =>
    obtain ⟨row, _, found, reading, _⟩ := ready
    have core := CoreStep.malformed (c := c) s id ⟨.decompression, .connection⟩
      ⟨row, found, Or.inr (Or.inr (Or.inr ⟨rfl, message row found⟩))⟩ false ⟨row, found, reading⟩
    simpa [faultResult] using core

theorem fieldInput_inDomain (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (f : Frame) (bytes : Bytes) : InDomain (fieldInput a c s id r f bytes) := by
  unfold fieldInput
  split
  · split <;> trivial
  · trivial

theorem frameInput_inDomain (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (raw : Http3Spec.RawFrame) : InDomain (frameInput a c s id r raw) := by
  unfold frameInput
  split
  · trivial
  · split <;> first | trivial | exact fieldInput_inDomain _ _ _ _ _ _ _

/-- The other side of `InDomain` for decoder instructions: every event the
reference reader delivers is in the domain. A decoder-stream instruction whose
integer is 2^64 or more is not delivered as an instruction: `decoderLimits`
makes it a read failure, which `readNext` delivers as
`.malformed id ⟨.decoderStream, .connection⟩` (`decoder_limits_read`). -/
theorem readNext_inDomain {a : Adapter} {c : Config} {s : Connection} {id : Nat} {bytes rest : Bytes}
    {e : Event} (h : readNext a c s id bytes = .input e rest) : InDomain e := by
  unfold readNext at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        all_goals (repeat' split at h) <;> cases h
        all_goals first
          | trivial
          | exact frameInput_inDomain _ _ _ _ _ _
          | exact decoder_inDomain (decoder_limits_value a (by assumption))
          | exact encoder_limits_value a c (by assumption)

/-- A decoder-stream instruction is delivered only when its integer is below
2^64; a complete instruction with a larger integer is a read failure, which
`readNext` delivers as a connection error of type
QPACK_DECODER_STREAM_ERROR. -/
theorem decoder_limits_read {a : Adapter} {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .decoder)
    {b : UInt8} {bs : Bytes} {failure : Qpack.Fail}
    (failed : Qpack.parseDecoderInstr a.decoderLimits (b :: bs) = .error failure)
    (complete : failure ≠ .truncated) :
    readNext a c s id (b :: bs) = .input (.malformed id ⟨.decoderStream, .connection⟩) [] := by
  cases failure <;> simp_all [readNext]

inductive SetupRefusal where
  | unencodableSettings
  deriving DecidableEq, Repr

/-- Wire-domain admission for trusted setup. Authentication and semantic
configuration evidence still belong to the setup owner. An unencodable local
SETTINGS frame is refused before startup can enqueue it, rather than waiting
for a writer failure after the control stream has already opened. -/
def Engine.initialize {σ : Type} (impl : Engine σ) (config : Config) (negotiated : Negotiated) :
    Except SetupRefusal σ :=
  if SettingsEncodable config.localSettings then .ok (impl.start config negotiated)
  else .error .unencodableSettings

theorem Engine.initialize_accepts {σ : Type} (impl : Engine σ) (config : Config) (negotiated : Negotiated)
    (encoded : ∃ wire, Http3Spec.EncodesFrame (.settings config.localSettings) wire) :
    impl.initialize config negotiated = .ok (impl.start config negotiated) := by
  have ready := (settings_encodable_iff _).2 encoded
  simp [Engine.initialize, ready]

theorem Engine.initialize_valid {σ : Type} (impl : Engine σ) (config : Config) (negotiated : Negotiated)
    (valid : ConfigValid config) : impl.initialize config negotiated = .ok (impl.start config negotiated) :=
  impl.initialize_accepts config negotiated (config_settings_encodable valid)

theorem Engine.initialize_encodable {σ : Type} (impl : Engine σ) (config : Config) (negotiated : Negotiated)
    (state : σ) (started : impl.initialize config negotiated = .ok state) :
    ∃ wire, Http3Spec.EncodesFrame (.settings config.localSettings) wire := by
  unfold Engine.initialize at started
  split at started
  · exact (settings_encodable_iff _).1 (by assumption)
  · cases started

example {σ : Type} (impl : Engine σ) : impl.initialize Examples.config Examples.negotiated =
    .ok (impl.start Examples.config Examples.negotiated) := by
  have ready : SettingsEncodable Examples.config.localSettings = true := by decide +kernel
  simp [Engine.initialize, ready]

example {σ : Type} (impl : Engine σ) :
    impl.initialize { Examples.config with localSettings := [⟨0x21, 0⟩, ⟨6, 2 ^ 62⟩] } Examples.negotiated =
      .error .unencodableSettings := by
  have refused : SettingsEncodable [⟨0x21, 0⟩, ⟨6, 2 ^ 62⟩] = false := by decide +kernel
  simp only [Engine.initialize, refused, Bool.false_eq_true, ite_false]

/-- Commit is reached only after the complete output reservation succeeds.
Neither a blocked peer event nor a busy world call changes engine state. -/
def Engine.submit {σ : Type} (impl : Engine σ) (state : σ) (event : Event) : Except Output.Refusal σ :=
  match impl.prepare state event with
  | none => .error (Output.refusal event none)
  | some plan =>
    if Output.reserve (impl.capacity state) (impl.view state) plan then
      .ok (impl.commit state event)
    else .error (Output.refusal event (some plan))

def Engine.step {σ : Type} (impl : Engine σ) (state : σ) (event : Event) : Option σ :=
  match impl.submit state event with
  | .ok next => some next
  | .error _ => none

def Engine.ready {σ : Type} (impl : Engine σ) (state : σ) (event : Event) : Bool :=
  match impl.prepare state event with
  | none => false
  | some plan => Output.reserve (impl.capacity state) (impl.view state) plan

theorem Engine.step_ready {σ : Type} (impl : Engine σ) (state : σ) (event : Event) :
    (∃ next, impl.step state event = some next) ↔ impl.ready state event = true := by
  unfold Engine.step Engine.submit Engine.ready
  cases impl.prepare state event with
  | none => simp
  | some plan => cases h : Output.reserve (impl.capacity state) (impl.view state) plan <;> simp [h]

def Engine.dispatch {σ : Type} (impl : Engine σ) (config : Config) (state : σ)
    (opportunity : Opportunity) : Option Event :=
  (Http3Engine.dispatch config (impl.view state) opportunity).filter (impl.ready state)

/-- The states reached from a start with a supported `config` and valid
negotiated facts. -/
inductive Engine.Reachable {σ : Type} (impl : Engine σ) (trust : SetupTrust)
    (config : Config) : σ → Prop where
  | start (n : Negotiated) : ConfigValid config → NegotiatedValid config n →
      SetupEvidence trust config n → impl.supports config →
      Engine.Reachable impl trust config (impl.start config n)
  | step {st next : σ} (event : Event) : Engine.Reachable impl trust config st →
      impl.step st event = some next → Engine.Reachable impl trust config next

theorem Engine.initialized_reachable {σ : Type} (impl : Engine σ) (trust : SetupTrust)
    (config : Config) (negotiated : Negotiated) (state : σ)
    (valid : ConfigValid config) (facts : NegotiatedValid config negotiated)
    (source : SetupEvidence trust config negotiated) (supported : impl.supports config)
    (started : impl.initialize config negotiated = .ok state) : impl.Reachable trust config state := by
  rw [impl.initialize_valid config negotiated valid] at started
  cases started
  exact .start negotiated valid facts source supported

/-- The implementation's run over a list of inputs. -/
def Engine.run {σ : Type} (impl : Engine σ) : σ → List Event → Option σ
  | st, [] => some st
  | st, event :: rest => (impl.step st event).bind fun next => impl.run next rest

/-- An implementation whose steps from reachable states are spec steps runs
as the spec's `Run` from every reachable state. -/
theorem run_refines {σ : Type} {impl : Engine σ} {trust : SetupTrust} {config : Config}
    (hstep : ∀ st event next, impl.Reachable trust config st → impl.step st event = some next →
      Step config (impl.view st) event (impl.view next))
    {st final : σ} (hr : impl.Reachable trust config st) {events : List Event}
    (h : impl.run st events = some final) : Run config (impl.view st) events (impl.view final) := by
  induction events generalizing st with
  | nil =>
    simp only [Engine.run, Option.some.injEq] at h
    subst h
    exact .nil _
  | cons event rest ih =>
    simp only [Engine.run] at h
    cases hs : impl.step st event with
    | none => simp [hs] at h
    | some next =>
      simp only [hs, Option.bind_some] at h
      exact .cons _ _ _ _ _ (hstep st event next hr hs) (ih (.step event hr hs) h)

/-! ### Checks

A peer's control stream on the example client: its type octet, then an
empty SETTINGS frame, then a frame still arriving. -/

private def peerControl : Connection :=
  putStream Examples.started 3 { kind := .prefix, isLocal := false, sendingOpen := false }

private def controlOpen : Connection :=
  putStream Examples.started 3 { kind := .control, isLocal := false, sendingOpen := false }

private def keepAll : Policy := ⟨false, false, false, false⟩

private def tinyCodec : Adapter := ⟨{ Qpack.floorLimits with maxStringLength := 0 }, keepAll⟩
private def encoderInput : Connection := putStream Examples.tableSized 3
  { kind := .encoder, isLocal := false, sendingOpen := false }

/-- A private zero-string budget cannot reject an insertion fitting the
advertised table. The decoded table operation still rejects oversized entries. -/
example : readNext tinyCodec Examples.tableConfig encoderInput 3 [0x41, 120, 1, 121] =
    .input (.encoder 3 (.insertLiteral [120] [121])) [] := rfl

example : (receiveEncoder Examples.tableConfig encoderInput 3
    (.insertLiteral [120] [121])).qpack.decoding.size = 34 := by decide +kernel

example : (receiveEncoder Examples.tableConfig encoderInput 3
    (.insertLiteral [120] [121, 122])).closed = true := by decide +kernel

example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config peerControl 3 [0x00, 0x04, 0x00] =
    .input (.prefix 3 0 false) [0x04, 0x00] := rfl

example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config controlOpen 3 [0x04, 0x00, 0x07] =
    .input (.frame 3 (.settings []) false false false) [0x07] := rfl

example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config controlOpen 3 [0x07] = .more := rfl

/-- A truncated frame at a clean end of the control stream is H3_FRAME_ERROR. -/
example : finishInput controlOpen 3 [0x07] = .malformed 3 ⟨.frame, .connection⟩ := by
  simp [finishInput, controlOpen, putStream, Kind.framed]

/-- The control stream header the example client opens is the single octet 0x00. -/
example : StreamBytes 0 (.prefix 2 0) (some (2, [0x00])) :=
  ⟨[0x00], ⟨0, rfl, by decide, by decide⟩, rfl⟩

/-! ### Obligations -/

/-- A concrete fragment exercises the admission calls. Its command domain is
deliberately the two transitions tested here; it is not a complete engine or
a witness of the full engine obligations. -/
noncomputable def admissionExample (capacity : Output.Capacity) : Engine Connection where
  start := initial
  supports _ := True
  capacity := fun _ => capacity
  prepare := fun state event => match event with
    | .data id bytes => (sendData Examples.config state id bytes).map fun _ =>
        { lowerAdded := [.frame id (.data bytes)] }
    | .encoder _ instruction =>
        (applyEncoder Examples.tableConfig.staticTable 34 state.qpack.decoding instruction).map fun _ => {}
    | _ => none
  commit := fun state event => match event with
    | .data id bytes => (sendData Examples.config state id bytes).getD state
    | .encoder id instruction => receiveEncoder Examples.tableConfig state id instruction
    | _ => state
  write := fun _ _ => .unencodable
  drive := fun _ _ _ => none
  view := id

example : ((admissionExample ⟨3, 0, 0, 0, 1, 0⟩).step dataExample (.data 0 [1])).map
    (fun state => state.lower) = some [.frame 0 (.data [1])] := by
  have shared := dataExample_sender [1] (by decide)
  simp [dataStream, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at shared
  simp [Engine.step, Engine.submit, admissionExample, dataExample, sendData,
    Examples.fresh, initial, putStream, MaySendContent, SendingResponse,
    Examples.config, dataStream, shared, VarInt, Http3Spec.varintMax, Wire.Varint.max, emit, Output.reserve, Output.lower, Output.frame,
    Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory,
    Output.deferred, outstandingStorage, Output.applicationItems]

example : (admissionExample ⟨2, 0, 0, 0, 1, 0⟩).step dataExample (.data 0 [1]) = none := by
  have shared := dataExample_sender [1] (by decide)
  simp [dataStream, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at shared
  unfold Engine.step Engine.submit admissionExample
  simp [dataExample, sendData, Examples.fresh, initial, putStream, MaySendContent,
    SendingResponse, Examples.config, dataStream, shared, VarInt, Http3Spec.varintMax, Wire.Varint.max, emit, Output.reserve,
    Output.lower, Output.frame, Output.deferred, outstandingStorage, Output.applicationCharge,
    Output.mandatoryCharge, Output.Mandatory]

example : ((admissionExample ⟨0, 0, 0, 0, 1, 0⟩).run Examples.tableSized
    [.encoder 3 (.insertLiteral [120] [121]), .encoder 3 (.insertLiteral [97] [98])]).map
    (fun state => (state.qpack.decoding.size, state.qpack.decoding.insertCount)) = some (34, 2) := by
  decide +kernel

/-- Transition obligations. StreamingObligations adds the actual incremental
frame, payload, QPACK and DATA calls to this semantic kernel. -/
structure Obligations {σ : Type} (trust : SetupTrust) (impl : Engine σ) : Prop where
  /-- The supported domain is not empty: some valid configuration with
  valid negotiated facts is supported (owner decision 1). Without this an
  engine supporting nothing would have no reachable state and meet every
  other field. The setup evidence is left out because it belongs to the
  trust, not to the engine: these obligations are stated for every trust. -/
  supported : ∃ config n, ConfigValid config ∧ NegotiatedValid config n ∧ impl.supports config
  /-- With a valid configuration and valid negotiated facts it starts in
  `initial`, whether or not the configuration is supported: an unsupported
  start is a state that refuses every input. -/
  start : ∀ config n, ConfigValid config → NegotiatedValid config n →
    SetupEvidence trust config n → impl.view (impl.start config n) = initial config n
  /-- Preview accounts for the actual complete effects, including closure
  fanout. This is an implementation proof about commit, not a caller-supplied
  post-state bound. Storage capacity cannot silently grow at commit. -/
  prepareSound : ∀ config st event plan, ConfigValid config → impl.Reachable trust config st →
    impl.prepare st event = some plan →
    Step config (impl.view st) event (impl.view (impl.commit st event)) ∧
    plan.Realizes (impl.view st) (impl.view (impl.commit st event)) ∧
    impl.capacity (impl.commit st event) = impl.capacity st
  /-- Every semantically permitted input has a preview. Insufficient output
  storage delays commit; it cannot manufacture a protocol error or suppress a
  legal in-capacity QPACK insertion. Stated for inputs in the machine
  domain (`InDomain`). -/
  prepareComplete : ∀ config st event after, ConfigValid config → impl.Reachable trust config st →
    InDomain event → Step config (impl.view st) event after → (impl.prepare st event).isSome = true
  startBounded : ∀ config n, Output.Bounded (impl.capacity (impl.start config n))
    (impl.view (impl.start config n))
  /-- The capacity holds the startup duties, an owed decoder instruction,
  and the field delivery size we advertised
  (`Output.Floor`); `prepareSound` keeps it fixed. `startup_ready` and
  `Output.drained_feedback_fits` show the consequence: the engine does open
  its control stream, and owed QPACK feedback always fits once the mandatory
  queue has drained. -/
  startFloor : ∀ config n, ConfigValid config →
    Output.Floor config (impl.capacity (impl.start config n))
  /-- Every writer input either has an allowed encoding, is a no-byte
  transport operation, or is refused because no encoding exists. Field sections
  use the peer's maximum table capacity. Full driver admission separately proves
  that its pending commands have encodings and legal transport operands. -/
  write : ∀ config st out, ConfigValid config → impl.Reachable trust config st →
    WriteAllowed (impl.view st).peerSettings.table out (impl.write st out)
  /-- Actual decisions discharge the offered service turn. This does not
  authorize fabricating an opportunity or treating network silence as credit. -/
  drive : ∀ config st opportunity, ConfigValid config → impl.Reachable trust config st →
    impl.drive config st opportunity = impl.dispatch config st opportunity

theorem Obligations.settings_writer_encodes {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (state : σ) (id : Nat)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state) :
    impl.write state (.frame id (.settings config.localSettings)) ≠ .unencodable := by
  intro refused
  obtain ⟨wire, encoded⟩ := admitted_settings_encodable valid id (impl.view state).peerSettings.table
  apply writeAllowed_not_refused ⟨some (id, wire), encoded⟩
  simpa only [refused] using ob.write config state (.frame id (.settings config.localSettings)) valid reachable

theorem Obligations.stepSound {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (event : Event) (next : σ)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (taken : impl.step st event = some next) : Step config (impl.view st) event (impl.view next) := by
  unfold Engine.step Engine.submit at taken
  cases prepared : impl.prepare st event with
  | none => simp [prepared] at taken
  | some plan =>
    simp only [prepared] at taken
    by_cases reserved : Output.reserve (impl.capacity st) (impl.view st) plan = true
    · simp only [reserved, ite_true, Option.some.injEq] at taken
      subst next
      exact (ob.prepareSound config st event plan valid reachable prepared).1
    · simp [reserved] at taken

theorem Obligations.section_starts_empty {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (state next : σ) (id : Nat) (frame : Frame)
    (duplicates excess repair : Bool) (sec : Section) (row : Stream)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state)
    (taken : impl.step state (.frame id frame duplicates excess repair) = some next)
    (hasSection : frame.sec = some sec) (found : (impl.view state).streams id = some row) :
    row.pending = [] :=
  section_ready_empty (step_frame_ready (ob.stepSound config state _ next valid reachable taken)) hasSection found

/-- A correct implementation cannot consume another field section behind a
blocked section or retained FIN. The exact same offer remains at the provider;
prepareComplete does not require accepting it into an unbounded pending list. -/
theorem Obligations.blocked_section_pending {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (state : σ) (id : Nat) (frame : Frame)
    (duplicates excess repair : Bool) (sec : Section) (row : Stream)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state)
    (hasSection : frame.sec = some sec) (found : (impl.view state).streams id = some row)
    (blocked : row.pending ≠ []) :
    impl.step state (.frame id frame duplicates excess repair) = none := by
  cases taken : impl.step state (.frame id frame duplicates excess repair) with
  | none => rfl
  | some next => exact False.elim (blocked
      (ob.section_starts_empty config state next id frame duplicates excess repair sec row
        valid reachable taken hasSection found))

theorem Obligations.stepBounded {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (event : Event) (next : σ)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (taken : impl.step st event = some next) : Output.Bounded (impl.capacity next) (impl.view next) := by
  unfold Engine.step Engine.submit at taken
  cases prepared : impl.prepare st event with
  | none => simp [prepared] at taken
  | some plan =>
    simp only [prepared] at taken
    by_cases reserved : Output.reserve (impl.capacity st) (impl.view st) plan = true
    · simp only [reserved, ite_true, Option.some.injEq] at taken
      subst next
      have planCorrect := ob.prepareSound config st event plan valid reachable prepared
      rw [planCorrect.2.2]
      exact Output.reserve_bounded reserved planCorrect.2.1
    · simp [reserved] at taken

theorem Obligations.reachableBounded {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config st) : Output.Bounded (impl.capacity st) (impl.view st) := by
  cases reachable with
  | start n _ _ _ _ => exact ob.startBounded config n
  | step event reachable taken => exact ob.stepBounded config _ event _ valid reachable taken

/-- Driver refinement and the reservation gate discharge a real offered turn.
A decision cannot name an event whose output reservation failed. No future
network or application opportunity is assumed. -/
theorem drive_takes {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) (config : Config) (st : σ) (opportunity : Opportunity)
    (event : Event) (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (chosen : impl.drive config st opportunity = some event) :
    ∃ next, impl.step st event = some next := by
  rw [ob.drive config st opportunity valid reachable] at chosen
  unfold Engine.dispatch at chosen
  cases selected : Http3Engine.dispatch config (impl.view st) opportunity with
  | none => simp [selected] at chosen
  | some selectedEvent =>
    simp only [selected, Option.filter] at chosen
    split at chosen
    · rename_i ready
      cases chosen
      exact (impl.step_ready st event).2 ready
    · cases chosen

/-- An implementation that meets `Obligations` starts in a valid initial
state and runs as the spec's `Run` over every list of inputs it takes. -/
theorem start_run {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl)
    {config : Config} {n : Negotiated} (hc : ConfigValid config) (hn : NegotiatedValid config n)
    (source : SetupEvidence trust config n) (sup : impl.supports config)
    {events : List Event} {final : σ} (h : impl.run (impl.start config n) events = some final) :
    Run config (initial config n) events (impl.view final) := by
  have hr := run_refines (fun st event next hst hs => ob.stepSound config st event next hc hst hs)
    (Engine.Reachable.start n hc hn source sup) h
  rwa [ob.start config n hc hn source] at hr

/-- The first startup step from `initial` has exactly one result: the
control-stream open request. No error alternative or wire choice applies. -/
theorem startup_successor {c : Config} {n : Negotiated} {after : Connection}
    (step : Step c (initial c n) .sendOpportunity after) :
    after = flushFeedback (requestStartup (initial c n)) := by
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ | ⟨_, _, drain, _⟩
  · have core : intermediate = flushFeedback (requestStartup (initial c n)) := by
      cases result with
      | core next valid => cases valid; rfl
      | escalate next id error valid live detected kind =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial] at produced
        subst added
        simp at member
      | errorResponse next id r status fields sec clean valid live detected =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial] at produced
        subst added
        simp at member
      | finalInsteadOfContinue next base response id fields sec body valid continued =>
        cases valid
        simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial] at continued
      | otherOversizedStatus next id r status fields sec added valid found produced oversized =>
        cases valid
        simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial] at produced
        subst added
        simp at oversized
      | cancelAfterReset id r error input => cases input
    subst core
    have same : chosen = flushFeedback (requestStartup (initial c n)) := by
      rcases choices with same | ⟨old, fresh, produced, lengths, pairs, rfl⟩
      · exact same
      · simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial] at produced
        subst old
        match fresh, lengths, pairs with
        | [out], _, pairs =>
          have choice := pairs _ (List.mem_singleton_self _)
          cases choice
          simp [flushFeedback, requestStartup, requestCritical, nextCritical, initial]
    subst same
    simp [closeNotifications, flushFeedback, requestStartup, requestCritical, nextCritical, initial]
  · cases drain

/-- Retiring a stream has exactly one result, with no output effect. -/
theorem retire_successor {c : Config} {s after : Connection} {id : Nat}
    (step : Step c s (.retireStream id) after) : after = retireStream s id := by
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ | ⟨_, _, drain, _⟩
  · have core : intermediate = retireStream s id := by
      cases result with
      | core next valid => cases valid; rfl
      | escalate next _ error valid live detected kind =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [retireStream] at produced
        subst added
        simp at member
      | errorResponse next _ r status fields sec clean valid live detected =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [retireStream] at produced
        subst added
        simp at member
      | finalInsteadOfContinue next base response _ fields sec body valid continued =>
        cases valid
        simp [retireStream] at continued
      | otherOversizedStatus next _ r status fields sec added valid found produced oversized =>
        cases valid
        simp [retireStream] at produced
        subst added
        simp at oversized
      | cancelAfterReset _ r error input => cases input
    subst core
    have same : chosen = retireStream s id := by
      rcases choices with same | ⟨old, fresh, produced, lengths, _, rfl⟩
      · exact same
      · simp [retireStream] at produced
        subst old
        have empty : fresh = [] := List.eq_nil_of_length_eq_zero (by simpa using lengths.symm)
        subst empty
        simp [retireStream]
    subst same
    simp [closeNotifications, retireStream]
  · cases drain

/-- A retirement the reference service turn chooses is always ready: it has
no output effect, so no reservation can fail. The driver cannot withhold it. -/
theorem retire_ready {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {config : Config} {st : σ} {id : Nat}
    (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (live : (impl.view st).closed = false) (current : (impl.view st).restartPending = none)
    (ready : Retirable config (impl.view st) id) :
    impl.ready st (.retireStream id) = true := by
  have legal : Step config (impl.view st) (.retireStream id) (retireStream (impl.view st) id) :=
    Or.inl ⟨live, by simp [InputReady, current], _, _, .core _ (.retireStream _ id ready), .inl rfl,
      by simp [closeNotifications, retireStream]⟩
  have previewed := ob.prepareComplete config _ (.retireStream id) _ valid reachable trivial legal
  unfold Engine.ready
  cases prepared : impl.prepare st (.retireStream id) with
  | none => simp [prepared] at previewed
  | some plan =>
    obtain ⟨step, realizes, _⟩ := ob.prepareSound config _ _ plan valid reachable prepared
    apply (Output.reserve_iff_bounded realizes).2
    rw [retire_successor step]
    exact ob.reachableBounded config st valid reachable

/-- The actual driver retires whatever the reference service turn retires. -/
theorem drive_retires {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {config : Config} {st : σ} {id : Nat}
    (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (chosen : dispatch config (impl.view st) .service = some (.retireStream id)) :
    impl.drive config st .service = some (.retireStream id) := by
  have legal := dispatch_step config (impl.view st) .service _ chosen
  obtain ⟨_, step⟩ := legal
  rcases step with ⟨live, inputReady, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · have current : (impl.view st).restartPending = none := by
      cases restart : (impl.view st).restartPending with
      | none => rfl
      | some _ => simp [InputReady, restart] at inputReady
    have retirable : Retirable config (impl.view st) id := by
      cases result with
      | core next core => cases core; assumption
      | escalate next _ _ core => cases core; assumption
      | errorResponse next _ _ _ _ _ _ core => cases core; assumption
      | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; assumption
      | otherOversizedStatus next _ _ _ _ _ _ core => cases core; assumption
      | cancelAfterReset _ _ _ input => cases input
    rw [ob.drive config st .service valid reachable]
    simp [Engine.dispatch, chosen, retire_ready ob valid reachable live current retirable]
  · cases drain

theorem retirePush_successor {c : Config} {s after : Connection} {push : Nat}
    (step : Step c s (.retirePush push) after) : after = retirePush s push := by
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ | ⟨_, _, drain, _⟩
  · have core : intermediate = retirePush s push := by
      cases result with
      | core next valid => cases valid; rfl
      | escalate next _ error valid live detected kind =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [retirePush] at produced
        subst added
        simp at member
      | errorResponse next _ r status fields sec clean valid live detected =>
        cases valid
        rcases detected with ⟨added, produced, member⟩
        simp [retirePush] at produced
        subst added
        simp at member
      | finalInsteadOfContinue next base response _ fields sec body valid continued =>
        cases valid
        simp [retirePush] at continued
      | otherOversizedStatus next _ r status fields sec added valid found produced oversized =>
        cases valid
        simp [retirePush] at produced
        subst added
        simp at oversized
      | cancelAfterReset _ r error input => cases input
    subst core
    have same : chosen = retirePush s push := by
      rcases choices with same | ⟨old, fresh, produced, lengths, _, rfl⟩
      · exact same
      · simp [retirePush] at produced
        subst old
        have empty : fresh = [] := List.eq_nil_of_length_eq_zero (by simpa using lengths.symm)
        subst empty
        simp [retirePush]
    subst same
    simp [closeNotifications, retirePush]
  · cases drain

theorem retirePush_ready {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {config : Config} {st : σ} {push : Nat}
    (valid : ConfigValid config) (reachable : impl.Reachable trust config st)
    (live : (impl.view st).closed = false) (current : (impl.view st).restartPending = none)
    (ready : PushRetirable config (impl.view st) push) :
    impl.ready st (.retirePush push) = true := by
  have legal : Step config (impl.view st) (.retirePush push) (retirePush (impl.view st) push) :=
    Or.inl ⟨live, by simp [InputReady, current], _, _, .core _ (.retirePush _ push ready), .inl rfl,
      by simp [closeNotifications, retirePush]⟩
  have previewed := ob.prepareComplete config _ (.retirePush push) _ valid reachable trivial legal
  unfold Engine.ready
  cases prepared : impl.prepare st (.retirePush push) with
  | none => simp [prepared] at previewed
  | some plan =>
    obtain ⟨step, realizes, _⟩ := ob.prepareSound config _ _ plan valid reachable prepared
    apply (Output.reserve_iff_bounded realizes).2
    rw [retirePush_successor step]
    exact ob.reachableBounded config st valid reachable

/-- An engine meeting the obligations does open its control stream: from
its start, the startup turn is ready. With capacity ⟨0, 0, 0, 0⟩ this was
false while every old obligation held (RFC 9114 sections 6.2.1 and 7.2.4.2). -/
theorem startup_ready {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {config : Config} {n : Negotiated}
    (hc : ConfigValid config) (hn : NegotiatedValid config n) (source : SetupEvidence trust config n)
    (sup : impl.supports config) :
    impl.ready (impl.start config n) .sendOpportunity = true := by
  have reach : impl.Reachable trust config (impl.start config n) := .start n hc hn source sup
  have startView := ob.start config n hc hn source
  have legal : Step config (impl.view (impl.start config n)) .sendOpportunity
      (flushFeedback (requestStartup (initial config n))) := by
    rw [startView]
    refine Or.inl ⟨rfl, by simp [InputReady, initial], _, _, .core _ (.startup _), Or.inl rfl, ?_⟩
    simp [closeNotifications, flushFeedback, requestStartup, requestCritical, nextCritical, initial]
  have previewed := ob.prepareComplete config _ .sendOpportunity _ hc reach trivial legal
  unfold Engine.ready
  cases prepared : impl.prepare (impl.start config n) .sendOpportunity with
  | none => simp [prepared] at previewed
  | some plan =>
    obtain ⟨step, realizes, _⟩ := ob.prepareSound config _ _ plan hc reach prepared
    rw [startView] at step realizes
    rw [startView]
    apply (Output.reserve_iff_bounded realizes).2
    rw [startup_successor step]
    have floor := (ob.startFloor config n hc).1
    unfold Output.startupCharge at floor
    have bounded := ob.startBounded config n
    rw [startView] at bounded
    rcases bounded with ⟨app, _, up, sections, lowerItems, upperItems⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [Output.applicationCharge, Output.applicationItems, Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.lower,
        Output.deferred, flushFeedback, requestStartup, requestCritical, nextCritical, initial,
        criticalRequest, Critical.ticket, Lower.epochBarrier]
    omega

#print axioms startup_successor
#print axioms startup_ready
#print axioms retire_successor
#print axioms retire_ready
#print axioms drive_retires
#print axioms retireCandidate_decreases
#print axioms retirePushCandidate_decreases
#print axioms retirePush_successor
#print axioms retirePush_ready
#print axioms Output.reserve_iff_bounded
#print axioms Output.drained_feedback_fits
#print axioms Output.request_open_fits
#print axioms Output.advertised_delivery_fits
#print axioms Output.Capacity.withFloor_bounded
#print axioms admitted_headers_encodable
#print axioms admitted_promise_encodable
#print axioms settings_encodable_iff
#print axioms admitted_settings_encodable
#print axioms Engine.initialized_reachable
#print axioms Obligations.settings_writer_encodes
#print axioms Interface.readNext_inDomain
#print axioms Interface.receiveSectionRequired_saturate
#print axioms Interface.sectionRequired_saturate
#print axioms Interface.decoder_limits_read

end Interface

end Http3Engine
