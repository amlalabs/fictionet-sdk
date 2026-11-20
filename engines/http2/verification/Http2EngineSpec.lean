import Std.Tactic
import Std.Data.ExtTreeMap.Lemmas
import Http2EngineSpec.Records
import Http2ProtoSpec
import HpackProtoSpec
import HuffmanProtoSpec
import PrefixIntProtoSpec
import HttpSemantics
import Http2EngineSpec.Framing
import Http2EngineSpec.Hpack
import Http2EngineSpec.HpackSender
import ByteStream.Credit
import Admission.Ids
import Admission.Keyed

namespace Http2Spec


/-! # HTTP/2 endpoint engine from RFC 9113

## MUST and MUST NOT coverage

Names without a prefix are in `Http2Spec`; boundary names are in `Interface`;
names starting `Layers.` are in `Interface.Layers` at the end of this file,
which states the rules for the parts around the engine (TLS, the HPACK coder,
the driver, translation, forwarding, caches, the CONNECT relay).
Single-frame format and HPACK obligations are stated by the imported
`Http2ProtoSpec`, `HpackProtoSpec`, `HuffmanProtoSpec` and `PrefixIntProtoSpec`.
Their opening tables enumerate those obligations. This table covers the
endpoint state, the HTTP mapping and the rules for the surrounding parts.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| §3.4 | Initial SETTINGS is sent first; reject other initial frames and acknowledge the peer's SETTINGS after the preface. | `Start`, `Interface.initial`, `FrameError`, `ApplySettings`, `Interface.MagicRejected` |
| §4.3 | Field blocks are contiguous and completely decompressed, including discarded blocks. | `Assemble`, `Interface.received`, `Interface.baseAdvance`, `Interface.State.processFields` |
| §4.3 | Undecodable field blocks terminate the connection with COMPRESSION_ERROR. | `Interface.baseAdvance`, `Fail` |
| §4.3.1 | Ordered settings reductions update compression contexts before the next block; missing required updates cause COMPRESSION_ERROR. | `Interface.baseAdvance`, `Interface.received`, `Fail`, `Layers.applyTableSizes`, `Layers.decoderAfter`, `Layers.encoderAfter`, `Layers.DecoderReports`, `Layers.EncoderWrites` |
| §5.1 idle | Reject disallowed idle-stream frames and invalid promises with connection PROTOCOL_ERROR. | `Transition`, `FrameError` |
| §5.1 reserved local | Send only HEADERS, RST_STREAM or PRIORITY; reject received frames other than RST_STREAM, PRIORITY or WINDOW_UPDATE. | `Transition`, `FrameError` |
| §5.1 reserved remote | Send only RST_STREAM, WINDOW_UPDATE or PRIORITY; reject received frames other than HEADERS, RST_STREAM or PRIORITY. | `Transition`, `FrameError` |
| §5.1 half closed remote | Disallowed received frames cause stream STREAM_CLOSED. | `Transition`, `ClosedPermitted`, `FrameError` |
| §5.1 closed | Do not send further stream frames except RFC exceptions; process racing frames affecting compression or connection flow control. | `Transition`, `ClosedPermitted`, `Ignored`, `DiscardData`, `Interface.baseAdvance` |
| §5.1, §5.1.1, §5.4.2 | Reclaim completed stream records after draining work and establishing that the peer saw the close; retain identifier high-water marks and late-frame rules. | `Interface.retirable`, `Interface.retire` |
| §5.1.1 | Client identifiers are odd, server identifiers even; new identifiers strictly increase; unexpected identifiers cause connection PROTOCOL_ERROR. | `Local`, `Fresh`, `Establish`, `FrameError` |
| §5.1.2 | Do not exceed the peer's concurrent-stream limit; excess received HEADERS cause stream PROTOCOL_ERROR or REFUSED_STREAM. | `ActiveCount`, `Room`, `ReceiveRoom`, `FrameError`, `Choice` |
| §5.2.1 | Respect receiver flow-control limits. | `DataAllowed`, `FrameError` |
| §5.4 | Report detected connection errors. | `FrameError`, `HandleFrame`, `Fail`, `Interface.advance` |
| §5.4.1 | Close transport after sending GOAWAY for an error. | `Fail`, `Interface.transmission`, `Interface.advance` |
| §5.4.2 | Continue processing racing frames after sending RST_STREAM. | `ClosedPermitted`, `HandleFrame`, `DiscardData`, `Interface.baseAdvance` |
| §5.4.2 | Never respond to RST_STREAM with RST_STREAM. | `HandleFrame`, `Reset` |
| §5.5 | Discard unknown values and frames; an unknown frame interrupting a field block causes connection PROTOCOL_ERROR. | `FrameError`, `HandleFrame`, `ApplySettings` |
| §6.1 | Reject DATA on an invalid state with stream STREAM_CLOSED and account content and padding. | `Transition`, `FrameError`, `DebitConnection`, `ReceiveDebit` |
| §6.2, §6.6, §6.10 | Require same-stream CONTINUATION until END_HEADERS; reject interruptions with connection PROTOCOL_ERROR. | `Assemble`, `FrameError`, `Interface.baseAdvance` |
| §6.4 | Do not send further stream frames after receiving RST_STREAM; tolerate frames racing with a sent reset. | `Reset`, `Transition`, `ClosedPermitted` |
| §6.4 | Do not send idle-stream RST_STREAM; receipt on idle causes connection PROTOCOL_ERROR. | `Transition`, `FrameError` |
| §6.5 | Both endpoints send SETTINGS initially and support all defined parameters. | `Start`, `Interface.initial`, `ApplySettings`, `Interface.settingValue` |
| §6.5.2 | Do not push when peer push is disabled; after disabling is acknowledged reject received push with connection PROTOCOL_ERROR. | `FrameError`, `ReceiveAck` |
| §6.5.2 | Reject ENABLE_PUSH outside zero and one; servers never advertise one and clients reject one from servers. | `ApplySettings`, `Entries`, `Interface.advertised` |
| §6.5.2 | Reject INITIAL_WINDOW_SIZE above 2147483647 with connection FLOW_CONTROL_ERROR. | `ApplySettings`, `SettingsAllowed` |
| §6.5.2 | Advertise MAX_FRAME_SIZE only within 16384 through 16777215; reject other values with connection PROTOCOL_ERROR. | `Settings.Valid`, `ApplySettings`, `Interface.advertised` |
| §6.5.2 | Ignore unknown setting identifiers. | `ApplySettings`, `Interface.settingValue` |
| §6.5.3 | Process non-ACK settings promptly in wire order, ignore unknown entries and immediately emit ACK after processing. | `ApplySettings`, `HandleFrame`, `Interface.enqueue` |
| §6.6 | Promises use a fresh idle server stream and a peer-initiated open or half-closed remote parent. | `Fresh`, `FrameError`, `Transition` |
| §6.6 | A promise on an invalid receiving parent or with an illegal identifier causes connection PROTOCOL_ERROR; preserve reset-race processing. | `FrameError`, `ClosedPermitted`, `Assemble` |
| §6.7 | Answer non-ACK PING with ACK and identical data; set ACK on replies and do not reply to ACK. | `HandleFrame`, `Interface.transmission` |
| §6.8 | Open no new streams after receiving GOAWAY. | `FrameError` |
| §6.8 | Never increase sent GOAWAY Last-Stream-ID. | `GoawayAllowed`, `GoawayLast`, `Shutdown` |
| §6.8 | Process discarded compressed fields and count discarded DATA against connection flow control. | `Ignored`, `DiscardData`, `Interface.baseAdvance` |
| §6.9 | Process non-flow-controlled frames independently of flow-control windows. | `FrameError`, `HandleFrame` |
| §6.9 | Zero WINDOW_UPDATE is stream PROTOCOL_ERROR or connection PROTOCOL_ERROR on stream zero. | `WindowError`, `HandleFrame` |
| §6.9 | Do not reject WINDOW_UPDATE merely because a stream is half closed remote or closed. | `Transition`, `HandleFrame` |
| §6.9 | Account flow-controlled frames against connection credit even on errored streams. | `DebitConnection`, `DiscardData`, `HandleFrame` |
| §6.9.1 | Send no DATA larger than either window; never exceed the maximum window; overflow causes FLOW_CONTROL_ERROR of the corresponding scope. | `DataAllowed`, `WindowError`, `HandleFrame` |
| §6.9.2 | Adjust maintained stream windows by initial-window delta; retain negative values and block new DATA until permitted. | `SettingsWindow`, `LocalWindow`, `DataAllowed` |
| §6.9.2 | A setting change overflowing a stream window causes connection FLOW_CONTROL_ERROR. | `SettingsAllowed`, `ApplySettings` |
| §6.9.3 | Accept DATA in flight when the receive window was reduced. | `ReceiveWindow`, `PeakOf`, `Projected` |
| §7 | Unknown error codes cause no special behavior. | `ErrorCode.unknown`, `HandleFrame` |
| §8.1 | No other frames may interrupt HEADERS and its CONTINUATION frames. | `Assemble`, `FrameError` |
| §8.1 | Trailers contain no pseudo-fields; receiving them is malformed. | `Interface.classify`, `SequenceAllowed` |
| §8.1 | After the opening request HEADERS or final response HEADERS, receiving HEADERS without END_STREAM MUST make the request or response malformed. | `SequenceAllowed`, `FrameError` |
| §8.1 | END_STREAM before a final response is malformed. | `FrameError`, `SequenceAllowed` |
| §8.1 | Do not discard a complete response on NO_ERROR RST_STREAM. | `Reset`, `Interface.notice` |
| §8.1.1 | Never accept malformed responses or forward malformed messages; detected malformation causes stream PROTOCOL_ERROR. | `Interface.classify`, `FrameError`, `HandleFrame`, `Interface.notice`, `Layers.Forwardable`, `Layers.malformedError` |
| §8.2 | Construct only lowercase field names. | `Interface.fieldValid`, `Interface.classify` |
| §8.2.1 | Reject forbidden name bytes, uppercase names, extra colons, NUL/CR/LF in values and leading/trailing SP/HTAB. | `Interface.fieldValid`, `Interface.classify` |
| §8.2.1 | Invalid fields are malformed and are not forwarded. | `Interface.classify`, `Interface.notice`, `Layers.Forwardable` |
| §8.2.2 | Generate no connection-specific fields; receipt is malformed; TE is request-only and contains only trailers. | `Interface.classify` |
| §8.2.3 | Join split Cookie fields with semicolon-space before non-HTTP/2 delivery. | `Interface.applicationFields`, `Interface.notice`, `Interface.baseAdvance` trailer delivery |
| §8.3 | Use only defined pseudo-fields in their defined request/response context, never in trailers; violations are malformed. | `Interface.classify`, `Interface.ordered` |
| §8.3 | Pseudo-fields precede ordinary fields and never repeat; violations are malformed. | `Interface.ordered`, `Interface.classify` |
| §8.3.1 | Do not generate Host disagreeing with authority; authority contains no userinfo. | `Interface.classify`, `Interface.originKey` |
| §8.3.1 | HTTP and HTTPS paths are nonempty, use slash for empty paths, and asterisk only for OPTIONS. | `Interface.classify` |
| §8.3.1 | Every request has exactly one valid method, scheme and path except CONNECT. | `Interface.one`, `Interface.classify` |
| §8.3.2 | Every response includes a status pseudo-field. | `Interface.classify` |
| §8.4 | Pushed requests are safe and cacheable and indicate no content; unsafe/noncacheable/content-bearing promises reset the promised stream with PROTOCOL_ERROR. | `Interface.validPromise`, `FrameError` |
| §8.4 | A promise contains authority; unauthorized push causes stream PROTOCOL_ERROR. | `Interface.validPromise`, `Interface.originKey`, `Interface.baseAdvance` |
| §8.4 | Servers reject any received PUSH_PROMISE with connection PROTOCOL_ERROR. | `FrameError` |
| §8.4.1 | Promises contain a valid complete request and safe method; unsafe methods cause promised-stream PROTOCOL_ERROR. | `Interface.classify`, `Interface.validPromise`, `FrameError` |
| §8.4.1 | Clients never send PUSH_PROMISE. | `FrameError` |
| §6.6, §8.4.1 | Send PUSH_PROMISE only on an associated client-initiated stream that is open or half-closed remote with respect to the server. | `FrameError`, `Transition` |
| §5.1, §8.4.2 | Initial pushed response HEADERS may be sent on the promised reserved local stream, transitioning it to half-closed remote, or closed with END_STREAM. | `HeadersTransition`, `Transition`, `Finish` |
| §8.5 | CONNECT omits scheme and path. | `Interface.classify`, `Interface.connectAuthorityValid` |
| §8.5 | Connected streams prohibit frames other than DATA, RST_STREAM, WINDOW_UPDATE and PRIORITY and treat forbidden frames as stream PROTOCOL_ERROR. | `FrameError` |
| §8.5 | A proxy sends TCP RST for a tunnel stream error or HTTP/2 connection error. | `Fail`, `Reset`, `TransportLost`, `Interface.notice`, `Layers.TunnelResetsSent` |
| §8.7 | Never mark application-processed streams unprocessed, use REFUSED_STREAM for them, or send GOAWAY below them. | `FrameError`, `GoawayAllowed`, `LastProcessed`, `Shutdown` |
| §3.2 | Clients never offer, and servers never select, "h2c" in TLS. | `Layers.ClientOffer`, `Layers.ServerSelection` |
| §3.2, §3.3 | HTTP/2 over TLS is selected by ALPN "h2"; both endpoints send a connection preface once TLS completes, or at once with prior knowledge. | `Layers.TlsCarries`, `Layers.PrefaceOctets`, `Interface.initial` |
| §4.1, §4.2, §6 | Reserved bits, flags, padding, payload layouts, frame lengths, stream-zero checks and their error scopes. | `Http2.parseHeader`, `Http2.decodeBody`, `Http2.structuralViolations`, `Http2.padViolations`, `Http2.streamIdViolations`, `Http2.sizeViolation`, `Http2.encode` |
| §4.3, §10.5.1 | Decompress every completed field block, discarded ones included, unless the connection is closed; a decoding error is connection COMPRESSION_ERROR. | `Layers.DecoderReports`, `Interface.receive`, `Interface.missing_decoded_block_fails_compression` |
| §5.2.2 | Read and process frames from the TCP receive buffer as soon as data is available. | `Layers.PromptRead`, `Layers.PromptReads`, `Layers.stillWaiting`, `Layers.promptReads_write_shrinks` |
| §5.5 | An extension that changes existing elements or state is negotiated before use; a negotiating setting's initial value leaves it disabled. | `Layers.ExtensionUsable`, `Layers.ExtensionDefined` |
| §6.8 | Persistently stored GOAWAY debug data is safeguarded from unauthorized access. | `Layers.DebugDataProtected` |
| §8.2.2 | An intermediary translating HTTP/1.x to HTTP/2 removes connection-specific fields. | `Layers.FromHttp1`, `Layers.connectionSpecific` |
| §8.3.1 | A recipient never uses Host to determine the target URI when ":authority" is present. | `Layers.targetAuthority` |
| §8.3.1 | A client generating a request directly, or an intermediary forwarding one over HTTP/2, sends ":authority" exactly when the target has authority information. | `Layers.AuthorityConveyed` |
| §8.3.1 | A server other than an origin server compares Host and ":authority" after scheme-based normalization. | `Interface.originKey`, `Interface.classify` |
| §8.3.1 | An intermediary generating Host uses the ":authority" value, replacing any other Host, unless it changes the request target. | `Layers.HostFromAuthority` |
| §8.4 | A pushed response that is not cacheable is never stored by an HTTP cache. | `Layers.PushStorable` |
| §8.4, §10.4 | A pushed response for which the server is not authoritative is never used or cached. | `Interface.validPromise`, `Interface.receive`, `Layers.PushStorable`, `Layers.AuthoritiesChecked` |
| §9.1.1 | On a reused connection, the server certificate passes the checks for a new TLS connection to the host in the URI. | `Layers.ReuseAllowed`, `Layers.AuthoritiesChecked` |
| §9.2 | TLS 1.2 or later; SNI is supported; a client sends server_name for a domain name unless another mechanism indicates the host. | `Layers.TlsCarries`, `Layers.Supports`, `Layers.ClientServerName` |
| §9.2.1 | TLS 1.2 compression and renegotiation are disabled; a renegotiation is connection PROTOCOL_ERROR unless it precedes the preface. | `Layers.TlsCarries`, `Layers.tlsReceived`, `Layers.tlsMaySend` |
| §9.2.1 | Over TLS 1.2, support DHE of at least 2048 bits for DHE suites and ECDHE of at least 224 bits for ECDHE suites; a client accepts DHE up to 4096 bits. | `Layers.Supports`, `Layers.dheSuite`, `Layers.ecdheSuite` |
| §9.2.2 | Never generate INADEQUATE_SECURITY for a cipher suite that is not prohibited; a TLS 1.2 deployment supports TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 with P-256. | `Layers.SecurityErrorAllowed`, `Layers.securityInadequate`, `Layers.prohibitedSuites`, `Layers.Supports` |
| §9.2.3 | A server sends no post-handshake CertificateRequest; a client treats one as connection PROTOCOL_ERROR. | `Layers.tlsMaySend`, `Layers.tlsReceived` |
| §10.3 | An intermediary validates fields under §8.2 before translating a message, and removes or replaces fields that require removal before forwarding. | `Layers.Forwardable`, `Layers.carriedFrom`, `Layers.connectionSpecific` |
| §10.4 | A server shared by tenants keeps tenants from pushing resources they have no authority over. | `Layers.TenantPush` |
| §10.6 | On a secure channel, confidential and attacker-controlled content never share a compression dictionary; content of unknown source is not compressed; no generic stream compression is used. | `Layers.CompressionAllowed`, `Layers.TlsCarries` |
| §6.6, §6.8 | A PUSH_PROMISE received after our GOAWAY is still checked for its associated stream's state and its promised identifier, and still uses up that identifier. | `Ignored`, `FrameError`, `AcceptFrame` |
| §6.9 | A zero WINDOW_UPDATE increment on a closed stream is a stream PROTOCOL_ERROR, unless a RST_STREAM was already sent or received on it. | `FrameError`, `HandleFrame`, `Stream.resetReceived` |
| §8.3.1 | A request whose Host differs from ":authority" is malformed and is never generated, CONNECT included. | `Interface.classify` |
| RFC 7541 §6.2.3, §7.1.3 | A forwarded field that was received with the never-indexed literal is encoded with the never-indexed literal. | `Layers.NeverIndexedForwarded` |
| §8.4.1 (SHOULD) | A server sends PUSH_PROMISE before any frame that references the promised response. | `Layers.PromiseBeforeReference` |
| §8.4.2 (SHOULD NOT) | A client that accepted a push issues no request for the promised response until the promised stream has closed. | `Layers.RequestAwaitsPush` |
| §9.1 (SHOULD NOT) | A client opens at most one connection to a host and port pair with one configuration, replacements excepted. | `Layers.ConnectionsDistinct` |
| §10.7 (SHOULD) | An intermediary retains the padding of DATA frames it forwards, unless it changes the amount to improve the protection. | `Layers.DataPaddingRetained` |
| RFC 9113 and RFC 7541 | The engine refines the connection-level protocol specification `Http2.Conn`, and the two statements of HPACK decoding agree. | `Http2EngineSpec/ProtocolRefinement.lean`: `Http2Spec.Refinement.RefinesProtocol`, `Http2Spec.Refinement.HpackDecodersAgree` |

## INTERFACE

The public engine is `Interface.State`, `Interface.Input`,
`Interface.advance` and `Interface.Step` at the end of this file.
`Interface.Engine` is the API an implementation offers: its configuration,
inputs, and outputs (the transport octets, the application's notices, the
completed field blocks and the settings timer). `Interface.Obligations`, the
last structure in the file, states in Lean what an implementation of the
engine proves; the theorems after it follow from it.
Inputs are decoded protocol `Http2.Frame` values with the HPACK-decoded
`Hpack.Field` list at the end of each field block; application header
sections, DATA, push requests, resets, PING, SETTINGS and window grants;
transport loss and CONNECT TCP results; and a tick advancing milliseconds.
Outputs are FIFO wire obligations, application events and completed
field-block reports. Drains remove one queued output. Wire obligations use normalized
internal labels and are encoded as the corresponding protocol frame while
retaining the original content and fields. Complete outbound field blocks
are atomic: an encoder may fragment them into HEADERS/PUSH_PROMISE followed
by CONTINUATION, but cannot interleave another frame.

Below the engine are a reliable ordered TCP transport, the HTTP/2 frame
codec, and one HPACK encoder and decoder context per connection. The codec
reports actual framing errors with their required scope. HPACK must decode
every received block, even on discarded streams; compression failures and
missing mandatory table-size updates terminate the connection. Ordered
SETTINGS hooks update both contexts. Above the engine, the HTTP/URI layer
provides routing and certificate/proxy authority information, retains the
octets referenced by content positions, and handles HTTP semantics outside
this transport mapping. A proxy supporting CONNECT supplies the outbound TCP
connection and relays the tunnel data, FIN and RST indications.

The earlier `Http2Spec.Step` is an internal normalized transition kernel.
Its classified labels are not public inputs; the typed boundary derives
them from actual decoded fields and stored request/response state.

## Scope and layer contracts

The duties the paragraphs below give to other parts are stated as predicates
in `Interface.Layers`; the table above names each one.

This endpoint covers sections 3.4, 4.3, 4.3.1, 5, 6, 7 and the stateful
HTTP mapping in section 8, including CONNECT and server push. RFC MUSTs are
guards or fixed results. SHOULDs are required at this boundary or are
explicit driver obligations. RFC MAYs are receiver choices or enabled
optional inputs; they are never evidence supplied by a caller that a rule
does not apply. Flow-control/window algorithms, application scheduling and
resource budgets are endpoint configuration choices. Neither peer progress
nor application consumption is assumed without the stated fairness premise.

Single-frame syntax, reserved bits, flags, padding bytes and frame lengths
belong to `protocols/http2/verification/spec/Http2ProtoSpec.lean`; HPACK bytes and
table updates belong to `protocols/hpack/verification/spec/HpackProtoSpec.lean`.
The engine specifies contiguity, state-dependent rejection, window
accounting, ordered settings application and acknowledgment, compression
context update hooks, message sequencing and content-length across DATA.
The boundary types import their protocol definitions.
`Message`, `Fields` and the classified `Setting` are internal transition
labels; `Interface.Frame`, `Interface.Priority`, `Interface.Setting` and
`Interface.Field` correspond to the protocol types of those names.

The client magic string and HTTP/2 selection (sections 3.1 through 3.3) are
transport/codec responsibilities: the magic precedes the client's SETTINGS,
and invalid magic reports PROTOCOL_ERROR. TLS version, SNI, ciphers,
renegotiation and post-handshake authentication requirements (section 9.2)
are transport obligations; prohibited TLS events report connection
PROTOCOL_ERROR. Origin authentication and connection pooling/reuse
(sections 9.1 and 9.1.1) require DNS, TLS and knowledge of other connections
and therefore belong to the connection manager. It must check authority
before reuse and avoid duplicate host/port/configuration connections except
for the replacements and distinct identities section 9.1 permits
(`Layers.ConnectionsDistinct`).
This single-connection endpoint cannot decide those cross-connection facts.

URI grammar and authority normalization, safe/cacheable method knowledge,
HTTP cache storage, proxy translation and tenant authorization are HTTP
layer obligations (sections 8.2, 8.3.1, 8.4, 9.1.1 and 10). They are not
excluded endpoint behaviors: the typed boundary checks the decoded field
rules it can determine, passes the fields and rejects invalid push origins;
the integrator must additionally apply HTTP semantics to those actual
fields. New extension semantics require prior negotiation under section 5.5;
this base-RFC endpoint discards unsupported frame types except inside a field
block or on an established CONNECT tunnel. Opaque extension frames may be
sent without changing base-RFC state; a negotiated extension that changes
existing elements needs its additional specification. CONNECT is in scope.

Queues must be serviced promptly, independently of application reads
(section 5.2.2). PING and SETTINGS replies are enqueued in the same atomic
receive step and ahead of newly requested sends. A driver must prioritize
PING replies before admitting further ordinary traffic, preserving already
committed transport order and any active field block. SETTINGS ACK is
committed immediately after processing its entries.
Time is monotonic milliseconds. The RTT estimate is supplied by transport
measurement and the configurable SETTINGS processing allowance is additional
to RTT, rather than treating an unmeasured timeout as proof of peer failure.
-/

/- RFC 9113 section 5.1, Figure 2, and section 7 (REFUSED_STREAM). -/
inductive State where
  | idle | reservedLocal | reservedRemote | opened
  | halfClosedLocal | halfClosedRemote | closed | refused
  deriving DecidableEq, Repr

/- RFC 9113 sections 2.2 and 5.1. Directions are relative to this endpoint. -/
inductive Direction where
  | send | receive
  deriving DecidableEq, Repr

/- RFC 9113 section 2.2. -/
abbrev Role := Http2.Role

/- RFC 9113 section 7. Only errors used by the typed engine are classified;
   unknown wire error codes retain their value and have no special behavior. -/
abbrev ErrorCode := Http2.ErrorCode

/- RFC 9113 section 6.5.2. One SETTINGS entry with its value as sent.
   Unknown identifiers are carried and ignored. -/
inductive Setting where
  | headerTableSize (v : Nat) | enablePush (v : Nat) | maxConcurrentStreams (v : Nat)
  | initialWindowSize (v : Nat) | maxFrameSize (v : Nat) | maxHeaderListSize (v : Nat)
  | unknown (id v : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 section 6.5.2. The values one endpoint has set; the defaults
   are the initial values. None is the initial unlimited value. -/
structure Settings where
  headerTableSize : Nat := Http2.defaultHeaderTableSize
  enablePush : Bool := true
  maxConcurrentStreams : Option Nat := none
  initialWindowSize : Nat := Http2.defaultWindow
  maxFrameSize : Nat := Http2.minMaxFrameSize
  maxHeaderListSize : Option Nat := none
  deriving DecidableEq, Repr

/- RFC 9113 sections 4.3, 6.10, 8.1, 8.1.1 and 8.4.1. How a HEADERS,
   PUSH_PROMISE or CONTINUATION frame ends a field block: END_HEADERS clear
   (more), set on a valid block (done), set on a block that decodes to an
   informational (1xx) response head with a status, or set on a block that
   is malformed (8.1.1); for PUSH_PROMISE, a block that is not "a valid and
   complete set of request header fields" with a safe method (8.4.1).
   sized is a valid header section (8.1) with a content-length field of the
   given value, for a message that can have content: "A request or response
   is also malformed if the value of a content-length header field does not
   equal the sum of the DATA frame payload lengths that form the content,
   unless the message is defined as having no content. For example, 204 or
   304 responses contain no content, as does the response to a HEAD
   request" (8.1.1). A block without content-length, or for a message
   defined as having no content, is done: no length check applies. -/
inductive Fields where
  | more | done | informational (status : Nat) | malformed | sized (length : Nat)
  | request (head connect : Bool) (length : Option Nat)
  | response (status : Nat) (length : Option Nat)
  | trailers (hasPseudoHeader : Bool)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.3.2, 6.1 through 6.4, 6.6, 6.9 and 6.10. headers and
   pushPromise are complete valid field blocks, as processed and as sent.
   headersFrame and pushPromiseFrame are received frames as decoded, with
   how their field block ends; CONTINUATION frames complete a block.
   HEADERS and PRIORITY carry the deprecated dependency, which is ignored
   (section 5.3.2), as are weight and exclusivity.
   interim is a complete HEADERS frame without END_STREAM carrying an
   informational (1xx) response head with its status (8.1): "a server MAY
   send any number of interim responses before the HEADERS frame
   containing a final response". unknown is a frame of a type this
   endpoint does not know (5.5). -/
inductive Message where
  | headers (endStream : Bool)
  | interim (status : Nat)
  | unknown (type : Nat)
  | headersFrame (endStream : Bool) (depends : Option Nat) (fields : Fields)
  | pushPromiseFrame (promised : Nat) (fields : Fields)
  | continuation (fields : Fields)
  | data (bytes padding : Nat) (endStream : Bool)
  | pushPromise (promised : Nat)
  | reset (error : ErrorCode)
  | priority (depends : Nat)
  | windowUpdate (more : Nat)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | ping (data : Nat) | pingAck (data : Nat)
  | settings (entries : List Setting) | settingsAck
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4, 6.1, 6.6 and 8.1. Application notifications.
   Lengths describe delivered content; padding is never delivered. -/
inductive FieldRejection where
  | malformed | ignoredAfterGoaway | compressionError | resourceLimit
  deriving DecidableEq, Repr

inductive Event where
  | request (stream : Nat) | opened (stream : Nat)
  | promised (stream parent : Nat) | response (stream : Nat)
  | informational (stream status : Nat)
  | data (stream bytes : Nat) | endStream (stream : Nat)
  | reset (stream : Nat) (error : ErrorCode) | closed (stream : Nat)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | pingAck (data : Nat)
  | settings (localSettings peerSettings : Settings)
  | error (error : ErrorCode)
  | trailers (stream : Nat)
  | encoderSettings (entries : List Setting)
  | decoderSettings (entries : List Setting)
  | transportLost (uncertainStreams : List Nat)
  | malformed (stream octets : Nat) (reason : FieldRejection)
  | tunnelData (stream bytes : Nat) | tunnelFin (stream : Nat)
  | tunnelReset (stream : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4.1 and 6.8. Transport closure is an obligation of
   the driver after an error GOAWAY, whose last identifier is mandatory. -/
inductive Wire where
  | frame (stream : Nat) (message : Message)
  | goaway (lastStream : Nat) (error : ErrorCode)
  | closeTransport
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1 and 5.4.2. Compression processing remains required
   even when a closed stream's field block is discarded. -/
structure Output where
  wire : List Wire := []
  events : List Event := []
  processFields : Bool := false
  deriving DecidableEq, Repr

/- RFC 9113 section 5.1. A refused stream is already RFC-closed. -/
def RfcState : State → State
  | .refused => .closed
  | s => s

/- RFC 9113 section 5.1.2. Reserved streams do not count toward concurrency. -/
def Active (s : State) : Bool :=
  s == .opened || s == .halfClosedLocal || s == .halfClosedRemote

/- RFC 9113 section 5.1. END_STREAM is processed after HEADERS opens a stream. -/
def Finish (s : State) (d : Direction) (flag : Bool) : State :=
  if flag then
    match s, d with
    | .opened, .send => .halfClosedLocal
    | .opened, .receive => .halfClosedRemote
    | .halfClosedLocal, .receive | .halfClosedRemote, .send => .closed
    | _, _ => s
  else s

/- RFC 9113 sections 5.1 and 5.4. Illegal sends are blocked locally, while
   illegal receives cause a stream or connection error with the required scope. -/
inductive Outcome where
  | accept (state : State)
  | blocked
  | streamError (error : ErrorCode)
  | connectionError (error : ErrorCode)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1, 5.4 and 6.6. PUSH_PROMISE has a connection error
   for an invalid parent state, including half-closed (remote) on receipt. -/
def Forbidden (s : State) (d : Direction) (promise : Bool := false) : Outcome :=
  match d with
  | .send => .blocked
  | .receive =>
    if promise then .connectionError .protocolError
    else if s == .halfClosedRemote then .streamError .streamClosed
    else .connectionError .protocolError

/- RFC 9113 sections 5.1 and 8.1. HEADERS, including an interim response
   head, which never carries END_STREAM. -/
def HeadersTransition (s : State) (d : Direction) (flag : Bool) : Outcome :=
  match s, d with
  | .idle, _ => .accept (Finish .opened d flag)
  | .reservedLocal, .send => .accept (Finish .halfClosedRemote d flag)
  | .reservedRemote, .receive => .accept (Finish .halfClosedLocal d flag)
  | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send =>
    .accept (Finish s d flag)
  | .closed, .receive => .accept .closed
  | _, _ => Forbidden s d

/- RFC 9113 sections 5.1, 6.3, 6.4 and 6.6. This covers every state and
   typed frame in both directions. A received frame on a closed stream is
   accepted here as closed; what the receiver then does with it, among the
   behaviors 5.1, 5.4.2, 6.1 and 6.6 permit, is ClosedPermitted's choice. A
   HEADERS that tries to open a skipped identifier is not a closed-stream
   frame: it is the 5.1.1 error, checked by FrameError on the stored state.
   Reservation of the promised stream is checked separately by FrameError. -/
def Transition (state : State) (d : Direction) (m : Message) : Outcome :=
  let s := RfcState state
  match m with
  | .interim _ => HeadersTransition s d false
  | .headers flag => HeadersTransition s d flag
  | .priority _ => .accept s
  | .reset _ =>
    if s == .idle then Forbidden s d
    else if s == .closed && d == .send then .blocked
    else .accept .closed
  | .windowUpdate _ =>
    if s == .idle || (s == .reservedLocal && d == .send) ||
        (s == .reservedRemote && d == .receive) then Forbidden s d
    else if s == .closed && d == .send then .blocked
    else .accept s
  | .data _ _ flag =>
    match s, d with
    | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send =>
      .accept (Finish s d flag)
    | .closed, .receive => .accept .closed
    | _, _ => Forbidden s d
  | .pushPromise _ =>
    match s, d with
    | .opened, _ | .halfClosedLocal, .receive | .halfClosedRemote, .send => .accept s
    | .closed, .receive => .accept .closed
    | _, _ => Forbidden s d true
  | .goaway _ _ | .ping _ | .pingAck _ | .settings _ | .settingsAck | .unknown _
  | .headersFrame _ _ _ | .pushPromiseFrame _ _ | .continuation _ => Forbidden s d true

/- RFC 9113 sections 5.1.1 and 6.9. The identifier and window share this bound. -/
abbrev MaxWindow := Http2.maxWindow

/- RFC 9113 sections 5.2.1 and 6.9.2. -/
abbrev InitialWindow := Http2.defaultWindow

/- RFC 9113 section 10.5. The engine's bounds: PINGs of ours outstanding,
   and SETTINGS of ours waiting for an ACK. -/
def PingLimit : Nat := 8
def SettingsLimit : Nat := 4

/- RFC 9113 sections 6.7 and 10.5. The newest PingLimit outstanding PINGs;
   an older one is forgotten, and its late ACK matches nothing. This is
   core's bounded recent suffix, `Admission.keepRecent`. -/
def Recent (pings : List Nat) : List Nat := Admission.keepRecent PingLimit pings

/- RFC 9113 section 5.1.1. Zero is reserved for connection control. -/
def ValidId (id : Nat) : Prop := 0 < id ∧ id ≤ MaxWindow

/- RFC 9113 section 8.1. Initial HEADERS here means request or final
   response HEADERS; informational heads leave the phase initial. -/
inductive Phase where
  | initial | body | ended
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1, 5.2 and 8.1. Counters identify content positions,
   not wire sequence numbers. Reset preserves counters for run specifications.
   owed is receive credit consumed (padding on receipt, content on delivery)
   and not yet given back by a WINDOW_UPDATE we sent (5.2.2, 6.9.1). -/
structure Stream where
  state : State := .idle
  sendWindow : Int := InitialWindow
  /-- RFC 9113 section 6.9.2: once a SETTINGS delta makes the window
      negative, only a WINDOW_UPDATE leaving it positive releases DATA. -/
  sendAwaitsPositive : Bool := false
  recvWindow : Int := InitialWindow
  owed : Nat := 0
  sendPhase : Phase := .initial
  recvPhase : Phase := .initial
  received : Nat := 0
  delivered : Nat := 0
  requested : Bool := false
  responded : Bool := false
  failed : Bool := false
  endDelivered : Bool := false
  closedDelivered : Bool := false
  /- RFC 9113 sections 5.1 and 5.4.2: we sent RST_STREAM on this stream,
     so "The peer that sends the RST_STREAM frame MUST be prepared to
     receive any frames that were sent or enqueued for sending by the
     remote peer". -/
  racing : Bool := false
  /- RFC 9113 section 6.4: the peer sent RST_STREAM on this stream. "After
     receiving a RST_STREAM on a stream, the receiver MUST NOT send
     additional frames for that stream, except for PRIORITY." -/
  resetReceived : Bool := false
  /- RFC 9113 section 5.1: how many SETTINGS frames of ours had been sent
     when the stream closed. An acknowledgment of a later one shows the
     peer has received the frames that closed it. -/
  closedAt : Nat := 0
  /- RFC 9113 section 8.7: a received frame on this stream has been passed
     to the application (a request, response or informational head, or
     content). "If frames that are on a stream are passed to the
     application layer for any stream, then REFUSED_STREAM MUST NOT be used
     for that stream". -/
  passed : Bool := false
  /- RFC 9113 section 8.1.1: the content-length of the message received
     on this stream, when it has one and can have content. -/
  declared : Option Nat := none
  /- RFC 9113 sections 5.4.2 and 8.5: milliseconds of the last reset sent,
     and whether this stream is an established CONNECT tunnel. -/
  resetAt : Option Nat := none
  connectRequested : Bool := false
  headRequested : Bool := false
  tunnel : Bool := false
  noContent : Bool := false
  sendDeclared : Option Nat := none
  sentContent : Nat := 0
  sendNoContent : Bool := false
  connectReady : Bool := false
  peerSaw : Bool := false
  deriving DecidableEq, Repr

instance : Inhabited Stream := ⟨{}⟩

@[simp] theorem stream_default : (default : Stream) = ({} : Stream) := rfl

/- RFC 9113 sections 4.3 and 6.10. A received field block waiting for
   CONTINUATION frames: its stream and what the whole block amounts to. -/
inductive Block where
  | headers (stream : Nat) (endStream : Bool)
  | promise (stream : Nat) (promised : Nat)
  deriving DecidableEq, Repr

def Block.stream : Block → Nat
  | .headers id _ | .promise id _ => id

/- RFC 9113 sections 3.4, 5.1.1, 5.1.2, 5.2.2, 6.5.2, 6.9.1 and 6.9.2. None
   means the initial unlimited concurrent-stream setting; zero is an ordinary
   finite limit. owed is connection receive credit consumed (padding on
   receipt, content on delivery or discard) and not yet given back.
   prefaceReceived records that the peer's first frame, a SETTINGS, came. -/
structure Connection where
  role : Role
  streams : Records Stream := .finite ∅
  localHigh : Nat := 0
  remoteHigh : Nat := 0
  peerSettings : Settings := {}
  localSettings : Settings := {}
  unacked : List Settings := []
  waiting : Option Settings := none
  sendWindow : Int := InitialWindow
  recvWindow : Int := InitialWindow
  owed : Nat := 0
  prefaceReceived : Bool := false
  failure : Option ErrorCode := none
  goawaySent : Option Nat := none
  goawayReceived : Option Nat := none
  transportClosed : Bool := false
  pings : List Nat := []
  block : Option Block := none
  /- RFC 9113 sections 5.1 and 6.5.3: SETTINGS frames of ours the peer has
     acknowledged; ACKs come in the order the frames were sent. -/
  settingsAcked : Nat := 0
  /- RFC 9113 sections 5.4.2, 6.5.3 and 6.8: monotonic milliseconds;
     RTT comes from the transport, never from an unconstrained verdict.
     The SETTINGS deadline includes a processing allowance beyond RTT. -/
  now : Nat := 0
  rtt : Nat := 100
  settingsDelay : Nat := 5000
  /- RFC 9113 section 6.5.3: when each unacknowledged SETTINGS frame of ours
     was written to the transport, oldest first. A frame still queued has no
     stamp yet: the peer cannot acknowledge what it has not been sent, so its
     acknowledgment timer starts when the transport takes it (`stampWritten`). -/
  settingsSentAt : List Nat := []
  firstGoawayAt : Option Nat := none
  unackedEntries : List (List Setting) := []
  /- RFC 9113 section 10.5: reserved streams have a separate resource
     limit; they are not counted against MAX_CONCURRENT_STREAMS. -/
  reservedLimit : Nat := 100
  pingClosed : List (Nat × List Nat) := []
  settingsLimit : Nat := SettingsLimit

/- RFC 9113 section 5.1.1. -/
def Local (c : Connection) (id : Nat) : Bool :=
  match c.role with | .client => id % 2 == 1 | .server => id % 2 == 0

/- RFC 9113 section 5.1.1. Skipped idle identifiers are implicitly closed. -/
def Lookup (c : Connection) (id : Nat) : Stream :=
  let s := c.streams id
  let high := if Local c id then c.localHigh else c.remoteHigh
  if s.state == .idle && id ≤ high then { s with state := .closed } else s

/- RFC 9113 section 5.1.1. An update changes exactly one explicit stream. -/
def Put (c : Connection) (id : Nat) (s : Stream) : Connection :=
  { c with streams := c.streams.put id s }

/- RFC 9113 section 5.1.1. Opening and reserving both advance the high-water mark. -/
def Establish (c : Connection) (id : Nat) (s : Stream) : Connection :=
  let c' := Put c id s
  if Local c id then { c' with localHigh := max c.localHigh id }
  else { c' with remoteHigh := max c.remoteHigh id }

/- RFC 9113 section 5.1.2. Count active streams independently for each initiator. -/
def ActiveCount (c : Connection) (localSide : Bool) : Nat :=
  ((c.streams.keys (if localSide then c.localHigh else c.remoteHigh)).filter
    fun id => id != 0 && Local c id == localSide && Active (Lookup c id).state).length

/- RFC 9113 sections 5.1.2 and 6.5.2. A reduced limit does not invalidate
   existing streams, but forbids another opening while at or over the limit. -/
def Room (count : Nat) (limit : Option Nat) : Bool :=
  match limit with | none => true | some n => count < n

/- RFC 9113 section 5.1.1. There is no reuse and no wrap at exhaustion. Each
   initiator's high-water mark is the largest identifier it used, so core's
   identifier mark (`Admission.Unused`, the first identifier never used) is
   that plus one. -/
def Fresh (c : Connection) (d : Direction) (id : Nat) : Bool :=
  0 < id && id ≤ MaxWindow &&
    (match d with
    | .send => Local c id && decide (Admission.Unused (c.localHigh + 1) id)
    | .receive => !Local c id && decide (Admission.Unused (c.remoteHigh + 1) id))

/- Flow-control windows (RFC 9113 section 6.9) are the shared credit
   account `ByteStream.Credit` (core/verification/byte-stream-spec), with an
   HTTP/2 window read as `Credit.ofWindow`: the window is what is available.
   `Http2CreditEquivalence` keeps the earlier local arithmetic and proves it
   equal to these definitions. -/

/- RFC 9113 sections 5.2.1, 6.1 and 6.9.1. The full DATA payload, padding
   included, consumes both windows (`Credit.MaySend` on each). A zero-length
   END_STREAM is allowed even with negative credit
   (`Credit.EmptyEndStream.allowed`). -/
def DataAllowed (stream connection : Int) (bytes padding : Nat) (last : Bool) : Bool :=
  decide ((ByteStream.Credit.ofWindow stream).MaySend .allowed false (bytes + padding) last ∧
    (ByteStream.Credit.ofWindow connection).MaySend .allowed false (bytes + padding) last)

/-- RFC 9113 sections 6.9.1 and 6.9.2: a held-back positive window is
    still blocked until WINDOW_UPDATE (`sendAwaitsPositive`, the shared
    `Credit.awaitsPositive` state). The empty END_STREAM exception
    applies when no stream-window space is available. -/
def SendDataAllowed (s : Stream) (connection : Int) (bytes padding : Nat) (last : Bool) : Bool :=
  decide ((ByteStream.Credit.ofWindow s.sendWindow).MaySend .allowed s.sendAwaitsPositive
      (bytes + padding) last ∧
    (ByteStream.Credit.ofWindow connection).MaySend .allowed false (bytes + padding) last)

/- RFC 9113 sections 6.1 and 6.9.1. Frame headers consume no flow credit;
   content and padding are charged (`Credit.charge`). -/
def ReceiveDebit (before after : Int) (bytes padding : Nat) : Prop :=
  after = ((ByteStream.Credit.ofWindow before).charge (bytes + padding)).available

/- RFC 9113 sections 6.9 and 6.9.1. A zero increment is PROTOCOL_ERROR;
   overflowing the upper bound (`Credit.grant` refused) is FLOW_CONTROL_ERROR.
   Negative windows are valid. -/
def WindowError (before : Int) (more : Nat) : Option ErrorCode :=
  if more = 0 || more > MaxWindow then some .protocolError
  else if ((ByteStream.Credit.ofWindow before).grant more MaxWindow).isNone then
    some .flowControlError
  else none

/- RFC 9113 sections 6.9 and 6.9.1: the window after an accepted
   WINDOW_UPDATE is the granted one. -/
def WindowIncrease (before after : Int) (more : Nat) : Prop :=
  0 < more ∧ more ≤ MaxWindow ∧
    ((ByteStream.Credit.ofWindow before).grant more MaxWindow).map (·.available) = some after

/- RFC 9113 section 6.9.2. A SETTINGS delta applies to every maintained
   stream window (`Credit.shift`). There is deliberately no lower-bound
   clamp. -/
def InitialWindowChange (before after : Int) (old new : Nat) : Prop :=
  new ≤ MaxWindow ∧
    ((ByteStream.Credit.ofWindow before).shift old new MaxWindow).map (·.available) = some after

/- The shared account's rules read on a bare window, as window arithmetic. -/

theorem windowGrant_isNone (before : Int) (more : Nat) :
    ((ByteStream.Credit.ofWindow before).grant more MaxWindow).isNone =
      decide (before + (more : Int) > (MaxWindow : Int)) := by
  unfold ByteStream.Credit.grant; split <;> simp_all

theorem windowShift_isSome (before : Int) (old new : Nat) :
    ((ByteStream.Credit.ofWindow before).shift old new MaxWindow).isSome =
      decide (before + (new : Int) - old ≤ (MaxWindow : Int)) := by
  unfold ByteStream.Credit.shift; split <;> simp_all
  omega

theorem dataAllowed_arith (sw cw : Int) (bytes padding : Nat) (last : Bool) :
    DataAllowed sw cw bytes padding last = true ↔
      (bytes + padding = 0 ∧ last = true) ∨
      (0 ≤ sw ∧ 0 ≤ cw ∧ ((bytes + padding : Nat) : Int) ≤ sw ∧ ((bytes + padding : Nat) : Int) ≤ cw) := by
  cases last <;>
    simp [DataAllowed, ByteStream.Credit.MaySend, ByteStream.Credit.Allows,
      ByteStream.Credit.ofWindow, ByteStream.Credit.available] <;> omega

theorem windowIncrease_arith (before after : Int) (more : Nat) :
    WindowIncrease before after more ↔
      0 < more ∧ more ≤ MaxWindow ∧ after = before + more ∧ after ≤ (MaxWindow : Int) := by
  unfold WindowIncrease ByteStream.Credit.grant
  split <;> simp_all [ByteStream.Credit.available, ByteStream.Credit.ofWindow]
  omega

theorem initialWindowChange_arith (before after : Int) (old new : Nat) :
    InitialWindowChange before after old new ↔
      new ≤ MaxWindow ∧ after = before + (new : Int) - old ∧ after ≤ (MaxWindow : Int) := by
  unfold InitialWindowChange ByteStream.Credit.shift
  split <;> simp_all [ByteStream.Credit.available, ByteStream.Credit.ofWindow] <;> omega

/- RFC 9113 sections 5.2 and 6.9.1. Writable reservations must fit the
   stream buffer, its unconsumed window and the unreserved connection credit.
   The bounded buffer capacity is the engine's resource policy, not an RFC size. -/
def Grant (queued outstanding more capacity : Nat) (window connection : Int) : Prop :=
  queued + outstanding + more ≤ capacity ∧
    ((queued + outstanding + more : Nat) : Int) ≤ window ∧ (more : Int) ≤ connection

/- RFC 9113 section 8.1. Initial headers precede DATA; additional headers
   are trailers and must terminate the message. Interim responses come only
   before the final response head and leave the phase initial (NextPhase).
   Field validation is upstream. -/
def SequenceAllowed (phase : Phase) (m : Message) : Bool :=
  match m with
  | .interim _ => phase == .initial
  | .headers last => phase == .initial || (phase == .body && last)
  | .data _ _ _ => phase == .body
  | _ => true

/- RFC 9113 section 8.1. -/
def NextPhase (phase : Phase) (m : Message) : Phase :=
  match m with
  | .headers last | .data _ _ last => if last then .ended else .body
  | .reset _ => .ended
  | _ => phase

/- RFC 9113 section 6.9.2. The stream windows an endpoint "maintains":
   streams that exist and are not closed. Idle streams take the initial size
   when they open; closed streams have no window left to adjust. -/
def Maintained (s : State) : Bool :=
  s != .idle && RfcState s != .closed

/- RFC 9113 sections 5.1 and 6.9.2: windows are directional. An endpoint
   need not keep a send window after its END_STREAM, nor a receive window
   after the peer's END_STREAM. Reservations use the current initial size. -/
def SendMaintained (s : State) : Bool :=
  s == .opened || s == .halfClosedRemote || s == .reservedLocal

def ReceiveMaintained (s : State) : Bool :=
  s == .opened || s == .halfClosedLocal || s == .reservedRemote

/- RFC 9113 sections 6.5.3 and 6.9.2. The largest INITIAL_WINDOW_SIZE of
   ours the peer may be applying, given the values of ours still pending:
   the acknowledged value and every pending one. The peer applies each in
   order on receipt (6.5.3), so its view of a stream's window can reach the
   largest of them before our ACK arrives. -/
def PeakOf (c : Connection) (pending : List Settings) : Nat :=
  (pending.map (·.initialWindowSize)).foldl max c.localSettings.initialWindowSize

/- RFC 9113 section 6.5.3. Pending values were actually sent and have not
   yet been acknowledged. An unsent queued setting cannot affect the peer. -/
def Pending (c : Connection) : List Settings := c.unacked

/- RFC 9113 sections 6.5.3 and 6.9.3: before an acknowledgment the peer
   can have applied any prefix of the SETTINGS we actually sent. A queued
   SETTINGS cannot affect its behavior. Increases must be accepted before
   their ACK; reductions cannot reject frames sent under the earlier limit. -/
def ReceiveWindow (c : Connection) (s : Stream) : Int :=
  s.recvWindow + (PeakOf c c.unacked : Int) - c.localSettings.initialWindowSize

def ReceiveRoom (c : Connection) (count : Nat) : Bool :=
  (c.localSettings :: c.unacked).any fun v => Room count v.maxConcurrentStreams

/- RFC 9113 section 6.5.3: all receive-facing decoder limits must allow
   a pending increase, while an acknowledged reduction becomes enforceable.
   HPACK reduction instructions are additionally required after the ACK. -/
def ReceiveLimits (c : Connection) : Settings :=
  { c.localSettings with
    headerTableSize := (c.unacked.map (·.headerTableSize)).foldl max c.localSettings.headerTableSize
    maxFrameSize := (c.unacked.map (·.maxFrameSize)).foldl max c.localSettings.maxFrameSize }

/- RFC 9113 sections 6.9.1 and 6.9.2. The largest window the peer can
   hold for a stream we receive on. Our recvWindow includes only
   acknowledged SETTINGS; frames in flight only lower the peer's view. -/
def Projected (c : Connection) (s : Stream) : Int :=
  s.recvWindow + (PeakOf c (Pending c) : Int) - c.localSettings.initialWindowSize

/- RFC 9113 sections 6.9.1 and 6.9.2. "A sender MUST NOT allow a
   flow-control window to exceed 2^31-1 octets", and the peer "MUST treat a
   change to SETTINGS_INITIAL_WINDOW_SIZE that causes any flow-control window
   to exceed the maximum size as a connection error". With these pending
   values of ours, no maintained stream window, as the peer can see it,
   exceeds the maximum. -/
def WindowsFit (c : Connection) (pending : List Settings) : Prop :=
  ∀ id, ReceiveMaintained (c.streams id).state = true →
    (c.streams id).recvWindow + (PeakOf c pending : Int) - c.localSettings.initialWindowSize ≤
      (MaxWindow : Int)

/-- Inspect only the finite maintained records of an actual engine. -/
noncomputable def windowsFitCheck (c : Connection) (pending : List Settings) : Bool :=
  c.streams.every (fun _ stream => !ReceiveMaintained stream.state ||
    decide (stream.recvWindow + (PeakOf c pending : Int) - c.localSettings.initialWindowSize ≤
      (MaxWindow : Int)))

@[simp] theorem windowsFitCheck_true (c : Connection) (pending : List Settings) :
    windowsFitCheck c pending = true ↔ WindowsFit c pending := by
  unfold windowsFitCheck
  rw [Records.every_iff _ _ (by intro id; simp [ReceiveMaintained])]
  constructor
  · intro checked id maintained
    simpa only [maintained, Bool.not_true, Bool.false_or, decide_eq_true_eq] using checked id
  · intro fits id
    cases maintained : ReceiveMaintained (c.streams id).state with
    | false => simp only [Bool.not_false, Bool.true_or]
    | true =>
      simpa only [maintained, Bool.not_true, Bool.false_or, decide_eq_true_eq] using fits id maintained

/- RFC 9113 section 8.1.1. Content of bytes more octets, after received,
   fits the declared content-length; when it ends the message (last) the
   total equals it. Content is the DATA payload without padding (6.1).
   Without a declared length there is nothing to check. -/
def Length (declared : Option Nat) (received bytes : Nat) (last : Bool) : Bool :=
  match declared with
  | none => true
  | some n => received + bytes ≤ n && (!last || received + bytes == n)

/-- Owner decision 1 (2026-11-18: "clocks and counters may move to machine
    integers ... HTTP/2"), the content-length a stream record keeps: the
    declared value, or 2^64 for any value at or past it. The engine counts
    content (`received`, `sentContent`) in 64 bits, and the supported domain
    keeps each count below 2^64 (`Interface.Input.supported`); below that
    every declared value at or past 2^64 compares the same way
    (`length_capped`). RFC 9110 section 8.6 has recipients of a large
    Content-Length guard the same overflow. The value itself is still
    checked exactly where it is read from the fields (a message that ends
    at its HEADERS must declare zero, RFC 9113 section 8.1.1).

    The three places that keep a length (`Sized`, `SemanticHeaders`,
    `SendHeaders`) take the keeping function as `keep`, `capLength` by
    default, and so does every function from them up to
    `Interface.advance`. With `keep := id` the spec keeps the declared
    value exactly; `Capped.advance_capped` shows the two agree, read through
    the cap, on every supported input. -/
def capLength (n : Nat) : Nat := min n (2 ^ 64)

/-- `Length` on a kept (capped) content-length agrees with `Length` on the
    declared value whenever the content counted stays below 2^64. -/
theorem length_capped (d : Option Nat) (received bytes : Nat) (last : Bool)
    (below : received + bytes < 2 ^ 64) :
    Length (d.map capLength) received bytes last = Length d received bytes last := by
  cases d with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Length, capLength]
    by_cases h : n ≤ 2 ^ 64
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega)]
      rw [Bool.eq_iff_iff]
      cases last <;> simp <;> omega

/- RFC 9113 sections 5.4 and 7. -/
inductive Fault where
  | blocked | stream (error : ErrorCode) | connection (error : ErrorCode)
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.4 and 6.9. An illegal local command emits no frame. -/
def Scope (d : Direction) (connection : Bool) (error : ErrorCode) : Fault :=
  if d == .send then .blocked
  else if connection then .connection error else .stream error

/- RFC 9113 sections 4.2, 5.1, 5.1.1, 5.1.2, 6.1, 6.4, 6.6, 6.9 and 8.1.
   Priority is universally permitted but still requires a nonzero stream ID.
   PUSH_PROMISE needs push enabled by its receiver (6.5.2).
   Closed frames bypass message sequencing, never connection DATA accounting.
   Outbound DATA fits the peer's MAX_FRAME_SIZE (4.2); inbound frame sizes
   are checked by the frame decoder against our acknowledged value, which
   Event.settings hands it when the peer acknowledges our SETTINGS, and
   the stream-scoped size errors are SizeError.
   "The identifier of a newly established stream MUST be numerically greater
   than all streams that the initiating endpoint has opened or reserved ...
   An endpoint that receives an unexpected stream identifier MUST respond
   with a connection error ... PROTOCOL_ERROR" (5.1.1): a HEADERS on a
   stream that was never established gets the opening checks, even when
   Lookup reports that skipped identifier as implicitly closed.
   Our WINDOW_UPDATE is bounded by the window the peer can see (Projected). -/
def FrameError (c : Connection) (d : Direction) (id : Nat) (m : Message) : Option Fault := Id.run do
  if id > MaxWindow then return some (Scope d true .protocolError)
  -- RFC 9113 section 8.7: "A server MUST NOT indicate that a stream has not
  -- been processed unless it can guarantee that fact. If frames that are on
  -- a stream are passed to the application layer for any stream, then
  -- REFUSED_STREAM MUST NOT be used for that stream".
  if d == .send && m == .reset .refusedStream && (Lookup c id).passed then
    return some .blocked
  match m with
  | .headersFrame _ _ _ | .pushPromiseFrame _ _ | .continuation _ | .unknown _ =>
    return some (Scope d true .protocolError)
  | _ => pure ()
  -- RFC 9113 section 8.1: interim responses are sent by a server, on a
  -- response, before the final head; 101 is not supported (8.6). A received
  -- interim head is checked by Informational, not here.
  if let .interim st := m then
    if d == .receive || c.role != .server || st < 100 || 199 < st || st == 101 ||
        (Lookup c id).state == .idle then
      return some (Scope d true .protocolError)
  if id == 0 then
    match m with
    | .windowUpdate more =>
      match WindowError (if d == .receive then c.sendWindow else c.recvWindow) more with
      | some e => return some (Scope d true e)
      | none => return none
    | .goaway _ _ => return (if d == .send then some .blocked else none)
    | .ping _ => return none
    | .pingAck _ => return (if d == .send then some .blocked else none)
    | .settings _ | .settingsAck => return (if d == .send then some .blocked else none)
    | _ => return some (Scope d true .protocolError)
  -- RFC 9113 section 6.8: "Receivers of a GOAWAY frame MUST NOT open
  -- additional streams on the connection." Its sender may still open its own.
  -- A PUSH_PROMISE reserves a stream and does not open it (5.1.1 keeps the
  -- two apart: "opened or reserved"), so the RFC does not forbid it here.
  -- Refusing it is this engine's choice: the HEADERS that would open the
  -- promised stream is forbidden, so the promise could never be kept, and
  -- no rule obliges a server to push (8.4).
  if d == .send && c.goawayReceived.isSome then
    match m with
    | .headers _ | .interim _ =>
      if (Lookup c id).state == .idle || (Lookup c id).state == .reservedLocal then
        return some .blocked
    | .pushPromise _ => return some .blocked
    | _ => pure ()
  if let .data bytes padding last := m then
    if padding > 256 then return some (Scope d true .frameSizeError)
    if d == .send && bytes + padding > c.peerSettings.maxFrameSize then return some .blocked
    let cw := if d == .send then c.sendWindow else c.recvWindow
    if !DataAllowed cw cw bytes padding last then
      return some (Scope d true .flowControlError)
  let s := Lookup c id
  match Transition s.state d m with
  | .blocked => return some .blocked
  | .streamError e => return some (.stream e)
  | .connectionError e => return some (.connection e)
  | .accept _ => pure ()
  -- RFC 9113 section 8.5: an established tunnel carries DATA and stream
  -- management only. Connection frames retain their connection error scope.
  if s.tunnel && s.state != .idle && RfcState s.state != .closed then
    match m with
    | .headers _ | .interim _ | .pushPromise _ =>
      return some (Scope d false .protocolError)
    | _ => pure ()
  let phase := if d == .send then s.sendPhase else s.recvPhase
  if RfcState s.state != .closed && !SequenceAllowed phase m then
    return some (Scope d false .protocolError)
  match m with
  | .headers last =>
    if (c.streams id).state == .idle then
      if !Fresh c d id || (d == .send && c.role != .client) ||
          (d == .receive && c.role != .server) then
        return some (Scope d true .protocolError)
    let opening := s.state == .idle || s.state == .reservedLocal || s.state == .reservedRemote
    if opening && !(if Local c id then
        Room (ActiveCount c true) c.peerSettings.maxConcurrentStreams
        else ReceiveRoom c (ActiveCount c false)) then
      return some (Scope d false .refusedStream)
    -- RFC 9113 section 8.1.1: trailers that end the message end its
    -- content, which must then equal the declared content-length.
    if d == .receive && RfcState s.state != .closed && s.recvPhase == .body &&
        !Length s.declared s.received 0 last then
      return some (.stream .protocolError)
    if d == .send && s.sendPhase == .body &&
        !Length s.sendDeclared s.sentContent 0 last then return some .blocked
  | .pushPromise promised =>
    if (d == .send && c.role != .server) || (d == .receive && c.role != .client) ||
        id % 2 != 1 || !Fresh c d promised || (Lookup c promised).state != .idle ||
        (d == .send && !c.peerSettings.enablePush) ||
        (d == .receive && !c.localSettings.enablePush) then
      return some (Scope d true .protocolError)
  | .data bytes padding last =>
    let cw := if d == .send then c.sendWindow else c.recvWindow
    let sw := if d == .send then s.sendWindow else ReceiveWindow c s
    if d == .send && !SendDataAllowed s cw bytes padding last then return some .blocked
    if RfcState s.state != .closed && !DataAllowed sw cw bytes padding last then
      return some (Scope d false .flowControlError)
    -- RFC 9113 section 8.1.1: content past the declared content-length, or
    -- a message ending with a different total, is malformed: "Malformed
    -- requests or responses that are detected MUST be treated as a stream
    -- error (Section 5.4.2) of type PROTOCOL_ERROR".
    if d == .receive && RfcState s.state != .closed &&
        ((!s.tunnel && !Length s.declared s.received bytes last) ||
         (s.noContent && bytes != 0)) then
      return some (.stream .protocolError)
    if d == .send && ((!s.tunnel && !Length s.sendDeclared s.sentContent bytes last) ||
        (s.sendNoContent && bytes != 0)) then return some .blocked
  | .windowUpdate more =>
    -- RFC 9113 section 6.9: "A receiver MUST treat the receipt of a
    -- WINDOW_UPDATE frame with a flow-control window increment of 0 as a
    -- stream error (Section 5.4.2) of type PROTOCOL_ERROR". The sentence
    -- names no stream state, so it holds on a closed stream too. Two other
    -- rules take the RST_STREAM away there, and only they do: we already
    -- sent one on the stream ("an endpoint SHOULD NOT send more than one
    -- RST_STREAM frame for any stream", 5.4.2; a later one is ClosedPermitted's
    -- timed choice), or the peer reset it ("After receiving a RST_STREAM on
    -- a stream, the receiver MUST NOT send additional frames for that
    -- stream", 6.4).
    if (more == 0 || more > MaxWindow) &&
        (RfcState s.state != .closed || !(s.resetAt.isSome || s.resetReceived)) then
      return some (Scope d false .protocolError)
    if (if d == .receive then SendMaintained s.state else ReceiveMaintained s.state) then
      match WindowError (if d == .receive then s.sendWindow else Projected c s) more with
      | some e => return some (Scope d false e)
      | none => pure ()
  | _ => pure ()
  return none

/- RFC 9113 section 6.8. "Endpoints MUST NOT increase the value they send
   in the last stream identifier": a later GOAWAY names at most the earlier one. -/
def LastProcessed (c : Connection) : Nat :=
  match c.goawaySent with | some l => min l c.remoteHigh | none => c.remoteHigh

/- RFC 9113 sections 5.4.1 and 6.8. On a connection error, no new stream
   work is permitted; the last peer identifier, error and transport closure
   must be emitted. -/
def Fail (c : Connection) (e : ErrorCode) : Output × Connection :=
  ({ wire := [.goaway (LastProcessed c) e, .closeTransport], events := [.error e] ++
       ((c.streams.keys (max c.localHigh c.remoteHigh)).filter
         fun id => c.role == .server && (Lookup c id).tunnel && Active (Lookup c id).state).map
         Event.tunnelReset },
   { c with failure := some e, goawaySent := some (LastProcessed c), transportClosed := true,
            block := none })

/- RFC 9113 section 6.8. A received last stream never raises an earlier one. -/
def GoawayLast (c : Connection) (last : Nat) : Nat :=
  match c.goawayReceived with | some before => min before last | none => last

/- RFC 9113 sections 6.8 and 8.7. Streams this endpoint started above the
   peer's last stream were not processed by the peer. -/
def Unprocessed (c : Connection) (last id : Nat) : Bool :=
  id != 0 && Local c id && last < id && (Lookup c id).state != .idle &&
    RfcState (Lookup c id).state != .closed

/- RFC 9113 sections 6.8 and 8.7. A received GOAWAY is reported; each
   unprocessed stream ends as refused (safe to retry) with no reset sent.
   Streams at or below the last stream continue. -/
def Refused (s : Stream) (mark : Nat) : Stream :=
  { s with state := .closed, failed := true, sendPhase := .ended, recvPhase := .ended,
           closedAt := mark }

/- RFC 9113 sections 5.1 and 6.5.3. The SETTINGS frames of ours sent so
   far: those acknowledged and those waiting for an ACK. -/
def CloseMark (c : Connection) : Nat := c.settingsAcked + c.unacked.length

def Undelivered (s : Stream) : Nat := s.received - s.delivered

def ReceiveGoaway (c : Connection) (last : Nat) (e : ErrorCode) : Output × Connection :=
  let l := GoawayLast c last
  let refused := (c.streams.keys c.localHigh).filter (Unprocessed c l)
  ({ events := .goaway l e :: refused.map (fun id => Event.reset id .refusedStream) },
   { c with
       goawayReceived := some l
       owed := c.owed + (refused.map (fun id => Undelivered (Lookup c id))).sum
       streams := c.streams.change (fun id stream =>
         if Unprocessed c l id then Refused (Lookup c id) (CloseMark c) else stream) })

@[simp] theorem receiveGoaway_stream (c : Connection) (last : Nat) (e : ErrorCode) (id : Nat) :
    (ReceiveGoaway c last e).2.streams id =
      if Unprocessed c (GoawayLast c last) id then Refused (Lookup c id) (CloseMark c)
      else c.streams id := by
  apply Records.get_change
  intro erased
  have unused : Unprocessed c (GoawayLast c last) id = false := by
    simp only [Unprocessed, Lookup, erased]
    split_ifs <;> simp [RfcState]
  simp [unused]

/- RFC 9113 section 6.8. "After sending a GOAWAY frame, the sender can
   discard frames for streams initiated by the receiver with identifiers
   higher than the identified last stream". The stream of a frame is its
   stream identifier. A PUSH_PROMISE is a frame of its associated stream,
   which the receiver of the promise initiated, so a promise is never
   discarded for its promised identifier: "A receiver MUST treat the receipt
   of a PUSH_PROMISE on a stream that is neither "open" nor "half-closed
   (local)" as a connection error", and one "that promises an illegal stream
   identifier" likewise (6.6), GOAWAY or not. FrameError checks it, and
   AcceptFrame keeps the identifier it uses up (5.1.1).
   Only frames for streams are discarded: SETTINGS, PING and GOAWAY are
   connection frames, and one with a nonzero stream identifier is the
   connection error 6.5, 6.7 and 6.8 require. -/
def StreamFrame : Message → Bool
  | .headers _ | .interim _ | .data _ _ _ | .pushPromise _ | .reset _
  | .windowUpdate _ | .priority _ => true
  | _ => false

def Ignored (c : Connection) (d : Direction) (id : Nat) (m : Message) : Bool :=
  d == .receive && StreamFrame m && match c.goawaySent with
  | none => false
  | some last => id != 0 && !Local c id && last < id

/- RFC 9113 sections 5.4.2, 6.4 and 7. Refusal happens before application
   processing. A received reset never elicits a reset; this is also enforced
   for errors on an invalid reset by HandleFrame's escalation rule.
   Content the reset stream will never deliver is consumed for the
   connection window, so its credit is owed back (6.9.1).
   send means this endpoint sends the RST_STREAM; it then must accept the
   frames the peer sent before receiving it (5.4.2), recorded as racing. -/
def Reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) : Output × Connection :=
  let s := Lookup c id
  let s' := { s with
    state := (if e == .refusedStream && send then .refused else .closed)
    failed := true
    sendPhase := .ended
    recvPhase := .ended
    racing := s.racing || send
    resetReceived := s.resetReceived || !send
    resetAt := if send then some c.now else s.resetAt
    peerSaw := s.peerSaw || !send
    closedAt := if RfcState s.state == .closed then s.closedAt else CloseMark c }
  ({ wire := if send then [.frame id (.reset e)] else [], events := [.reset id e] ++
       (if c.role == .server && s.tunnel then [.tunnelReset id] else []) },
   Establish { c with owed := c.owed + (if s.failed then 0 else Undelivered s) } id s')

/- RFC 9113 sections 5.1, 6.8 and 6.9. Even discarded or erroneous DATA
   debits the connection window unless processing terminates the connection.
   Received padding is consumed at once ("padding ... MUST be ignored",
   6.1), so its credit is owed back. -/
def DebitConnection (c : Connection) (d : Direction) (m : Message) : Connection :=
  match m with
  | .data bytes padding _ =>
    if d == .send then { c with sendWindow := c.sendWindow - (bytes + padding : Nat) }
    else { c with recvWindow := c.recvWindow - (bytes + padding : Nat), owed := c.owed + padding }
  | _ => c

/- RFC 9113 sections 5.1, 6.8 and 6.9.1. Received content that is
   discarded (closed, ignored or reset stream) is consumed on receipt. -/
def DiscardData (c : Connection) (m : Message) : Connection :=
  match m with
  | .data bytes _ _ => { c with owed := c.owed + bytes }
  | _ => c

/- RFC 9113 sections 4.3, 6.8 and 5.4.2. A received HEADERS or PUSH_PROMISE
   field block is decompressed even when it is discarded or reset. -/
def CarriesFields (d : Direction) (m : Message) : Bool :=
  d == .receive && (match m with | .headers _ | .pushPromise _ => true | _ => false)

/- RFC 9113 sections 6.5.2 and 6.9.2. Settings are applied in arrival
   order. Existing streams can exceed a newly
   lowered concurrency limit. Only stream windows change with initial size:
   "a receiver MUST adjust the size of all stream flow-control windows that
   it maintains by the difference between the new value and the old value". -/
def SettingsWindow (c : Connection) (new : Nat) : Connection :=
  { c with peerSettings := { c.peerSettings with initialWindowSize := new }, streams := c.streams.change (fun _ s =>
      if SendMaintained s.state then
        { s with
          sendWindow := s.sendWindow + (new : Int) - c.peerSettings.initialWindowSize
          sendAwaitsPositive := s.sendAwaitsPositive ||
            decide (s.sendWindow + (new : Int) - c.peerSettings.initialWindowSize < 0) }
      else s) }

@[simp] theorem settingsWindow_stream (c : Connection) (new id : Nat) :
    (SettingsWindow c new).streams id =
      if SendMaintained (c.streams id).state then
        { c.streams id with
          sendWindow := (c.streams id).sendWindow + (new : Int) - c.peerSettings.initialWindowSize
          sendAwaitsPositive := (c.streams id).sendAwaitsPositive ||
            decide ((c.streams id).sendWindow + (new : Int) - c.peerSettings.initialWindowSize < 0) }
      else c.streams id := by
  apply Records.get_change
  intro _
  rfl

/- RFC 9113 section 6.9.2. Overflow of any maintained window is a
   connection error, rather than a per-stream reset. Closed streams have
   no maintained window. -/
def SettingsAllowed (c : Connection) (new : Nat) : Prop :=
  new ≤ MaxWindow ∧ ∀ id, SendMaintained (c.streams id).state = true →
    ((ByteStream.Credit.ofWindow (c.streams id).sendWindow).shift
      c.peerSettings.initialWindowSize new MaxWindow).isSome = true

noncomputable def settingsAllowedCheck (c : Connection) (new : Nat) : Bool :=
  decide (new ≤ MaxWindow) && c.streams.every (fun _ stream => !SendMaintained stream.state ||
    ((ByteStream.Credit.ofWindow stream.sendWindow).shift
      c.peerSettings.initialWindowSize new MaxWindow).isSome)

@[simp] theorem settingsAllowedCheck_true (c : Connection) (new : Nat) :
    settingsAllowedCheck c new = true ↔ SettingsAllowed c new := by
  simp only [settingsAllowedCheck, Bool.and_eq_true, decide_eq_true_eq]
  rw [Records.every_iff _ _ (by intro id; simp [SendMaintained])]
  constructor
  · rintro ⟨size, checked⟩
    refine ⟨size, fun id maintained => ?_⟩
    simpa only [maintained, Bool.not_true, Bool.false_or, decide_eq_true_eq] using checked id
  · rintro ⟨size, fits⟩
    refine ⟨size, fun id => ?_⟩
    cases maintained : SendMaintained (c.streams id).state with
    | false => simp only [Bool.not_false, Bool.true_or]
    | true =>
      simpa only [maintained, Bool.not_true, Bool.false_or, decide_eq_true_eq] using fits id maintained

/- RFC 9113 section 4.2. The largest frame payload any endpoint may allow. -/
abbrev MaxFrame := Http2.maxMaxFrameSize

/- RFC 9113 section 6.5.2. Values a sender may set. -/
def Settings.Valid (v : Settings) : Bool :=
  v.initialWindowSize ≤ MaxWindow && Http2.minMaxFrameSize ≤ v.maxFrameSize &&
  v.maxFrameSize ≤ MaxFrame && v.headerTableSize < 2^32 &&
  v.maxConcurrentStreams.all (· < 2^32) && v.maxHeaderListSize.all (· < 2^32)

/- RFC 9113 sections 6.5.1 and 6.5.2. The entries sent for some values.
   A server leaves out ENABLE_PUSH: "if a server does include a value, it
   MUST be 0", and its value has no meaning for a server. -/
def Entries (r : Role) (v : Settings) : List Setting :=
  [.headerTableSize v.headerTableSize] ++
  (if r == .client then [.enablePush (if v.enablePush then 1 else 0)] else []) ++
  (match v.maxConcurrentStreams with | some n => [.maxConcurrentStreams n] | none => []) ++
  [.initialWindowSize v.initialWindowSize, .maxFrameSize v.maxFrameSize] ++
  (match v.maxHeaderListSize with | some n => [.maxHeaderListSize n] | none => [])

/- RFC 9113 section 6.5.2. One received entry, with the connection error
   each invalid value requires; unknown identifiers "MUST" be ignored. -/
noncomputable def ApplySetting (c : Connection) (x : Setting) : Except ErrorCode Connection := by
  classical
  exact match x with
  | .headerTableSize v => .ok { c with peerSettings := { c.peerSettings with headerTableSize := v } }
  | .enablePush v =>
    if 1 < v || (v == 1 && c.role == .client) then .error .protocolError
    else .ok { c with peerSettings := { c.peerSettings with enablePush := v == 1 } }
  | .maxConcurrentStreams v =>
    .ok { c with peerSettings := { c.peerSettings with maxConcurrentStreams := some v } }
  | .initialWindowSize v =>
    if settingsAllowedCheck c v then .ok (SettingsWindow c v) else .error .flowControlError
  | .maxFrameSize v =>
    if Http2.minMaxFrameSize ≤ v && v ≤ MaxFrame then
      .ok { c with peerSettings := { c.peerSettings with maxFrameSize := v } }
    else .error .protocolError
  | .maxHeaderListSize v =>
    .ok { c with peerSettings := { c.peerSettings with maxHeaderListSize := some v } }
  | .unknown _ _ => .ok c

/- RFC 9113 section 6.5.3. "The values in the SETTINGS frame MUST be
   processed in the order they appear". -/
noncomputable def ApplySettings (c : Connection) : List Setting → Except ErrorCode Connection
  | [] => .ok c
  | x :: xs =>
    match ApplySetting c x with
    | .ok c' => ApplySettings c' xs
    | .error e => .error e

/- RFC 9113 section 6.5.3. "Once all values have been processed, the
   recipient MUST immediately emit a SETTINGS frame with the ACK flag set."
   An invalid value is a connection error instead, with no ACK. -/
noncomputable def ReceiveSettings (c : Connection) (entries : List Setting) : Output × Connection :=
  match ApplySettings c entries with
  | .ok c' => ({ wire := [.frame 0 .settingsAck],
                 events := [.settings c'.localSettings c'.peerSettings,
                            .encoderSettings entries] }, c')
  | .error e => Fail c e

/- RFC 9113 section 6.9.2. A receiver adjusts every stream window it
   maintains by the difference when its own initial size takes effect. -/
def LocalWindow (c : Connection) (delta : Int) : Connection :=
  { c with streams := c.streams.change (fun _ s =>
      if ReceiveMaintained s.state then { s with recvWindow := s.recvWindow + delta } else s) }

@[simp] theorem localWindow_stream (c : Connection) (delta : Int) (id : Nat) :
    (LocalWindow c delta).streams id =
      if ReceiveMaintained (c.streams id).state then
        { c.streams id with recvWindow := (c.streams id).recvWindow + delta }
      else c.streams id := by
  apply Records.get_change
  intro _
  rfl

/- RFC 9113 section 6.5.3. Our values take effect when the peer
   acknowledges them, oldest first. An ACK for nothing changes nothing.
   Values set while SettingsLimit frames were unacknowledged go out now. -/
def ReceiveAck (c : Connection) : Output × Connection :=
  match c.unacked with
  | [] => ({}, c)
  | v :: rest =>
    let c' := LocalWindow { c with localSettings := v, unacked := rest,
                                   settingsSentAt := c.settingsSentAt.drop 1,
                                   unackedEntries := c.unackedEntries.drop 1,
                                   settingsAcked := c.settingsAcked + 1 }
      ((v.initialWindowSize : Int) - c.localSettings.initialWindowSize)
    match c.waiting with
    | none => ({ events := [.settings v c.peerSettings,
                           .decoderSettings (c.unackedEntries.headD [])] }, c')
    | some w =>
      ({ wire := [.frame 0 (.settings (Entries c.role w))],
         events := [.settings v c.peerSettings,
                    .decoderSettings (c.unackedEntries.headD [])] },
       { c' with unacked := rest ++ [w], waiting := none,
                 unackedEntries := c'.unackedEntries ++ [Entries c.role w] })

/- RFC 9113 sections 5.1, 6.1, 6.2, 6.4, 6.6, 6.9 and 8.1. Successful frames
   emit exactly their wire obligation or application indication. Content is
   buffered by position and delivered by Deliver, so padding cannot leak.
   Push reservation is performed even when its parent is already closed. -/
noncomputable def AcceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message) : Output × Connection := Id.run do
  let out : Output := {
    wire := (if d == .send then [.frame id m] else [])
    processFields := CarriesFields d m }
  if id == 0 then
    match m with
    | .windowUpdate more =>
      return (out, if d == .receive then { c with sendWindow := c.sendWindow + more }
                   else { c with recvWindow := c.recvWindow + more, owed := c.owed - more })
    | .goaway last e => return ReceiveGoaway c last e
    | .ping x =>
      if d == .receive then return ({ wire := [.frame 0 (.pingAck x)] }, c)
      else
        -- Only stored records are listed. A skipped or retired identifier
        -- has no record and is already known closed to the peer (5.1.1).
        let closed := (c.streams.keys (max c.localHigh c.remoteHigh)).filter
          fun sid => (c.streams sid).state != .idle &&
            RfcState (c.streams sid).state == .closed
        return (out, { c with
          pings := Recent (c.pings ++ [x])
          pingClosed := (c.pingClosed ++ [(x, closed)]).drop
            ((c.pingClosed ++ [(x, closed)]).length - PingLimit) })
    | .pingAck x =>
      if x ∈ c.pings then
        let observed := (c.pingClosed.find? (fun p => p.1 == x)).map (·.2) |>.getD []
        return ({ events := [.pingAck x] }, { c with
          pings := c.pings.erase x
          pingClosed := c.pingClosed.eraseP (fun p => p.1 == x),
          -- A record retired since the PING stays erased.
          streams := c.streams.change (fun sid stream =>
            if sid ∈ observed && stream.state != .idle then
              { stream with peerSaw := true }
            else stream) })
      else return ({}, c)
    | .settings entries => return ReceiveSettings c entries
    | .settingsAck => return ReceiveAck c
    | _ => return (out, c)
  -- RFC 9113 section 6.3: "Sending or receiving a PRIORITY frame does not
  -- affect the state of any stream (Section 5.1). The PRIORITY frame can be
  -- sent on a stream in any state, including "idle"". Identifiers are used
  -- up only by opening or reserving (5.1.1), so no stream and no
  -- high-water mark changes.
  if let .priority _ := m then return (out, c)
  let s := Lookup c id
  if d == .receive && s.state == .halfClosedLocal then
    if let .windowUpdate _ := m then return (out, c)
  if let .reset e := m then
    if RfcState s.state == .closed then return (out, c)
    if d == .receive && e == .noError && c.role == .client && s.recvPhase == .ended then
      return (out, Put c id { s with state := .closed, sendPhase := .ended,
                                     resetReceived := true, closedAt := CloseMark c })
    let (resetOut, c') := Reset c id e (d == .send)
    return ({ out with events := resetOut.events }, c')
  if let .pushPromise promised := m then
    let reserved : Stream := {
      state := (if d == .send then .reservedLocal else .reservedRemote)
      sendWindow := c.peerSettings.initialWindowSize
      recvWindow := c.localSettings.initialWindowSize
      sendPhase := (if d == .receive then .ended else .initial)
      recvPhase := (if d == .send then .ended else .initial)
      endDelivered := d == .send
      requested := true }
    -- RFC 9113 sections 5.1.1 and 6.8: a promise received after our GOAWAY
    -- for a stream above its last stream identifier is validated like any
    -- other and still uses up the promised identifier, but the stream "will
    -- not be processed": it is not offered to the application and ends as
    -- refused, as Shutdown ends the ones promised before the GOAWAY. Frames
    -- on it are then Ignored.
    if d == .receive && c.goawaySent.any (fun last => decide (last < promised)) then
      return ({ out with events := [] }, Establish c promised (Refused reserved (CloseMark c)))
    return ({ out with events := if d == .receive then [.promised promised id] else [.opened promised] },
      Establish c promised reserved)
  let c' := DebitConnection c d m
  if RfcState s.state == .closed then return (out, DiscardData c' m)
  let state := match Transition s.state d m with | .accept next => next | _ => s.state
  let sw := if s.state == .idle then (c.peerSettings.initialWindowSize : Int) else s.sendWindow
  let rw := if s.state == .idle then (c.localSettings.initialWindowSize : Int) else s.recvWindow
  let s' := { s with
    state := state
    sendWindow := sw
    recvWindow := rw
    sendPhase := if d == .send then NextPhase s.sendPhase m else s.sendPhase,
    recvPhase := if d == .receive then NextPhase s.recvPhase m else s.recvPhase,
    closedAt := if RfcState state == .closed then CloseMark c else s.closedAt }
  let s' := match m with
    | .data bytes padding _ =>
      if d == .send then { s' with
        sendWindow := s'.sendWindow - (bytes + padding : Nat)
        sendAwaitsPositive := s'.sendAwaitsPositive ||
          decide (s'.sendWindow - (bytes + padding : Nat) < 0)
        sentContent := s'.sentContent + bytes }
      else { s' with recvWindow := s'.recvWindow - (bytes + padding : Nat),
                     received := s'.received + bytes, owed := s'.owed + padding }
    | .windowUpdate more =>
      if d == .receive then { s' with
        sendWindow := s'.sendWindow + more
        sendAwaitsPositive := decide (s'.sendWindow + more < 0) ||
          (s'.sendAwaitsPositive && !decide (0 < s'.sendWindow + more)) }
      else { s' with recvWindow := s'.recvWindow + more, owed := s'.owed - more }
    | _ => s'
  let events := match m with
    | .headers _ =>
      if s.state == .idle then
        if d == .send then [Event.opened id] else [.request id]
      else if d == .receive && s.recvPhase == .initial then [.response id] else []
    | _ => []
  -- RFC 9113 section 8.7: a request or response head indicated here has
  -- been passed to the application.
  let s' := if events.isEmpty then s' else { s' with passed := s'.passed || d == .receive }
  let s' := match m with
    | .headers _ =>
      if s.state == .idle then { s' with requested := true }
      else if d == .receive && c.role == .client then { s' with responded := true }
      else if d == .send && c.role == .server then { s' with responded := true }
      else s'
    | _ => s'
  return ({ out with events := events }, Establish c' id s')

/- RFC 9113 sections 5.1, 5.4.2, 6.1 and 6.6. Permitted handling of
   otherwise valid frames on closed streams: minimal processing, a timed
   additional STREAM_CLOSED reset, or a connection STREAM_CLOSED or
   PROTOCOL_ERROR where the state and causal observations permit it.
   DATA always consumes connection credit unless the connection fails.
   PUSH_PROMISE still reserves its child when minimally processed. -/
inductive ClosedPolicy where
  | discard | reset | streamClosed | protocolError
  deriving DecidableEq, Repr

/- RFC 9113 sections 5.1, 5.1.2, 5.4.1, 5.4.2, 6.1 and 6.6. The choices the
   RFC leaves to the receiver of a frame. escalate: "An endpoint MAY choose
   to treat a stream error as a connection error" (5.4.1). retry: the code
   for a HEADERS beyond our concurrent-stream limit, "PROTOCOL_ERROR or
   REFUSED_STREAM. The choice of error code determines whether the endpoint
   wishes to enable automatic retry" (5.1.2). closed: the closed-stream
   behavior, used only where ClosedPermitted allows it. -/
structure Choice where
  escalate : Bool := false
  retry : Bool := true
  closed : ClosedPolicy := .discard
  deriving DecidableEq, Repr

/- RFC 9113 section 5.1. The peer has received the frames that closed the
   stream: it acknowledged a SETTINGS frame we sent after the close ("an
   endpoint that sends a SETTINGS frame after closing a stream can safely
   treat receipt of a DATA frame on that stream as an error after receiving
   an acknowledgment of the settings"). A skipped identifier (5.1.1) was
   never opened, and the peer knows it is closed. -/
def Seen (c : Connection) (id : Nat) : Bool :=
  (c.streams id).peerSaw || (c.streams id).state == .idle ||
    (c.streams id).closedAt < c.settingsAcked

/- RFC 9113 sections 5.1 and 5.4.2. We reset the stream and the peer may
   not have received the RST_STREAM yet: "An endpoint that sends a
   RST_STREAM frame on a stream that is in the "open" or "half-closed
   (local)" state could receive any type of frame ... An endpoint MUST
   minimally process and then discard any frames it receives in this
   state", and 6.6: "an endpoint that has sent RST_STREAM on the associated
   stream MUST handle PUSH_PROMISE frames that might have been created
   before the RST_STREAM frame is received and processed". -/
def Racing (c : Connection) (id : Nat) : Bool := (c.streams id).racing && !Seen c id

/- RFC 9113 sections 5.1, 5.4.2, 6.1 and 6.6. Section 5.1 expressly permits
   minimal processing for every closed stream. It is mandatory while a
   locally reset stream can still have frames in flight. A reset is never
   sent in response to RST_STREAM or instead of processing a promise; any
   additional reset waits more than the measured RTT since the last one.
   WINDOW_UPDATE and RST_STREAM in flight are tolerated. Causal evidence
   that the peer saw the close permits connection PROTOCOL_ERROR.
   Malformed frame syntax remains subject to sections 4.2 and 6. -/
def ClosedPermitted (c : Connection) (id : Nat) (m : Message) : ClosedPolicy → Bool
  | .discard => true
  | .reset => !Racing c id && (match m with
      | .reset _ | .pushPromise _ => false
      | _ => (Seen c id || (match m with | .data _ _ _ => true | _ => false)) &&
        match (c.streams id).resetAt with
        | none => true
        | some sent => sent + c.rtt < c.now)
  | .streamClosed => !Racing c id && (Seen c id ||
      match m with | .windowUpdate _ | .reset _ => false | _ => true)
  | .protocolError => Seen c id ||
      (!Racing c id && match m with | .pushPromise _ => true | _ => false)

/- RFC 9113 sections 5.1 and 6.1: choose minimal processing whenever the
   requested closed-stream response is unavailable. This includes DATA
   window accounting and does not relax single-frame syntax validation. -/
def ClosedDefault (c : Connection) (id : Nat) (m : Message) : ClosedPolicy :=
  if ClosedPermitted c id m .discard then .discard else .reset

/- RFC 9113 sections 5.1, 5.4.2, 6.1 and 6.6. The chosen closed-stream
   behavior, or ClosedDefault when the choice is not permitted here.
   A RST_STREAM sent on a closed stream changes no stream state and
   discards no content already received; DATA still counts toward the
   connection window and is consumed. -/
noncomputable def Closed (ch : Choice) (c : Connection) (id : Nat) (m : Message) : Output × Connection :=
  match (if ClosedPermitted c id m ch.closed then ch.closed else ClosedDefault c id m) with
  | .discard => AcceptFrame c .receive id m
  | .reset =>
    ({ wire := [.frame id (.reset .streamClosed)], processFields := CarriesFields .receive m },
     Put (DiscardData (DebitConnection c .receive m) m) id
       { Lookup c id with resetAt := some c.now })
  | .streamClosed => Fail c .streamClosed
  | .protocolError => Fail c .protocolError

/- RFC 9113 section 5.3.2. PRIORITY is never a closed-stream error. -/
def Policed : Message → Bool
  | .priority _ => false
  | _ => true

/- RFC 9113 section 5.1.2. The refusal code the receiver chose. -/
def StreamCode (ch : Choice) (e : ErrorCode) : ErrorCode :=
  if e == .refusedStream && !ch.retry then .protocolError else e

/- RFC 9113 sections 5.1, 5.4.1, 5.4.2, 6.8 and 6.9. No RST_STREAM response
   to reset, including malformed reset input. Stream errors preserve
   connection accounting, or become connection errors by the receiver's
   choice (5.4.1). Ignored frames still count toward the connection window
   and still have their field blocks decompressed (6.8: "HEADERS,
   PUSH_PROMISE, and CONTINUATION frames MUST be minimally processed"). -/
noncomputable def HandleFrame (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message) : Output × Connection :=
  if d == .receive && (match m with
      | .data bytes padding last => !DataAllowed c.recvWindow c.recvWindow bytes padding last
      | _ => false) then Fail c .flowControlError else
  if Ignored c d id m then
    ({ processFields := CarriesFields d m }, DiscardData (DebitConnection c d m) m) else
  match FrameError c d id m with
  | none =>
    if d == .receive && id != 0 && Policed m && RfcState (Lookup c id).state == .closed then
      Closed ch c id m
    else AcceptFrame c d id m
  | some .blocked => ({}, c)
  | some (.connection e) => Fail c e
  | some (.stream e) =>
    match m with
    | .reset _ => Fail c e
    | _ =>
      if ch.escalate || (Lookup c id).state == .idle &&
          (match m with | .headers _ | .interim _ => false | _ => true) then
        Fail c (StreamCode ch e) else
      -- RFC 9113 sections 5.4.2 and 6.9: a stream error on a stream that is
      -- already closed (a zero WINDOW_UPDATE) is reported by RST_STREAM. It
      -- changes no stream state and discards no content already received,
      -- like the STREAM_CLOSED reply of 6.1 (Closed).
      -- A closed stream with no stored record (a skipped identifier, 5.1.1,
      -- or a retired record) has no memory of a RST_STREAM received on it,
      -- after which none may be sent (6.4). There the error is reported as a
      -- connection error, which 5.4.1 always allows.
      if RfcState (Lookup c id).state == .closed then
        if (c.streams id).state == .idle then Fail c (StreamCode ch e) else
        ({ wire := [.frame id (.reset (StreamCode ch e))], processFields := CarriesFields d m },
         Put (DiscardData (DebitConnection c d m) m) id
           { Lookup c id with resetAt := some c.now }) else
      let (out, c') := Reset (DiscardData (DebitConnection c d m) m) id (StreamCode ch e) true
      ({ out with processFields := CarriesFields d m }, c')

/- RFC 9113 sections 4.3, 5.1, 5.1.1, 5.4.1 and 8.1.1. "Malformed requests
   or responses that are detected MUST be treated as a stream error ... of
   type PROTOCOL_ERROR" (8.1.1), and the block is still decompressed (4.3).
   On a live stream that is a reset. A HEADERS on an idle stream opens it
   ("Receiving a HEADERS frame causes the stream to become "open"", 5.1),
   so the new stream is opened and reset, with a reset notification.
   On a closed stream the frame gets the closed-stream
   behavior chosen (5.1). "An endpoint MAY choose to treat a stream error
   as a connection error" (5.4.1): escalate. -/
noncomputable def ProtocolFault (ch : Choice) (c : Connection) (id : Nat) (endStream : Bool) : Output × Connection :=
  let s := Lookup c id
  if RfcState s.state == .closed then Closed ch c id (.headers endStream)
  else if ch.escalate then Fail c .protocolError
  else if s.state == .idle then
    let opened := Establish c id { s with
      state := Finish .opened .receive endStream
      sendWindow := c.peerSettings.initialWindowSize
      recvWindow := c.localSettings.initialWindowSize
      requested := true }
    let (out, c') := Reset opened id .protocolError true
    ({ out with processFields := true }, c')
  else
    let (out, c') := Reset c id .protocolError true
    ({ out with processFields := true }, c')

/- RFC 9113 sections 4.3, 5.1, 6.8 and 8.1.1. A malformed HEADERS block:
   ignored after our GOAWAY like any other, and a stream-state error first
   if the frame itself is not allowed, else the 8.1.1 stream error. -/
noncomputable def MalformedHeaders (ch : Choice) (c : Connection) (id : Nat) (endStream : Bool) : Output × Connection :=
  if Ignored c .receive id (.headers endStream) then ({ processFields := true }, c)
  else match FrameError c .receive id (.headers endStream) with
    | some _ => HandleFrame ch c .receive id (.headers endStream)
    | none => ProtocolFault ch c id endStream

/- RFC 9113 sections 5.4.2, 6.6 and 8.4.1. "If a client receives a
   PUSH_PROMISE that does not include a complete and valid set of header
   fields or the :method pseudo-header field identifies a method that is not
   safe, it MUST respond on the promised stream with a stream error ... of
   type PROTOCOL_ERROR." The frame is processed as PUSH_PROMISE (reserving
   the promised stream, or the error that frame itself causes), and the
   promised stream it reserved is then reset, or the connection fails if
   the receiver escalates the stream error (5.4.1). -/
noncomputable def MalformedPromise (ch : Choice) (c : Connection) (id promised : Nat) : Output × Connection :=
  let (o, c') := HandleFrame ch c .receive id (.pushPromise promised)
  if c'.failure.isNone && (c'.streams promised).state == .reservedRemote then
    if ch.escalate then
      let (f, c'') := Fail c' .protocolError
      ({ f with processFields := true }, c'')
    else
    let (r, c'') := Reset c' promised .protocolError true
    ({ wire := o.wire ++ r.wire, events := r.events, processFields := true }, c'')
  else (o, c')

/- RFC 9113 section 8.1. "An endpoint ... can send zero or more HEADERS
   frames containing the message headers of informational (1xx) HTTP
   responses" before the final one. A 1xx head from a client, after the final
   head, or with END_STREAM ("A HEADERS frame with the END_STREAM flag set that
   carries an informational status code is malformed") is malformed, and so is
   101: "HTTP/2 does not support the 101 (Switching Protocols) informational
   status code" (section 8.6). A valid one is indicated on its own, moves the
   stream as HEADERS without END_STREAM does, and leaves the final response
   still expected. Stream-state errors are those of HEADERS. On a closed
   stream it gets the closed-stream behavior chosen (5.1); discarded, it
   gives no indication. -/
noncomputable def Informational (ch : Choice) (c : Connection) (id : Nat) (endStream : Bool) (status : Nat) : Output × Connection :=
  let s := Lookup c id
  if Ignored c .receive id (.headers endStream) then ({ processFields := true }, c)
  else if c.role == .server || endStream || status == 101 || status < 100 || 199 < status ||
      (s.state != .idle && RfcState s.state != .closed && s.recvPhase != .initial) then
    MalformedHeaders ch c id endStream
  else match FrameError c .receive id (.headers false) with
    | some _ => HandleFrame ch c .receive id (.headers false)
    | none =>
      if RfcState s.state == .closed then Closed ch c id (.headers false)
      else
        let next := match Transition s.state .receive (.headers false) with
          | .accept n => n
          | _ => s.state
        ({ events := [.informational id status], processFields := true },
         Put c id { s with state := next, passed := true })

/- RFC 9113 sections 4.3, 6.10, 8.1, 8.1.1 and 8.4.1. A whole field block,
   by what the decoder found in it. -/
/- RFC 9113 sections 8.1 and 8.1.1. A valid header section declaring a
   content-length of n. It is processed as HEADERS; if it starts the
   message on a live stream, the stream records n, which Length checks
   against the content that follows. With END_STREAM the message has no
   content, so a nonzero n makes it malformed ("does not equal the sum of
   the DATA frame payload lengths"). On trailers, or a stream that is not
   live, the value bounds nothing and the block is processed as done. -/
noncomputable def Sized (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (n : Nat)
    (keep : Nat → Nat := capLength) : Output × Connection :=
  let s := Lookup c id
  if !(s.state == .idle || (RfcState s.state != .closed && s.recvPhase == .initial)) then
    HandleFrame ch c .receive id (.headers e)
  else if e && n != 0 then MalformedHeaders ch c id e
  else
    let (o, c') := HandleFrame ch c .receive id (.headers e)
    let s' := Lookup c' id
    if c'.failure.isNone && s'.state != .idle && RfcState s'.state != .closed then
      (o, Put c' id { s' with declared := some (keep n) })
    else (o, c')

/- RFC 9113 sections 8.1, 8.1.1, 8.3, 8.4 and 8.5: these are semantic
   facts extracted from the actual decoded Hpack.Field list, not application
   permission to declare an arbitrary block valid. A request has exactly one
   method, and therefore cannot be both HEAD and CONNECT. Header validation
   must use the stored phase: pseudo-headers are forbidden in trailers and
   a response to HEAD has no content regardless of Content-Length.
   CONNECT's authority, absent scheme/path and successful TCP establishment
   are checked before entering tunnel mode; non-2xx responses remain HTTP. -/
noncomputable def SemanticHeaders (ch : Choice) (c : Connection) (id : Nat)
    (last : Bool) (f : Fields) (keep : Nat → Nat := capLength) : Output × Connection :=
  let s := Lookup c id
  match f with
  | .request head connect length =>
    if c.role != .server || s.recvPhase != .initial || (head && connect) then
      MalformedHeaders ch c id last
    else
      let (o, c') := match length with
        | none => HandleFrame ch c .receive id (.headers last)
        | some n => Sized ch c id last n keep
      if (Lookup c' id).failed || c'.failure.isSome || Ignored c .receive id (.headers last) then (o, c')
      else (o, Put c' id { Lookup c' id with headRequested := head, connectRequested := connect })
  | .response status length =>
    if c.role != .client || s.recvPhase != .initial || status < 100 || 599 < status then
      MalformedHeaders ch c id last
    else if status < 200 then Informational ch c id last status
    else
      let tunnel := s.connectRequested && status < 300
      let empty := !tunnel && (s.headRequested || status == 204 || status == 304)
      let (o, c') := if empty || tunnel then HandleFrame ch c .receive id (.headers last)
        else match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n keep
      if (Lookup c' id).failed || c'.failure.isSome || RfcState s.state == .closed ||
          Ignored c .receive id (.headers last) then (o, c')
      else (o, Put c' id { (Lookup c' id) with
        noContent := empty
        tunnel := tunnel
        declared := if empty || tunnel then none else length.map keep })
  | .trailers pseudo =>
    if pseudo || s.recvPhase != .body || !last then MalformedHeaders ch c id last
    else HandleFrame ch c .receive id (.headers last)
  | _ => MalformedHeaders ch c id last

/- RFC 9113 sections 8.1 and 8.5: the same metadata applies to locally
   encoded header sections. The HTTP layer validates individual fields;
   the engine enforces their relationship to earlier frames and content.
   The proxy signals a completed outbound TCP connection before a 2xx CONNECT
   response. DATA and FIN are then relayed in order via the tunnel events. -/
noncomputable def SendHeaders (c : Connection) (id : Nat) (last : Bool)
    (f : Fields) (keep : Nat → Nat := capLength) : Output × Connection :=
  let s := Lookup c id
  let send (length : Option Nat) (empty tunnel : Bool) :=
    if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
    let (o, c') := HandleFrame {} c .send id (.headers last)
    if o.wire.isEmpty then (o, c') else
      (o, Put c' id { (Lookup c' id) with
        sendDeclared := if empty || tunnel then none else length.map keep
        sendNoContent := empty
        tunnel := tunnel })
  match f with
  | .request head connect length =>
    if c.role != .client || s.state != .idle || (head && connect) then ({}, c)
    else
      let (o, c') := send length false false
      if o.wire.isEmpty then (o, c') else
        (o, Put c' id { Lookup c' id with headRequested := head, connectRequested := connect })
  | .response status length =>
    if c.role != .server || s.sendPhase != .initial || status < 100 || 599 < status then ({}, c)
    else if status < 200 then
      if last then ({}, c) else HandleFrame {} c .send id (.interim status)
    else if s.connectRequested && status < 300 && !s.connectReady then ({}, c)
    else send length (!(s.connectRequested && status < 300) &&
      (s.headRequested || status == 204 || status == 304))
      (s.connectRequested && status < 300)
  | .trailers pseudo =>
    if pseudo || s.sendPhase != .body || !last then ({}, c)
    else HandleFrame {} c .send id (.headers last)
  | _ => ({}, c)

noncomputable def Complete (ch : Choice) (c : Connection) (id : Nat) (b : Block) (f : Fields)
    (keep : Nat → Nat := capLength) : Output × Connection :=
  match b, f with
  | _, .more => ({}, c)
  | .headers _ e, .done => HandleFrame ch c .receive id (.headers e)
  | .headers _ e, .sized n => Sized ch c id e n keep
  | .promise _ p, .sized _ => HandleFrame ch c .receive id (.pushPromise p)
  | .headers _ e, .informational st => Informational ch c id e st
  | .headers _ e, .malformed => MalformedHeaders ch c id e
  | .promise _ p, .done => HandleFrame ch c .receive id (.pushPromise p)
  | .promise _ p, .informational _ | .promise _ p, .malformed => MalformedPromise ch c id p
  | .headers _ e, .request _ _ _ | .headers _ e, .response _ _
  | .headers _ e, .trailers _ => SemanticHeaders ch c id e f keep
  | .promise _ p, .request head connect length =>
    if connect || length.any (· != 0) then MalformedPromise ch c id p
    else
      let (o, c') := HandleFrame ch c .receive id (.pushPromise p)
      if c'.failure.isNone && o.events.contains (.promised p id) then
        (o, Put c' p { c'.streams p with headRequested := head }) else (o, c')
  | .promise _ p, .response _ _ | .promise _ p, .trailers _ => MalformedPromise ch c id p

/- RFC 9113 sections 4.3, 6.3 and 6.10. "Field blocks MUST be transmitted as
   a contiguous sequence of frames, with no interleaved frames of any other
   type or from any other stream." A received HEADERS or PUSH_PROMISE without
   END_HEADERS opens a block; only CONTINUATION on its stream may follow, and
   the one with END_HEADERS makes the block one frame. Anything else is a
   connection PROTOCOL_ERROR, PRIORITY included ("A PRIORITY frame cannot be
   sent between consecutive frames that comprise a single field block").
   This endpoint sends complete blocks, and its own sends involve no
   receiver choice. "Implementations MUST discard frames that have unknown
   or unsupported types ... However, extension frames that appear in the
   middle of a field block ... MUST be treated as a connection error ... of
   type PROTOCOL_ERROR" (5.5): an unknown frame outside a block is
   discarded with no other effect, and inside one fails the connection. -/
noncomputable def Assemble (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (keep : Nat → Nat := capLength) : Output × Connection :=
  if d == .send then HandleFrame {} c d id m else
  match c.block, m with
  | some b, .continuation f =>
    if b.stream == id then
      match f with
      | .more => ({}, c)
      | _ => Complete ch { c with block := none } id b f keep
    else Fail c .protocolError
  | some _, _ => Fail c .protocolError
  | none, .continuation _ => Fail c .protocolError
  | none, .unknown _ =>
    if (Lookup c id).tunnel && Active (Lookup c id).state then
      if ch.escalate then Fail c .protocolError else Reset c id .protocolError true
    else ({}, c)
  | none, .interim st => Informational ch c id false st
  | none, .headersFrame e _ f =>
    match f with
    | .more =>
      if id == 0 then Fail c .protocolError else ({}, { c with block := some (.headers id e) })
    | _ => Complete ch c id (.headers id e) f keep
  | none, .pushPromiseFrame p f =>
    match f with
    | .more =>
      if id == 0 then Fail c .protocolError else ({}, { c with block := some (.promise id p) })
    | _ => Complete ch c id (.promise id p) f keep
  | none, m => HandleFrame ch c .receive id m

/- RFC 9113 sections 4.2, 6.1 and 6.3. A received frame whose length is
   wrong where 4.2 lets the error be scoped to a stream: DATA longer than
   our SETTINGS_MAX_FRAME_SIZE, with its whole payload length, and PRIORITY
   with a length other than 5 octets. -/
inductive SizeFault where
  | data (length : Nat)
  | priority
  deriving DecidableEq, Repr

/- RFC 9113 sections 4.2, 5.1, 5.4.1, 5.4.2, 6.1, 6.3, 6.4, 6.8 and 6.9.
   "An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame
   exceeds the size defined in SETTINGS_MAX_FRAME_SIZE ... A frame size
   error in a frame that could alter the state of the entire connection
   MUST be treated as a connection error (Section 5.4.1); this includes
   ... any frame with a stream identifier of 0" (4.2), and "A PRIORITY
   frame with a length other than 5 octets MUST be treated as a stream
   error (Section 5.4.2) of type FRAME_SIZE_ERROR" (6.3).
   - The whole DATA payload counts against the connection window unless
     the connection fails: "This is necessary even if the frame is in
     error" (6.9). More than the connection window is its
     FLOW_CONTROL_ERROR, as for any DATA (6.9.1).
   - After our GOAWAY, a frame on a peer stream above the last is ignored
     (6.8).
   - A size violation still requires FRAME_SIZE_ERROR (4.2). If another
     RST_STREAM is unavailable during a reset race or before one RTT,
     report it as a connection error under 5.4.1.
   - The receiver may treat the stream error as a connection error (5.4.1).
     It must where the stream cannot be reset: "RST_STREAM frames MUST NOT
     be sent for a stream in the "idle" state" (6.4). DATA on a reserved
     stream is a connection error by 5.1 as well.
   - Otherwise the stream error is a RST_STREAM of type FRAME_SIZE_ERROR
     (5.4.2), which closes a live stream (Reset). On a closed stream it
     changes no state, like the STREAM_CLOSED reply of 6.1. -/
noncomputable def SizeError (ch : Choice) (c : Connection) (id : Nat) (f : SizeFault) : Output × Connection :=
  let m : Message := match f with | .data n => .data n 0 false | .priority => .priority 0
  let c' := DiscardData (DebitConnection c .receive m) m
  let s := Lookup c id
  let connectionScope := s.state == .idle || (match f with
    | .data _ => s.state == .reservedLocal || s.state == .reservedRemote
    | .priority => false)
  if id == 0 || id > MaxWindow then Fail c .frameSizeError
  else if (match f with
      | .data n => !DataAllowed c.recvWindow c.recvWindow n 0 false
      | .priority => false) then Fail c .flowControlError
  else if Ignored c .receive id m then
    -- RFC 9113 section 4.2: a frame-size violation still requires an
    -- error. A connection error also avoids sending RST_STREAM on an idle
    -- stream we deliberately did not establish after GOAWAY.
    Fail c .frameSizeError
  else if RfcState s.state == .closed && (Racing c id ||
      s.resetAt.any (fun sent => c.now ≤ sent + c.rtt)) then Fail c .frameSizeError
  else if ch.escalate || connectionScope then Fail c .frameSizeError
  else if RfcState s.state == .closed then
    ({ wire := [.frame id (.reset .frameSizeError)] }, Put c' id { s with resetAt := some c.now })
  else Reset c' id .frameSizeError true

/- RFC 9113 sections 5.1, 5.4, 6.5.2 and 6.8. Frames include both directions;
   application Read causes Deliver. Pause represents an idle scheduler turn.
   Timeout cancellation is an application policy expressed as an ordinary reset.
   Shutdown sends a graceful GOAWAY naming the given last stream.
   sizeError is a received frame with a stream-scoped size error (4.2). -/
inductive Input where
  | frame (d : Direction) (stream : Nat) (message : Message)
  | sizeError (stream : Nat) (fault : SizeFault)
  | settings (values : Settings)
  | deliver (stream bytes : Nat)
  | endStream (stream : Nat)
  | closed (stream : Nat)
  | connectionError (error : ErrorCode)
  | shutdown (lastStream : Nat)
  | finish
  | pause
  | sendHeaders (stream : Nat) (endStream : Bool) (fields : Fields)
  | tick (milliseconds : Nat)
  | settingsTimeout
  | transportLost
  | terminate
  | tunnelConnected (stream : Nat)
  | tunnelFailed (stream : Nat)
  deriving DecidableEq, Repr

/- RFC 9113 section 6.8. No stream is open or reserved. -/
def Quiet (c : Connection) : Bool :=
  (c.streams.keys (max c.localHigh c.remoteHigh)).all fun id =>
    (Lookup c id).state == .idle || RfcState (Lookup c id).state == .closed

/- RFC 9113 section 6.8. A graceful GOAWAY's last stream: at least every
   peer stream whose frames were passed to the application (Stream.passed;
   "the highest-numbered stream identifier for which the sender of the
   GOAWAY frame might have taken some action on or might yet take action
   on ... "processed" means that some data from the stream was passed to
   some higher layer of software"; "The last stream identifier can be set
   to 0 if no streams were processed"). Peer streams that were never passed
   on, such as ones refused with REFUSED_STREAM (8.7), may lie above it, so
   the peer can retry them, and so may a stream the peer promised whose
   response was not passed on. It is a valid identifier, and never more than
   an earlier GOAWAY named ("Endpoints MUST NOT increase the value they send
   in the last stream identifier"). Any such value is allowed, so the
   two-step shutdown is expressible: first 2^31-1 ("A server that is
   attempting to gracefully shut down a connection SHOULD send an initial
   GOAWAY frame with the last stream identifier set to 2^31-1 and a NO_ERROR
   code"), then "another GOAWAY frame with an updated last stream identifier"
   ("An endpoint MAY send multiple GOAWAY frames"). -/
def GoawayAllowed (c : Connection) (last : Nat) : Prop :=
  (∀ id, id ≠ 0 → Local c id = false → last < id → id ≤ MaxWindow →
      (Lookup c id).passed = false) ∧
    last ≤ MaxWindow ∧ ∀ l, c.goawaySent = some l → last ≤ l

noncomputable def goawayAllowedCheck (c : Connection) (last : Nat) : Bool :=
  decide (last ≤ MaxWindow) && c.goawaySent.all (fun before => decide (last ≤ before)) &&
    c.streams.every (fun id stream =>
      !(id != 0 && !Local c id && decide (last < id) && decide (id ≤ MaxWindow)) || !stream.passed)

@[simp] theorem goawayAllowedCheck_true (c : Connection) (last : Nat) :
    goawayAllowedCheck c last = true ↔ GoawayAllowed c last := by
  have sent : c.goawaySent.all (fun before => decide (last ≤ before)) = true ↔
      ∀ before, c.goawaySent = some before → last ≤ before := by
    cases c.goawaySent <;> simp
  have passed (id : Nat) : (Lookup c id).passed = (c.streams id).passed := by
    simp only [Lookup, apply_ite Stream.passed, ite_self]
  simp only [goawayAllowedCheck, Bool.and_eq_true, decide_eq_true_eq, sent]
  rw [Records.every_iff _ _ (by intro id; simp)]
  constructor
  · rintro ⟨⟨size, earlier⟩, checked⟩
    refine ⟨?_, size, earlier⟩
    intro id nonzero peer above valid
    have atId := checked id
    simpa [nonzero, peer, above, valid, passed] using atId
  · rintro ⟨processed, size, earlier⟩
    refine ⟨⟨size, earlier⟩, fun id => ?_⟩
    by_cases eligible : (id != 0 && !Local c id && decide (last < id) && decide (id ≤ MaxWindow)) = true
    · have conditions := eligible
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at conditions
      have unpassed := processed id conditions.1.1.1 conditions.1.1.2 conditions.1.2 conditions.2
      simpa [eligible, passed] using unpassed
    · simp [eligible]

/- RFC 9113 sections 6.8 and 8.7. A peer stream above the last stream of
   our GOAWAY that is still open or reserved: "Once the GOAWAY is sent, the
   sender will ignore frames sent on streams initiated by the receiver if
   the stream has an identifier higher than the included last stream
   identifier", and the peer treats it as not processed. GoawayAllowed
   leaves only streams never passed on here, such as one the peer promised
   whose response was not passed on. It ends as refused, with no reset
   sent. -/
def Abandoned (c : Connection) (last id : Nat) : Bool :=
  id != 0 && !Local c id && last < id && (Lookup c id).state != .idle &&
    RfcState (Lookup c id).state != .closed

def Shutdown (c : Connection) (last : Nat) : Output × Connection :=
  let dropped := (c.streams.keys c.remoteHigh).filter (Abandoned c last)
  ({ wire := [.goaway last .noError],
     events := dropped.map (fun id => Event.reset id .refusedStream) },
   { c with
       goawaySent := some last
       firstGoawayAt := c.firstGoawayAt.or (some c.now)
       owed := c.owed + (dropped.map (fun id => Undelivered (Lookup c id))).sum
       streams := c.streams.change (fun id stream =>
         if Abandoned c last id then Refused (Lookup c id) (CloseMark c) else stream) })

@[simp] theorem shutdown_stream (c : Connection) (last id : Nat) :
    (Shutdown c last).2.streams id =
      if Abandoned c last id then Refused (Lookup c id) (CloseMark c) else c.streams id := by
  apply Records.get_change
  intro erased
  have unused : Abandoned c last id = false := by
    simp only [Abandoned, Lookup, erased]
    split_ifs <;> simp [RfcState]
  simp [unused]

/- RFC 9113 sections 5.4.3 and 8.7: transport loss supplies no assurance
   that active requests were unprocessed. Report them as uncertain, never
   REFUSED_STREAM. The HTTP layer may retry idempotent requests. Completed
   responses remain available to be read. -/
def TransportLost (c : Connection) : Output × Connection :=
  let affected := (c.streams.keys (max c.localHigh c.remoteHigh)).filter
    fun id => Active (Lookup c id).state && (Lookup c id).recvPhase != .ended
  ({ events := [.transportLost affected] ++
       ((c.streams.keys (max c.localHigh c.remoteHigh)).filter
         fun id => c.role == .server && (Lookup c id).tunnel && Active (Lookup c id).state).map
         Event.tunnelReset },
   { c with transportClosed := true, block := none, streams := c.streams.change (fun id stream =>
       if id ∈ affected then Refused (Lookup c id) (CloseMark c)
       else if Active (Lookup c id).state then
         { Lookup c id with state := .closed, sendPhase := .ended, closedAt := CloseMark c }
       else stream) })

@[simp] theorem transportLost_stream (c : Connection) (id : Nat) :
    (TransportLost c).2.streams id =
      if id ∈ (c.streams.keys (max c.localHigh c.remoteHigh)).filter
          (fun id => Active (Lookup c id).state && (Lookup c id).recvPhase != .ended) then
        Refused (Lookup c id) (CloseMark c)
      else if Active (Lookup c id).state then
        { Lookup c id with state := .closed, sendPhase := .ended, closedAt := CloseMark c }
      else c.streams id := by
  apply Records.get_change
  intro erased
  have inactive : Active (Lookup c id).state = false := by
    simp only [Lookup, erased]
    split_ifs <;> rfl
  have absent : id ∉ (c.streams.keys (max c.localHigh c.remoteHigh)).filter
      (fun id => Active (Lookup c id).state && (Lookup c id).recvPhase != .ended) := by
    simp [inactive]
  simp [inactive, absent]

/- RFC 9113 section 6.5: omission means retain the old value, never reset
   an advertised finite limit to the initially unlimited value. -/
def SnapshotCompatible (c : Connection) (v : Settings) : Bool :=
  let previous := c.unacked.getLast?.getD c.localSettings
  (v.maxConcurrentStreams.isSome || previous.maxConcurrentStreams.isNone) &&
  (v.maxHeaderListSize.isSome || previous.maxHeaderListSize.isNone)

/- RFC 9113 sections 3.4, 5.1, 5.4, 5.2.2, 6.5.3, 6.8, 6.9.1 and 8.1.
   END is delivered only after all buffered content. Reset discards
   undelivered content except that a client retains a completed response
   after a received NO_ERROR reset (section 8.1). Delivered content is
   consumed, so its credit is owed back on the stream and the connection.
   "Clients and servers MUST treat an invalid connection preface as a
   connection error ... of type PROTOCOL_ERROR" (3.4): the peer's preface
   is a SETTINGS frame, so any other first frame is that error. Our own
   SETTINGS are sent only when no maintained window could then exceed
   2^31-1 at the peer (6.9.2). "Endpoints SHOULD always send a GOAWAY frame
   before closing a connection", and "a receiver of a GOAWAY that has no
   more use for the connection SHOULD still send a GOAWAY frame before
   terminating the connection" (6.8): finish sends one if none was sent. -/
noncomputable def Advance (ch : Choice) (c : Connection) (input : Input)
    (keep : Nat → Nat := capLength) : Output × Connection := by
  classical
  exact if c.failure.isSome then ({}, c) else
    match input with
    | .frame d id m =>
      if d == .send then (if c.transportClosed then ({}, c) else Assemble ch c d id m keep)
      else if c.transportClosed then ({}, c)
      else if c.prefaceReceived then Assemble ch c d id m keep
      else match m with
        | .settings _ => Assemble ch { c with prefaceReceived := true } d id m keep
        | _ => Fail c .protocolError
    | .sizeError id f =>
      -- RFC 9113 sections 3.4 and 4.3: it is not the peer's preface
      -- SETTINGS, and no frame may interrupt a field block.
      if c.transportClosed then ({}, c)
      else if !c.prefaceReceived || c.block.isSome then Fail c .protocolError
      else SizeError ch c id f
    | .settings v =>
      if v.Valid && SnapshotCompatible c v && !c.transportClosed && windowsFitCheck c (c.unacked ++ [v]) then
        if c.unacked.length < SettingsLimit then
          ({ wire := [.frame 0 (.settings (Entries c.role v))] },
           { c with unacked := c.unacked ++ [v], waiting := none,
                    unackedEntries := c.unackedEntries ++ [Entries c.role v] })
        else ({}, { c with waiting := some v })
      else ({}, c)
    | .deliver id bytes =>
      let s := Lookup c id
      if !s.failed && 0 < bytes && s.delivered + bytes ≤ s.received then
        ({ events := [if c.role == .server && s.tunnel then .tunnelData id bytes else .data id bytes] }, Put { c with owed := c.owed + bytes } id
          { s with delivered := s.delivered + bytes, owed := s.owed + bytes, passed := true })
      else ({}, c)
    | .endStream id =>
      let s := Lookup c id
      if !s.failed && !s.endDelivered && s.recvPhase == .ended && s.delivered == s.received then
        ({ events := [if c.role == .server && s.tunnel then .tunnelFin id else .endStream id] }, Put c id { s with endDelivered := true })
      else ({}, c)
    | .closed id =>
      let s := Lookup c id
      if !s.failed && !s.closedDelivered && s.state == .closed && s.endDelivered then
        ({ events := [.closed id] }, Put c id { s with closedDelivered := true })
      else ({}, c)
    | .connectionError e => Fail c e
    | .shutdown last =>
      if !c.transportClosed && goawayAllowedCheck c last then Shutdown c last
      else ({}, c)
    | .finish =>
      if (c.goawaySent.isSome || c.goawayReceived.isSome) && !c.transportClosed && Quiet c then
        match c.goawaySent with
        | some _ => ({ wire := [.closeTransport] }, { c with transportClosed := true, block := none })
        | none =>
          ({ wire := [.goaway (LastProcessed c) .noError, .closeTransport] },
           { c with goawaySent := some (LastProcessed c), transportClosed := true, block := none })
      else ({}, c)
    | .pause => ({}, c)
    | .sendHeaders id last fields =>
      if c.transportClosed then ({}, c) else SendHeaders c id last fields keep
    | .tick ms => ({}, { c with now := c.now + ms })
    | .settingsTimeout =>
      if !c.transportClosed && c.settingsSentAt.head?.any
          (fun sent => sent + c.rtt + c.settingsDelay ≤ c.now) then Fail c .settingsTimeout
      else ({}, c)
    | .transportLost => if c.transportClosed then ({}, c) else TransportLost c
    | .terminate =>
      if c.transportClosed then ({}, c) else
      let (o, c') := TransportLost c
      ({ o with wire := [.goaway (LastProcessed c) .noError, .closeTransport] },
       { c' with goawaySent := some (LastProcessed c) })
    | .tunnelConnected id =>
      let s := Lookup c id
      if c.role == .server && s.connectRequested && !c.transportClosed then
        ({}, Put c id { s with connectReady := true }) else ({}, c)
    | .tunnelFailed id =>
      let s := Lookup c id
      if c.role == .server && (s.tunnel || s.connectRequested) && Active s.state && !c.transportClosed then
        Reset c id .connectError true else ({}, c)

/- RFC 9113 section 3.4. "The server connection preface consists of a
   potentially empty SETTINGS frame ... that MUST be the first frame the
   server sends", and the client's magic string "MUST be followed by a
   SETTINGS frame". Every connection starts here: our SETTINGS are the
   first output, and they wait for the peer's ACK (6.5.3). -/
def Initial (r : Role) (ours : Settings) : Connection :=
  { role := r, unacked := [ours], unackedEntries := [Entries r ours] }

def Start (r : Role) (ours : Settings) : Output :=
  { wire := [.frame 0 (.settings (Entries r ours))] }

/- RFC 9113 sections 5.1 through 5.4. This relation is the complete
   specification step, including errors and the effects each step requires:
   a step is permitted exactly when some choice the RFC leaves to the
   receiver (Choice) produces it. -/
def Step (before : Connection) (input : Input) (output : Output) (after : Connection) : Prop :=
  ∃ ch : Choice, Advance ch before input = (output, after)

/- RFC 9113 sections 5.1 through 5.4. Every input has a specified result,
   including forbidden commands, protocol errors and terminal connections. -/
theorem step_total (c : Connection) (i : Input) : ∃ o c', Step c i o c' := by
  exact ⟨(Advance {} c i).1, (Advance {} c i).2, {}, rfl⟩

/- RFC 9113 sections 5.1, 5.4.1 and 5.4.2. The receiver's choices bear only
   on received frames: every other input has the same result for every
   choice. -/
theorem advance_choice_free (ch : Choice) (c : Connection) (i : Input)
    (h : ∀ id m, i ≠ .frame .receive id m) (h' : ∀ id f, i ≠ .sizeError id f) :
    Advance ch c i = Advance {} c i := by
  cases i with
  | frame d id m =>
    cases d with
    | receive => exact absurd rfl (h id m)
    | send => simp [Advance, Assemble]
  | sizeError id f => exact absurd rfl (h' id f)
  | _ => simp [Advance]

/- RFC 9113 sections 5.1 through 5.4. Inputs other than received frames
   have exactly one permitted result. -/
theorem step_local_deterministic (h : ∀ id m, i ≠ .frame .receive id m)
    (h' : ∀ id f, i ≠ .sizeError id f)
    (h₁ : Step c i o₁ c₁) (h₂ : Step c i o₂ c₂) : o₁ = o₂ ∧ c₁ = c₂ := by
  obtain ⟨ch₁, e₁⟩ := h₁
  obtain ⟨ch₂, e₂⟩ := h₂
  rw [advance_choice_free ch₁ c i h h'] at e₁
  rw [advance_choice_free ch₂ c i h h'] at e₂
  have e := e₁.symm.trans e₂
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/- RFC 9113 section 5.1. Closed/refused streams never reopen through a frame. -/
theorem closed_absorbing (d : Direction) (m : Message) (next : State)
    (h : Transition .closed d m = .accept next) : next = .closed := by
  cases d <;> cases m <;> simp_all [Transition, HeadersTransition, RfcState, Forbidden]

/- RFC 9113 section 5.1. Refusal is the same terminal RFC state as closure. -/
theorem refusal_is_closed (d : Direction) (m : Message) :
    Transition .refused d m = Transition .closed d m := by rfl

/- RFC 9113 sections 5.1 and 6.3. Priority neither opens nor closes a stream. -/
theorem priority_preserves (s : State) (d : Direction) :
    Transition s d (.priority dep) = .accept (RfcState s) := by rfl

/- RFC 9113 sections 5.1 and 6.4. Every nonterminal state can advance to
   closure; the only state with no state-changing frame is the RFC terminal one. -/
theorem terminal_exactly_closed (s : State) :
    (¬ ∃ d m next, Transition s d m = .accept next ∧ next ≠ RfcState s) ↔
      RfcState s = .closed := by
  constructor
  · intro h
    cases s with
    | idle => exact False.elim (h ⟨.send, .headers false, .opened, rfl, by decide⟩)
    | closed | refused => rfl
    | _ => exact False.elim (h ⟨.send, .reset .cancel, .closed, rfl, by decide⟩)
  · intro h ⟨d, m, next, step, different⟩
    have hc : Transition s d m = Transition .closed d m := by
      cases s <;> simp_all [RfcState, Transition]
    exact different ((closed_absorbing d m next (hc ▸ step)).trans h.symm)

/- RFC 9113 section 5.1. END_STREAM in either order reaches closed. -/
theorem two_ends_close :
    Finish (Finish .opened .send true) .receive true = .closed ∧
    Finish (Finish .opened .receive true) .send true = .closed := by decide

/- RFC 9113 sections 5.1 and 6.4. Reset on idle is a connection error on
   receipt and forbidden on send; a valid received reset emits no reset reply. -/
theorem idle_reset_forbidden (e : ErrorCode) :
    Transition .idle .receive (.reset e) = .connectionError .protocolError ∧
    Transition .idle .send (.reset e) = .blocked := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 5.1. A half-closed local endpoint cannot send content. -/
theorem half_closed_send_forbidden (b p : Nat) (last : Bool) :
    Transition .halfClosedLocal .send (.data b p last) = .blocked := by rfl

/- RFC 9113 section 5.1. Content arriving after peer END_STREAM is a stream error. -/
theorem half_closed_receive_error (b p : Nat) (last : Bool) :
    Transition .halfClosedRemote .receive (.data b p last) = .streamError .streamClosed := by rfl

/- RFC 9113 section 6.6. An invalid push parent is a connection error. -/
theorem invalid_push_parent (id : Nat) :
    Transition .halfClosedRemote .receive (.pushPromise id) = .connectionError .protocolError := by rfl

/- RFC 9113 section 5.1.2. Reservation does not consume active concurrency. -/
theorem reservations_not_active : Active .reservedLocal = false ∧
    Active .reservedRemote = false := by decide

/- RFC 9113 section 5.1.2. Exhausting a limit blocks a new active stream. -/
theorem limit_blocks (count limit : Nat) (h : limit ≤ count) :
    Room count (some limit) = false := by simp [Room]; omega

/- RFC 9113 section 5.1.1. Fresh IDs cannot be zero, reused or wrap. -/
theorem fresh_bounds (c : Connection) (d : Direction) (id : Nat)
    (h : Fresh c d id = true) : ValidId id ∧
      (if d = .send then c.localHigh else c.remoteHigh) < id := by
  cases d <;> simp_all [Fresh, ValidId, Bool.and_eq_true, Admission.Unused]

/- RFC 9113 section 5.1.1. Neither opening nor reservation can decrease
   either initiator's largest used identifier, including after reset. -/
theorem establish_high_monotone (c : Connection) (id : Nat) (s : Stream) :
    c.localHigh ≤ (Establish c id s).localHigh ∧
    c.remoteHigh ≤ (Establish c id s).remoteHigh := by
  unfold Establish
  split <;> simp [Put]

/- RFC 9113 section 5.1.1. The established stream is the one given. -/
theorem establish_self (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).streams id = s := by
  unfold Establish; split <;> simp [Put]

theorem establish_recv_window (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).recvWindow = c.recvWindow := by
  unfold Establish; split <;> rfl

/- RFC 9113 section 5.1.1. Advancing one name does not overwrite another. -/
theorem put_other (c : Connection) (id other : Nat) (s : Stream) (h : other ≠ id) :
    (Put c id s).streams other = c.streams other := by simp [Put, h]

/- RFC 9113 section 5.1.1. A skipped name is closed rather than reusable. -/
theorem skipped_closed (c : Connection) (id : Nat) (idle : (c.streams id).state = .idle)
    (below : id ≤ if Local c id then c.localHigh else c.remoteHigh) :
    (Lookup c id).state = .closed := by simp [Lookup, idle, below]

/- RFC 9113 section 6.9.1. Valid increments preserve the maximum window. -/
theorem window_increase_bound (h : WindowIncrease before after more) :
    before < after ∧ after ≤ (MaxWindow : Int) := by
  rcases (windowIncrease_arith _ _ _).mp h with ⟨positive, _, equation, bound⟩
  constructor
  · omega
  · exact bound

/- RFC 9113 sections 6.9 and 6.9.1. Accepted increments satisfy the
   arithmetic window specification, including the nonzero requirement. -/
theorem window_check_sound (before : Int) (more : Nat) (h : WindowError before more = none) :
    WindowIncrease before (before + more) more := by
  simp only [WindowError] at h
  split at h
  · contradiction
  · rename_i legal
    split at h
    · contradiction
    · rename_i bound
      simp only [Bool.or_eq_true, decide_eq_true_eq] at legal
      simp only [windowGrant_isNone, decide_eq_true_eq] at bound
      exact (windowIncrease_arith _ _ _).mpr ⟨by omega, by omega, rfl, by omega⟩

/- RFC 9113 section 6.9.1. Accepted DATA fits both windows, except the
   explicitly permitted empty END_STREAM, which consumes no credit. -/
theorem data_respects_windows (h : DataAllowed sw cw bytes padding last = true) :
    (bytes + padding = 0 ∧ last = true) ∨
    (0 ≤ sw ∧ 0 ≤ cw ∧ (bytes + padding : Nat) ≤ sw ∧ (bytes + padding : Nat) ≤ cw) := by
  exact (dataAllowed_arith _ _ _ _ _).mp h

/- RFC 9113 section 6.9.1. Sending positive content cannot make a window negative. -/
theorem debit_nonnegative (before after : Int) (bytes padding : Nat)
    (fits : (bytes + padding : Nat) ≤ before)
    (h : ReceiveDebit before after bytes padding) : 0 ≤ after := by
  simp only [ReceiveDebit, ByteStream.Credit.available_charge,
    ByteStream.Credit.available_ofWindow] at h
  omega

/- RFC 9113 section 6.9.2. SETTINGS never changes connection-level credit. -/
theorem settings_connection_unchanged (c : Connection) (n : Nat) :
    (SettingsWindow c n).sendWindow = c.sendWindow ∧
    (SettingsWindow c n).recvWindow = c.recvWindow := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 6.9.2. Valid SETTINGS applies the exact delta to every
   maintained stream, without saturation or replacement by the new initial value. -/
theorem settings_delta (c : Connection) (n id : Nat) (allowed : SettingsAllowed c n)
    (live : SendMaintained (c.streams id).state = true) :
    InitialWindowChange (c.streams id).sendWindow
      ((SettingsWindow c n).streams id).sendWindow c.peerSettings.initialWindowSize n := by
  have bound := allowed.2 id live
  simp only [windowShift_isSome, decide_eq_true_eq] at bound
  refine (initialWindowChange_arith _ _ _ _).mpr ⟨allowed.1, ?_, ?_⟩
  · simp only [settingsWindow_stream, live, ↓reduceIte]
  · simpa only [settingsWindow_stream, live, ↓reduceIte] using bound

/- RFC 9113 section 6.9.2. A closed stream keeps no window, so a SETTINGS
   change never fails the connection because of one. -/
theorem settings_skip_closed (c : Connection) (n id : Nat)
    (closed : SendMaintained (c.streams id).state = false) :
    (SettingsWindow c n).streams id = c.streams id := by
  simp only [settingsWindow_stream, closed, Bool.false_eq_true, ↓reduceIte]

/- RFC 9113 section 6.9.2. Decreasing initial size can produce a negative
   window; tracking that value is required, not an arithmetic error. -/
theorem settings_can_be_negative (before old new : Nat) (h : before + new < old) :
    (before : Int) + new - old < 0 := by omega

/- RFC 9113 sections 6.9.1 and 6.9.2. Negative stream credit forbids
   every positive-size DATA payload, including one carrying only padding. -/
theorem negative_window_blocks (sw cw : Int) (bytes padding : Nat) (last : Bool)
    (negative : sw < 0) (positive : 0 < bytes + padding) :
    DataAllowed sw cw bytes padding last = false := by
  cases h : DataAllowed sw cw bytes padding last
  · rfl
  · have := (dataAllowed_arith _ _ _ _ _).mp h
    omega

/- RFC 9113 section 6.9.1. Empty DATA with END_STREAM needs no flow credit. -/
theorem empty_end_allowed (sw cw : Int) : DataAllowed sw cw 0 0 true = true :=
  (dataAllowed_arith _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)

/- RFC 9113 sections 5.2 and 6.9.1. A granted reservation cannot overcommit
   any of the three resource constraints it reserves. -/
theorem grant_safe (h : Grant queued outstanding more capacity window connection) :
    more ≤ capacity ∧ (more : Int) ≤ window ∧ (more : Int) ≤ connection := by
  rcases h with ⟨buffer, stream, conn⟩
  constructor
  · omega
  · constructor
    · omega
    · exact conn

/- RFC 9113 section 8.1. DATA cannot precede the initial header block. -/
theorem data_requires_headers (b p : Nat) (last : Bool) :
    SequenceAllowed .initial (.data b p last) = false := by rfl

/- RFC 9113 section 8.1. A nonterminating second header block is malformed. -/
theorem trailers_require_end : SequenceAllowed .body (.headers false) = false := by rfl

/- RFC 9113 sections 5.4.1 and 6.8. Failure is terminal for stream work. -/
theorem failed_connection_stops (c : Connection) (i : Input) (h : c.failure.isSome = true) :
    Advance ch c i = ({}, c) := by simp [Advance, h]

/- RFC 9113 section 6.8. Nothing is sent after the transport close: no
   GOAWAY, SETTINGS, PING or other frame. -/
theorem closed_transport_sends_nothing (c : Connection) (h : c.transportClosed = true)
    (id : Nat) (m : Message) (v : Settings) :
    Advance ch c (.frame .send id m) = ({}, c) ∧ Advance ch c (.settings v) = ({}, c) ∧
    Advance ch c (.shutdown l) = ({}, c) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hf : c.failure <;> simp [Advance, h, hf]
  · cases hf : c.failure <;> simp [Advance, h, hf]
  · cases hf : c.failure <;> simp [Advance, h, hf]

/- RFC 9113 sections 5.4.1 and 6.8. GOAWAY on error carries the last peer
   stream and is followed by the transport-close obligation. -/
theorem error_goaway_closes (c : Connection) (e : ErrorCode) :
    (Fail c e).1.wire = [.goaway (LastProcessed c) e, .closeTransport] ∧
    (Fail c e).2.failure = some e := by exact ⟨rfl, rfl⟩

/- RFC 9113 section 6.8. The error GOAWAY names no stream above the peer's
   highest, and never more than an earlier graceful GOAWAY named. -/
theorem goaway_last_not_increased (c : Connection) :
    LastProcessed c ≤ c.remoteHigh ∧ ∀ l, c.goawaySent = some l → LastProcessed c ≤ l := by
  unfold LastProcessed
  cases c.goawaySent <;> simp

/- RFC 9113 section 6.8. "Receivers of a GOAWAY frame MUST NOT open
   additional streams on the connection." -/
theorem goaway_blocks_open (c : Connection) (id : Nat) (flag : Bool)
    (valid : ValidId id) (h : c.goawayReceived.isSome = true)
    (idle : (Lookup c id).state = .idle) :
    FrameError c .send id (.headers flag) = some .blocked := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [FrameError, big, nz, h, idle]

theorem goaway_blocks_push (c : Connection) (id p : Nat)
    (valid : ValidId id) (h : c.goawayReceived.isSome = true) :
    FrameError c .send id (.pushPromise p) = some .blocked := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [FrameError, big, nz, h]

/- RFC 9113 section 6.8. Sending a GOAWAY does not stop this endpoint
   from opening its own streams: the last stream identifier it names covers
   only peer-initiated streams, and the ban is on the receiver. -/
theorem own_goaway_allows_open (c : Connection) (id : Nat) (m : Message) (l : Nat) :
    FrameError { c with goawaySent := some l } .send id m =
      FrameError { c with goawaySent := none } .send id m := by
  rfl

/- RFC 9113 sections 4.3 and 6.8. Ignored frames change no stream; DATA
   still counts toward the connection window, and is consumed; a field
   block is still decompressed. -/
theorem ignored_frames_change_no_stream (c : Connection) (id : Nat) (m : Message)
    (h : Ignored c .receive id m = true)
    (credit : ∀ bytes padding last, m = .data bytes padding last →
      DataAllowed c.recvWindow c.recvWindow bytes padding last = true) :
    HandleFrame ch c .receive id m =
      ({ processFields := CarriesFields .receive m },
       DiscardData (DebitConnection c .receive m) m) ∧
    (DiscardData (DebitConnection c .receive m) m).streams = c.streams := by
  refine ⟨?_, ?_⟩
  · cases m <;> simp_all [HandleFrame]
  cases m <;> simp [DebitConnection, DiscardData]

theorem ignored_fields_processed (c : Connection) (id : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = true) :
    (HandleFrame ch c .receive id (.headers e)).1.processFields = true := by
  simp [HandleFrame, h, CarriesFields]

theorem ignored_promise_processed (c : Connection) (id p : Nat)
    (h : Ignored c .receive id (.pushPromise p) = true) :
    (HandleFrame ch c .receive id (.pushPromise p)).1.processFields = true := by
  simp [HandleFrame, h, CarriesFields]

/- RFC 9113 section 6.8. The received last stream never increases. -/
theorem received_last_never_increases (c : Connection) (last : Nat) (e : ErrorCode) :
    ∃ l, (ReceiveGoaway c last e).2.goawayReceived = some l ∧ l ≤ last ∧
      ∀ before, c.goawayReceived = some before → l ≤ before := by
  refine ⟨GoawayLast c last, rfl, ?_, ?_⟩
  · unfold GoawayLast; cases c.goawayReceived <;> simp
  · intro before h; simp [GoawayLast, h]

/- RFC 9113 sections 6.8 and 8.7. An unprocessed stream ends refused; every
   other stream, including all at or below the last stream, is unchanged. -/
theorem goaway_refuses_only_unprocessed (c : Connection) (last : Nat) (e : ErrorCode) (id : Nat) :
    (Unprocessed c (GoawayLast c last) id = true →
      ((ReceiveGoaway c last e).2.streams id).state = .closed ∧
      ((ReceiveGoaway c last e).2.streams id).failed = true) ∧
    (Unprocessed c (GoawayLast c last) id = false →
      (ReceiveGoaway c last e).2.streams id = c.streams id) := by
  constructor
  · intro h; simp only [receiveGoaway_stream, h, ↓reduceIte, Refused, and_self]
  · intro h; simp only [receiveGoaway_stream, h, Bool.false_eq_true, ↓reduceIte]

/- RFC 9113 section 6.8. A stream at or below the last stream is processed. -/
theorem below_last_processed (c : Connection) (l id : Nat) (h : id ≤ l) :
    Unprocessed c l id = false := by
  simp [Unprocessed]
  intros
  omega

/- RFC 9113 section 6.8. A graceful GOAWAY is sent exactly when its last
   stream is allowed, with NO_ERROR, and is remembered. -/
theorem shutdown_sends (c : Connection) (last : Nat) (live : c.failure = none)
    (open_ : c.transportClosed = false) (ok : GoawayAllowed c last) :
    Advance ch c (.shutdown last) = Shutdown c last := by
  simp [Advance, live, open_, ok]

theorem shutdown_wire (c : Connection) (last : Nat) :
    (Shutdown c last).1.wire = [.goaway last .noError] ∧
    (Shutdown c last).2.goawaySent = some last := ⟨rfl, rfl⟩

theorem shutdown_refused (c : Connection) (last : Nat) (bad : ¬ GoawayAllowed c last) :
    Advance ch c (.shutdown last) = ({}, c) := by
  cases hf : c.failure <;> simp [Advance, hf, bad]

/- RFC 9113 section 6.8. 2^31-1 is always an allowed first last stream. -/
theorem goaway_max_allowed (c : Connection) (none_ : c.goawaySent = none) :
    GoawayAllowed c MaxWindow :=
  ⟨fun _ _ _ a b => absurd (Nat.lt_of_lt_of_le a b) (Nat.lt_irrefl _), Nat.le_refl _,
   by simp [none_]⟩

/- RFC 9113 sections 6.8 and 8.7. The last stream may be below peer
   streams that were never passed on, such as ones refused before any
   processing; with no stream passed on it may be 0. -/
theorem goaway_zero_allowed (c : Connection) (none_ : c.goawaySent = none)
    (unpassed : ∀ id, (Lookup c id).passed = false) : GoawayAllowed c 0 :=
  ⟨fun id _ _ _ _ => unpassed id, by simp [MaxWindow], by simp [none_]⟩

/- RFC 9113 section 6.8. The recommended two-step shutdown: a first GOAWAY
   naming 2^31-1, then one naming any later last stream at or above every
   peer stream passed on. -/
theorem two_step_shutdown (c : Connection) (l2 : Nat) (live : c.failure = none)
    (open_ : c.transportClosed = false) (none_ : c.goawaySent = none)
    (bound : l2 ≤ MaxWindow)
    (passedBelow : ∀ id, id ≠ 0 → Local c id = false → l2 < id → id ≤ MaxWindow →
      (Lookup c id).passed = false) :
    (Advance ch c (.shutdown MaxWindow)).1.wire = [.goaway MaxWindow .noError] ∧
    (Advance ch (Advance ch c (.shutdown MaxWindow)).2 (.shutdown l2)).1.wire =
      [.goaway l2 .noError] := by
  have ok1 : GoawayAllowed c MaxWindow := goaway_max_allowed c none_
  rw [shutdown_sends c MaxWindow live open_ ok1]
  refine ⟨rfl, ?_⟩
  have same : ∀ id, id ≤ MaxWindow → Lookup (Shutdown c MaxWindow).2 id = Lookup c id := by
    intro id h
    have nl : ¬ MaxWindow < id := by omega
    have na : Abandoned c MaxWindow id = false := by simp [Abandoned, nl]
    have hs : (Shutdown c MaxWindow).2.streams id = c.streams id := by simp [Shutdown, na]
    unfold Lookup
    rw [hs]
    rfl
  have ok2 : GoawayAllowed (Shutdown c MaxWindow).2 l2 :=
    ⟨fun id a b d e => by
        rw [same id e]
        exact passedBelow id a (by simpa [Local, Shutdown] using b) d e,
     bound, by intro l h; simp [Shutdown] at h; omega⟩
  have live1 : (Shutdown c MaxWindow).2.failure = none := by simp [Shutdown, live]
  have open1 : (Shutdown c MaxWindow).2.transportClosed = false := by simp [Shutdown, open_]
  rw [shutdown_sends _ l2 live1 open1 ok2]
  rfl

/- RFC 9113 section 6.8. "Endpoints MUST NOT increase the value they send
   in the last stream identifier." -/
theorem shutdown_never_increases (c : Connection) (last l : Nat) (h : c.goawaySent = some l) :
    ∀ l', (Advance ch c (.shutdown last)).2.goawaySent = some l' → l' ≤ l := by
  intro l' sent
  by_cases ok : (c.failure.isSome = false ∧ c.transportClosed = false ∧ GoawayAllowed c last)
  · obtain ⟨hf, ho, allowed⟩ := ok
    have live : c.failure = none := by cases hc : c.failure <;> simp_all
    rw [shutdown_sends c last live ho allowed, (shutdown_wire c last).2] at sent
    simp at sent
    exact sent ▸ allowed.2.2 l h
  · have same : (Advance ch c (.shutdown last)).2 = c := by
      cases hf : c.failure with
      | some e => simp [Advance, hf]
      | none =>
        by_cases ho : c.transportClosed = false
        · have bad : ¬ GoawayAllowed c last := fun a => ok ⟨by simp [hf], ho, a⟩
          simp [Advance, hf, bad]
        · simp at ho; simp [Advance, hf, ho]
    rw [same, h] at sent
    simp at sent
    omega

/- RFC 9113 section 6.8. After either GOAWAY, closing the transport is
   permitted once no stream is open or reserved, and happens once. A GOAWAY
   is sent first if this endpoint has not sent one ("Endpoints SHOULD always
   send a GOAWAY frame before closing a connection"). -/
theorem finish_closes_once (c : Connection) (live : c.failure = none)
    (open_ : c.transportClosed = false) (g : c.goawaySent.isSome || c.goawayReceived.isSome)
    (quiet : Quiet c = true) :
    (Advance ch c .finish).1.wire.getLast? = some .closeTransport ∧
    Advance ch (Advance ch c .finish).2 .finish = ({}, (Advance ch c .finish).2) := by
  cases hs : c.goawaySent <;> simp_all [Advance]

theorem finish_sends_goaway (c : Connection) (live : c.failure = none)
    (open_ : c.transportClosed = false) (received : c.goawayReceived.isSome = true)
    (none_ : c.goawaySent = none) (quiet : Quiet c = true) :
    (Advance ch c .finish).1.wire = [.goaway (LastProcessed c) .noError, .closeTransport] := by
  simp [Advance, live, open_, received, none_, quiet]

/- RFC 9113 section 5.4.2. Reset preserves every other stream's stored state. -/
theorem reset_other (c : Connection) (id other : Nat) (e : ErrorCode) (send : Bool)
    (h : other ≠ id) : (Reset c id e send).2.streams other = c.streams other := by
  have hl : ∀ x : Nat, Local { c with owed := x } id = Local c id := fun _ => rfl
  simp only [Reset, Establish, hl]
  cases Local c id <;> simp [Put, h]

/- RFC 9113 sections 5.1 and 6.9. Closed-stream DATA is discarded, but
   continues to consume connection credit, including its padding, and all
   of it is owed back since it is consumed on receipt. -/
theorem closed_data_accounted (c : Connection) (id bytes padding : Nat) (last : Bool)
    (nonzero : id ≠ 0) (closed : RfcState (Lookup c id).state = .closed) :
    (AcceptFrame c .receive id (.data bytes padding last)).1.events = [] ∧
    (AcceptFrame c .receive id (.data bytes padding last)).2.recvWindow =
      c.recvWindow - (bytes + padding : Nat) ∧
    (AcceptFrame c .receive id (.data bytes padding last)).2.owed = c.owed + padding + bytes := by
  simp [AcceptFrame, nonzero, closed, DebitConnection, DiscardData]

/- RFC 9113 section 5.4.2. No reset input, even an invalid one, elicits
   another reset. A connection error can elicit GOAWAY instead. -/
theorem reset_never_replied (c : Connection) (id stream : Nat) (e reply : ErrorCode) :
    Wire.frame stream (.reset reply) ∉ (HandleFrame ch c .receive id (.reset e)).1.wire := by
  have accept : Wire.frame stream (.reset reply) ∉ (AcceptFrame c .receive id (.reset e)).1.wire := by
    simp [AcceptFrame]
    split
    · simp
    · split
      · simp
      · split <;> simp
  have notReset : ∀ p, (if ClosedPermitted c id (.reset e) p then p
      else ClosedDefault c id (.reset e)) ≠ .reset := by
    intro p; cases p <;> simp [ClosedPermitted, ClosedDefault] <;> split <;> simp
  have closed : Wire.frame stream (.reset reply) ∉ (Closed ch c id (.reset e)).1.wire := by
    unfold Closed
    generalize hp : (if ClosedPermitted c id (.reset e) ch.closed then ch.closed
      else ClosedDefault c id (.reset e)) = p
    cases p with
    | discard => exact accept
    | reset => exact absurd hp (notReset _)
    | streamClosed | protocolError => simp [Fail]
  unfold HandleFrame
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  split
  · split
    · exact closed
    · exact accept
  · simp
  · simp [Fail]
  · simp [Fail]

/- RFC 9113 section 8.1. A client with a complete response retains its
   content and read permission when NO_ERROR cancels the unfinished request. -/
theorem completed_response_retained (c : Connection) (id : Nat)
    (nonzero : id ≠ 0) (client : c.role = .client)
    (half : (Lookup c id).state = .halfClosedRemote)
    (ended : (Lookup c id).recvPhase = .ended) :
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).received =
      (Lookup c id).received ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).failed =
      (Lookup c id).failed := by
  simp [AcceptFrame, nonzero, client, half, ended, RfcState, Put]

/- RFC 9113 section 8.1. "Clients MUST NOT discard responses as a result of
   receiving such a RST_STREAM": the NO_ERROR reset after a complete response
   gives no reset indication, closes the stream, and keeps delivery open. -/
theorem no_error_reset_keeps_response (c : Connection) (id : Nat)
    (nonzero : id ≠ 0) (client : c.role = .client)
    (half : (Lookup c id).state = .halfClosedRemote)
    (ended : (Lookup c id).recvPhase = .ended) :
    (AcceptFrame c .receive id (.reset .noError)).1.events = [] ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).state = .closed ∧
    ((AcceptFrame c .receive id (.reset .noError)).2.streams id).delivered =
      (Lookup c id).delivered := by
  simp [AcceptFrame, nonzero, client, half, ended, RfcState, Put]

/- RFC 9113 section 6.8. Only stream frames and promises are ever ignored. -/
theorem control_not_ignored (c : Connection) (d : Direction) (m : Message)
    (h : ∀ p, m ≠ .pushPromise p) : Ignored c d 0 m = false := by
  unfold Ignored
  cases c.goawaySent <;> cases m <;> simp_all

/- RFC 9113 section 6.7. "Receivers of a PING frame that does not include
   an ACK flag MUST send a PING frame with the ACK flag set in response, with
   an identical frame payload." The answer is the step's only obligation. -/
theorem ping_answered (c : Connection) (x : Nat) :
    HandleFrame ch c .receive 0 (.ping x) = ({ wire := [.frame 0 (.pingAck x)] }, c) := by
  simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow]

/- RFC 9113 section 6.7. A PING on a stream is a connection PROTOCOL_ERROR. -/
theorem ping_on_stream_fails (c : Connection) (id x : Nat) (valid : ValidId id)
    (h : Ignored c .receive id (.ping x) = false) :
    HandleFrame ch c .receive id (.ping x) = Fail c .protocolError := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [HandleFrame, h, FrameError, big, nz, Transition, Forbidden]

/- RFC 9113 section 6.7. A sent PING is outstanding until its ACK. -/
theorem ping_sent_outstanding (c : Connection) (x : Nat) :
    (HandleFrame ch c .send 0 (.ping x)).2.pings = Recent (c.pings ++ [x]) ∧
    (HandleFrame ch c .send 0 (.ping x)).1.wire = [.frame 0 (.ping x)] := by
  simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow]

/- RFC 9113 section 10.5. At most PingLimit PINGs are outstanding; below
   the limit nothing is forgotten, and the newest PING is always kept. -/
theorem recent_bounded (pings : List Nat) : (Recent pings).length ≤ PingLimit :=
  Admission.length_keepRecent_le PingLimit pings

theorem recent_keeps_all (pings : List Nat) (room : pings.length ≤ PingLimit) :
    Recent pings = pings :=
  Admission.keepRecent_of_length_le room

theorem recent_keeps_newest (pings : List Nat) (x : Nat) : x ∈ Recent (pings ++ [x]) :=
  Admission.mem_keepRecent_append (by decide) pings x

/- RFC 9113 section 6.7. An ACK matching an outstanding PING answers it
   once; an ACK that matches none changes nothing. -/
theorem ping_ack_matches (c : Connection) (x : Nat) :
    (x ∈ c.pings → HandleFrame ch c .receive 0 (.pingAck x) =
      ({ events := [.pingAck x] }, { c with
        pings := c.pings.erase x
        pingClosed := c.pingClosed.eraseP (fun p => p.1 == x)
        streams := c.streams.change (fun sid stream =>
          if sid ∈ ((c.pingClosed.find? (fun p => p.1 == x)).map (·.2)).getD [] &&
              stream.state != .idle then
            { stream with peerSaw := true }
          else stream) })) ∧
    (x ∉ c.pings → HandleFrame ch c .receive 0 (.pingAck x) = ({}, c)) := by
  constructor
  · intro h; simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow, h]
  · intro h; simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow, h]

/- RFC 9113 section 6.5.2. The initial window default is section 6.9.2's. -/
theorem default_window : ({} : Settings).initialWindowSize = InitialWindow := rfl

/- RFC 9113 section 6.5.2. ENABLE_PUSH: "Any value other than 0 or 1 MUST
   be treated as a connection error ... of type PROTOCOL_ERROR", and "A client
   MUST treat receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1"
   the same way. -/
theorem enable_push_errors (c : Connection) (v : Nat) (h : 1 < v ∨ (v = 1 ∧ c.role = .client)) :
    ApplySetting c (.enablePush v) = .error .protocolError := by
  rcases h with big | ⟨one, client⟩
  · simp [ApplySetting, big]
  · simp [ApplySetting, one, client]

/- RFC 9113 sections 6.5.2 and 6.9.2. INITIAL_WINDOW_SIZE above 2^31-1 is
   a FLOW_CONTROL_ERROR. -/
theorem window_setting_error (c : Connection) (v : Nat) (h : MaxWindow < v) :
    ApplySetting c (.initialWindowSize v) = .error .flowControlError := by
  have no : ¬ SettingsAllowed c v := fun allowed => by have := allowed.1; omega
  simp [ApplySetting, no]

/- RFC 9113 section 6.5.2. MAX_FRAME_SIZE outside [2^14, 2^24-1] is a
   PROTOCOL_ERROR. -/
theorem frame_size_setting_error (c : Connection) (v : Nat)
    (h : v < Http2.minMaxFrameSize ∨ MaxFrame < v) :
    ApplySetting c (.maxFrameSize v) = .error .protocolError := by
  have no : ¬ (Http2.minMaxFrameSize ≤ v ∧ v ≤ MaxFrame) := by omega
  simp only [ApplySetting]
  split
  · rename_i yes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
    exact absurd yes no
  · rfl

/- RFC 9113 section 6.5.2. "An endpoint that receives a SETTINGS frame with
   any unknown or unsupported identifier MUST ignore that setting." -/
theorem unknown_setting_ignored (c : Connection) (i v : Nat) :
    ApplySetting c (.unknown i v) = .ok c := rfl

/- RFC 9113 section 6.5.3. Valid peer values are applied, then
   acknowledged once; an invalid one is a connection error with no ACK. -/
theorem peer_settings_acknowledged (c c' : Connection) (entries : List Setting)
    (h : ApplySettings c entries = .ok c') :
    ReceiveSettings c entries =
      ({ wire := [.frame 0 .settingsAck]
         events := [.settings c'.localSettings c'.peerSettings,
                    .encoderSettings entries] }, c') := by
  simp [ReceiveSettings, h]

theorem invalid_settings_not_acknowledged (c : Connection) (entries : List Setting) (e : ErrorCode)
    (h : ApplySettings c entries = .error e) :
    ReceiveSettings c entries = Fail c e ∧
    Wire.frame 0 .settingsAck ∉ (ReceiveSettings c entries).1.wire := by
  simp [ReceiveSettings, h, Fail]

/- RFC 9113 section 6.5.3. Sending values does not apply them. -/
theorem our_settings_wait_for_ack (c : Connection) (v : Settings) (live : c.failure = none) :
    (Advance ch c (.settings v)).2.localSettings = c.localSettings := by
  by_cases compatible : SnapshotCompatible c v = true <;>
    by_cases valid : v.Valid = true <;> cases hc : c.transportClosed <;>
    by_cases fit : WindowsFit c (c.unacked ++ [v]) <;>
    by_cases room : c.unacked.length < SettingsLimit <;>
    simp [Advance, live, compatible, valid, hc, fit, room]

/- RFC 9113 sections 6.5.3 and 10.5. At most SettingsLimit SETTINGS of ours
   wait for an ACK. Values set beyond them wait unsent, and newer values
   replace them: SETTINGS values are absolute (Entries lists every value),
   so the newest decide. -/
theorem settings_bounded (c : Connection) (v : Settings)
    (bound : c.unacked.length ≤ SettingsLimit) :
    (Advance ch c (.settings v)).2.unacked.length ≤ SettingsLimit := by
  cases hf : c.failure with
  | some e => simp [Advance, hf, bound]
  | none =>
    by_cases compatible : SnapshotCompatible c v = true <;>
      by_cases valid : v.Valid = true <;> cases hc : c.transportClosed <;>
      by_cases fit : WindowsFit c (c.unacked ++ [v]) <;>
      by_cases room : c.unacked.length < SettingsLimit <;>
      simp [Advance, hf, compatible, valid, hc, fit, room, bound]

theorem settings_wait_when_full (c : Connection) (v : Settings) (live : c.failure = none)
    (open_ : c.transportClosed = false) (valid : v.Valid = true)
    (compatible : SnapshotCompatible c v = true)
    (fit : WindowsFit c (c.unacked ++ [v])) (full : SettingsLimit ≤ c.unacked.length) :
    Advance ch c (.settings v) = ({}, { c with waiting := some v }) := by
  have room : ¬ c.unacked.length < SettingsLimit := by omega
  simp [Advance, live, open_, valid, compatible, fit, room]

/- RFC 9113 sections 6.9.1 and 6.9.2. Our SETTINGS go out, or wait to go
   out, only when no maintained stream window can then exceed 2^31-1 at
   the peer, so a conforming peer never has to reject them. -/
theorem own_settings_fit (c : Connection) (v : Settings) :
    (Advance ch c (.settings v)).2 = c ∨
      ((Advance ch c (.settings v)).2.streams = c.streams ∧
       (Advance ch c (.settings v)).2.localSettings = c.localSettings ∧
       (Pending (Advance ch c (.settings v)).2 = c.unacked ++ [v] ∨
        (Pending (Advance ch c (.settings v)).2 = c.unacked ∧
         (Advance ch c (.settings v)).2.waiting = some v)) ∧
       WindowsFit c (c.unacked ++ [v])) := by
  cases hf : c.failure with
  | some e => left; simp [Advance, hf]
  | none =>
    by_cases compatible : SnapshotCompatible c v = true <;>
      by_cases valid : v.Valid = true <;> cases hc : c.transportClosed <;>
      by_cases fit : WindowsFit c (c.unacked ++ [v]) <;>
      by_cases room : c.unacked.length < SettingsLimit <;>
      simp [Advance, hf, compatible, valid, hc, fit, room, Pending]

theorem ack_bounded (c : Connection) (bound : c.unacked.length ≤ SettingsLimit) :
    (ReceiveAck c).2.unacked.length ≤ SettingsLimit := by
  cases h : c.unacked with
  | nil => simp [ReceiveAck, h]
  | cons v rest =>
    rw [h] at bound
    cases hw : c.waiting <;> simp_all [ReceiveAck, LocalWindow]; omega

/- RFC 9113 section 6.5.3. Each ACK applies the oldest unacknowledged
   values, and waiting values then go out; an ACK with none outstanding
   changes nothing. -/
theorem ack_applies_oldest (c : Connection) (v : Settings) (rest : List Settings)
    (h : c.unacked = v :: rest) :
    (ReceiveAck c).2.localSettings = v ∧ (ReceiveAck c).2.unacked = rest ++ c.waiting.toList ∧
    (ReceiveAck c).2.waiting = none := by
  cases hw : c.waiting <;> simp [ReceiveAck, h, hw, LocalWindow]

theorem ack_sends_waiting (c : Connection) (v w : Settings) (rest : List Settings)
    (h : c.unacked = v :: rest) (hw : c.waiting = some w) :
    (ReceiveAck c).1.wire = [.frame 0 (.settings (Entries c.role w))] := by
  simp [ReceiveAck, h, hw]

theorem stray_ack_ignored (c : Connection) (h : c.unacked = []) : ReceiveAck c = ({}, c) := by
  simp [ReceiveAck, h]

/- RFC 9113 section 6.9.2. When our initial window takes effect, every
   maintained stream's receive window moves by exactly the difference. -/
theorem ack_moves_receive_windows (c : Connection) (v : Settings) (rest : List Settings) (id : Nat)
    (h : c.unacked = v :: rest) (live : ReceiveMaintained (c.streams id).state = true) :
    ((ReceiveAck c).2.streams id).recvWindow =
      (c.streams id).recvWindow + v.initialWindowSize - c.localSettings.initialWindowSize := by
  cases hw : c.waiting <;>
    simp only [ReceiveAck, h, hw, localWindow_stream, live, ↓reduceIte] <;> omega

/- RFC 9113 sections 6.5.2 and 6.6. With push disabled, a received
   PUSH_PROMISE is never accepted. -/
theorem push_disabled_never_accepted (c : Connection) (id p : Nat)
    (off : c.localSettings.enablePush = false) :
    FrameError c .receive id (.pushPromise p) ≠ none := by
  unfold FrameError
  simp [off]
  repeat' split
  all_goals simp_all

/- RFC 9113 sections 4.3 and 6.10. Inside a block, any frame other than
   CONTINUATION, on any stream, is a connection PROTOCOL_ERROR. -/
theorem block_interrupted_fails (c : Connection) (b : Block) (id : Nat) (m : Message)
    (open_ : c.block = some b) (other : ∀ f, m ≠ .continuation f) :
    Assemble ch c .receive id m = Fail c .protocolError := by
  cases m <;> simp_all [Assemble]

/- RFC 9113 section 6.10. CONTINUATION on another stream is a connection
   PROTOCOL_ERROR, and so is CONTINUATION with no block open. -/
theorem continuation_elsewhere_fails (c : Connection) (b : Block) (id : Nat) (f : Fields)
    (open_ : c.block = some b) (other : b.stream ≠ id) :
    Assemble ch c .receive id (.continuation f) = Fail c .protocolError := by
  simp [Assemble, open_, other]

theorem stray_continuation_fails (c : Connection) (id : Nat) (f : Fields) (none_ : c.block = none) :
    Assemble ch c .receive id (.continuation f) = Fail c .protocolError := by
  simp [Assemble, none_]

/- RFC 9113 section 6.10. A CONTINUATION without END_HEADERS only waits. -/
theorem continuation_more_waits (c : Connection) (b : Block) (open_ : c.block = some b) :
    Assemble ch c .receive b.stream (.continuation .more) = ({}, c) := by
  simp [Assemble, open_]

/- RFC 9113 sections 4.3 and 6.10. HEADERS without END_HEADERS followed by
   CONTINUATION frames up to END_HEADERS is the same step as the complete
   HEADERS frame; the same holds for PUSH_PROMISE. -/
theorem block_assembles (c : Connection) (id : Nat) (e : Bool) (f : Fields) (nz : id ≠ 0)
    (none_ : c.block = none) (whole : f ≠ .more) :
    Assemble ch (Assemble ch c .receive id (.headersFrame e none .more)).2 .receive id
      (.continuation f) =
      Assemble ch c .receive id (.headersFrame e none f) := by
  have back : { { c with block := some (Block.headers id e) } with block := none } = c := by
    cases c; simp_all
  cases f <;> simp_all [Assemble, Block.stream]

theorem promise_assembles (c : Connection) (id p : Nat) (f : Fields) (nz : id ≠ 0)
    (none_ : c.block = none) (whole : f ≠ .more) :
    Assemble ch (Assemble ch c .receive id (.pushPromiseFrame p .more)).2 .receive id
      (.continuation f) =
      Assemble ch c .receive id (.pushPromiseFrame p f) := by
  have back : { { c with block := some (Block.promise id p) } with block := none } = c := by
    cases c; simp_all
  cases f <;> simp_all [Assemble, Block.stream]

/- RFC 9113 sections 4.3 and 6.10. A whole valid block is the plain frame. -/
theorem headers_done (c : Connection) (id : Nat) (e : Bool) (dep : Option Nat)
    (none_ : c.block = none) :
    Assemble ch c .receive id (.headersFrame e dep .done) = HandleFrame ch c .receive id (.headers e) := by
  simp [Assemble, none_, Complete]

theorem promise_done (c : Connection) (id p : Nat) (none_ : c.block = none) :
    Assemble ch c .receive id (.pushPromiseFrame p .done) =
      HandleFrame ch c .receive id (.pushPromise p) := by
  simp [Assemble, none_, Complete]

/- RFC 9113 sections 5.3.2 and 6.3. "The PRIORITY frame can be sent on a
   stream in any state, including idle or closed", and "Sending or
   receiving a PRIORITY frame does not affect the state of any stream".
   Its only error here is the stream identifier zero; its dependency,
   including one on itself, is ignored, in HEADERS as in PRIORITY. -/
theorem priority_any_state (c : Connection) (d : Direction) (id dep : Nat) (valid : ValidId id) :
    FrameError c d id (.priority dep) = none := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [FrameError, big, nz, Transition, SequenceAllowed]

theorem priority_changes_no_stream (c : Connection) (d : Direction) (id dep : Nat) (nz : id ≠ 0) :
    AcceptFrame c d id (.priority dep) =
      ({ wire := if d == .send then [.frame id (.priority dep)] else [] }, c) := by
  cases d <;> simp [AcceptFrame, nz, CarriesFields]

/- RFC 9113 sections 5.1.1 and 6.3. A received PRIORITY, on a stream in
   any state, idle included, leaves the whole connection as it was: no
   stream state and no high-water mark changes, so a later HEADERS on that
   identifier or a lower new one still opens a stream. -/
theorem priority_received_changes_nothing (c : Connection) (id dep : Nat) (valid : ValidId id) :
    HandleFrame ch c .receive id (.priority dep) = ({}, c) := by
  have nz : id ≠ 0 := by have := valid.1; omega
  simp only [HandleFrame, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    priority_any_state c .receive id dep valid]
  split
  · simp [CarriesFields, DebitConnection, DiscardData]
  · simp [Policed, priority_changes_no_stream c .receive id dep nz]

/- RFC 9113 section 6.3. PRIORITY with a length other than 5 on a live
   stream, which this receiver does not escalate, is the stream error
   FRAME_SIZE_ERROR: a RST_STREAM that closes the stream. -/
theorem priority_size_resets (c : Connection) (id : Nat) (valid : ValidId id)
    (keep : ch.escalate = false) (notIgnored : Ignored c .receive id (.priority 0) = false)
    (live : Active (Lookup c id).state = true) :
    (SizeError ch c id .priority).1.wire = [.frame id (.reset .frameSizeError)] ∧
    RfcState (((SizeError ch c id .priority).2.streams id).state) = .closed := by
  obtain ⟨pos, bound⟩ := valid
  have nz : (id == 0) = false := by simp; omega
  have big : ¬ id > MaxWindow := by omega
  have ni : (Lookup c id).state ≠ .idle := by
    intro h; simp [h, Active] at live
  have nc : RfcState (Lookup c id).state ≠ .closed := by
    intro h; cases hs : (Lookup c id).state <;> simp_all [Active, RfcState]
  simp [SizeError, nz, big, notIgnored, nc, ni, keep, Reset, DiscardData, DebitConnection,
    establish_self]; rfl

/- RFC 9113 sections 4.2 and 6.9. An oversized DATA frame on a live stream
   that does not fail the connection still debits the connection window
   by its whole payload, and that credit is owed back. -/
theorem data_size_debits (c : Connection) (id n : Nat) (valid : ValidId id)
    (keep : ch.escalate = false) (notIgnored : Ignored c .receive id (.data n 0 false) = false)
    (fits : DataAllowed c.recvWindow c.recvWindow n 0 false = true)
    (live : Active (Lookup c id).state = true) :
    (SizeError ch c id (.data n)).2.recvWindow = c.recvWindow - n := by
  obtain ⟨pos, bound⟩ := valid
  have nz : (id == 0) = false := by simp; omega
  have big : ¬ id > MaxWindow := by omega
  have ni : (Lookup c id).state ≠ .idle := by
    intro h; simp [h, Active] at live
  have nc : RfcState (Lookup c id).state ≠ .closed := by
    intro h; cases hs : (Lookup c id).state <;> simp_all [Active, RfcState]
  have nr : (Lookup c id).state ≠ .reservedLocal ∧ (Lookup c id).state ≠ .reservedRemote := by
    constructor <;> intro h <;> simp [h, Active] at live
  simp [SizeError, nz, big, notIgnored, fits, nc, ni, nr, keep, Reset, DiscardData,
    DebitConnection, establish_recv_window]

theorem priority_on_stream_zero_fails (c : Connection) (dep : Nat) :
    FrameError c .receive 0 (.priority dep) = some (.connection .protocolError) := by
  simp [FrameError, MaxWindow, Scope]

theorem priority_received (c : Connection) (id dep : Nat) (none_ : c.block = none) :
    Assemble ch c .receive id (.priority dep) = HandleFrame ch c .receive id (.priority dep) := by
  simp [Assemble, none_]

theorem headers_priority_ignored (c : Connection) (id : Nat) (dep : Option Nat) (e : Bool)
    (f : Fields) (none_ : c.block = none) :
    Assemble ch c .receive id (.headersFrame e dep f) =
      Assemble ch c .receive id (.headersFrame e none f) := by
  cases f <;> simp [Assemble, none_]

/- RFC 9113 section 5.1.1. "The identifier of a newly established stream
   MUST be numerically greater than all streams that the initiating
   endpoint has opened or reserved ... An endpoint that receives an
   unexpected stream identifier MUST respond with a connection error ... of
   type PROTOCOL_ERROR": a HEADERS that tries to open a peer identifier
   below one the peer already used is that error, not a closed-stream frame. -/
theorem out_of_order_open_fails (c : Connection) (id : Nat) (e : Bool) (valid : ValidId id)
    (peer : Local c id = false) (never : (c.streams id).state = .idle)
    (skipped : id ≤ c.remoteHigh) :
    FrameError c .receive id (.headers e) = some (.connection .protocolError) := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  have below : ¬ c.remoteHigh < id := by omega
  simp [FrameError, big, nz, Lookup, peer, never, skipped, Transition, HeadersTransition, RfcState,
    Fresh, Admission.Unused, below, Scope]

/- RFC 9113 section 5.1. Trailers on a stream that really was closed are
   still minimally processed and discarded. -/
theorem closed_headers_discarded (c : Connection) (id : Nat) (e : Bool) (nz : id ≠ 0)
    (closed : RfcState (Lookup c id).state = .closed) :
    AcceptFrame c .receive id (.headers e) = ({ processFields := true }, c) := by
  simp [AcceptFrame, nz, closed, DebitConnection, DiscardData, CarriesFields]

/- RFC 9113 sections 4.3, 5.4.2 and 8.1.1. A malformed message on a live
   stream resets it with PROTOCOL_ERROR, and its field block is still
   decompressed; on a closed stream it gets the closed-stream behavior
   chosen; the receiver may instead escalate to a connection error (5.4.1). -/
theorem malformed_scope (ch : Choice) (c : Connection) (id : Nat) (e : Bool) :
    (RfcState (Lookup c id).state ≠ .closed → (Lookup c id).state ≠ .idle →
      ProtocolFault {} c id e =
        ({ (Reset c id .protocolError true).1 with processFields := true },
         (Reset c id .protocolError true).2)) ∧
    (RfcState (Lookup c id).state = .closed → ProtocolFault ch c id e = Closed ch c id (.headers e)) ∧
    (RfcState (Lookup c id).state ≠ .closed →
      ProtocolFault { ch with escalate := true } c id e = Fail c .protocolError) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · simp [ProtocolFault, a, b]
  · simp [ProtocolFault, a]
  · simp [ProtocolFault, a]

/- RFC 9113 sections 5.1 and 5.4.2. Resetting a stream closes it and
   leaves the connection working. -/
theorem establish_keeps_failure (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).failure = c.failure := by
  unfold Establish; split <;> rfl

theorem reset_keeps_failure (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) :
    (Reset c id e send).2.failure = c.failure := by
  simp only [Reset, establish_keeps_failure]

theorem reset_closes (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) :
    RfcState ((Reset c id e send).2.streams id).state = .closed := by
  have put : ∀ (c' : Connection) (s : Stream), (Establish c' id s).streams id = s := by
    intro c' s; unfold Establish; split <;> simp [Put]
  simp only [Reset, put]
  split <;> rfl

/- RFC 9113 sections 5.1 and 8.1.1. A malformed request on a new stream
   opens that stream and resets it with PROTOCOL_ERROR; the connection
   continues. -/
theorem malformed_new_stream_reset (c : Connection) (id : Nat) (e : Bool)
    (idle : (Lookup c id).state = .idle) :
    (ProtocolFault {} c id e).1.wire = [.frame id (.reset .protocolError)] ∧
    (ProtocolFault {} c id e).1.processFields = true ∧
    (ProtocolFault {} c id e).2.failure = c.failure ∧
    RfcState ((ProtocolFault {} c id e).2.streams id).state = .closed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ProtocolFault, idle, RfcState, Reset]
  · simp [ProtocolFault, idle, RfcState]
  · simp [ProtocolFault, idle, RfcState, reset_keeps_failure, establish_keeps_failure]
  · simp [ProtocolFault, idle, RfcState]
    exact reset_closes _ _ _ _

theorem malformed_fields_processed (c : Connection) (id : Nat) (e : Bool) (ch : Choice)
    (live : RfcState (Lookup c id).state ≠ .closed) (keep : ch.escalate = false) :
    (ProtocolFault ch c id e).1.processFields = true := by
  by_cases i : (Lookup c id).state = .idle
  · simp [ProtocolFault, keep, i, RfcState]
  · simp [ProtocolFault, live, keep, i]

/- RFC 9113 sections 8.1 and 8.6. 101 is refused, and so is a 1xx head
   with END_STREAM, from a client, or after the final head. -/
theorem switching_protocols_refused (c : Connection) (id : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = false) :
    Informational ch c id e 101 = MalformedHeaders ch c id e := by
  simp [Informational, h]

theorem informational_end_stream_malformed (c : Connection) (id st : Nat)
    (h : Ignored c .receive id (.headers true) = false) :
    Informational ch c id true st = MalformedHeaders ch c id true := by
  simp [Informational, h]

theorem informational_from_client_malformed (c : Connection) (id st : Nat) (e : Bool)
    (server : c.role = .server) (h : Ignored c .receive id (.headers e) = false) :
    Informational ch c id e st = MalformedHeaders ch c id e := by
  simp [Informational, h, server]

theorem informational_after_final_malformed (c : Connection) (id st : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = false)
    (live : (Lookup c id).state ≠ .idle ∧ RfcState (Lookup c id).state ≠ .closed)
    (final : (Lookup c id).recvPhase ≠ .initial) :
    Informational ch c id e st = MalformedHeaders ch c id e := by
  simp [Informational, h, live.1, live.2, final]

/- RFC 9113 section 8.1. A valid 1xx head is its own indication, and the
   stream still waits for its final response. -/
theorem informational_delivered (c : Connection) (id st : Nat)
    (h : Ignored c .receive id (.headers false) = false) (client : c.role = .client)
    (range : 100 ≤ st ∧ st ≤ 199) (not101 : st ≠ 101)
    (initial : (Lookup c id).recvPhase = .initial)
    (live : RfcState (Lookup c id).state ≠ .closed)
    (ok : FrameError c .receive id (.headers false) = none) :
    (Informational ch c id false st).1.events = [.informational id st] ∧
    ((Informational ch c id false st).2.streams id).recvPhase = .initial ∧
    ((Informational ch c id false st).2.streams id).responded = (Lookup c id).responded := by
  have lo : ¬ st < 100 := by omega
  have hi : ¬ 199 < st := by omega
  simp [Informational, h, client, lo, hi, not101, initial, ok, live, Put]

/- RFC 9113 section 5.1. A 1xx head on a closed stream is a closed-stream
   frame like any HEADERS; minimally processed, it gives the application
   nothing. -/
theorem informational_closed (c : Connection) (id st : Nat)
    (h : Ignored c .receive id (.headers false) = false) (client : c.role = .client)
    (range : 100 ≤ st ∧ st ≤ 199) (not101 : st ≠ 101)
    (closed : RfcState (Lookup c id).state = .closed)
    (ok : FrameError c .receive id (.headers false) = none) :
    Informational ch c id false st = Closed ch c id (.headers false) := by
  have lo : ¬ st < 100 := by omega
  have hi : ¬ 199 < st := by omega
  simp [Informational, h, client, lo, hi, not101, closed, ok]

theorem informational_closed_discarded (c : Connection) (id st : Nat) (nz : id ≠ 0)
    (h : Ignored c .receive id (.headers false) = false) (client : c.role = .client)
    (range : 100 ≤ st ∧ st ≤ 199) (not101 : st ≠ 101)
    (closed : RfcState (Lookup c id).state = .closed)
    (ok : FrameError c .receive id (.headers false) = none) :
    Informational {} c id false st = ({ processFields := true }, c) := by
  rw [informational_closed c id st h client range not101 closed ok]
  simp [Closed, ClosedPermitted, closed_headers_discarded c id false nz closed]

/- RFC 9113 sections 4.3, 6.8 and 8.1. An ignored 1xx head is still
   decompressed. -/
theorem informational_ignored_processed (c : Connection) (id st : Nat) (e : Bool)
    (h : Ignored c .receive id (.headers e) = true) :
    Informational ch c id e st = ({ processFields := true }, c) := by
  simp [Informational, h]

/- RFC 9113 sections 4.3 and 8.1. A block whose last CONTINUATION carries
   a 1xx head is that informational step. -/
theorem informational_block (c : Connection) (id st : Nat) (e : Bool)
    (open_ : c.block = some (.headers id e)) :
    Assemble ch c .receive id (.continuation (.informational st)) =
      Informational ch { c with block := none } id e st := by
  simp [Assemble, open_, Block.stream, Complete]

/- RFC 9113 section 8.4.1. A PUSH_PROMISE whose block is not a valid
   request, split or not, is the stream error on the promised stream. -/
theorem malformed_promise (c : Connection) (id p : Nat) (none_ : c.block = none) :
    Assemble ch c .receive id (.pushPromiseFrame p .malformed) = MalformedPromise ch c id p ∧
    Assemble ch c .receive id (.pushPromiseFrame p (.informational st)) = MalformedPromise ch c id p := by
  simp [Assemble, none_, Complete]

theorem malformed_promise_split (c : Connection) (id p : Nat) (f : Fields)
    (open_ : c.block = some (.promise id p)) (bad : f = .malformed ∨ ∃ st, f = .informational st) :
    Assemble ch c .receive id (.continuation f) = MalformedPromise ch { c with block := none } id p := by
  rcases bad with h | ⟨st, h⟩ <;> subst h <;> simp [Assemble, open_, Block.stream, Complete]

theorem malformed_promise_resets (c : Connection) (id p : Nat)
    (reserved : ((HandleFrame ch c .receive id (.pushPromise p)).2.streams p).state = .reservedRemote)
    (live : (HandleFrame ch c .receive id (.pushPromise p)).2.failure = none)
    (keep : ch.escalate = false) :
    Wire.frame p (.reset .protocolError) ∈ (MalformedPromise ch c id p).1.wire ∧
    (MalformedPromise ch c id p).1.processFields = true := by
  simp [MalformedPromise, reserved, live, keep, Reset]

/- RFC 9113 sections 5.1 and 5.4.2. While the peer may not yet have
   received our RST_STREAM, every frame on the stream is minimally
   processed and discarded, whatever the receiver would otherwise choose. -/
theorem closed_racing_discards (ch : Choice) (c : Connection) (id : Nat) (m : Message)
    (racing : Racing c id = true) :
    Closed ch c id m = AcceptFrame c .receive id m := by
  have unseen : Seen c id = false := by
    simp only [Racing, Bool.and_eq_true, Bool.not_eq_true'] at racing; exact racing.2
  have dp : ClosedPermitted c id m .discard = true := by
    simp [ClosedPermitted]
  have np : ∀ p, p ≠ .discard → ClosedPermitted c id m p = false := by
    intro p hp; cases p <;> simp_all [ClosedPermitted]
  have dd : ClosedDefault c id m = .discard := by simp [ClosedDefault, dp]
  cases hp : ch.closed
  · simp [Closed, hp, dp]
  all_goals simp [Closed, hp, np, dd]

/- RFC 9113 section 6.1. DATA on a closed stream may be answered with a
   STREAM_CLOSED stream error unless we are waiting for the peer to see our
   RST_STREAM. -/
theorem closed_data_reset_permitted (c : Connection) (id b p : Nat) (l : Bool)
    (h : Racing c id = false)
    (elapsed : ∀ sent, (c.streams id).resetAt = some sent → sent + c.rtt < c.now) :
    ClosedPermitted c id (.data b p l) .reset = true := by
  cases ht : (c.streams id).resetAt <;> simp_all [ClosedPermitted]

/- RFC 9113 section 5.1 permits minimal processing for all streams in
   the closed state, including accounting for DATA connection credit. -/
theorem closed_data_discard_permitted (c : Connection) (id b p : Nat) (l : Bool) :
    ClosedPermitted c id (.data b p l) .discard = true ∧
    ClosedDefault c id (.data b p l) = .discard := by
  simp [ClosedPermitted, ClosedDefault]

/- RFC 9113 section 6.6. PUSH_PROMISE on a closed stream we did not reset
   may be a connection PROTOCOL_ERROR. -/
theorem closed_push_error_permitted (c : Connection) (id p : Nat)
    (h : Racing c id = false) : ClosedPermitted c id (.pushPromise p) .protocolError = true := by
  simp [ClosedPermitted, h]

/- RFC 9113 section 5.1. Once the peer has seen the close, any frame other
   than PRIORITY may be a connection error of type PROTOCOL_ERROR or
   STREAM_CLOSED. -/
theorem closed_seen_errors_permitted (c : Connection) (id : Nat) (m : Message)
    (h : Seen c id = true) :
    ClosedPermitted c id m .protocolError = true ∧ ClosedPermitted c id m .streamClosed = true := by
  simp [ClosedPermitted, Racing, h]

/- RFC 9113 section 5.1. Before the peer has seen the close, WINDOW_UPDATE
   and RST_STREAM may still be in flight from it and are never errors. -/
theorem closed_race_frames_tolerated (c : Connection) (id n : Nat) (e : ErrorCode) (p : ClosedPolicy)
    (h : Seen c id = false) (err : p ≠ .discard) :
    ClosedPermitted c id (.windowUpdate n) p = false ∧ ClosedPermitted c id (.reset e) p = false := by
  cases p <;> simp_all [ClosedPermitted]

/- RFC 9113 section 5.4.2. RST_STREAM is never sent on a closed stream in
   response to a RST_STREAM. -/
theorem closed_reset_not_answered (c : Connection) (id : Nat) (e : ErrorCode) :
    ClosedPermitted c id (.reset e) .reset = false := by
  simp [ClosedPermitted]

/- RFC 9113 section 5.1.2. Both refusal codes are available to the
   receiver of a HEADERS beyond its concurrent-stream limit. -/
theorem refusal_code_choice :
    StreamCode {} .refusedStream = .refusedStream ∧
    StreamCode { retry := false } .refusedStream = .protocolError := by
  exact ⟨rfl, rfl⟩

/- RFC 9113 section 5.4.1. "An endpoint MAY choose to treat a stream error
   as a connection error": a receiver that escalates fails the connection
   with the stream error's code. -/
theorem stream_error_escalated (ch : Choice) (c : Connection) (d : Direction) (id : Nat)
    (m : Message) (e : ErrorCode)
    (h : Ignored c d id m = false) (err : FrameError c d id m = some (.stream e))
    (notReset : ∀ x, m ≠ .reset x) :
    HandleFrame { ch with escalate := true } c d id m = Fail c (StreamCode { ch with escalate := true } e) := by
  have credit : ∀ bytes padding last, d = .receive → m = .data bytes padding last →
      DataAllowed c.recvWindow c.recvWindow bytes padding last = true := by
    intro bytes padding last direction message
    subst d m
    cases fits : DataAllowed c.recvWindow c.recvWindow bytes padding last
    · simp [FrameError, Scope, fits] at err
      repeat' split at err
      all_goals simp_all
    · rfl
  cases m <;> cases d <;> simp_all [HandleFrame]

/- RFC 9113 section 8.1. Interim responses leave the response head still
   to come: after any number of them, the final HEADERS is still allowed,
   and DATA is not. -/
theorem interim_keeps_phase (st : Nat) :
    SequenceAllowed .initial (.interim st) = true ∧ NextPhase .initial (.interim st) = .initial ∧
    SequenceAllowed .body (.interim st) = false := by
  exact ⟨rfl, rfl, rfl⟩

/- RFC 9113 section 8.1. A server may send an interim response on a
   request stream it has not yet answered. -/
theorem interim_sendable (c : Connection) (id st : Nat) (valid : ValidId id)
    (server : c.role = .server) (range : 100 ≤ st ∧ st ≤ 199) (not101 : st ≠ 101)
    (half : (Lookup c id).state = .halfClosedRemote) (initial : (Lookup c id).sendPhase = .initial)
    (ordinary : (Lookup c id).tunnel = false) :
    FrameError c .send id (.interim st) = none := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  have lo : ¬ st < 100 := by omega
  have hi : ¬ 199 < st := by omega
  simp [FrameError, big, nz, server, lo, hi, not101, half, initial, Transition, HeadersTransition,
    RfcState, Finish, SequenceAllowed, ordinary]

/- RFC 9113 section 5.5. "Implementations MUST discard frames that have
   unknown or unsupported types": outside a field block such a frame has
   no effect. -/
theorem unknown_discarded (ch : Choice) (c : Connection) (id t : Nat) (none_ : c.block = none)
    (ordinary : (Lookup c id).tunnel = false) :
    Assemble ch c .receive id (.unknown t) = ({}, c) := by
  simp [Assemble, none_, ordinary]

/- RFC 9113 section 5.5. "extension frames that appear in the middle of a
   field block ... MUST be treated as a connection error ... of type
   PROTOCOL_ERROR". -/
theorem unknown_in_block_fails (ch : Choice) (c : Connection) (b : Block) (id t : Nat)
    (open_ : c.block = some b) :
    Assemble ch c .receive id (.unknown t) = Fail c .protocolError := by
  simp [Assemble, open_]

/- RFC 9113 sections 6.5, 6.7 and 6.8. Connection frames are never
   discarded under our GOAWAY: SETTINGS on a stream is a connection
   PROTOCOL_ERROR in every case ("If an endpoint receives a SETTINGS frame
   whose Stream Identifier field is anything other than 0x00, the endpoint
   MUST respond with a connection error"). -/
theorem connection_frames_not_ignored (c : Connection) (d : Direction) (id : Nat) :
    (∀ es, Ignored c d id (.settings es) = false) ∧ Ignored c d id .settingsAck = false ∧
    (∀ x, Ignored c d id (.ping x) = false) ∧ (∀ x, Ignored c d id (.pingAck x) = false) ∧
    (∀ l e, Ignored c d id (.goaway l e) = false) := by
  simp [Ignored, StreamFrame]

theorem settings_on_stream_fails (ch : Choice) (c : Connection) (id : Nat) (es : List Setting)
    (valid : ValidId id) :
    HandleFrame ch c .receive id (.settings es) = Fail c .protocolError := by
  obtain ⟨pos, bound⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  have nz : id ≠ 0 := by omega
  simp [HandleFrame, Ignored, StreamFrame, FrameError, big, nz, Transition, Forbidden]

/- RFC 9113 sections 5.1 through 5.4. Runs include idle turns, so progress
   is not obtained by excluding stalled executions from the transition system. -/
structure Run where
  state : Nat → Connection
  input : Nat → Input
  output : Nat → Output
  valid : ∀ n, Step (state n) (input n) (output n) (state (n + 1))

/- RFC 9113 sections 5.2.2 and 8.1. Enabledness means that a real Step
   with this action exists, not that the scheduler has already chosen it. -/
def Enabled (action : Connection → Input → Output → Connection → Prop) (c : Connection) : Prop :=
  ∃ i o c', Step c i o c' ∧ action c i o c'

/- RFC 9113 section 5.2.2. Weak fairness is an environmental assumption:
   an action continuously enabled from a point is eventually scheduled.
   The RFC requires timely processing to avoid deadlock, not a time bound. -/
def WeakFair (r : Run) (action : Connection → Input → Output → Connection → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → Enabled action (r.state m)) →
    ∃ m, n ≤ m ∧ action (r.state m) (r.input m) (r.output m) (r.state (m + 1))

/- RFC 9113 sections 5.2.2 and 8.1. An outstanding content position is an
   obligation; reset or connection failure resolves it with an error,
   rather than pretending delivery occurred. -/
def PendingByte (id position : Nat) (c : Connection) : Prop :=
  c.failure = none ∧ (Lookup c id).failed = false ∧
    (Lookup c id).delivered ≤ position

/- RFC 9113 section 3.4. A run of a real connection begins with Start: our
   SETTINGS are its first frame, before any input is processed. -/
def Begins (r : Run) (role : Role) (ours : Settings) : Prop :=
  r.state 0 = Initial role ours

theorem start_settings_first (role : Role) (ours : Settings) :
    (Start role ours).wire.head? = some (.frame 0 (.settings (Entries role ours))) ∧
    (Initial role ours).unacked = [ours] ∧ (Initial role ours).prefaceReceived = false :=
  ⟨rfl, rfl, rfl⟩

/- RFC 9113 section 3.4. "Clients and servers MUST treat an invalid
   connection preface as a connection error ... of type PROTOCOL_ERROR":
   a first received frame that is not SETTINGS is that error. -/
theorem first_frame_must_be_settings (c : Connection) (id : Nat) (m : Message)
    (live : c.failure = none) (fresh : c.prefaceReceived = false)
    (open_ : c.transportClosed = false)
    (other : ∀ e, m ≠ .settings e) :
    Advance ch c (.frame .receive id m) = Fail c .protocolError := by
  cases m <;> simp_all [Advance]

theorem first_settings_accepted (c : Connection) (entries : List Setting)
    (live : c.failure = none) (fresh : c.prefaceReceived = false)
    (open_ : c.transportClosed = false) :
    Advance ch c (.frame .receive 0 (.settings entries)) =
      Assemble ch { c with prefaceReceived := true } .receive 0 (.settings entries) := by
  simp [Advance, live, fresh, open_]

/- RFC 9113 sections 5.2.2 and 6.9.1. "The receiver of a frame sends a
   WINDOW_UPDATE frame as it consumes data and frees up space in
   flow-control windows", and "Endpoints MUST read and process HTTP/2
   frames ... Failure to read promptly could lead to a deadlock". Consumed
   credit is owed back. The return is the WINDOW_UPDATE that gives back all
   that is owed, or as much as fits under the window the peer can see. -/
def ReturnAmount (c : Connection) (id : Nat) : Nat :=
  if id = 0 then min c.owed (MaxWindow - c.recvWindow).toNat
  else min (Lookup c id).owed (MaxWindow - Projected c (Lookup c id)).toNat

def ReturnCredit (id : Nat) : Connection → Input → Output → Connection → Prop :=
  fun c i _ _ => i = .frame .send id (.windowUpdate (ReturnAmount c id))

/- RFC 9113 section 5.1. States in which the peer may still send DATA. -/
def Receiving (s : State) : Bool := s == .opened || s == .halfClosedLocal

def OwedOf (c : Connection) (id : Nat) : Nat :=
  if id = 0 then c.owed else (Lookup c id).owed

def WindowOf (c : Connection) (id : Nat) : Int :=
  if id = 0 then c.recvWindow else Projected c (Lookup c id)

/- RFC 9113 sections 5.1, 5.4.1 and 6.9. Credit can still be given back:
   the connection works, the stream can still receive, and the debt fits in
   one WINDOW_UPDATE ("The legal range for the increment ... is 1 to
   2^31-1", 6.9). -/
def Returnable (c : Connection) (id : Nat) : Prop :=
  c.failure = none ∧ c.transportClosed = false ∧ OwedOf c id ≤ MaxWindow ∧
    (id = 0 ∨ (ValidId id ∧ Receiving (Lookup c id).state = true))

/- RFC 9113 section 5.1.1. A stream Lookup does not report as closed is
   exactly its stored state. -/
theorem lookup_live (c : Connection) (id : Nat) (h : (Lookup c id).state ≠ .closed) :
    Lookup c id = c.streams id := by
  unfold Lookup at h ⊢
  by_cases hl : Local c id <;> simp only [hl, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;>
    split <;> simp_all

/- RFC 9113 section 6.9.1. One return step gives back everything owed, or
   raises the window the peer can see to the maximum. -/
theorem return_connection_step (c : Connection) (h : Returnable c 0) :
    OwedOf (Advance ch c (.frame .send 0 (.windowUpdate (ReturnAmount c 0)))).2 0 = 0 ∨
    (MaxWindow : Int) ≤ WindowOf (Advance ch c (.frame .send 0 (.windowUpdate (ReturnAmount c 0)))).2 0 := by
  obtain ⟨live, open_, fits, _⟩ := h
  simp only [OwedOf, WindowOf, ↓reduceIte] at fits ⊢
  have split_ : ReturnAmount c 0 = c.owed ∨
      (ReturnAmount c 0 : Int) = MaxWindow - c.recvWindow ∨
      (ReturnAmount c 0 = 0 ∧ (MaxWindow : Int) ≤ c.recvWindow) := by
    simp only [ReturnAmount, ↓reduceIte]; omega
  have le_owed : ReturnAmount c 0 ≤ c.owed := by
    simp only [ReturnAmount, ↓reduceIte]; exact Nat.min_le_left _ _
  have le_room : (ReturnAmount c 0 : Int) ≤ MaxWindow - c.recvWindow ∨ ReturnAmount c 0 = 0 := by
    simp only [ReturnAmount, ↓reduceIte]; omega
  by_cases zero : ReturnAmount c 0 = 0
  · have blocked : WindowError c.recvWindow (ReturnAmount c 0) = some .protocolError := by
      simp [WindowError, zero]
    have same : (Advance ch c (.frame .send 0 (.windowUpdate (ReturnAmount c 0)))).2 = c := by
      simp [Advance, live, open_, Assemble, HandleFrame, Ignored, FrameError, MaxWindow, blocked,
        Scope]
    rw [same]
    omega
  · have ok : WindowError c.recvWindow (ReturnAmount c 0) = none := by
      simp only [WindowError, windowGrant_isNone]
      have h1 : ¬ (ReturnAmount c 0 = 0 ∨ ReturnAmount c 0 > MaxWindow) := by omega
      have h2 : ¬ (c.recvWindow + (ReturnAmount c 0 : Int) > (MaxWindow : Int)) := by omega
      simp [h1, h2]
    have after : (Advance ch c (.frame .send 0 (.windowUpdate (ReturnAmount c 0)))).2 =
        { c with recvWindow := c.recvWindow + (ReturnAmount c 0 : Nat),
                 owed := c.owed - ReturnAmount c 0 } := by
      simp [Advance, live, open_, Assemble, HandleFrame, Ignored, FrameError, MaxWindow, ok,
        AcceptFrame]
    rw [after]
    dsimp only
    omega

/- RFC 9113 sections 5.1 and 6.9.1. The same for a stream that can still
   receive, measured by the window the peer can see. -/
theorem return_stream_step (c : Connection) (id : Nat) (nz : id ≠ 0) (h : Returnable c id) :
    OwedOf (Advance ch c (.frame .send id (.windowUpdate (ReturnAmount c id)))).2 id = 0 ∨
    (MaxWindow : Int) ≤
      WindowOf (Advance ch c (.frame .send id (.windowUpdate (ReturnAmount c id)))).2 id := by
  obtain ⟨live, open_, fits, which⟩ := h
  have valid : ValidId id ∧ Receiving (Lookup c id).state = true := by
    rcases which with z | v
    · exact absurd z nz
    · exact v
  obtain ⟨⟨pos_id, bound⟩, recv⟩ := valid
  have big : ¬ id > MaxWindow := by omega
  simp only [OwedOf, WindowOf, nz, ↓reduceIte] at fits ⊢
  have state : (Lookup c id).state = .opened ∨ (Lookup c id).state = .halfClosedLocal := by
    simp only [Receiving, Bool.or_eq_true, beq_iff_eq] at recv; exact recv
  have notIdle : (Lookup c id).state ≠ .idle := by rcases state with s | s <;> simp [s]
  have notClosed : RfcState (Lookup c id).state ≠ .closed := by
    rcases state with s | s <;> simp [s, RfcState]
  have trans : Transition (Lookup c id).state .send (.windowUpdate (ReturnAmount c id)) =
      .accept (Lookup c id).state := by
    rcases state with s | s <;> simp [s, Transition, RfcState]
  have split_ : ReturnAmount c id = (Lookup c id).owed ∨
      (ReturnAmount c id : Int) = MaxWindow - Projected c (Lookup c id) ∨
      (ReturnAmount c id = 0 ∧ (MaxWindow : Int) ≤ Projected c (Lookup c id)) := by
    simp only [ReturnAmount, nz, ↓reduceIte]; omega
  have le_owed : ReturnAmount c id ≤ (Lookup c id).owed := by
    simp only [ReturnAmount, nz, ↓reduceIte]; exact Nat.min_le_left _ _
  have le_room : (ReturnAmount c id : Int) ≤ MaxWindow - Projected c (Lookup c id) ∨
      ReturnAmount c id = 0 := by
    simp only [ReturnAmount, nz, ↓reduceIte]; omega
  by_cases zero : ReturnAmount c id = 0
  · have trans_zero : Transition (Lookup c id).state .send (.windowUpdate 0) =
        .accept (Lookup c id).state := by simpa [zero] using trans
    have err : FrameError c .send id (.windowUpdate (ReturnAmount c id)) = some .blocked := by
      simp [FrameError, big, nz, trans_zero, SequenceAllowed, notClosed, zero, Scope]
    have same : (Advance ch c (.frame .send id (.windowUpdate (ReturnAmount c id)))).2 = c := by
      simp [Advance, live, open_, Assemble, HandleFrame, Ignored, err]
    rw [same]
    omega
  · have ok : WindowError (Projected c (Lookup c id)) (ReturnAmount c id) = none := by
      simp only [WindowError, windowGrant_isNone]
      have h1 : ¬ (ReturnAmount c id = 0 ∨ ReturnAmount c id > MaxWindow) := by omega
      have h2 : ¬ (Projected c (Lookup c id) + (ReturnAmount c id : Int) > (MaxWindow : Int)) := by
        omega
      simp [h1, h2]
    have none_ : FrameError c .send id (.windowUpdate (ReturnAmount c id)) = none := by
      have increment : ¬ (ReturnAmount c id = 0 ∨ MaxWindow < ReturnAmount c id) := by omega
      simp [FrameError, big, nz, trans, SequenceAllowed, notClosed, ok, increment]
    let s' : Stream := { Lookup c id with
      recvWindow := (Lookup c id).recvWindow + (ReturnAmount c id : Nat)
      owed := (Lookup c id).owed - ReturnAmount c id }
    have after : (Advance ch c (.frame .send id (.windowUpdate (ReturnAmount c id)))).2 =
        Establish c id s' := by
      simp [Advance, live, open_, Assemble, HandleFrame, Ignored, none_, AcceptFrame, nz,
        notClosed, trans, notIdle, DebitConnection, NextPhase, s']
    have look : Lookup (Establish c id s') id = s' := by
      have st : s'.state ≠ .idle := notIdle
      unfold Lookup Establish
      split <;> simp_all [Put]
    have peak : PeakOf (Establish c id s') (Pending (Establish c id s')) = PeakOf c (Pending c) := by
      unfold Establish; split <;> rfl
    have loc : (Establish c id s').localSettings = c.localSettings := by
      unfold Establish; split <;> rfl
    have hp : Projected (Establish c id s') s' =
        Projected c (Lookup c id) + (ReturnAmount c id : Int) := by
      simp only [Projected, peak, loc, s']; omega
    have ow : s'.owed = (Lookup c id).owed - ReturnAmount c id := rfl
    rw [after, look, hp, ow]
    omega

/- RFC 9113 sections 5.2.2 and 6.9.1. Weak fairness of the concrete return
   input is the only assumption: it is the engine's own scheduling, which
   "MUST read and process" frames promptly (5.2.2). Under it, whenever
   credit can still be returned, all owed credit is eventually given back
   to the peer, or the window it can see reaches the maximum. A peer that
   stops sending is not assumed away: owed credit only grows when this
   endpoint consumes, and nothing here needs the peer to act. -/
theorem fair_credit_returned (r : Run) (id start : Nat) (fair : WeakFair r (ReturnCredit id)) :
    ∃ m, start ≤ m ∧ (¬ Returnable (r.state m) id ∨ OwedOf (r.state (m + 1)) id = 0 ∨
      (MaxWindow : Int) ≤ WindowOf (r.state (m + 1)) id) := by
  have enabled : ∀ m, start ≤ m → Enabled (ReturnCredit id) (r.state m) := by
    intro m _
    let c := r.state m
    let i := Input.frame .send id (.windowUpdate (ReturnAmount c id))
    exact ⟨i, (Advance {} c i).1, (Advance {} c i).2, ⟨{}, rfl⟩, rfl⟩
  obtain ⟨m, hm, chosen⟩ := fair start enabled
  refine ⟨m, hm, ?_⟩
  by_cases ret : Returnable (r.state m) id
  · right
    obtain ⟨ch, step⟩ := r.valid m
    unfold ReturnCredit at chosen
    rw [chosen] at step
    have next : r.state (m + 1) = (Advance ch (r.state m)
        (.frame .send id (.windowUpdate (ReturnAmount (r.state m) id)))).2 :=
      (congrArg Prod.snd step).symm
    rw [next]
    by_cases z : id = 0
    · subst z; exact return_connection_step (ch := ch) _ ret
    · exact return_stream_step (ch := ch) _ id z ret
  · left; exact ret

/- RFC 9113 sections 5.2.2 and 6.9.1. If credit stays returnable, it is
   eventually returned. -/
theorem credit_eventually_returned (r : Run) (id start : Nat) (fair : WeakFair r (ReturnCredit id))
    (stays : ∀ m, start ≤ m → Returnable (r.state m) id) :
    ∃ m, start < m ∧ (OwedOf (r.state m) id = 0 ∨ (MaxWindow : Int) ≤ WindowOf (r.state m) id) := by
  obtain ⟨m, hm, h⟩ := fair_credit_returned r id start fair
  rcases h with bad | done
  · exact absurd (stays m hm) bad
  · exact ⟨m + 1, by omega, done⟩

/- RFC 9113 sections 5.2.2 and 6.9.1. Consuming content creates the debt:
   delivering n octets owes n more on the stream and on the connection. -/
theorem deliver_owes (c : Connection) (id n : Nat) (live : c.failure = none)
    (ok : (Lookup c id).failed = false ∧ 0 < n ∧ (Lookup c id).delivered + n ≤ (Lookup c id).received) :
    (Advance ch c (.deliver id n)).2.owed = c.owed + n ∧
    ((Advance ch c (.deliver id n)).2.streams id).owed = (Lookup c id).owed + n := by
  obtain ⟨f, p, b⟩ := ok
  simp [Advance, live, f, p, b, Put]

/- RFC 9113 sections 6.9 and 6.9.1. "A sender that receives a
   WINDOW_UPDATE frame updates the corresponding window by the amount
   specified in the frame": credit the peer returns is available to send. -/
theorem received_update_raises_send_window (c : Connection) (more : Nat)
    (ok : WindowError c.sendWindow more = none) :
    HandleFrame ch c .receive 0 (.windowUpdate more) =
      ({}, { c with sendWindow := c.sendWindow + more }) := by
  simp [HandleFrame, control_not_ignored, FrameError, MaxWindow, ok, AcceptFrame, CarriesFields]

/- RFC 9113 sections 5.1 and 8.1. Updating delivery credit cannot change
   the delivered content position, even for an implicitly closed stream. -/
theorem lookup_put_delivered (c : Connection) (id : Nat) (s : Stream) :
    (Lookup (Put c id s) id).delivered = s.delivered := by
  have same : (Put c id s).streams id = s := by simp [Put]
  simp only [Lookup, same]
  split <;> split <;> rfl

/- RFC 9113 sections 5.2.2 and 8.1. A concrete fair action is draining the
   currently buffered content. It refers to the real input, not its outcome. -/
def Drain (id : Nat) : Connection → Input → Output → Connection → Prop :=
  fun c i _ _ => i = .deliver id ((Lookup c id).received - (Lookup c id).delivered)

/- RFC 9113 sections 5.2.2 and 8.1. A permitted drain delivers all current
   content without delivering padding or depending on further wire credit. -/
theorem drain_delivers (c : Connection) (id : Nat) (live : c.failure = none)
    (unfailed : (Lookup c id).failed = false)
    (waiting : (Lookup c id).delivered < (Lookup c id).received) :
    (Lookup (Advance ch c (.deliver id ((Lookup c id).received -
      (Lookup c id).delivered))).2 id).delivered = (Lookup c id).received := by
  have positive : 0 < (Lookup c id).received - (Lookup c id).delivered := by omega
  have sum : (Lookup c id).delivered +
      ((Lookup c id).received - (Lookup c id).delivered) = (Lookup c id).received := by omega
  simp [Advance, live, unfailed, positive, sum, lookup_put_delivered]

/- RFC 9113 sections 5.2.2 and 8.1. For an already received position,
   readiness here only asks that buffered content is retained until delivery
   or failure. Fairness is on the concrete drain input. This gives a delivery
   theorem without assuming fairness of an action defined by its success. -/
theorem fair_drain_delivers (r : Run) (id position start : Nat)
    (retained : ∀ n, start ≤ n → PendingByte id position (r.state n) →
      position < (Lookup (r.state n) id).received)
    (fair : WeakFair r (Drain id)) :
    ∃ n, start ≤ n ∧ ¬ PendingByte id position (r.state n) := by
  classical
  apply Classical.byContradiction
  intro absent
  have pending : ∀ n, start ≤ n → PendingByte id position (r.state n) := by
    intro n hn
    exact Classical.byContradiction (fun h => absent ⟨n, hn, h⟩)
  have enabled : ∀ n, start ≤ n → Enabled (Drain id) (r.state n) := by
    intro n hn
    let c := r.state n
    let i := Input.deliver id ((Lookup c id).received - (Lookup c id).delivered)
    exact ⟨i, (Advance {} c i).1, (Advance {} c i).2, ⟨{}, rfl⟩, rfl⟩
  obtain ⟨n, hn, chosen⟩ := fair start enabled
  have before := pending n hn
  have prior := before.2.2
  have received := retained n hn before
  obtain ⟨ch, step⟩ := r.valid n
  have delivered := drain_delivers (ch := ch) (r.state n) id before.1 before.2.1 (by omega)
  rw [show r.input n = .deliver id ((Lookup (r.state n) id).received -
    (Lookup (r.state n) id).delivered) from chosen] at step
  have next := congrArg Prod.snd step
  rw [next] at delivered
  dsimp only at delivered
  have after := pending (n + 1) (by omega)
  have bound := after.2.2
  omega

/- RFC 9113 sections 5.2.2 and 8.1. The fairness assumptions are necessary:
   the relation admits an idle run from any state, including pending work. -/
noncomputable def IdleRun (c : Connection) : Run where
  state := fun _ => c
  input := fun _ => .pause
  output := fun _ => {}
  valid := by
    intro n
    exact ⟨{}, by simp [Advance]⟩

/- RFC 9113 sections 5.2.2 and 8.1. Idle scheduling never resolves pending work. -/
theorem idle_has_no_progress (c : Connection) (pending : Connection → Prop) (h : pending c) :
    ∀ n, pending ((IdleRun c).state n) := by intro n; exact h

/- RFC 9113 section 8.7. Once a received frame on a stream has been passed
   to the application, a RST_STREAM(REFUSED_STREAM) on it is never sent:
   the command is blocked and nothing changes. -/
theorem refused_after_passed_blocked (ch : Choice) (c : Connection) (id : Nat)
    (valid : id ≤ MaxWindow) (passed : (Lookup c id).passed = true) :
    HandleFrame ch c .send id (.reset .refusedStream) = ({}, c) := by
  have small : ¬ id > MaxWindow := by omega
  simp [HandleFrame, Ignored, FrameError, small, passed]

/- RFC 9113 section 8.7. A server never passes a request to the application
   and then refuses its stream: the request indication marks the stream. -/
theorem request_marks_passed (c : Connection) (id : Nat) (e : Bool) (nz : id ≠ 0)
    (idle : (Lookup c id).state = .idle) :
    ((AcceptFrame c .receive id (.headers e)).2.streams id).passed = true := by
  simp [AcceptFrame, nz, idle, RfcState, DebitConnection, Establish, Put]
  split <;> simp

/- RFC 9113 section 8.1.1. Received DATA past the declared content-length
   on a live stream is never accepted as it is: it is an error of some
   scope (the stream PROTOCOL_ERROR, unless an earlier rule applies). -/
theorem data_past_length (c : Connection) (id bytes padding n : Nat) (last : Bool)
    (live : RfcState (Lookup c id).state ≠ .closed)
    (ordinary : (Lookup c id).tunnel = false)
    (declared : (Lookup c id).declared = some n)
    (over : n < (Lookup c id).received + bytes) :
    FrameError c .receive id (.data bytes padding last) ≠ none := by
  have bad : Length (Lookup c id).declared (Lookup c id).received bytes last = false := by
    simp [Length, declared]
    omega
  unfold FrameError
  simp [bad, live, Scope, ordinary]
  repeat' split
  all_goals simp [Id.run]

/- RFC 9113 section 8.1.1. A message ending with content short of the
   declared content-length is malformed. -/
theorem end_short_of_length (n received bytes : Nat) (short : received + bytes < n) :
    Length (some n) received bytes true = false := by
  simp [Length]
  omega

/- RFC 9113 section 8.1.1. Content that exactly matches the declared
   length, or any content when none is declared, passes. -/
theorem length_exact (n received bytes : Nat) (last : Bool) (exact : received + bytes = n) :
    Length (some n) received bytes last = true ∧ Length none received bytes last = true := by
  simp [Length, exact]

/- RFC 9113 sections 6.8 and 6.9. Ignoring an abandoned stream never
   permits DATA to exceed the connection's remaining credit. -/
theorem ignored_data_over_credit :
    let c : Connection := {
      role := .server
      goawaySent := some 0
      recvWindow := 1 }
    Ignored c .receive 1 (.data 2 0 false) = true ∧
      HandleFrame {} c .receive 1 (.data 2 0 false) = Fail c .flowControlError := by
  exact ⟨rfl, rfl⟩

/- RFC 9113 sections 6.5.3 and 6.9.2. A peer can use an increased initial
   window before its acknowledgment reaches us, even from zero credit. -/
theorem pending_window_accepts_early_data :
    let c : Connection := {
      role := .server
      localSettings := { initialWindowSize := 0 }
      unacked := [{ initialWindowSize := 10 }]
      streams := .arbitrary fun _ => { state := .opened, recvPhase := .body, recvWindow := 0 } }
    ReceiveWindow c (Lookup c 1) = 10 ∧
      FrameError c .receive 1 (.data 10 0 false) = none := by
  decide

/- RFC 9113 sections 5.1 and 6.9 allow a legal stale WINDOW_UPDATE on a
   stream whose local direction has ended to be ignored without changing
   its credit. The increment's legal range still applies. -/
theorem stale_update_after_local_end :
    let c : Connection := {
      role := .client
      streams := .arbitrary fun _ => { state := .halfClosedLocal, sendWindow := MaxWindow } }
    HandleFrame {} c .receive 1 (.windowUpdate 1) = ({}, c) ∧
      FrameError c .receive 1 (.windowUpdate (MaxWindow + 1)) =
        some (.stream .protocolError) := by
  exact ⟨rfl, rfl⟩

/- RFC 9113 section 8.5 makes every successful CONNECT response a
   tunnel, including status 204; its DATA is not HTTP response content. -/
theorem connect_response_allows_tunnel_data :
    let c : Connection := {
      role := .client
      streams := .arbitrary fun _ => { state := .opened, connectRequested := true } }
    let next := (SemanticHeaders {} c 1 false (.response 204 (some 0))).2
    (Lookup next 1).tunnel = true ∧ (Lookup next 1).noContent = false ∧
      FrameError next .receive 1 (.data 1 0 false) = none := by
  exact ⟨rfl, rfl, rfl⟩

/- RFC 9113 section 5.4.2 permits an additional reset only after more
   than one round trip, even when another signal has confirmed closure. -/
theorem repeated_reset_waits_beyond_round_trip :
    let c : Connection := {
      role := .client
      now := 200
      rtt := 100
      streams := .arbitrary fun _ => { state := .closed, peerSaw := true, resetAt := some 100 } }
    ClosedPermitted c 1 (.data 1 0 false) .reset = false ∧
      ClosedPermitted { c with now := 201 } 1 (.data 1 0 false) .reset = true := by
  decide

/- RFC 9113 section 6.9. "A receiver MUST treat the receipt of a
   WINDOW_UPDATE frame with a flow-control window increment of 0 as a stream
   error (Section 5.4.2) of type PROTOCOL_ERROR", on a closed stream too: a
   RST_STREAM that changes no state. Not when the peer reset the stream (6.4)
   or we already sent a RST_STREAM on it (5.4.2). -/
theorem zero_update_on_closed_stream :
    let c : Connection := {
      role := .client
      streams := .arbitrary fun _ => { state := .closed } }
    let peerReset : Connection := {
      role := .client
      streams := .arbitrary fun _ => { state := .closed, resetReceived := true } }
    let weReset : Connection := {
      role := .client
      streams := .arbitrary fun _ => { state := .closed, racing := true, resetAt := some 0 } }
    FrameError c .receive 1 (.windowUpdate 0) = some (.stream .protocolError) ∧
      (HandleFrame {} c .receive 1 (.windowUpdate 0)).1.wire = [.frame 1 (.reset .protocolError)] ∧
      (Lookup (HandleFrame {} c .receive 1 (.windowUpdate 0)).2 1).state = .closed ∧
      FrameError peerReset .receive 1 (.windowUpdate 0) = none ∧
      FrameError weReset .receive 1 (.windowUpdate 0) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/- RFC 9113 sections 5.4.1, 5.1.1 and 6.9. On a skipped identifier, which is
   closed and has no record, the zero increment is a connection error. -/
theorem zero_update_on_skipped_stream :
    let c : Connection := { role := .server, remoteHigh := 5 }
    HandleFrame {} c .receive 3 (.windowUpdate 0) = Fail c .protocolError := by
  rfl

/- RFC 9113 sections 5.1.1, 6.6 and 6.8. After our GOAWAY a PUSH_PROMISE is
   still a frame of its associated stream: it is not ignored, a valid one
   uses up the promised identifier without reaching the application, and one
   on a stream in the wrong state is the connection error 6.6 requires. -/
theorem promise_after_goaway_checked :
    let c : Connection := {
      role := .client
      goawaySent := some 0
      localHigh := 1
      streams := .arbitrary fun id => if id == 1 then { state := .opened } else {} }
    Ignored c .receive 1 (.pushPromise 2) = false ∧
      (HandleFrame {} c .receive 1 (.pushPromise 2)).1.events = [] ∧
      (HandleFrame {} c .receive 1 (.pushPromise 2)).1.processFields = true ∧
      (HandleFrame {} c .receive 1 (.pushPromise 2)).2.remoteHigh = 2 ∧
      (Lookup (HandleFrame {} c .receive 1 (.pushPromise 2)).2 2).state = .closed ∧
      HandleFrame {} c .receive 3 (.pushPromise 2) = Fail c .protocolError ∧
      Ignored (HandleFrame {} c .receive 1 (.pushPromise 2)).2 .receive 2 (.headers true) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- RFC 9113 section 6.8. Once the transport is closed, even a received
   PING has no response obligation and cannot revive the connection. -/
theorem closed_transport_receives_nothing (c : Connection) (id : Nat) (m : Message)
    (closed : c.transportClosed = true) :
    Advance ch c (.frame .receive id m) = ({}, c) := by
  cases failure : c.failure <;> simp [Advance, failure, closed]

end Http2Spec

namespace Http2Spec.Interface

/-! ## Typed protocol boundary (RFC 9113 sections 4, 6 and 8)

`Step` in this namespace is the externally usable engine relation. The
earlier `Http2Spec.Step` is its normalized transition kernel: its `done`,
`sized`, `headers` and `interim` labels are internal classifications, never
independent application or network inputs. `classify` below obtains them
from decoded fields and the stored request/response phase. In particular,
callers cannot bypass HEAD or CONNECT checks by choosing an ambiguous label.

The boundary uses `Http2.Frame`, `Http2.Priority`, `Http2.Setting`, and
`Hpack.Field` from the protocol specifications. Fragments, DATA, padding and opaque
PING data are retained by the adapter; the kernel uses their lengths or an
injective opaque key. No byte parser or encoder is defined here.

The frame decoder enforces RFC 9113 sections 4.1, 4.2 and 6's single-frame
syntax using `ReceiveLimits`. A successful receive supplies a decoded field
list exactly on a frame completing a field block. It MUST be the result of
`Hpack.Decodes` (strict: size updates only at the start of a block) on the
concatenated fragments in connection order, using one `Hpack.Ctx` per
direction. Decoding failure is `compressionFailure` even
on a discarded stream. Every ordered `encoderSettings` and `decoderSettings`
event is applied through `Hpack.Ctx.setLimit`, including intermediate
reductions within one SETTINGS frame, before the next block. The encoder
must satisfy `Hpack.EncoderAllowed`. Neither a failed decompression nor a
missing mandatory Dynamic Table Size Update may be called a malformed HTTP
field section. The latter is a stream error; the former are connection
COMPRESSION_ERROR (sections 4.3 and 4.3.1).
The decoder tracks compressed fragment bytes, fragment count and decoded
field-section size against the configured budgets while assembling and
decoding, rather than allocating an arbitrarily large final list first.
Resource exhaustion may close the connection with ENHANCE_YOUR_CALM without
finishing the block (sections 10.5 and 10.5.1); after closure neither layer
continues assembly. These limits are independent of the advisory peer
MAX_HEADER_LIST_SIZE and the active-stream concurrency limit.

The HTTP/URI layer supplies valid URI control data and normalized authority
comparisons under sections 8.3.1, 9.1.1 and 10.1. `authorities` is the set of
scheme/authority pairs established by DNS, TLS certificate validation or an
explicit proxy configuration. It is not a per-message accept/reject flag.
The HTTP layer must not forward malformed messages; it must reconstruct
Cookie fields with `; ` before delivery to a non-HTTP/2 context, remove
connection-specific fields before translation, and preserve HPACK's
never-indexed forwarding indication (sections 8.2.3, 10.3; RFC 7541 6.2.3).
Content coding on a secure channel must use separate dictionaries for
confidential and attacker-controlled sources and must be disabled if source
identity is unreliable; generic TLS stream compression is forbidden
(section 10.6). These classifications belong to the HTTP content-coding
layer, not to DATA byte counters. A forwarding adapter retains received
DATA padding unless its padding policy improves the protection (10.7,
`Layers.DataPaddingRetained`).
The TCP tunnel adapter relays `tunnelData` and `tunnelFin` in order and emits
TCP RST for `tunnelReset`; its successful connection and failure are inputs.

Outputs are queues: an admitted `advance` appends each batch, and drain inputs
remove only its head. A busy local submission keeps its complete input with
the caller and leaves all state unchanged (section 10.5). `processFields`
reports the payload octets of complete blocks already processed by
HPACK; it cannot defer the required decompression until an application read.
The codec also retains `Hpack.Decoded.neverIndexed` for the forwarding layer
(`Layers.NeverIndexedForwarded` binds what it does with it);
the engine receives that decoded list's `field` projection. DATA positions in the kernel refer to the retained original
octets, never padding. A driver MUST promptly feed available received frames
and service output queues, independently of application reads (section 5.2.2).
The adapter retains the DATA payload and decoded header lists until their
matching application indications have been drained.
-/

abbrev Bytes := List UInt8

/-- RFC 7541 section 1.3: exactly `Hpack.Field`. -/
abbrev Field := Hpack.Field

/-- RFC 9113 section 6.5.1: exactly `Http2.Setting`. -/
abbrev Setting := Http2.Setting

/-- RFC 9113 section 6.3: exactly `Http2.Priority`. -/
abbrev Priority := Http2.Priority

/-- RFC 9113 sections 4 and 6: exactly the protocol's `Http2.Frame` shape.
    `ErrorCode` above corresponds to `Http2.ErrorCode`, including all codes. -/
abbrev Frame := Http2.Frame

/-- RFC 9113 sections 8.2 and 8.3: ASCII names and values after HPACK. -/
def ascii (s : String) : Bytes := s.toUTF8.toList

def values (fs : List Field) («name» : String) : List Bytes :=
  (fs.filter (fun f => f.name == ascii «name»)).map (·.value)

def one (fs : List Field) («name» : String) : Option Bytes :=
  match values fs «name» with | [v] => some v | _ => none

def pseudo (f : Field) : Bool := f.name.head? == some 58

/-- RFC 9113 section 8.2.1 and RFC 9110 section 5.1: token characters. -/
def tokenByte (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
  (97 ≤ b.toNat && b.toNat ≤ 122) || (ascii "!#$%&'*+-.^_`|~").contains b

/-- RFC 9113 section 8.2.1. The minimum every implementation "MUST perform"
    is `HttpSemantics.h2NameMinimum` and `h2ValueMinimum`. This engine checks
    the full grammar instead, which the same section permits and recommends:
    "HTTP/2 implementations SHOULD validate field names and values according
    to their definitions in Sections 5.1 and 5.5 of [HTTP], respectively,
    and treat messages that contain prohibited characters as malformed
    (Section 8.1.1)", and "An implementation that validates fields according
    to the definitions in Sections 5.1 and 5.5 of [HTTP] only needs an
    additional check that field names do not include uppercase characters."
    Names are nonempty lowercase tokens (RFC 9110 section 5.1); values hold
    HTAB, SP, visible ASCII and obs-text only, with no leading or trailing
    whitespace (RFC 9110 section 5.5). -/
def fieldValid (f : Field) : Bool :=
  let «name» := if pseudo f then f.name.drop 1 else f.name
  !«name».isEmpty && «name».all (fun b => tokenByte b && !(65 ≤ b.toNat && b.toNat ≤ 90)) &&
  f.value.all (fun b => b == 9 || 32 ≤ b.toNat && b != 127) &&
  !(f.value.head?.any (fun b => b == 32 || b == 9)) &&
  !(f.value.getLast?.any (fun b => b == 32 || b == 9))

/-- RFC 9113 section 8.3.1 and RFC 3986 section 6.2: ASCII scheme/host
    folding and percent normalization precede default-port comparison.
    An origin server may additionally normalize URI components in its HTTP
    router; the connection manager supplies these same canonical origin keys. -/
def lower (bs : Bytes) : Bytes := bs.map fun b =>
  if 65 ≤ b.toNat && b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

def hexValue (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b.toNat && b.toNat ≤ 70 then some (b.toNat - 55) else none

def unreserved (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
  (97 ≤ b.toNat && b.toNat ≤ 122) || (ascii "-._~").contains b

def percentNormalize : Bytes → Bytes
  | 37 :: a :: b :: rest =>
    match hexValue a, hexValue b with
    | some x, some y =>
      let decoded := UInt8.ofNat (16*x+y)
      if unreserved decoded then decoded :: percentNormalize rest
      else 37 :: (lower [a,b]) ++ percentNormalize rest
    | _, _ => 37 :: a :: b :: percentNormalize rest
  | b :: rest => b :: percentNormalize rest
  | [] => []

def uriString (bs : Bytes) : String := String.ofList (bs.map (fun b => Char.ofNat b.toNat))

/-- RFC 9113 sections 8.3.1 and 10.1; RFC 3986 section 3.2.2: normalize
    the address value of IPv6 literals, including a final embedded IPv4
    address, so compressed and expanded spellings identify the same host. -/
def hexWord (s : String) : Option Nat :=
  let bs := ascii s
  if bs.isEmpty || 4 < bs.length then none else
    bs.foldl (fun acc b => acc.bind (fun n => (hexValue b).map (fun v => 16*n+v))) (some 0)

def ipv4Words (s : String) : Option (List Nat) := do
  let values ← (s.splitOn ".").mapM (fun p =>
    if p.isEmpty || !p.toList.all Char.isDigit then none else p.toNat?)
  match values with
  | [a,b,c,d] => if values.all (· < 256) then some [256*a+b,256*c+d] else none
  | _ => none

def ipv6Side (allowIPv4 : Bool) (s : String) : Option (List Nat) := do
  if s.isEmpty then return []
  let groups := s.splitOn ":"
  let words ← groups.zipIdx |>.mapM (fun (part, i) =>
    if part.contains '.' then
      if allowIPv4 && i + 1 == groups.length then ipv4Words part else none
    else (hexWord part).map List.singleton)
  return words.flatten

def ipv6Words (s : String) : Option (List Nat) := do
  match s.splitOn "::" with
  | [full] =>
    let words ← ipv6Side true full
    if words.length == 8 then some words else none
  | [left, right] =>
    let left ← ipv6Side false left
    let right ← ipv6Side true right
    if left.length + right.length < 8 then
      some (left ++ List.replicate (8-left.length-right.length) 0 ++ right)
    else none
  | _ => none

/-- RFC 4291 section 2.2, form 1, as RFC 3986 section 3.2.2 reads it: one
    16-bit piece of an IPv6 address in lowercase hexadecimal, no leading
    zero. The piece is read back as hexadecimal (`hexWord`), so the rendered
    host is the same address to any later reader, such as the certificate
    check of `ReuseAllowed`. -/
def hexText (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- An IPv6 literal is written as its eight pieces (`hexText`), so every
    spelling of one address, compressed, expanded, or with an embedded IPv4
    address, has one canonical form, which parses back to the same pieces. -/
def canonicalHost (host : String) : String :=
  if host.startsWith "[" && host.endsWith "]" then
    let inner := String.ofList (host.toList.drop 1 |>.dropLast)
    match ipv6Words inner with
    | some words => "[" ++ String.intercalate ":" (words.map hexText) ++ "]"
    | none => host
  else host

/-- RFC 3986 section 3.2.3: port = *DIGIT, read as a decimal number. Only
    digits: `String.toNat?` alone also reads `_` as a digit separator, which
    would make "4_43" the port 443. -/
def portNumber (port : String) : Option Nat :=
  if port.toList.all Char.isDigit then port.toNat? else none

/-- RFC 3986 sections 3.2 and 6.2.3: only the host is folded. Default
    HTTP/HTTPS ports disappear; an explicit nondefault port is retained.
    Bracketed IP literals are not split at their internal colons. -/
def originKey (scheme authority : Bytes) : Bytes × Bytes :=
  let scheme := lower scheme
  let normalized := lower (percentNormalize authority)
  let text := uriString normalized
  let parts := if text.startsWith "[" then text.splitOn "]:" else text.splitOn ":"
  let normalized := match parts with
    | [host, port] =>
      let defaultPort := port.isEmpty || (scheme == ascii "http" && portNumber port == some 80) ||
        (scheme == ascii "https" && portNumber port == some 443)
      let host := if text.startsWith "[" then host ++ "]" else host
      let host := canonicalHost host
      if defaultPort then ascii host else
        match portNumber port with
        | some n => ascii (host ++ ":" ++ toString n)
        | none => normalized
    | _ => ascii (canonicalHost text)
  (scheme, normalized)

/-- RFC 9113 section 8.3: pseudo-fields precede regular fields and never repeat. -/
def ordered : Bool → List Bytes → List Field → Bool
  | _, _, [] => true
  | regular, seen, f :: rest =>
    if pseudo f then !regular && !seen.contains f.name && ordered false (f.name :: seen) rest
    else ordered true seen rest

/-- RFC 9113 section 8.1.1: parse the actual declared decimal length. -/
def decimal (bs : Bytes) : Option Nat :=
  if bs.isEmpty || !bs.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) then none
  else some (bs.foldl (fun n b => n * 10 + b.toNat - 48) 0)

def contentLength (fs : List Field) : Option (Option Nat) :=
  match values fs "content-length" with
  | [] => some none
  | bs :: rest => match decimal bs with
    | none => none
    | some n => if rest.all (fun v => decimal v == some n) then some (some n) else none

/-- RFC 9113 section 8.5: CONNECT uses a nonempty host and explicit decimal
    port, including bracketed IPv6 literals, with no path or userinfo. -/
def connectAuthorityValid (authority : Bytes) : Bool :=
  let text := uriString authority
  let parts := if text.startsWith "[" then text.splitOn "]:" else text.splitOn ":"
  match parts with
  | [host, port] => !host.isEmpty && !(authority.any (fun b => (ascii "@/?#").contains b)) &&
      !port.isEmpty && (portNumber port).any (· < 65536)
  | _ => false

/-- RFC 9113 section 8.3.1; RFC 3986 section 3.1: a scheme starts with
    an ASCII letter and then contains letters, digits, plus, minus or dot. -/
def schemeValid (scheme : Bytes) : Bool :=
  let letter (b : UInt8) := (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)
  scheme.head?.any letter && scheme.all (fun b => letter b ||
    (48 ≤ b.toNat && b.toNat ≤ 57) || (ascii "+-.").contains b)

/-- The shared HTTP semantics see the same decoded HPACK octets. -/
def semanticField (f : Field) : HttpSemantics.Field :=
  ⟨f.name.map (fun b => ⟨b.toBitVec⟩), f.value.map (fun b => ⟨b.toBitVec⟩)⟩

/-- The section determined by the stream phase and request direction. -/
def sectionSite (c : Connection) (sending : Bool) (id : Nat) (promise : Bool) :
    HttpSemantics.Section :=
  let s := Lookup c id
  let phase := if sending then s.sendPhase else s.recvPhase
  if !promise && phase != .initial then .trailers
  else if promise || (if sending then c.role == .client else c.role == .server) then .request
  else .response

/-- RFC 9113 sections 8.2.2 and 8.3: use the shared HTTP field-section
    grammar. It includes case-insensitive TE lists and the complete URI path
    grammar, including empty paths for schemes other than HTTP and HTTPS.
    The engine additionally checks the recommended full field grammar and
    the HTTP/2 authority/Host agreement before classifying kernel metadata. -/
def classify (c : Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (fs : List Field) : Fields := Id.run do
  if !fs.all fieldValid then return .malformed
  let site := sectionSite c sending id promise
  if !HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ => false)
      (fs.map semanticField) then return .malformed
  if site == .trailers then return .trailers false
  let some length := contentLength fs | return .malformed
  if site == .request then
    let some method := one fs ":method" | return .malformed
    let connect := method == ascii "CONNECT"
    -- RFC 9113 section 8.3.1: "Clients MUST NOT generate a request with a
    -- Host header field that differs from the ":authority" pseudo-header
    -- field. A server SHOULD treat a request as malformed if it contains a
    -- Host header field that identifies an entity that differs from the
    -- entity in the ":authority" pseudo-header field." The sentences cover
    -- every request, CONNECT included. A CONNECT request has no ":scheme"
    -- (8.5), so no default port is dropped from either side: the empty
    -- scheme compares host and port as written, after host normalization.
    let some scheme := (if connect then some [] else one fs ":scheme") | return .malformed
    if (one fs ":authority").any (fun authority =>
        (values fs "host").any (fun host => originKey scheme authority != originKey scheme host)) then
      return .malformed
    return .request (method == ascii "HEAD") connect length
  else
    let some status := one fs ":status" | return .malformed
    let some n := decimal status | return .malformed
    if status.length != 3 || n < 100 || 599 < n || n == 101 then return .malformed
    return .response n length

/-- RFC 9113 sections 6.5.1 and 6.5.2: convert the protocol's identifier/value
    shape to the kernel's classified entry; known identifiers cannot hide as unknown. -/
def settingValue (s : Setting) : Http2Spec.Setting :=
  match s.id with
  | 1 => .headerTableSize s.value | 2 => .enablePush s.value
  | 3 => .maxConcurrentStreams s.value | 4 => .initialWindowSize s.value
  | 5 => .maxFrameSize s.value | 6 => .maxHeaderListSize s.value
  | n => .unknown n s.value

/-- RFC 9113 section 6.7: an injective key for exactly eight opaque octets;
    it carries no sequence-number or acknowledgment semantics for DATA. -/
abbrev pingKey := Http2.beNat

/-- RFC 9113 section 6.1: total padding includes its length octet. -/
def paddingSize (p : Option Bytes) : Nat := p.elim 0 (fun bs => bs.length + 1)

/-- RFC 9113 sections 6 and 8: an output retains the actual DATA, fields or
    protocol frame. Header encoding may choose any HPACK representation and
    fragmentation accepted by the protocol specifications. -/
inductive Transmission where
  | frame (frame : Frame)
  | headers (stream : Nat) (endStream : Bool) (fields : List Field)
  | pushPromise (stream promised : Nat) (fields : List Field)
  | closeTransport
  deriving DecidableEq, Repr

/-- RFC 9113 sections 8.1 and 8.2.3: a notification carries the fields or
    exact content octets to which its event refers. Padding never appears. -/
structure Notice where
  event : Event
  fields : Option (List Field) := none
  content : Bytes := []
  deriving DecidableEq, Repr

/-- RFC 9113 sections 4.3 and 6.10: only the final fragment carries the
    decoded complete list; CONTINUATION uses the saved block's parent. -/
def received (c : Connection) (f : Frame) (decoded : Option (List Field)) : Http2Spec.Input :=
  let fields (id : Nat) (promise complete : Bool) :=
    if !complete then Fields.more else
    match decoded with | some fs => classify c false id promise fs | none => .malformed
  match f with
  | .data id last padding data => .frame .receive id (.data data.length (paddingSize padding) last)
  | .headers id last complete _ priority _ =>
    .frame .receive id (.headersFrame last (priority.map (·.dependency)) (fields id false complete))
  | .pushPromise id complete _ promised _ =>
    .frame .receive id (.pushPromiseFrame promised (fields id true complete))
  | .continuation id complete _ =>
    let promise := match c.block with | some (.promise _ _) => true | _ => false
    .frame .receive id (.continuation (fields id promise complete))
  | .priority id p => .frame .receive id (.priority p.dependency)
  | .rstStream id e => .frame .receive id (.reset e)
  | .settings ack params => .frame .receive 0 (if ack then .settingsAck else .settings (params.map settingValue))
  | .ping ack data => .frame .receive 0 (if ack then .pingAck (pingKey data) else .ping (pingKey data))
  | .goaway last e _ => .frame .receive 0 (.goaway last e)
  | .windowUpdate id more => .frame .receive id (.windowUpdate more)
  | .unknown t _ id _ => .frame .receive id (.unknown t)

/-- RFC 9113 sections 6.2, 6.6 and 6.10: the field block fragment a frame
    carries; no other frame carries one. -/
def fragmentBytes : Frame → Bytes
  | .headers _ _ _ _ _ bytes | .pushPromise _ _ _ _ bytes | .continuation _ _ bytes => bytes
  | _ => []

/-- RFC 9113 sections 4.3 and 10.5: the open field block, as the engine
    keeps it until END_HEADERS. Section 4.3 has the receiver concatenate the
    fragments and decompress the result, so their order is kept and their
    frame boundaries are not; section 10.5 lets the engine charge the frames
    and their whole payloads (padding and priority fields included) to its
    budgets, so the frame count and the payload octets are kept. -/
structure Fragments where
  frames : Nat := 0
  payload : Nat := 0
  bytes : Bytes := []
  deriving DecidableEq

/-- The open block with one more frame of it received. -/
def Fragments.push (b : Fragments) (f : Frame) : Fragments :=
  { frames := b.frames + 1, payload := b.payload + f.payload.length,
    bytes := b.bytes ++ fragmentBytes f }

/-- RFC 9113 sections 4.3, 6.5, 8.4 and 10.1: a single connection, its
    verified authority set, and FIFO output queues. -/
structure State where
  engine : Connection
  authorities : List (Bytes × Bytes) := []
  wire : List Transmission := []
  events : List Notice := []
  /- RFC 9113 sections 4.3 and 10.5: one entry per complete field block
     HPACK has already processed, its frames' payload octets. The receive
     that completed the block decompressed it (`decoderReceive`); the entry
     is what the block still charges to the output budgets until it drains. -/
  processFields : List Nat := []
  fragments : Fragments := {}
  content : Records Bytes := .finite ∅
  prefaceDrained : Bool := false
  /- RFC 9113 section 10.5: pending output work is measured and bounded;
     an application that does not drain cannot force unlimited replies. -/
  outputLimit : Nat := 4096
  blockLimit : Nat := 16 * 1024 * 1024
  /- RFC 9113 section 10.5: stream records kept, live or closed and not yet
     retired. MAX_CONCURRENT_STREAMS (5.1.2) limits only active streams. -/
  streamLimit : Nat := 4096
  /- RFC 9113 sections 5.2 and 6.9: storage reserved for unread content
     and DATA the peer is still entitled to send on connection credit. -/
  receiveLimit : Nat := 16 * 1024 * 1024
  /- RFC 9113 sections 5.2.2 and 10.5: bytes retained in pending wire,
     application and compressed-field work, separately from descriptors. -/
  outputByteLimit : Nat := 16 * 1024 * 1024

/-- RFC 9113 sections 3 through 8: typed inputs, rather than internal labels. -/
inductive Input where
  | receive (frame : Frame) (decoded : Option (List Field))
  | sendHeaders (stream : Nat) (endStream : Bool) (fields : List Field)
  | sendData (stream : Nat) (endStream : Bool) (padding : Option Bytes) (data : Bytes)
  | pushPromise (stream promised : Nat) (fields : List Field)
  | priority (stream : Nat) (spec : Priority)
  | windowUpdate (stream increment : Nat)
  | reset (stream : Nat) (code : ErrorCode)
  | ping (opaqueData : Bytes)
  | extension (type flags stream : Nat) (payload : Bytes)
  | settings (entries : List Setting)
  | deliver (stream bytes : Nat)
  | endStream (stream : Nat) | closed (stream : Nat)
  | tick (milliseconds : Nat) | settingsTimeout
  | rttEstimate (milliseconds : Nat)
  | shutdown (lastStream : Nat) | finish | terminate | transportLost
  | tunnelConnected (stream : Nat) | tunnelFailed (stream : Nat)
  | frameSizeError (stream : Nat) (fault : SizeFault)
  | decoderError (error : ErrorCode) | compressionFailure
  | drainWire | drainEvent | drainFields
  deriving DecidableEq, Repr

/-- RFC 9113 sections 5.2 and 6.1: only received DATA appends content,
    delivery removes its prefix, and a failed stream discards what cannot
    be delivered. Each update keeps the authoritative finite store. -/
def contentAfter (s : State) (input : Input) (next : Connection) : Records Bytes :=
  let content := match input with
    | .receive (.data id _ _ bytes) _ =>
      if (next.streams id).received == (Lookup s.engine id).received + bytes.length &&
          !(next.streams id).failed then s.content.put id (s.content id ++ bytes) else s.content
    | .deliver id n =>
      if (next.streams id).delivered == (Lookup s.engine id).delivered + n then
        s.content.put id ((s.content id).drop n) else s.content
    | _ => s.content
  content.change (fun id bytes => if (Lookup next id).failed then [] else bytes)

/-- RFC 9113 sections 5.1 and 5.1.1: discard a completed stream record only
    after its notices and committed work have drained. A SETTINGS acknowledgment
    after the close proves that the peer saw it; until then reset races still
    need their stream metadata. Keep the last reset time until an additional
    reset would satisfy section 5.4.2; this timer is not evidence of peer receipt.
    A closed transport needs no such evidence. After a healthy close, buffered
    completed content still waits for delivery and the final stream notices;
    only an actual connection or stream failure permits discarding it.
    The identifier remains below its initiator's high-water mark. -/
def retirable (s : State) (id : Nat) : Bool :=
  let c := s.engine
  let stream := c.streams id
  0 < id && id ≤ (if Local c id then c.localHigh else c.remoteHigh) &&
    stream.state != .idle &&
    ((c.transportClosed && (c.failure.isSome || stream.failed || stream.closedDelivered)) ||
      (RfcState stream.state == .closed && Seen c id &&
      (stream.failed || stream.closedDelivered) &&
      stream.resetAt.all (fun sent => sent + c.rtt < c.now))) &&
    s.wire.isEmpty && s.events.isEmpty && s.processFields.isEmpty &&
    s.fragments.frames == 0 && c.block.isNone &&
    ((c.transportClosed && (c.failure.isSome || stream.failed)) || (s.content id).isEmpty)

/-- Local reclamation creates no output, keeps connection credit and identifier
    high-water marks, and erases every field of the stream record. Late frames
    still use Lookup and the existing closed-stream rules (RFC 9113 section 5.1).
    This operation also applies to failed streams once their notices drain.
    The engine applies it to every retirable identifier at the end of each
    accepted step (`sweep`); it is not an input. -/
def retire (s : State) (id : Nat) : State :=
  if retirable s id then
    { s with
      engine := Put s.engine id {}
      content := s.content.put id [] }
  else s

/-- RFC 9113 sections 5.1 and 5.1.1: the engine retires stream records
    itself. Every step it accepts ends by erasing each record that is
    `retirable`; no caller names a stream or has to remember to ask. Each
    erased record is `retire` of its identifier, so the waits of `retirable`
    apply unchanged. Queues, credit and high-water marks are untouched. -/
def sweep (s : State) : State :=
  { s with
    engine := { s.engine with
      streams := s.engine.streams.change (fun id stream => if retirable s id then {} else stream) }
    content := s.content.change (fun id bytes => if retirable s id then [] else bytes) }

@[simp] theorem sweep_stream (s : State) (id : Nat) :
    (sweep s).engine.streams id = if retirable s id then {} else s.engine.streams id := by
  apply Records.get_change
  intro _
  split <;> rfl

@[simp] theorem sweep_content (s : State) (id : Nat) :
    (sweep s).content id = if retirable s id then [] else s.content id := by
  apply Records.get_change
  intro _
  split <;> rfl

@[simp] theorem sweep_wire (s : State) : (sweep s).wire = s.wire := rfl
@[simp] theorem sweep_events (s : State) : (sweep s).events = s.events := rfl
@[simp] theorem sweep_processFields (s : State) : (sweep s).processFields = s.processFields := rfl
@[simp] theorem sweep_fragments (s : State) : (sweep s).fragments = s.fragments := rfl
@[simp] theorem sweep_prefaceDrained (s : State) :
    (sweep s).prefaceDrained = s.prefaceDrained := rfl
@[simp] theorem sweep_outputLimit (s : State) : (sweep s).outputLimit = s.outputLimit := rfl
@[simp] theorem sweep_blockLimit (s : State) : (sweep s).blockLimit = s.blockLimit := rfl
@[simp] theorem sweep_streamLimit (s : State) : (sweep s).streamLimit = s.streamLimit := rfl
@[simp] theorem sweep_receiveLimit (s : State) : (sweep s).receiveLimit = s.receiveLimit := rfl
@[simp] theorem sweep_outputByteLimit (s : State) : (sweep s).outputByteLimit = s.outputByteLimit := rfl
@[simp] theorem sweep_authorities (s : State) : (sweep s).authorities = s.authorities := rfl
@[simp] theorem sweep_failure (s : State) : (sweep s).engine.failure = s.engine.failure := rfl
@[simp] theorem sweep_transportClosed (s : State) :
    (sweep s).engine.transportClosed = s.engine.transportClosed := rfl
@[simp] theorem sweep_now (s : State) : (sweep s).engine.now = s.engine.now := rfl
@[simp] theorem sweep_localHigh (s : State) :
    (sweep s).engine.localHigh = s.engine.localHigh := rfl
@[simp] theorem sweep_remoteHigh (s : State) :
    (sweep s).engine.remoteHigh = s.engine.remoteHigh := rfl

/-- RFC 9113 section 6.5: apply the actual outgoing entries to their previous
    values. Omitted settings persist, duplicate entries are processed in order. -/
def advertised (role : Role) : Settings → List Http2Spec.Setting → Option Settings
  | v, [] => some v
  | v, x :: xs =>
    let next := match x with
      | .headerTableSize n => some { v with headerTableSize := n }
      | .enablePush n => if n > 1 || role == Http2.Role.server && n != 0 then none
          else some { v with enablePush := n == 1 }
      | .maxConcurrentStreams n => some { v with maxConcurrentStreams := some n }
      | .initialWindowSize n => if n > MaxWindow then none
          else some { v with initialWindowSize := n }
      | .maxFrameSize n => if n < Http2.minMaxFrameSize || MaxFrame < n then none
          else some { v with maxFrameSize := n }
      | .maxHeaderListSize n => some { v with maxHeaderListSize := some n }
      | .unknown _ _ => some v
    next.bind (fun w => advertised role w xs)

/-- RFC 9113 sections 6.5.3 and 6.9.2: every intermediate window change must
    be safe, even if a duplicate setting later overwrites it in the frame. -/
def advertisedPrefixes (role : Role) (v : Settings) : List Http2Spec.Setting → List Settings
  | [] => []
  | x :: xs => match advertised role v [x] with
    | none => []
    | some w => w :: advertisedPrefixes role w xs

/-- RFC 9113 sections 6.5 and 10.5: the adapter applies backpressure to
    optional local SETTINGS when its outstanding-frame budget is full. -/
noncomputable def sendSettings (c : Connection) (entries : List Setting) : Output × Connection := by
  classical
  exact
    let xs := entries.map settingValue
    let previous := c.unacked.getLast?.getD c.localSettings
    match advertised c.role previous xs with
    | none => ({}, c)
    | some v =>
      if c.transportClosed || c.failure.isSome || c.unacked.length ≥ c.settingsLimit ||
          !entries.all (fun p => p.id < 2^16 && p.value < 2^32) ||
          entries.length * 6 > c.peerSettings.maxFrameSize ||
          !(advertisedPrefixes c.role previous xs).all
            (fun w => windowsFitCheck c (c.unacked ++ [w])) then ({}, c)
      else
        ({ wire := [.frame 0 (.settings xs)] },
         { c with
           unacked := c.unacked ++ [v]
           unackedEntries := c.unackedEntries ++ [xs] })

/-- RFC 9113 sections 8.4 and 10.5: valid promised requests are safe,
    cacheable, content-free, and for an authority validated for this peer.
    HEAD metadata belongs to the promised stream in both directions. -/
def validPromise (s : State) (fs : List Field) : Bool :=
  let method := one fs ":method"
  (method == some (ascii "GET") || method == some (ascii "HEAD")) &&
  s.authorities.any (fun p => match one fs ":scheme", one fs ":authority" with
    | some scheme, some authority => originKey scheme authority == originKey p.1 p.2
    | _, _ => false) &&
  (contentLength fs).any (fun n => n.isNone || n == some 0)

def reservedCount (c : Connection) : Nat :=
  ((c.streams.keys c.remoteHigh).filter
    (fun id => (Lookup c id).state == .reservedRemote)).length

/-- RFC 9113 section 6.5.1: lossless projection back to protocol settings. -/
def protocolSetting : Http2Spec.Setting → Setting
  | .headerTableSize v => ⟨1,v⟩ | .enablePush v => ⟨2,v⟩
  | .maxConcurrentStreams v => ⟨3,v⟩ | .initialWindowSize v => ⟨4,v⟩
  | .maxFrameSize v => ⟨5,v⟩ | .maxHeaderListSize v => ⟨6,v⟩
  | .unknown id v => ⟨id,v⟩

/-- RFC 9113 sections 4.3 and 6: retain all source values when lowering
    normalized obligations to typed transmissions. Control replies copy the
    actual incoming opaque bytes, never an unrelated application buffer. -/
def transmission (input : Input) : Wire → Transmission
  | .closeTransport => .closeTransport
  | .goaway last e => .frame (.goaway last e [])
  | .frame id m => match m with
    | .headers last =>
      match input with
      | .sendHeaders _ _ fs => .headers id last fs
      | _ => .headers id last []
    | .interim _ => match input with
      | .sendHeaders _ _ fs => .headers id false fs
      | _ => .headers id false []
    | .pushPromise p => match input with
      | .pushPromise _ _ fs => .pushPromise id p fs
      | _ => .pushPromise id p []
    | .data _ _ last => match input with
      | .sendData _ _ padding bytes => .frame (.data id last padding bytes)
      | _ => .frame (.data id last none [])
    | .priority dependency => match input with
      | .priority _ p => .frame (.priority id p)
      | _ => .frame (.priority id ⟨false, dependency, 0⟩)
    | .reset e => .frame (.rstStream id e)
    | .settings entries => .frame (.settings false (entries.map protocolSetting))
    | .settingsAck => .frame (.settings true [])
    | .windowUpdate more => .frame (.windowUpdate id more)
    | .ping _ => match input with
      | .ping bytes => .frame (.ping false bytes)
      | _ => .frame (.ping false [])
    | .pingAck _ => match input with
      | .receive (.ping _ bytes) _ => .frame (.ping true bytes)
      | _ => .frame (.ping true [])
    | .goaway last e => .frame (.goaway last e [])
    | _ => .closeTransport

/-- RFC 9113 section 8.2.3: combine Cookie fields for the HTTP application,
    retaining the original field list for HPACK processing. -/
def applicationFields (fs : List Field) : List Field :=
  let cookies := values fs "cookie"
  if cookies.isEmpty then fs else
    fs.filter (fun f => f.name != ascii "cookie") ++
      [⟨ascii "cookie", (ascii "; ").intercalate cookies⟩]

/-- RFC 9113 sections 8.1 and 8.5: exact queued application content.
    Neither consumed bytes nor malformed fields become an unrelated notice. -/
def notice (s : State) (input : Input) (e : Event) : Notice :=
  let decoded := match input with | .receive _ fields => fields.map applicationFields | _ => none
  match e with
  | .request _ | .response _ | .informational _ _ | .promised _ _ => ⟨e, decoded, []⟩
  | .data id n | .tunnelData id n => ⟨e, none, (s.content id).take n⟩
  | _ => ⟨e, none, []⟩

/-- RFC 9113 sections 3.4, 4.3, 6.5.3 and 6.7: queued transmissions are
    committed sends in transport order. Replies are committed immediately,
    ahead of any future application send. Reordering an ACK ahead of earlier
    DATA would falsely imply that that DATA used the new settings. A drain
    observes a previously committed send; it does not authorize a new send
    on a now-closed stream. Loss discards the unusable transport tail. -/
def enqueue (s : State) (input : Input) (c' : Connection) (new : List Transmission) : List Transmission :=
  let old := if input == .drainWire then s.wire.drop 1 else s.wire
  let old := if input == .transportLost then [] else old
  let old := if (c'.failure.isSome && s.engine.failure.isNone) || input == .terminate then
      if !s.prefaceDrained then old.take 1 else [] else old
  old ++ new

/-- RFC 9113 sections 8.4.1 and 10.5: classify a bad push on the promised
    stream, or reject excess reservations without claiming a concurrency error. -/
noncomputable def receive (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) (keep : Nat → Nat := capLength) : Output × Connection :=
  let c := s.engine
  let bad := decoded.any (fun fs => !validPromise s fs)
  let action := received c f decoded
  let action := match action with
    | .frame .receive id (.pushPromiseFrame p fields) =>
      .frame .receive id (.pushPromiseFrame p (if fields != .more && bad then .malformed else fields))
    | .frame .receive id (.continuation fields) =>
      match c.block with
      | some (.promise _ _) =>
        .frame .receive id (.continuation (if fields != .more && bad then .malformed else fields))
      | _ => action
    | _ => action
  let needsDecoded := match f with
    | .headers _ _ complete _ _ _ | .pushPromise _ complete _ _ _ |
      .continuation _ complete _ => complete
    | _ => false
  let (o, c') := if needsDecoded && decoded.isNone && c.prefaceReceived && !c.transportClosed && c.failure.isNone then
      Fail c .compressionError else Advance ch c action keep
  let newReservations := (c'.streams.keys c'.remoteHigh).filter
    (fun id => (c'.streams id).state == .reservedRemote && (c.streams id).state != .reservedRemote)
  if c'.failure.isSome || reservedCount c' ≤ c.reservedLimit then (o, c') else
  match newReservations with
  | [] => (o, c')
  | id :: _ =>
    let (r, c'') := Reset c' id .enhanceYourCalm true
    ({ wire := o.wire ++ r.wire,
       events := o.events.filter (fun e => match e with
         | .promised child _ => child != id | _ => true) ++ r.events,
       processFields := o.processFields }, c'')

/-- RFC 9113 section 7: unsupported wire error codes occupy the 32-bit
    extension space; canonical decoding uses named constructors for known codes. -/
abbrev codeValid := Http2.ErrorCode.valid

/-- RFC 9113 sections 4.3 and 10.5.1: count actual compressed fragment
    octets as well as frame work; an endless block cannot evade the budget. -/
def fragmentSize : Frame → Nat
  | .headers _ _ _ _ _ bytes | .pushPromise _ _ _ _ bytes | .continuation _ _ bytes => bytes.length
  | _ => 0

theorem fragmentSize_eq (f : Frame) : fragmentSize f = (fragmentBytes f).length := by
  cases f <;> rfl

/-- RFC 9113 sections 4.1, 4.2 and 6: a direct typed input obeys the same
    frame layout and receive size rules as the codec. Prefer a mandatory
    connection violation over a stream violation, as DecodeAllowed requires.
    Noncanonical typed values that cannot be a decoded frame are protocol
    errors. Optional nonzero-padding violations remain receiver choices. -/
noncomputable def receiveChecked (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) (keep : Nat → Nat := capLength) : Output × Connection :=
  let h := f.header
  let limit := (ReceiveLimits s.engine).maxFrameSize
  if h.inRange && decide (h.length ≤ limit) &&
      decide (Http2.decodeFrame h f.payload = some f) then receive ch s f decoded keep
  else
    let required := (Http2.Interface.frameViolations limit h f.payload).filter (·.mandatory)
    let violation := (required.find? (fun v => decide (v.scope = .connection))).orElse
      (fun _ => required.head?)
    match violation with
    | some v =>
      match v.scope, Http2.FrameType.ofNat h.type with
      | .stream id, .data => Advance ch s.engine (.sizeError id (.data h.length)) keep
      | .stream id, .priority => Advance ch s.engine (.sizeError id .priority) keep
      | _, _ => Advance ch s.engine (.connectionError v.code) keep
    | none => Advance ch s.engine (.connectionError .protocolError) keep

/-- RFC 9113 section 6.5.3: the transport has taken the head of the wire
    queue. When it is a SETTINGS frame of ours, its acknowledgment timer
    starts now: the frames are written in the order they were queued, so the
    stamped frames are the oldest unacknowledged ones. -/
def writtenStamps (s : State) (c : Connection) : List Nat :=
  match s.wire.head? with
  | some (.frame (.settings false _)) =>
    if c.settingsSentAt.length < c.unacked.length then c.settingsSentAt ++ [c.now]
    else c.settingsSentAt
  | _ => c.settingsSentAt

def stampWritten (s : State) (c : Connection) : Connection :=
  { c with settingsSentAt := writtenStamps s c }

/-- Only the stamps change. -/
@[simp] theorem stampWritten_def (s : State) (c : Connection) :
    stampWritten s c = { c with settingsSentAt := writtenStamps s c } := rfl

/-- The stamps are not part of any stream's record. -/
@[simp] theorem Lookup_stamps (c : Connection) (l : List Nat) (k : Nat) :
    Lookup { c with settingsSentAt := l } k = Lookup c k := rfl

/-- The stamps stay at most one per unacknowledged frame. -/
theorem writtenStamps_length (s : State) (c : Connection)
    (h : c.settingsSentAt.length ≤ c.unacked.length) :
    (writtenStamps s c).length ≤ c.unacked.length := by
  unfold writtenStamps
  split
  · split
    · simp only [List.length_append, List.length_singleton]; omega
    · exact h
  · exact h

/-- RFC 9113 sections 4 through 8: append obligations to queues; a read of
    application data cannot suppress SETTINGS/PING processing or field decoding. -/
noncomputable def baseAdvance (ch : Choice) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : State :=
  let c := s.engine
  let result : Output × Connection := match input with
    | .receive f decoded => receiveChecked ch s f decoded keep
    | .sendHeaders id last fs =>
      (Advance {} c (.sendHeaders id last (classify c true id false fs)) keep)
    | .sendData id last padding data =>
      if padding.all (fun p => p.length < 256 && p.all (· == 0)) then
        (Advance {} c (.frame .send id (.data data.length (paddingSize padding) last)) keep) else ({}, c)
    | .pushPromise id p fs =>
      if classify c true id true fs == .malformed || !validPromise s fs then ({}, c) else
      let (o, c') := (Advance {} c (.frame .send id (.pushPromise p)) keep)
      if o.wire.contains (.frame id (.pushPromise p)) then
        (o, Put c' p { c'.streams p with headRequested := one fs ":method" == some (ascii "HEAD") })
      else (o, c')
    | .priority id p =>
      if p.dependency ≤ MaxWindow && p.weight < 256 then
        (Advance {} c (.frame .send id (.priority p.dependency)) keep) else ({}, c)
    | .windowUpdate id n => (Advance {} c (.frame .send id (.windowUpdate n)) keep)
    | .reset id e => if codeValid e then (Advance {} c (.frame .send id (.reset e)) keep) else ({}, c)
    | .ping bytes => if bytes.length == 8 then (Advance {} c (.frame .send 0 (.ping (pingKey bytes))) keep) else ({}, c)
    | .extension _ _ _ _ => ({}, c)
    | .settings entries => sendSettings c entries
    | .deliver id n => (Advance {} c (.deliver id n) keep)
    | .endStream id => (Advance {} c (.endStream id) keep)
    | .closed id => (Advance {} c (.closed id) keep)
    | .tick ms => (Advance {} c (.tick ms) keep)
    | .rttEstimate ms => ({}, { c with rtt := ms })
    | .settingsTimeout => (Advance {} c .settingsTimeout keep)
    | .shutdown last => (Advance {} c (.shutdown last) keep)
    | .finish => (Advance {} c .finish keep)
    | .terminate => (Advance {} c .terminate keep)
    | .transportLost => (Advance {} c .transportLost keep)
    | .tunnelConnected id => (Advance {} c (.tunnelConnected id) keep)
    | .tunnelFailed id => (Advance {} c (.tunnelFailed id) keep)
    | .frameSizeError id fault => (Advance ch c (.sizeError id fault) keep)
    | .decoderError e =>
      (Advance {} c (.connectionError (if codeValid e then e else .internalError)) keep)
    | .compressionFailure => (Advance {} c (.connectionError .compressionError) keep)
    | .drainWire => ({}, stampWritten s c)
    | .drainEvent | .drainFields => ({}, c)
  let (o, c') := result
  let extension := match input with
    | .extension t flags id payload =>
      if 10 ≤ t && t < 256 && flags < 256 && id ≤ MaxWindow &&
          payload.length ≤ c.peerSettings.maxFrameSize && !c.transportClosed && c.failure.isNone &&
          !((Lookup c id).tunnel && Active (Lookup c id).state) then
        [Transmission.frame (.unknown t flags id payload)] else []
    | _ => []
  let trailers := match input with
    | .receive (.headers id true true _ _ _) (some fs) |
      .receive (.continuation id true _) (some fs) =>
      if (Lookup c id).recvPhase == .body && (Lookup c' id).recvPhase == .ended &&
          !(Lookup c' id).failed && c'.failure.isNone &&
          classify c false id false fs == .trailers false then
        [Notice.mk (.trailers id) (some (applicationFields fs)) []] else []
    | _ => []
  let fragments := match input with
    | .receive (.headers ..) _ | .receive (.pushPromise ..) _ =>
      match input with | .receive f _ => ({} : Fragments).push f | _ => {}
    | .receive (.continuation ..) _ =>
      match input with | .receive f _ => s.fragments.push f | _ => s.fragments
    | _ => s.fragments
  { s with
    engine := c'
    wire := enqueue s input c' (o.wire.map (transmission input) ++ extension)
    events := (if input == .drainEvent then s.events.drop 1 else s.events) ++
      o.events.map (notice s input) ++ trailers
    processFields := (if input == .drainFields then s.processFields.drop 1 else s.processFields) ++
      (if o.processFields then [fragments.payload] else [])
    fragments := if c'.block.isNone || c'.failure.isSome || c'.transportClosed then {} else fragments
    content := contentAfter s input c'
    prefaceDrained := s.prefaceDrained || input == .drainWire }

/-- RFC 9113 sections 3.4, 5 and 6: initialization queues the mandatory
    preface SETTINGS; the transport prepends the client magic when appropriate.
    A zero output budget is invalid local configuration: the old constructor
    already exceeded it with the mandatory first transmission. -/
def initial (role : Role) (ours : Settings) (authorities : List (Bytes × Bytes))
    (rttMilliseconds : Nat := 100) (settingsProcessingMilliseconds : Nat := 5000)
    (reservedStreamLimit : Nat := 100) (queuedOutputLimit : Nat := 4096)
    (outstandingSettingsLimit : Nat := SettingsLimit)
    (fieldBlockLimit : Nat := 16 * 1024 * 1024)
    (storedStreamLimit : Nat := 4096)
    (receiveBufferLimit : Nat := 16 * 1024 * 1024)
    (queuedOutputByteLimit : Nat := 16 * 1024 * 1024) : Option State :=
  if ours.Valid && 0 < queuedOutputLimit && InitialWindow ≤ receiveBufferLimit &&
      36 ≤ queuedOutputByteLimit && 0 < outstandingSettingsLimit then some {
    engine := { Initial role ours with
      rtt := rttMilliseconds
      settingsDelay := settingsProcessingMilliseconds
      reservedLimit := reservedStreamLimit
      settingsLimit := outstandingSettingsLimit }
    authorities := authorities
    outputLimit := queuedOutputLimit
    blockLimit := fieldBlockLimit
    streamLimit := storedStreamLimit
    receiveLimit := receiveBufferLimit
    outputByteLimit := queuedOutputByteLimit
    wire := [.frame (.settings false ((Entries role ours).map protocolSetting))] }
  else none

/-- RFC 9113 sections 3.4, 5.4, 6.1, 6.8 and 8.1.1: externally observable
    permissions in addition to the stream kernel's choices. Error substitution
    never invents REFUSED_STREAM or rewrites a peer's received error code. -/
structure Options where
  receiver : Choice := {}
  reportCode : Option ErrorCode := none
  omitInvalidPrefaceGoaway : Bool := false
  rejectNonzeroPadding : Bool := false
  malformedResponseStatus : Option Nat := some 400
  debugData : Bytes := []

/-- RFC 9113 section 5.4: all invalid SETTINGS entries can be inspected
    before choosing one connection error, without acknowledging any of them. -/
noncomputable def settingsErrors (c : Connection) : List Http2Spec.Setting → List ErrorCode
  | [] => []
  | x :: xs => match ApplySetting c x with
    | .ok c' => settingsErrors c' xs
    | .error e => e :: settingsErrors c xs

/-- RFC 9113 section 5.4: additional independently detected conditions.
    They affect error-code choice only after an error has actually occurred;
    a connection error cannot be downgraded to a stream error. -/
noncomputable def detectedCodes (s : State) : Input → List ErrorCode
  | .receive (.settings false entries) _ => settingsErrors s.engine (entries.map settingValue)
  | .receive (.data id last _ bytes) _ =>
    let stream := Lookup s.engine id
    if !stream.tunnel && !Length stream.declared stream.received bytes.length last ||
        stream.noContent && !bytes.isEmpty then [.protocolError] else []
  | .receive (.headers id _ true _ _ _) (some fs) =>
    if classify s.engine false id false fs == .malformed then [.protocolError] else []
  | _ => []

/-- RFC 9113 sections 5.4 and 7: extract only locally emitted errors. -/
def emittedError : Transmission → Option ErrorCode
  | .frame (.rstStream _ e) | .frame (.goaway _ e _) => if e == .noError then none else some e
  | _ => none

def replaceError (selected : Option ErrorCode) (debug : Bytes) : Transmission → Transmission
  | .frame (.rstStream id e) => .frame (.rstStream id (if e == .noError then e else selected.getD e))
  | .frame (.goaway last e _) =>
    .frame (.goaway last (if e == .noError then e else selected.getD e) debug)
  | f => f

def replaceNoticeError (selected : Option ErrorCode) (n : Notice) : Notice :=
  { n with event := match n.event with
    | .error e => .error (selected.getD e)
    | .reset id e => .reset id (if e == .noError then e else selected.getD e)
    | e => e }

/-- Identify the HEADERS section that this frame can finish. Saved
    CONTINUATION fragments belong to the same section, in wire order. -/
def headerRange (s : State) (input : Input) : Option (Nat × Bool × Bool × Nat) :=
  let wireSize (f : Frame) := 9 + f.payload.length
  match input with
  | .receive (f@(.headers id last complete ..)) _ => some (id, last, complete, wireSize f)
  | .receive (f@(.continuation id complete _)) _ =>
    match s.engine.block with
    | some (.headers parent last) =>
      if id == parent then
        some (id, last, complete, 9 * s.fragments.frames + s.fragments.payload + wireSize f)
      else none
    | _ => none
  | _ => none

def deliversHead (id : Nat) : Event → Bool
  | .request stream | .response stream | .informational stream _ | .trailers stream => stream == id
  | _ => false

/-- One audit notice describes a consumed, undelivered HEADERS section.
    The reset and connection notices independently describe its effects. -/
def rejectedHead (s base : State) (input : Input) : Option Notice := do
  let (id, last, complete, octets) ← headerRange s input
  if s.engine.transportClosed || s.engine.failure.isSome ||
      (!complete && base.engine.failure.isNone) || base.events.any (fun n => deliversHead id n.event) then
    none
  else
    let reason := match base.engine.failure with
      | some .enhanceYourCalm => FieldRejection.resourceLimit
      | some .compressionError => .compressionError
      | _ => if Ignored s.engine .receive id (.headers last) then .ignoredAfterGoaway else .malformed
    some ⟨.malformed id octets reason, none, []⟩

@[simp] theorem rejectedHead_nonreceive (s base : State) (input : Input)
    (other : ∀ f d, input ≠ .receive f d) : rejectedHead s base input = none := by
  cases input <;> first | exact absurd rfl (other _ _) | rfl

/-- RFC 9113 sections 3.4, 5.4.1, 6.8 and 8.1.1: apply choices to the newly
    emitted batch, then enqueue it. Past queued messages retain their bytes.
    The two-stage graceful server shutdown waits at least one RTT before
    lowering its initial maximum last-stream identifier. Error GOAWAY is immediate. -/
noncomputable def attempted (options : Options) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : State := by
  classical
  exact
    match input with
    | .drainWire | .drainEvent | .drainFields => baseAdvance options.receiver s input keep
    | _ =>
      let c := s.engine
      let gracefulBlocked := match input with
        | .shutdown last => c.role == Http2.Role.server &&
          ((c.goawaySent.isNone && last != MaxWindow) ||
           (c.goawaySent == some MaxWindow && last < MaxWindow &&
             c.firstGoawayAt.any (fun sent => c.now < sent + c.rtt)))
        | _ => false
      if gracefulBlocked then s else
      let paddingError := options.rejectNonzeroPadding && (match input with
        | .receive (.data _ _ p _) _ | .receive (.headers _ _ _ p _ _) _ |
          .receive (.pushPromise _ _ p _ _) _ => p.any (fun (bs : Bytes) => bs.any (· != 0))
        | _ => false)
      let overloaded := match input with
        | .receive f decoded =>
          s.wire.length + s.events.length + s.processFields.length + s.fragments.frames ≥ s.outputLimit ||
          s.fragments.bytes.length + fragmentSize f > s.blockLimit ||
          decoded.any (fun fs => (fs.map (fun field => field.name.length + field.value.length + 32)).sum > s.blockLimit)
        | _ => false
      let base := if (paddingError || overloaded) && c.failure.isNone && !c.transportClosed then
          let (o, c') := Fail c (if paddingError then .protocolError else .enhanceYourCalm)
          { s with
            engine := c'
            wire := o.wire.map (transmission input)
            events := o.events.map (fun e => Notice.mk e none [])
            processFields := [] }
        else baseAdvance options.receiver { s with wire := [], events := [], processFields := [] } input keep
      let errors := base.wire.filterMap emittedError
      let selected := options.reportCode.filter (fun e => !errors.isEmpty &&
        (e == .protocolError || e == .internalError || errors.contains e ||
          (!overloaded && (detectedCodes s input).contains e)))
      let responseId := if overloaded then none else match input with
        | .receive (.headers id _ true _ _ _) (some fs) =>
          if classify c false id false fs == Fields.malformed then some id else none
        | .receive (.continuation id true _) (some fs) =>
          match c.block with
          | some (.headers _ _) => if classify c false id false fs == Fields.malformed then some id else none
          | _ => none
        | _ => none
      let requiresBadRequest := match input with
        | .receive _ (some fs) => fs.any (fun f => !fieldValid f)
        | _ => false
      let responseStatus := if requiresBadRequest &&
          !options.malformedResponseStatus.any (fun n => 200 ≤ n && n ≤ 599) then
        some 400 else options.malformedResponseStatus
      let response := match responseId with
        | none => []
        | some id =>
          let stream := Lookup c id
          if c.role == Http2.Role.server && stream.recvPhase == Phase.initial && stream.sendPhase == Phase.initial &&
              base.wire.any (fun f => match f with
                | .frame (.rstStream sid _) => sid == id | _ => false) then
            match responseStatus with
            | some status =>
              if 200 ≤ status && status ≤ 599 then
                [Transmission.headers id false [⟨ascii ":status", ascii (toString status)⟩]] else []
            | none => []
          else []
      let wire := response ++ base.wire.map
        (replaceError selected (options.debugData.take (min MaxFrame c.peerSettings.maxFrameSize - 8)))
      let invalidPreface := !c.prefaceReceived && (match input with
        | .receive (.settings false _) _ => false
        | .receive _ _ | .decoderError .protocolError => true
        | _ => false)
      let wire := if options.omitInvalidPrefaceGoaway && invalidPreface then
          wire.filter (fun f => match f with | .frame (.goaway _ _ _) => false | _ => true)
        else wire
      let engine := { base.engine with failure := base.engine.failure.map (fun e => selected.getD e) }
      { base with
        engine := engine
        wire := enqueue s input engine wire
        events := s.events ++ base.events.map (replaceNoticeError selected) ++
          (rejectedHead s base input).toList
        processFields := s.processFields ++ base.processFields
        fragments := if engine.failure.isSome || engine.transportClosed then {} else base.fragments }

/-- RFC 9113 sections 5.2.2 and 10.5: ordinary local submissions may wait
    for the application or transport to drain pending work. This is local
    admission, not a wire error or a change to the peer's entitlement.
    Terminal transport facts and protocol timers are not submissions. -/
def Input.localSubmission : Input → Bool
  | .sendHeaders .. | .sendData .. | .pushPromise .. | .priority ..
  | .windowUpdate .. | .reset .. | .ping .. | .extension .. | .settings ..
  | .deliver .. | .endStream .. | .closed .. | .shutdown .. | .finish
  | .terminate | .tunnelConnected .. | .tunnelFailed .. => true
  | _ => false

/-- Owner decision 1 (2026-11-18), the supported domain: the engine's clock
    and its round-trip estimate are 64-bit counts of milliseconds, a real
    machine limit (2^64 milliseconds is about 584 million years). RFC 9113
    sets no clock; its timers (sections 5.4.2 and 6.5.3) compare durations
    only. -/
def clockMax : Nat := 2 ^ 64 - 1

/-- Owner decision 1: whether an input stays inside the machine limits. A
    tick that would carry the running clock past `clockMax`, or a round-trip
    estimate above it, is outside the domain; the engine refuses it and
    changes nothing (`admitted`: fail closed). A failed connection's clock
    has stopped (`attempted`), so every tick is inside there. The content
    counters of a stream record (`sentContent`, `received`) are 64-bit too:
    a DATA frame, sent or received, whose content would bring its stream's
    count to 2^64 is outside (2^64 octets on one stream; the decision's
    "clocks and counters below 2^64"). Below that bound a kept
    content-length reads the same capped or not (`Capped.advance_capped`).
    Every other input is inside. -/
@[simp] def Input.supported (s : State) : Input → Bool
  | .tick ms => s.engine.failure.isSome || decide (s.engine.now + ms ≤ clockMax)
  | .rttEstimate ms => decide (ms ≤ clockMax)
  | .sendData id _ _ data => decide ((s.engine.streams id).sentContent + data.length < 2 ^ 64)
  | .receive (.data id _ _ bytes) _ => decide ((s.engine.streams id).received + bytes.length < 2 ^ 64)
  | _ => true

/-- Owner decision 1, the content counts alone: a DATA frame, sent or
    received, keeps its stream's 64-bit count below 2^64. The run
    hypothesis the decision states ("the clock and counters stay below
    2^64") for an input that counts content. -/
def Input.countsFit (s : State) : Input → Prop
  | .sendData id _ _ data => (s.engine.streams id).sentContent + data.length < 2 ^ 64
  | .receive (.data id _ _ bytes) _ => (s.engine.streams id).received + bytes.length < 2 ^ 64
  | _ => True

/-- A received frame is inside the domain exactly when its content fits
    the count. -/
theorem Input.supported_receive (s : State) (f : Frame) (d : Option (List Field)) :
    (Input.receive f d).supported s = true ↔ (Input.receive f d).countsFit s := by
  cases f <;> simp [Input.supported, Input.countsFit]

/-- RFC 9113 sections 4.3 and 10.5: pending output descriptors, including
    notices and completed field blocks. This counts descriptors, not payload
    bytes; an empty frame still costs one descriptor. -/
def outputWork (s : State) : Nat :=
  s.wire.length + s.events.length + s.processFields.length

/-- RFC 9113 sections 5.1.1 and 10.5: the stream records the connection
    keeps, live or closed and not yet retired. Identifiers above both
    high-water marks have never been used. -/
def stored (c : Connection) : Nat :=
  ((c.streams.keys (max c.localHigh c.remoteHigh)).filter
    fun id => c.streams id != ({} : Stream)).length

/-- RFC 9113 section 6.5.2: decoded field storage uses the header-list
    accounting, including the per-field overhead used by HPACK. -/
def fieldBytes (fs : List Field) : Nat :=
  (fs.map fun f => f.name.length + f.value.length + 32).sum

/-- Pending wire work retains either a protocol payload or uncompressed
    fields. A frame descriptor is counted separately by `outputWork`. -/
def transmissionBytes : Transmission → Nat
  | .frame f => f.payload.length
  | .headers _ _ fs | .pushPromise _ _ fs => fieldBytes fs
  | .closeTransport => 0

/-- SETTINGS notifications retain the original ordered entries. -/
def eventBytes : Event → Nat
  | .encoderSettings xs | .decoderSettings xs => 6 * xs.length
  | .transportLost ids => 8 * ids.length
  | _ => 0

def noticeBytes (n : Notice) : Nat :=
  n.content.length + n.fields.elim 0 fieldBytes + eventBytes n.event

/-- Every variable-size object in the three output queues, including
    padding in completed blocks and original SETTINGS entries. -/
def queuedBytes (s : State) : Nat :=
  (s.wire.map transmissionBytes).sum + (s.events.map noticeBytes).sum + s.processFields.sum

/-- Content stored on identifiers established by this connection. The
    corresponding support theorem accounts for all other identifiers. -/
def contentBytes (s : State) : Nat :=
  ((s.content.keys (max s.engine.localHigh s.engine.remoteHigh)).map
    fun id => (s.content id).length).sum

/-- RFC 9113 sections 5.2 and 6.9: advertised connection credit reserves
    storage before the peer uses it. Application delivery releases storage;
    a WINDOW_UPDATE cannot promise the same bytes twice. -/
def receiveReservation (s : State) : Nat := contentBytes s + s.engine.recvWindow.toNat

theorem contentBytes_le (s t : State)
    (localHigh : t.engine.localHigh = s.engine.localHigh)
    (remoteHigh : t.engine.remoteHigh = s.engine.remoteHigh)
    (content : ∀ id, (t.content id).length ≤ (s.content id).length) :
    contentBytes t ≤ contentBytes s := by
  unfold contentBytes
  rw [localHigh, remoteHigh]
  have same : ∀ id, 0 < (t.content id).length →
      id ∈ t.content.keys (max s.engine.localHigh s.engine.remoteHigh) →
        id ∈ s.content.keys (max s.engine.localHigh s.engine.remoteHigh) := by
    intro id positive member
    apply Records.nondefault_mem_keys
    · intro empty
      have bound := content id
      rw [empty] at bound
      change (t.content id).length ≤ 0 at bound
      omega
    · exact Records.mem_keys_le _ _ _ member
  have weighted (ids pool : List Nat) (nodup : ids.Nodup)
      (inside : ∀ id ∈ ids, 0 < (t.content id).length → id ∈ pool) :
      (ids.map fun id => (t.content id).length).sum ≤
        (pool.map fun id => (s.content id).length).sum := by
    induction ids generalizing pool with
    | nil => simp
    | cons id ids ih =>
      have distinct := List.nodup_cons.mp nodup
      by_cases empty : (t.content id).length = 0
      · simpa only [List.map_cons, List.sum_cons, empty, Nat.zero_add] using
          ih pool distinct.2 (fun next member positive =>
            inside next (List.mem_cons_of_mem _ member) positive)
      · have present : id ∈ pool := inside id (by simp) (by omega)
        have tail := ih (pool.erase id) distinct.2 (by
          intro next member positive
          have different : next ≠ id := by
            intro equal
            subst next
            exact distinct.1 member
          exact (List.mem_erase_of_ne different).mpr
            (inside next (List.mem_cons_of_mem _ member) positive))
        have rearranged := ((List.perm_cons_erase present).map
          (fun id => (s.content id).length)).sum_eq
        rw [rearranged]
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (content id) tail
  exact weighted _ _ (Records.keys_nodup _ _)
    (fun id member positive => same id positive member)

/-- Separate reservations at the protocol's existing refusal points: local
    calls wait for output or receive room; peer-driven resource exhaustion
    is a section 10.5 connection error. -/
def resourceFits (s t : State) : Bool :=
  decide (queuedBytes t ≤ s.outputByteLimit) &&
  decide (receiveReservation t ≤ s.receiveLimit)

/-- The descriptor and compressed-fragment budgets, kept separately so
    their existing proofs do not depend on the additional reservations. -/
def descriptorsFit (s t : State) : Bool :=
  decide (outputWork t ≤ s.outputLimit) && decide (stored t.engine ≤ s.streamLimit) &&
    decide (t.fragments.frames ≤ s.outputLimit) &&
    decide (t.fragments.bytes.length ≤ s.blockLimit)

/-- Inputs whose content the peer chose: a received frame, and a frame the
    reader rejected for its size (RFC 9113 section 4.2). -/
def Input.peerDriven : Input → Bool
  | .receive .. | .frameSizeError .. => true
  | _ => false

/-- RFC 9113 sections 4.3 and 10.5: a transition's complete result fits the
    budgets the configuration gave: pending output descriptors, stored stream
    records, and the fragments of an unfinished field block by count and by
    octets. -/
def fits (s t : State) : Bool :=
  descriptorsFit s t && resourceFits s t

theorem fits_descriptors (s t : State) (fit : fits s t = true) :
    descriptorsFit s t = true := by
  have both : descriptorsFit s t = true ∧ resourceFits s t = true := by
    simpa only [fits, Bool.and_eq_true] using fit
  exact both.1

theorem fits_resources (s t : State) (fit : fits s t = true) :
    resourceFits s t = true := by
  have both : descriptorsFit s t = true ∧ resourceFits s t = true := by
    simpa only [fits, Bool.and_eq_true] using fit
  exact both.2

/-- RFC 9113 sections 5.4.1, 6.8 and 10.5: the connection error for a peer
    input whose effects do not fit. "An endpoint MAY treat activity that is
    suspicious as a connection error ... of type ENHANCE_YOUR_CALM." Nothing
    of the rejected frame is kept: the stream table, the content and the
    notices are those before it. The unsent queue is dropped as for every
    connection error, GOAWAY and the transport close are queued, and tunnels
    are reset. -/
def overflowed (s : State) (rejected : Option (Nat × Nat) := none) : State :=
  let c := s.engine
  let (o, c') := Fail c .enhanceYourCalm
  { s with
    engine := c'
    wire := (if s.prefaceDrained then [] else s.wire.take 1) ++
      [.frame (.goaway (LastProcessed c) .enhanceYourCalm []), .closeTransport]
    events := s.events ++ o.events.map (fun e =>
      match e, rejected with
      | .error _, some (id, octets) => ⟨.malformed id octets .resourceLimit, none, []⟩
      | _, _ => ⟨e, none, []⟩)
    fragments := {} }

/-- RFC 9113 section 10.5: `attempted` with the budgets applied to what the
    peer sends. `attempted` alone let rejected-size frames queue a RST_STREAM
    each without limit, and let streams the peer opened and closed stay
    stored without limit. A peer input whose result does not fit fails the
    connection (`overflowed`); on a connection that has already failed or
    lost its transport it changes nothing. Local calls are refused by
    `admitted` instead. -/
noncomputable def proposed (options : Options) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : State :=
  let candidate := attempted options s input keep
  if input.peerDriven && !fits s candidate then
    if s.engine.failure.isNone && !s.engine.transportClosed then
      overflowed s ((headerRange s input).map fun (id, _, _, octets) => (id, octets))
    else s
  else candidate

/-- RFC 9113 sections 5.1.2, 5.2 and 6.9.1: a frame submission transfers
    ownership only when the engine can commit its transmission. In particular,
    exhausting a send window is backpressure, not a successful call that
    discards its content. Inspect the new batch alone, so a previously queued
    frame cannot make a blocked submission look ready. -/
noncomputable def localReady (options : Options) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : Bool :=
  let fieldsFit : Bool := match input with
    | .sendHeaders _ _ fields | .pushPromise _ _ fields => decide (fieldBytes fields ≤ s.outputByteLimit)
    | _ => true
  fieldsFit &&
  match input with
  | .sendHeaders .. | .sendData .. | .pushPromise .. | .priority ..
  | .windowUpdate .. | .reset .. | .ping .. | .extension .. | .settings .. =>
    !(baseAdvance options.receiver { s with wire := [], events := [], processFields := [] }
      input keep).wire.isEmpty
  | _ => true

/-- RFC 9113 sections 5.2 and 10.5: reserve the complete effects of a local call
    before accepting it. The former interface accepted calls regardless of
    pending output, so empty extension frames alone exceeded every bound.
    Flow, stream and frame constraints also return busy when a frame cannot
    be queued. The refusal leaves input ownership unchanged. -/
noncomputable def admitted (options : Options) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : Bool :=
  input.supported s &&
    (!input.localSubmission ||
      (localReady options s input keep && fits s (proposed options s input keep)))

theorem admitted_fits (options : Options) (s : State) (input : Input)
    (isLocal : input.localSubmission = true) (accepted : admitted options s input = true) :
    fits s (proposed options s input) = true := by
  simp only [admitted, isLocal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at accepted
  exact accepted.2.2

theorem admitted_ready (options : Options) (s : State) (input : Input)
    (isLocal : input.localSubmission = true) (accepted : admitted options s input = true) :
    localReady options s input = true := by
  simp only [admitted, isLocal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at accepted
  exact accepted.2.1

/-- An admitted input is inside the supported domain. -/
theorem admitted_supported (options : Options) (s : State) (input : Input)
    (accepted : admitted options s input = true) : input.supported s = true := by
  simp only [admitted, Bool.and_eq_true] at accepted
  exact accepted.1

/-- Inside the supported domain, an input that is not a local submission is
    admitted under every option set: only local calls wait for room. -/
theorem admitted_of_not_local (options : Options) (s : State) (input : Input)
    (inside : input.supported s = true) (notLocal : input.localSubmission = false) :
    admitted options s input = true := by
  simp only [admitted, inside, notLocal, Bool.not_false, Bool.true_or, Bool.and_self]

/-- RFC 9113 sections 5.2.2 and 10.5: a busy local call changes no state.
    All admitted calls retain the protocol transition and all its effects,
    and end with the engine's own retirement of finished streams (`sweep`). -/
noncomputable def advance (options : Options) (s : State) (input : Input)
    (keep : Nat → Nat := capLength) : State :=
  if admitted options s input keep then sweep (proposed options s input keep) else s

/-- RFC 9113 section 10.5: whether the engine accepted a call, together
    with its complete transition. False is an API busy refusal and consumes
    no input. The old state-only result could not report that refusal. -/
def Submission (before : State) (input : Input) (accepted : Bool) (after : State) : Prop :=
  ∃ options : Options, admitted options before input = accepted ∧
    advance options before input = after

/-- RFC 9113 sections 5.1, 5.4 and 6: allowed receiver choices are quantified,
    not supplied as unchecked facts about the connection. -/
def Step (before : State) (input : Input) (after : State) : Prop :=
  ∃ options : Options, advance options before input = after

/- RFC 9113 section 6.1: a permitted send retains every content octet,
   including zero and non-ASCII bytes, in the committed transmission. -/
theorem sending_data_preserves_octets :
    let s : State := { engine := {
      role := .client
      streams := .arbitrary fun _ => { state := .opened, sendPhase := .body } } }
    (advance {} s (.sendData 1 false none [0, 1, 255])).wire =
      [.frame (.data 1 false none [0, 1, 255])] := by
  rfl

/- RFC 9113 section 4.3: a completed field block without decoded fields
   fails compression rather than being accepted as an empty response. -/
theorem missing_decoded_block_fails_compression :
    let s : State := { engine := {
      role := .client
      prefaceReceived := true
      streams := .arbitrary fun _ => { state := .opened } } }
    let next := advance {} s (.receive (.headers 1 false true none none [0]) none)
    next.engine.failure = some .compressionError ∧
      next.wire = [.frame (.goaway 0 .compressionError []), .closeTransport] := by
  exact ⟨rfl, rfl⟩

/-- A malformed idle-stream head produces a reset and one byte-counted
    audit notice. The audit notice is separate from the stream lifecycle. -/
theorem malformed_request_reported :
    let s : State := { engine := { role := .server, prefaceReceived := true } }
    (advance {} s (.receive (.headers 1 true true none none [0x82]) (some []))).events =
      [⟨.reset 1 .protocolError, none, []⟩, ⟨.malformed 1 10 .malformed, none, []⟩] := by
  decide +kernel

/-- A head discarded after GOAWAY remains attributable even though it
    opens no stream and reaches no HTTP application handler. -/
theorem ignored_request_reported :
    let s : State := { engine := { role := .client, prefaceReceived := true, goawaySent := some 0 } }
    let fields : List Field := [⟨ascii ":status", ascii "204"⟩]
    let next := advance {} s (.receive (.headers 2 false true none none [0x89]) (some fields))
    next.events = [⟨.malformed 2 10 .ignoredAfterGoaway, none, []⟩] ∧
      next.engine.streams 2 = ({} : Stream) := by
  decide +kernel

/- RFC 9113 section 6.5.3: the SETTINGS acknowledgment follows content
   already committed to the transport, preserving the peer's wire order. -/
theorem settings_ack_follows_committed_data :
    let s : State := {
      engine := { role := .server, prefaceReceived := true }
      wire := [.frame (.data 1 false none [7, 8])] }
    (advance {} s (.receive (.settings false []) none)).wire =
      [.frame (.data 1 false none [7, 8]), .frame (.settings true [])] := by
  rfl

/- RFC 9113 sections 8.1 and 8.3: accepted trailing fields have their own
   application indication and terminate the peer's message. -/
theorem received_trailers_are_indicated :
    let s : State := { engine := {
      role := .client
      prefaceReceived := true
      streams := .arbitrary fun _ => { state := .opened, recvPhase := .body } } }
    let next := advance {} s (.receive (.headers 1 true true none none []) (some []))
    next.events = [⟨.trailers 1, some [], []⟩] ∧
      (Lookup next.engine 1).recvPhase = .ended := by
  exact ⟨rfl, rfl⟩

/- RFC 9113 sections 5.1 and 6.8: informational responses open reserved
   push streams too, so GOAWAY prohibits them from starting new streams. -/
theorem goaway_blocks_informational_push_open :
    let s : State := { engine := {
      role := .server
      localHigh := 2
      goawayReceived := some MaxWindow
      streams := .arbitrary fun _ => { state := .reservedLocal } } }
    let next := advance {} s (.sendHeaders 2 false [⟨ascii ":status", ascii "103"⟩])
    next.wire = [] ∧ (Lookup next.engine 2).state = .reservedLocal := by
  have classified : classify {
      role := .server
      localHigh := 2
      goawayReceived := some MaxWindow
      streams := .arbitrary fun _ => { state := .reservedLocal } }
      true 2 false [⟨ascii ":status", ascii "103"⟩] = .response 103 none := by
    decide +kernel
  have room : decide (fieldBytes [⟨ascii ":status", ascii "103"⟩] ≤ 16 * 1024 * 1024) = true := by
    decide +kernel
  simp only [advance, admitted, localReady, Input.localSubmission, proposed, Input.peerDriven,
    attempted, baseAdvance, classified, room, Bool.true_and]
  exact ⟨rfl, rfl⟩

/- RFC 9113 section 8.3.1: a CONNECT request whose Host differs from
   ":authority" is malformed, and one whose Host agrees is a request. -/
theorem connect_host_agrees_with_authority :
    classify { role := .server } false 1 false
        [⟨ascii ":method", ascii "CONNECT"⟩, ⟨ascii ":authority", ascii "example.com:443"⟩,
         ⟨ascii "host", ascii "other.example:443"⟩] = .malformed ∧
      classify { role := .server } false 1 false
        [⟨ascii ":method", ascii "CONNECT"⟩, ⟨ascii ":authority", ascii "example.com:443"⟩,
         ⟨ascii "host", ascii "EXAMPLE.com:443"⟩] = .request false true none := by
  constructor <;> cbv

/- RFC 9113 sections 4.3 and 10.5: field block fragments count toward
   retained work, so CONTINUATION cannot bypass the connection's limit. -/
theorem unfinished_field_block_obeys_output_limit :
    let s : State := {
      engine := { role := .server, prefaceReceived := true, block := some (.headers 1 false) }
      fragments := ({} : Fragments).push (.headers 1 false false none none [1])
      outputLimit := 1 }
    let next := advance {} s (.receive (.continuation 1 false [2]) none)
    next.engine.failure = some .enhanceYourCalm ∧ next.fragments = {} := by
  exact ⟨rfl, rfl⟩

/- RFC 9113 sections 4.3 and 5.4.1: failed connections discard retained
   field fragments, including any later CONTINUATION input. -/
theorem failed_connection_retains_no_field_fragments :
    let s : State := {
      engine := { role := .server, failure := some .compressionError, transportClosed := true }
      fragments := ({} : Fragments).push (.headers 1 false false none none [1]) }
    let next := advance {} s (.receive (.continuation 1 false [2]) none)
    next.engine.failure = some .compressionError ∧ next.fragments = {} := by
  exact ⟨rfl, rfl⟩

/-! ## RFC 9113 sections 8.2.3 and 8.8 examples

Field lists preserve the order printed in the RFC. The complex request's
field block can be split across HEADERS and CONTINUATION; classification
uses the complete decoded list, never a fragment alone.
-/

namespace Examples

private def field («name» value : String) : Field := ⟨ascii «name», ascii value⟩

/-- Section 8.2.3: split and combined Cookie fields yield the same application field. -/
example :
    applicationFields [field "cookie" "a=b", field "cookie" "c=d", field "cookie" "e=f"] =
      [field "cookie" "a=b; c=d; e=f"] ∧
    applicationFields [field "cookie" "a=b; c=d; e=f"] =
      [field "cookie" "a=b; c=d; e=f"] := by decide +kernel

private def simpleRequest : List Field := [field ":method" "GET", field ":scheme" "https",
  field ":authority" "example.org", field ":path" "/resource", field "host" "example.org",
  field "accept" "image/jpeg"]
private def simpleResponse : List Field := [field ":status" "304", field "etag" "\"xyzzy\"",
  field "expires" "Thu, 23 Jan ..."]
private def complexRequest : List Field := [field ":method" "POST", field ":authority" "example.org",
  field ":path" "/resource", field ":scheme" "https", field "content-type" "image/jpeg",
  field "host" "example.org", field "content-length" "123"]
private def responseWithBody : List Field := [field ":status" "200", field "content-type" "image/jpeg",
  field "content-length" "123"]
private def informational : List Field := [field ":status" "100", field "extension-field" "bar"]
private def finalHeaders : List Field := [field ":status" "200", field "content-type" "image/jpeg",
  field "trailer" "Foo"]
private def trailers : List Field := [field "foo" "bar"]

/-- Section 8.8.1: GET is complete in HEADERS with END_STREAM. -/
example : classify { role := .server } false 1 false simpleRequest =
    .request false false none := by cbv
example : classify { role := .client } true 1 false simpleRequest =
    .request false false none := by cbv
example : Transition .idle .receive (.headers true) = .accept .halfClosedRemote := by decide

/-- Section 8.8.2: 304 is a final response with no content. -/
example : classify { role := .client, streams := .arbitrary fun _ => { state := .halfClosedLocal } }
    false 1 false simpleResponse = .response 304 none := by decide +kernel
example : Transition .halfClosedLocal .receive (.headers true) = .accept .closed := by decide

/-- Section 8.8.3: the complete POST field list declares exactly 123 content octets. -/
example : classify { role := .server } false 1 false complexRequest =
    .request false false (some 123) := by cbv
example : SequenceAllowed .initial (.headers false) = true ∧
    SequenceAllowed .body (.data 123 0 true) = true ∧
    Length (some 123) 0 123 true = true := by decide

/-- Section 8.8.4: a final 200 response followed by the declared body. -/
example : classify { role := .client } false 1 false responseWithBody =
    .response 200 (some 123) := by decide +kernel
example : Transition .halfClosedLocal .receive (.headers false) = .accept .halfClosedLocal ∧
    Transition .halfClosedLocal .receive (.data 123 0 true) = .accept .closed := by decide

/-- Section 8.8.5: informational, final, DATA and trailers, in that order. -/
example : classify { role := .client } false 1 false informational =
    .response 100 none := by decide +kernel
example : classify { role := .client } false 1 false finalHeaders =
    .response 200 none := by decide +kernel
example : classify { role := .client, streams := .arbitrary fun _ => { recvPhase := .body } }
    false 1 false trailers = .trailers false := by decide +kernel
example : NextPhase .initial (.interim 100) = .initial ∧
    NextPhase .initial (.headers false) = .body ∧
    NextPhase .body (.data 291 0 false) = .body ∧
    NextPhase .body (.headers true) = .ended := by decide

/-- Sections 8.1.1 and 8.3: reject uppercase names, missing pseudo-fields,
    pseudo-fields after ordinary fields, duplicate status and pseudo-field trailers. -/
example : classify { role := .server } false 1 false
    (simpleRequest ++ [field "Host" "example.org"]) = .malformed := by decide +kernel
example : classify { role := .server } false 1 false
    [field ":method" "GET", field ":path" "/"] = .malformed := by decide +kernel
example : classify { role := .client } false 1 false
    [field "etag" "x", field ":status" "200"] = .malformed := by decide +kernel
example : classify { role := .client } false 1 false
    [field ":status" "200", field ":status" "200"] = .malformed := by decide +kernel
example : classify { role := .client, streams := .arbitrary fun _ => { recvPhase := .body } }
    false 1 false [field ":status" "200"] = .malformed := by decide +kernel
example : Length (some 123) 0 122 true = false ∧
    Length (some 123) 0 124 true = false := by decide

/-- A named valid send trace emits the exact simple request and half closes the stream. -/
private def readyClient : State := { engine := { role := .client, prefaceReceived := true } }
private def simpleSend : Input := .sendHeaders 1 true simpleRequest

example :
    ∃ next, Step readyClient simpleSend next ∧
      next.wire = [.headers 1 true simpleRequest] ∧
      (Lookup next.engine 1).state = .halfClosedLocal := by
  refine ⟨advance {} readyClient simpleSend, ⟨{}, rfl⟩, ?_⟩
  have classified : classify readyClient.engine true 1 false simpleRequest =
      .request false false none := by cbv
  simp only [simpleSend, advance, admitted, localReady, Input.localSubmission, proposed, Input.peerDriven, attempted, baseAdvance, classified]
  decide +kernel

/-- A bad trace cannot emit DATA on the idle stream while preserving the state. -/
example : ¬ Step readyClient (.sendData 1 true none [1])
    { readyClient with wire := [.frame (.data 1 true none [1])] } := by
  rintro ⟨options, h⟩
  have hw := congrArg State.wire h
  have blocked : (Advance {} readyClient.engine (.frame .send 1 (.data 1 0 true))).1.wire = [] := by
    rfl
  dsimp only [readyClient] at blocked
  unfold advance at hw
  split at hw
  · simp [proposed, Input.peerDriven, attempted, baseAdvance, readyClient, enqueue, paddingSize, blocked] at hw
  · simp [readyClient] at hw

end Examples

end Http2Spec.Interface

/-! ## Rules for the parts around the engine

RFC 9113 sections 3.2, 3.3, 4.3, 4.3.1, 5.2.2, 5.5, 6.8, 8.1.1, 8.2.1, 8.2.2,
8.3.1, 8.4, 8.5, 9.1.1, 9.2, 10.3, 10.4, 10.5.1 and 10.6 also bind the parts of
an HTTP/2 implementation around `Step`: protocol selection and TLS, the HPACK
coder, the driver that feeds frames, extension definitions, GOAWAY debug-data
storage, HTTP/1 translation and forwarding, HTTP caches, the CONNECT TCP relay
and content coding. Each rule below is a predicate over the values that part
chooses, stated with the engine's types where the rule touches them. An
implementation conforms when its engine steps satisfy `Step` and each of its
parts satisfies the predicates here. -/

namespace Http2Spec.Interface.Layers

/-! ### Protocol selection and the connection preface (sections 3.2 to 3.4) -/

/-- §3.1: the ALPN protocol identifiers (RFC 7301). -/
def h2 : Bytes := ascii "h2"
def h2c : Bytes := ascii "h2c"

/-- RFC 8446 §4.2.1: TLS 1.2 as a protocol version on the wire. -/
def tls12 : Nat := 0x0303

/-- §9.2.1: the ephemeral key exchange a handshake used, with its size in bits. -/
inductive KeyExchange where
  | dhe (bits : Nat) | ecdhe (bits : Nat) | static
  deriving DecidableEq, Repr

/-- What the TLS layer negotiated for one connection. -/
structure TlsSession where
  /-- The negotiated protocol version, as a wire value. -/
  version : Nat
  /-- ALPN protocol names the client offered (RFC 7301 §3.1). -/
  offered : List Bytes
  /-- The ALPN protocol name the server selected. -/
  selected : Option Bytes
  /-- The record compression method; 0 is null (RFC 5246 §6.2.2; TLS 1.3
      allows only 0, RFC 8446 §4.1.2). -/
  compression : Nat
  /-- The negotiated cipher suite, by its IANA name. -/
  suite : String
  keyExchange : KeyExchange
  /-- The server_name the client sent (RFC 6066 §3), if any. -/
  serverName : Option Bytes
  deriving DecidableEq, Repr

/-- §3.2: a client never offers "h2c" in TLS. -/
def ClientOffer (offered : List Bytes) : Prop := h2c ∉ offered

/-- §3.2: a server never selects "h2c" in TLS. -/
def ServerSelection (selected : Option Bytes) : Prop := selected ≠ some h2c

/-- §3.2, §3.3, §9.2, §9.2.1, §10.6: HTTP/2 runs over a TLS connection only
    when ALPN negotiated "h2", neither side used "h2c", the version is TLS 1.2
    or later, and TLS compression is disabled. -/
def TlsCarries (s : TlsSession) : Prop :=
  ClientOffer s.offered ∧ ServerSelection s.selected ∧ s.selected = some h2 ∧
    tls12 ≤ s.version ∧ s.compression = 0

/-- §3.2, §3.3, §3.4: once TLS completes, or at once on a prior-knowledge TCP
    connection, an endpoint's first octets are its connection preface: the
    client magic (clients only), then the encoding of the SETTINGS frame that
    `initial` queued first. -/
def PrefaceOctets (s : State) (written : Bytes) : Prop :=
  ∃ ps rest, s.wire.head? = some (.frame (.settings false ps)) ∧
    written = (if s.engine.role == .client then Http2.clientMagic else []) ++
      Http2.encode (.settings false ps) ++ rest

/-! ### TLS (sections 9.1.1, 9.2, 9.2.1, 9.2.2, 9.2.3, Appendix A) -/

/-- §9.2: how a client identifies the server it connects to. -/
inductive Target where
  | domain (host : Bytes) | address (literal : Bytes)
  deriving DecidableEq, Repr

/-- §9.2: a client connecting to a server identified by a domain name sends
    server_name with that name, unless another mechanism indicates the host. -/
def ClientServerName (target : Target) (otherIndication : Bool) (s : TlsSession) : Prop :=
  match target with
  | .domain host => otherIndication = false → s.serverName = some host
  | .address _ => True

/-- §9.2, §9.2.1, §9.2.2: what the TLS implementation under HTTP/2 supports. -/
structure TlsSupport where
  serverName : Bool
  /-- Finite-field DHE group sizes, in bits, it can use (and accepts). -/
  dhe : Nat → Bool
  /-- ECDHE curve sizes, in bits, it can use. -/
  ecdhe : Nat → Bool
  /-- The TLS 1.2 cipher suites it can negotiate, by IANA name. -/
  suites : List String
  /-- Named elliptic curves, by IANA name. -/
  groups : List String

/-- TLS 1.2 cipher suites that use ephemeral finite field Diffie-Hellman
    (RFC 5246 §7.4.3 and §8.1.2): the signed ones (IANA names TLS_DHE_*) and
    the anonymous ones (TLS_DH_anon_*), which §9.2.2 discourages but does not
    forbid negotiating. -/
def dheSuite (suite : String) : Bool :=
  suite.startsWith "TLS_DHE_" || suite.startsWith "TLS_DH_anon_"

/-- TLS 1.2 cipher suites that use ephemeral elliptic curve Diffie-Hellman
    (RFC 8422 §2): the signed ones (IANA names TLS_ECDHE_*) and the anonymous
    ones (TLS_ECDH_anon_*). -/
def ecdheSuite (suite : String) : Bool :=
  suite.startsWith "TLS_ECDHE_" || suite.startsWith "TLS_ECDH_anon_"

/-- §9.2: SNI is supported. §9.2.1 restricts TLS 1.2 only: when DHE suites can
    be negotiated, DHE of at least 2048 bits can be used, and a client accepts
    every DHE size from 2048 up to 4096 bits (smaller sizes may be refused);
    when ECDHE suites can be negotiated, ECDHE of at least 224 bits can be
    used. §9.2.2: a TLS 1.2 deployment supports
    TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 with P-256 (secp256r1). A stack
    without TLS 1.2 meets these through SNI alone. -/
def Supports (role : Http2.Role) (tls12Deployed : Bool) (t : TlsSupport) : Prop :=
  t.serverName = true ∧
  (tls12Deployed = true →
    ((∃ n ∈ t.suites, dheSuite n = true) →
      (∃ n, 2048 ≤ n ∧ t.dhe n = true) ∧
      (role = .client → ∀ n, 2048 ≤ n → n ≤ 4096 → t.dhe n = true)) ∧
    ((∃ n ∈ t.suites, ecdheSuite n = true) → ∃ n, 224 ≤ n ∧ t.ecdhe n = true) ∧
    "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256" ∈ t.suites ∧ "secp256r1" ∈ t.groups)

/-- §9.2.1, §9.2.3: TLS messages after the handshake that HTTP/2 restricts. -/
inductive TlsEvent where
  /-- A TLS 1.2 renegotiation. -/
  | renegotiation
  /-- A TLS 1.3 post-handshake CertificateRequest (RFC 8446 §4.6.2). -/
  | certificateRequest
  deriving DecidableEq, Repr

/-- §9.2.1, §9.2.3: the engine input the TLS layer feeds when it receives such
    a message. A renegotiation the peer starts after sending its connection
    preface, and any post-handshake CertificateRequest at a client (even one
    that offered post_handshake_auth), are connection errors of type
    PROTOCOL_ERROR; `decoderError` reports a connection error. A renegotiation
    before the peer's preface is permitted. -/
def tlsReceived (s : State) : TlsEvent → Option Input
  | .renegotiation =>
    if s.engine.prefaceReceived then some (.decoderError .protocolError) else none
  | .certificateRequest =>
    if s.engine.role == .client then some (.decoderError .protocolError) else none

/-- §9.2.1, §9.2.3: this endpoint starts a renegotiation only before its own
    preface is written, and never sends a post-handshake CertificateRequest
    (a server must not; a client never does, RFC 8446 §4.3.2). -/
def tlsMaySend (s : State) : TlsEvent → Bool
  | .renegotiation => !s.prefaceDrained
  | .certificateRequest => false

/-- Appendix A: the prohibited TLS 1.2 cipher suites, in the RFC's order. -/
def prohibitedSuites : List String := [
  "TLS_NULL_WITH_NULL_NULL",
  "TLS_RSA_WITH_NULL_MD5",
  "TLS_RSA_WITH_NULL_SHA",
  "TLS_RSA_EXPORT_WITH_RC4_40_MD5",
  "TLS_RSA_WITH_RC4_128_MD5",
  "TLS_RSA_WITH_RC4_128_SHA",
  "TLS_RSA_EXPORT_WITH_RC2_CBC_40_MD5",
  "TLS_RSA_WITH_IDEA_CBC_SHA",
  "TLS_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_RSA_WITH_DES_CBC_SHA",
  "TLS_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_DSS_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_DSS_WITH_DES_CBC_SHA",
  "TLS_DH_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_RSA_WITH_DES_CBC_SHA",
  "TLS_DH_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_DSS_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DHE_DSS_WITH_DES_CBC_SHA",
  "TLS_DHE_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_RSA_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DHE_RSA_WITH_DES_CBC_SHA",
  "TLS_DHE_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_DH_anon_EXPORT_WITH_RC4_40_MD5",
  "TLS_DH_anon_WITH_RC4_128_MD5",
  "TLS_DH_anon_EXPORT_WITH_DES40_CBC_SHA",
  "TLS_DH_anon_WITH_DES_CBC_SHA",
  "TLS_DH_anon_WITH_3DES_EDE_CBC_SHA",
  "TLS_KRB5_WITH_DES_CBC_SHA",
  "TLS_KRB5_WITH_3DES_EDE_CBC_SHA",
  "TLS_KRB5_WITH_RC4_128_SHA",
  "TLS_KRB5_WITH_IDEA_CBC_SHA",
  "TLS_KRB5_WITH_DES_CBC_MD5",
  "TLS_KRB5_WITH_3DES_EDE_CBC_MD5",
  "TLS_KRB5_WITH_RC4_128_MD5",
  "TLS_KRB5_WITH_IDEA_CBC_MD5",
  "TLS_KRB5_EXPORT_WITH_DES_CBC_40_SHA",
  "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_SHA",
  "TLS_KRB5_EXPORT_WITH_RC4_40_SHA",
  "TLS_KRB5_EXPORT_WITH_DES_CBC_40_MD5",
  "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_MD5",
  "TLS_KRB5_EXPORT_WITH_RC4_40_MD5",
  "TLS_PSK_WITH_NULL_SHA",
  "TLS_DHE_PSK_WITH_NULL_SHA",
  "TLS_RSA_PSK_WITH_NULL_SHA",
  "TLS_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DH_DSS_WITH_AES_128_CBC_SHA",
  "TLS_DH_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DHE_DSS_WITH_AES_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_128_CBC_SHA",
  "TLS_DH_anon_WITH_AES_128_CBC_SHA",
  "TLS_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DH_DSS_WITH_AES_256_CBC_SHA",
  "TLS_DH_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DHE_DSS_WITH_AES_256_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_256_CBC_SHA",
  "TLS_DH_anon_WITH_AES_256_CBC_SHA",
  "TLS_RSA_WITH_NULL_SHA256",
  "TLS_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DH_DSS_WITH_AES_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA",
  "TLS_DHE_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_AES_256_CBC_SHA256",
  "TLS_DH_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DHE_DSS_WITH_AES_256_CBC_SHA256",
  "TLS_DHE_RSA_WITH_AES_256_CBC_SHA256",
  "TLS_DH_anon_WITH_AES_128_CBC_SHA256",
  "TLS_DH_anon_WITH_AES_256_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA",
  "TLS_PSK_WITH_RC4_128_SHA",
  "TLS_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_PSK_WITH_AES_128_CBC_SHA",
  "TLS_PSK_WITH_AES_256_CBC_SHA",
  "TLS_DHE_PSK_WITH_RC4_128_SHA",
  "TLS_DHE_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_DHE_PSK_WITH_AES_128_CBC_SHA",
  "TLS_DHE_PSK_WITH_AES_256_CBC_SHA",
  "TLS_RSA_PSK_WITH_RC4_128_SHA",
  "TLS_RSA_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_RSA_PSK_WITH_AES_128_CBC_SHA",
  "TLS_RSA_PSK_WITH_AES_256_CBC_SHA",
  "TLS_RSA_WITH_SEED_CBC_SHA",
  "TLS_DH_DSS_WITH_SEED_CBC_SHA",
  "TLS_DH_RSA_WITH_SEED_CBC_SHA",
  "TLS_DHE_DSS_WITH_SEED_CBC_SHA",
  "TLS_DHE_RSA_WITH_SEED_CBC_SHA",
  "TLS_DH_anon_WITH_SEED_CBC_SHA",
  "TLS_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_AES_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_AES_256_GCM_SHA384",
  "TLS_DH_anon_WITH_AES_128_GCM_SHA256",
  "TLS_DH_anon_WITH_AES_256_GCM_SHA384",
  "TLS_PSK_WITH_AES_128_GCM_SHA256",
  "TLS_PSK_WITH_AES_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_AES_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_AES_256_GCM_SHA384",
  "TLS_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_PSK_WITH_NULL_SHA256",
  "TLS_PSK_WITH_NULL_SHA384",
  "TLS_DHE_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_NULL_SHA256",
  "TLS_DHE_PSK_WITH_NULL_SHA384",
  "TLS_RSA_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_NULL_SHA256",
  "TLS_RSA_PSK_WITH_NULL_SHA384",
  "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA256",
  "TLS_EMPTY_RENEGOTIATION_INFO_SCSV",
  "TLS_ECDH_ECDSA_WITH_NULL_SHA",
  "TLS_ECDH_ECDSA_WITH_RC4_128_SHA",
  "TLS_ECDH_ECDSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_NULL_SHA",
  "TLS_ECDHE_ECDSA_WITH_RC4_128_SHA",
  "TLS_ECDHE_ECDSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDH_RSA_WITH_NULL_SHA",
  "TLS_ECDH_RSA_WITH_RC4_128_SHA",
  "TLS_ECDH_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_NULL_SHA",
  "TLS_ECDHE_RSA_WITH_RC4_128_SHA",
  "TLS_ECDHE_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA",
  "TLS_ECDH_anon_WITH_NULL_SHA",
  "TLS_ECDH_anon_WITH_RC4_128_SHA",
  "TLS_ECDH_anon_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDH_anon_WITH_AES_128_CBC_SHA",
  "TLS_ECDH_anon_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_3DES_EDE_CBC_SHA",
  "TLS_SRP_SHA_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_AES_128_CBC_SHA",
  "TLS_SRP_SHA_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_RSA_WITH_AES_256_CBC_SHA",
  "TLS_SRP_SHA_DSS_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_AES_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_AES_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_AES_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_AES_256_GCM_SHA384",
  "TLS_ECDHE_PSK_WITH_RC4_128_SHA",
  "TLS_ECDHE_PSK_WITH_3DES_EDE_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA",
  "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA384",
  "TLS_ECDHE_PSK_WITH_NULL_SHA",
  "TLS_ECDHE_PSK_WITH_NULL_SHA256",
  "TLS_ECDHE_PSK_WITH_NULL_SHA384",
  "TLS_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_DSS_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_DSS_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_DSS_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_DSS_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_DH_anon_WITH_ARIA_128_CBC_SHA256",
  "TLS_DH_anon_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_ECDSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_ARIA_256_CBC_SHA384",
  "TLS_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_ARIA_256_GCM_SHA384",
  "TLS_DH_anon_WITH_ARIA_128_GCM_SHA256",
  "TLS_DH_anon_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDH_ECDSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_ARIA_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_ARIA_256_GCM_SHA384",
  "TLS_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_PSK_WITH_ARIA_128_GCM_SHA256",
  "TLS_PSK_WITH_ARIA_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_ARIA_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_ARIA_256_GCM_SHA384",
  "TLS_ECDHE_PSK_WITH_ARIA_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_ARIA_256_CBC_SHA384",
  "TLS_ECDHE_ECDSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_ECDSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDHE_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_RSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDH_RSA_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDH_RSA_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_DSS_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_DSS_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_DH_anon_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_DH_anon_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_ECDH_RSA_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_ECDH_RSA_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_PSK_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_PSK_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_RSA_PSK_WITH_CAMELLIA_128_GCM_SHA256",
  "TLS_RSA_PSK_WITH_CAMELLIA_256_GCM_SHA384",
  "TLS_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_DHE_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_DHE_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_RSA_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_ECDHE_PSK_WITH_CAMELLIA_128_CBC_SHA256",
  "TLS_ECDHE_PSK_WITH_CAMELLIA_256_CBC_SHA384",
  "TLS_RSA_WITH_AES_128_CCM",
  "TLS_RSA_WITH_AES_256_CCM",
  "TLS_RSA_WITH_AES_128_CCM_8",
  "TLS_RSA_WITH_AES_256_CCM_8",
  "TLS_PSK_WITH_AES_128_CCM",
  "TLS_PSK_WITH_AES_256_CCM",
  "TLS_PSK_WITH_AES_128_CCM_8",
  "TLS_PSK_WITH_AES_256_CCM_8"
]

/-- §9.2.1, §9.2.2, Appendix A: the conditions under which an endpoint may
    close with INADEQUATE_SECURITY: a version below TLS 1.2, or on TLS 1.2 a
    prohibited cipher suite, TLS compression, or an ephemeral key below
    2048 (DHE) or 224 (ECDHE) bits. -/
def securityInadequate (s : TlsSession) : Bool :=
  s.version < tls12 || (s.version == tls12 && (prohibitedSuites.contains s.suite ||
    s.compression != 0 || match s.keyExchange with
      | .dhe bits => bits < 2048
      | .ecdhe bits => bits < 224
      | .static => false))

/-- §9.2.2: INADEQUATE_SECURITY is never generated for a cipher suite that is
    not prohibited: the TLS layer feeds that connection error only when one of
    the conditions of `securityInadequate` holds. -/
def SecurityErrorAllowed (s : TlsSession) (input : Input) : Prop :=
  input = .decoderError .inadequateSecurity → securityInadequate s = true

/-- §9.1.1: `valid host` is the check a client performs on this connection's
    server certificate when forming a new TLS connection to `host`. A client
    sends a request for an "https" authority on an existing connection only
    when the check passes for the normalized authority (`originKey`). -/
def ReuseAllowed (valid : Bytes → Bool) (fs : List Field) : Prop :=
  ∀ scheme authority, one fs ":scheme" = some scheme → lower scheme = ascii "https" →
    one fs ":authority" = some authority → valid (originKey scheme authority).2 = true

/-- §9.1.1, §10.1: every "https" authority the engine accepts pushes for passed
    the same certificate check. -/
def AuthoritiesChecked (valid : Bytes → Bool) (s : State) : Prop :=
  ∀ p ∈ s.authorities, lower p.1 = ascii "https" → valid (originKey p.1 p.2).2 = true

/-! ### The driver, extensions and debug data (sections 5.2.2, 5.5, 6.8) -/

/-- §5.2.2: in state `s`, `pending` are the complete frames waiting in the TCP
    receive buffer and `input` is what the driver feeds next. While frames
    wait, the driver feeds the first of them, or writes one transmission that
    is already queued; it never waits for the application to read. Writing
    removes one queued transmission and queues none (`enqueue`, `baseAdvance`),
    so a waiting frame is fed before any other input, after at most as many
    writes as there are queued transmissions. -/
def PromptRead (s : State) (pending : List Frame) (input : Input) : Prop :=
  match pending with
  | [] => True
  | f :: _ => (∃ decoded, input = .receive f decoded) ∨ (input = .drainWire ∧ s.wire ≠ [])

/-- The frames still waiting after the driver feeds `input` while `waiting`
    wait: feeding a received frame consumes the first waiting one (`PromptRead`
    makes it that frame); any other input consumes none. -/
def stillWaiting (waiting : List Frame) (input : Input) : List Frame :=
  match waiting, input with
  | _ :: more, .receive _ _ => more
  | _, _ => waiting

/-- §5.2.2: a driver run from state `s` with the complete frames `pending`
    already in the TCP receive buffer. Each entry is `(arrived, input, after)`:
    the frames that arrived in the buffer before this step, the input the
    driver feeds, and the state it produces. Each input is applied to the
    state the previous one produced (`Step`), the waiting frames carry from
    step to step (`stillWaiting`), and every step reads promptly. -/
def PromptReads (s : State) (pending : List Frame) :
    List (List Frame × Input × State) → Prop
  | [] => True
  | (arrived, input, after) :: rest =>
    PromptRead s (pending ++ arrived) input ∧ Step s input after ∧
      PromptReads after (stillWaiting (pending ++ arrived) input) rest

/-- The write `PromptRead` allows removes one queued transmission and queues
    none. -/
theorem drainWire_queues_none (o : Options) (s : State) :
    (advance o s .drainWire).wire = s.wire.drop 1 := by
  simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted, baseAdvance, enqueue]
  intro failed unfailed
  simp [unfailed] at failed

/-- §5.2.2: in a prompt run, a step that writes while frames wait leaves
    fewer queued transmissions, so writes cannot postpone a waiting frame
    beyond the number of transmissions queued when it arrived. -/
theorem promptReads_write_shrinks (s : State) (pending arrived : List Frame)
    (after : State) (rest : List (List Frame × Input × State))
    (waiting : pending ++ arrived ≠ [])
    (run : PromptReads s pending ((arrived, .drainWire, after) :: rest)) :
    after.wire.length < s.wire.length := by
  obtain ⟨prompt, ⟨o, step⟩, -⟩ := run
  obtain ⟨f, more, eq⟩ := List.exists_cons_of_ne_nil waiting
  rw [eq] at prompt
  rcases prompt with ⟨_, h⟩ | ⟨-, queued⟩
  · cases h
  · rw [← step, drainWire_queues_none, List.length_drop]
    have : 0 < s.wire.length := List.length_pos_iff.mpr queued
    omega

/-- §5.5: an extension as its definition specifies it. -/
structure Extension where
  /-- It changes existing protocol elements or state. -/
  changesExisting : Bool
  /-- The setting that negotiates it, as identifier and initial value, if any. -/
  setting : Option (Nat × Nat)
  /-- The setting values that indicate willingness to use it. -/
  willing : Nat → Bool

/-- §6.5.2: an endpoint's value of a setting: the last value it sent, or the
    initial value. -/
def settingOf (id initial : Nat) (sent : List Setting) : Nat :=
  ((sent.filter (·.id == id)).getLast?.map (·.value)).getD initial

/-- §5.5: a setting used for negotiation starts with the extension disabled. -/
def ExtensionDefined (e : Extension) : Prop :=
  ∀ id initial, e.setting = some (id, initial) → e.willing initial = false

/-- §5.5: an extension that changes existing elements is used only after it is
    negotiated: through its setting, both endpoints' values indicate
    willingness; through another method, that method has completed (`agreed`). -/
def ExtensionUsable (e : Extension) (ours peers : List Setting) (agreed : Bool) : Prop :=
  e.changesExisting = true → match e.setting with
    | some (id, initial) =>
      e.willing (settingOf id initial ours) = true ∧ e.willing (settingOf id initial peers) = true
    | none => agreed = true

/-- §6.8: the principals that read persistently stored GOAWAY debug data. Only
    principals the storage authorizes read it. -/
def DebugDataProtected (authorized : Nat → Bool) (readers : List Nat) : Prop :=
  ∀ p ∈ readers, authorized p = true

/-! ### The HPACK coder (sections 4.3, 4.3.1, 10.5.1) -/

def completesBlock : Frame → Bool
  | .headers _ _ complete _ _ _ | .pushPromise _ complete _ _ _ | .continuation _ complete _ => complete
  | _ => false

/-- §4.3: the compressed field block a frame completes; CONTINUATION adds to
    the fragments the engine saved. -/
def blockBytes (s : State) (f : Frame) : Bytes :=
  match f with
  | .continuation .. => s.fragments.bytes ++ fragmentBytes f
  | _ => fragmentBytes f

/-- RFC 9113 section 10.5.1. The receiver can close on compressed growth
    or at the first decoded representation that spends the remaining budget. -/
def ReceiveOverBudget (L : Hpack.Limits) (ctx : Hpack.Ctx) (s : State) (f : Frame) : Prop :=
  s.engine.failure = none ∧ s.engine.transportClosed = false ∧
    (s.fragments.bytes.length + fragmentSize f > s.blockLimit ∨
      completesBlock f = true ∧ Hpack.Exceeds L s.blockLimit ctx (blockBytes s f))

/-- §4.3, §10.5.1: the decoder decompresses every completed block in its
    context `ctx`, discarded streams included, and reports the decoded fields.
    A decoding error is reported as a missing list, which the engine turns into
    connection COMPRESSION_ERROR (`missing_decoded_block_fails_compression`).
    RFC 7541 §4.2: a size update "MUST occur at the beginning of the first
    header block following the change". RFC 7541 leaves a decoder's reaction
    to a later one open (`Hpack.DecoderAllowed` permits both); the framing
    spec (`Http2.hpackFields`) rejects it, and this decoder does the same: it
    accepts a block only under the strict reading.
    Other frames carry no list and leave the context unchanged. Once the
    connection is closed, nothing more need be decoded (§10.5.1). -/
def DecoderReports (L : Hpack.Limits) (ctx : Hpack.Ctx) (s : State) (f : Frame)
    (decoded : Option (List Field)) (ctx' : Hpack.Ctx) : Prop :=
  if s.engine.failure.isSome || s.engine.transportClosed then True
  else if completesBlock f then
    match decoded with
    | some fs => ∃ hs, Hpack.Decodes L true ctx (blockBytes s f) hs ctx' ∧ hs.map (·.field) = fs
    | none => Hpack.DecoderAllowed L ctx (blockBytes s f) .decodingError
  else decoded = none ∧ ctx' = ctx

/-- §4.3.1, §6.5.3: apply every SETTINGS_HEADER_TABLE_SIZE in order,
    intermediate values included, through `Hpack.Ctx.setLimit`. -/
def applyTableSizes (ctx : Hpack.Ctx) (entries : List Http2Spec.Setting) : Hpack.Ctx :=
  entries.foldl (fun c e => match e with | .headerTableSize n => c.setLimit n | _ => c) ctx

/-- §4.3.1: a `decoderSettings` notice updates the decoder context before the
    next block. -/
def decoderAfter (ctx : Hpack.Ctx) (n : Notice) : Hpack.Ctx :=
  match n.event with | .decoderSettings entries => applyTableSizes ctx entries | _ => ctx

/-- §4.3.1: an `encoderSettings` notice updates the encoder context before the
    next block. -/
def encoderAfter (cap : Nat) (ctx : Hpack.Ctx) (n : Notice) : Hpack.Ctx :=
  match n.event with
  | .encoderSettings entries => entries.foldl (fun c e => match e with
      | .headerTableSize n => c.setLimit (min cap n)
      | _ => c) ctx
  | _ => ctx

/-- RFC 7541 sections 2.3.2 and 6.3: a smaller local encoder maximum is
    announced in the first block. Its initial dynamic table is empty. -/
def encoderInitial (cap : Nat) : Hpack.Ctx :=
  let size := min cap Http2.defaultHeaderTableSize
  { Hpack.Ctx.initial size with pendingMin :=
      if size < Http2.defaultHeaderTableSize then some size else none }

/-- §4.3, §4.3.1; RFC 7541 §4.2, §6.2.3: the field block written for a queued
    HEADERS or PUSH_PROMISE carries exactly its fields, starts with a
    conforming size update after a reduction, and keeps a forwarded field's
    never-indexed form (`Hpack.EncoderAllowed`). -/
def EncoderWrites (ctx : Hpack.Ctx) (t : Transmission) (hs : List Hpack.Input) (bs : Bytes)
    (ctx' : Hpack.Ctx) : Prop :=
  match t with
  | .headers _ _ fs | .pushPromise _ _ fs => hs.map (·.field) = fs ∧ Hpack.Sender.Writes ctx hs bs ctx'
  | _ => False

/-- RFC 7541 §6.2.3: "Intermediaries MUST use the same representation for
    encoding this header field", and §7.1.3: "An intermediary MUST NOT
    re-encode a value that uses the never-indexed literal representation with
    another representation that would index it."

    `received` is the list the decoder gave for a received field block
    (the `hs` of `DecoderReports`, whose `field` projection is the list the
    engine saw). `sent` is the list the encoder is given for a field block
    this endpoint writes (the `hs` of `EncoderWrites`). `source i = some j`
    says the `i`-th field sent forwards the `j`-th field received; a field
    the endpoint generates itself has no source. Every forwarded field keeps
    its name and value, and one received as never-indexed is given to the
    encoder as never-indexed, which `Hpack.EncoderAllowed` then writes with
    the never-indexed literal. -/
def NeverIndexedForwarded (received : List Hpack.Decoded) (sent : List Hpack.Input)
    (source : Nat → Option Nat) : Prop :=
  ∀ (i j : Nat) (x : Hpack.Input) (d : Hpack.Decoded), sent[i]? = some x → source i = some j →
    received[j]? = some d →
    d.neverIndexed = true → x.field = d.field ∧ x.neverIndexed = true

/-! ### Translation, forwarding and authority (sections 8.1.1, 8.2, 8.3.1, 10.3) -/

def ows (b : UInt8) : Bool := b == 32 || b == 9

def trim (bs : Bytes) : Bytes := ((bs.dropWhile ows).reverse.dropWhile ows).reverse

/-- RFC 9110 §7.6.1: the connection options the Connection fields list,
    folded to lowercase. -/
def connectionOptions (fs : List Field) : List Bytes :=
  (fs.filter (fun f => lower f.name == ascii "connection")).flatMap
    (fun f => (f.value.splitOn 44).map (fun o => lower (trim o)))

/-- RFC 9113 §8.2.2, RFC 9110 §7.6.1: whether `f` is connection-specific in
    the message `fs`: Connection, a field it names, Proxy-Connection,
    Keep-Alive, Transfer-Encoding or Upgrade, or TE with a value other than
    "trailers". -/
def connectionSpecific (fs : List Field) (f : Field) : Bool :=
  let n := lower f.name
  ["connection", "proxy-connection", "keep-alive", "transfer-encoding", "upgrade"].any
    (fun x => n == ascii x) ||
  (connectionOptions fs).contains n || (n == ascii "te" && f.value != ascii "trailers")

/-- §8.2.2: an intermediary translating the HTTP/1.x message `http1` to HTTP/2
    sends no field that is connection-specific in it. -/
def FromHttp1 (http1 out : List Field) : Prop :=
  ∀ f ∈ out, connectionSpecific http1 f = false

/-- The stream of a notice that carries a received header section. -/
def sectionStream : Event → Option Nat
  | .request id | .response id | .trailers id | .informational id _ | .promised id _ => some id
  | _ => none

/-- RFC 9110 §5.1: `f` passes on the field of the received message `fs` with
    the same value and a name equal up to case, so a translation to HTTP/1.1
    may recase the name. -/
def carriedFrom (fs : List Field) (f : Field) : Bool :=
  fs.any (fun g => lower g.name == lower f.name && g.value == f.value)

/-- §8.1.1: a notice carrying the error a detected malformed message on
    stream `id` causes: PROTOCOL_ERROR, or INTERNAL_ERROR, the code
    `Options.reportCode` may report in its place (§7). The error is a reset of
    the stream, or a connection error: a receiver may treat the stream error
    as a connection error (§5.4.1, `Choice.escalate`), and then `Fail` queues
    `.error` and no reset. A NO_ERROR or CANCEL code does not mark the message
    malformed. Neither notice records why it was queued, and a connection
    error names no stream, so these codes for another reason (such as a zero
    WINDOW_UPDATE, §6.9) also count. -/
def malformedError (id : Nat) : Event → Bool
  | .reset sid e => sid == id && (e == .protocolError || e == .internalError)
  | .error e => e == .protocolError || e == .internalError
  | _ => false

/-- §8.1.1, §8.2, §10.3: in state `s` an intermediary that is not a tunnel
    takes the notice `n` from the head of the engine's notice queue, and
    forwards, or translates to another HTTP version, the received header
    section it carries. The engine queues no notice for a malformed section.
    A later reset or connection error leaves queued notices in place, so the
    engine may find the message malformed (for example a content-length
    mismatch on later DATA) while its header section still waits; §8.1.1 lets
    an intermediary forward a message only before it detects the error, so no
    `malformedError` of the stream may be queued. Notices leave the queue in
    order, so that error is still queued behind `n`. The received fields are valid under §8.2
    (`fieldValid`, and none connection-specific). `carried` are the received
    fields it passes on: none requires removal under RFC 9110 §7.6.1. Fields
    it generates itself for the next hop, including the replacements §10.3
    allows (such as Transfer-Encoding: chunked on an HTTP/1.1 hop, RFC 9112
    §6), are not among them and are not constrained here. -/
def Forwardable (s : State) (n : Notice) (carried : List Field) : Prop :=
  s.events.head? = some n ∧
  ∃ id fs, sectionStream n.event = some id ∧ n.fields = some fs ∧
    (∀ m ∈ s.events, malformedError id m.event = false) ∧
    (∀ f ∈ fs, fieldValid f = true ∧ connectionSpecific fs f = false) ∧
    ∀ f ∈ carried, carriedFrom fs f = true ∧ connectionSpecific fs f = false

/-- §8.3.1: the authority of a received request's target URI: ":authority"
    when present; Host is used only when ":authority" is absent. -/
def targetAuthority (fs : List Field) : Option Bytes :=
  match values fs ":authority" with
  | [] => one fs "host"
  | _ => one fs ":authority"

/-- §8.3.1: a request a client generates directly, or an intermediary forwards
    over HTTP/2, carries ":authority" exactly when the target URI (for an
    intermediary, the original request's control data) has authority
    information, and then with that value. -/
def AuthorityConveyed (authority : Option Bytes) (fs : List Field) : Prop :=
  values fs ":authority" = authority.toList

/-- §8.3.1: an intermediary that generates an HTTP/1.1 request `out` from the
    HTTP/2 request `fs` without changing the request target writes exactly one
    Host field, with the ":authority" value, replacing any other. -/
def HostFromAuthority (fs out : List Field) (targetChanged : Bool) : Prop :=
  targetChanged = false → ∀ authority, one fs ":authority" = some authority →
    (out.filter (fun f => lower f.name == ascii "host")).map (·.value) = [authority]

/-! ### Push, CONNECT and compression (sections 8.4, 8.5, 10.4, 10.6) -/

/-- §8.4, §10.4: an HTTP cache stores a pushed response only when it is
    cacheable (RFC 9111 §3, `cacheable`) and its promise was valid for an
    authority of this connection (`validPromise`). The engine resets an invalid
    promise and reports no `promised` notice for it, so it is never used. -/
def PushStorable (s : State) (promise : List Field) (cacheable : Bool) : Prop :=
  cacheable = true ∧ validPromise s promise = true

/-- §10.4: a server shared by tenants pushes for tenant `t` only resources whose
    normalized origin and path `owns t` grants it. -/
def TenantPush (owns : Nat → Bytes × Bytes → Bytes → Bool) (t : Nat) (promise : List Field) : Prop :=
  ∃ scheme authority path, one promise ":scheme" = some scheme ∧
    one promise ":authority" = some authority ∧ one promise ":path" = some path ∧
    owns t (originKey scheme authority) path = true

/-- §8.4.1: "The server SHOULD send PUSH_PROMISE (Section 6.6) frames prior
    to sending any frames that reference the promised responses." `sent` is
    the frames a server writes, in order. `references f p` is the HTTP
    layer's knowledge that frame `f` carries a reference to the response
    promised on stream `p` (for example a link in DATA to the pushed
    resource). Every such frame comes after the PUSH_PROMISE for `p`. -/
def PromiseBeforeReference (sent : List Frame) (references : Frame → Nat → Bool) : Prop :=
  ∀ (i : Nat) (f : Frame) (p : Nat), sent[i]? = some f → references f p = true →
    ∃ j : Nat, j < i ∧ ∃ id complete padding block,
      sent[j]? = some (Http2.Frame.pushPromise id complete padding p block)

/-- §8.4.2: "Once a client receives a PUSH_PROMISE frame and chooses to accept
    the pushed response, the client SHOULD NOT issue any requests for the
    promised response until after the promised stream has closed." `promise`
    is the request header section of an accepted promise for stream
    `promised`; `request` is a request header section the client is about to
    send in state `s`. A request for the same resource (the same method,
    normalized origin and path) waits until the promised stream is closed. -/
def RequestAwaitsPush (s : State) (promised : Nat) (promise request : List Field) : Prop :=
  (one request ":method" = one promise ":method" ∧
    one request ":path" = one promise ":path" ∧
    ∃ scheme authority scheme' authority',
      one promise ":scheme" = some scheme ∧ one promise ":authority" = some authority ∧
      one request ":scheme" = some scheme' ∧ one request ":authority" = some authority' ∧
      originKey scheme' authority' = originKey scheme authority) →
  RfcState (Lookup s.engine promised).state = .closed

/-- §9.1: one HTTP/2 connection a client has open, as its connection manager
    knows it: the host and port it was opened for ("derived from a URI, a
    selected alternative service, or a configured proxy"), the server_name and
    client certificate it uses, and whether it was opened as a replacement
    for another ("to replace connections that are near to exhausting the
    available stream identifier space, to refresh the keying material for a
    TLS connection, or to replace connections that have encountered
    errors"). -/
structure OpenConnection where
  host : Bytes
  port : Nat
  serverName : Option Bytes
  clientCertificate : Option Bytes
  replacement : Bool
  deriving DecidableEq, Repr

/-- §9.1: "Clients SHOULD NOT open more than one HTTP/2 connection to a given
    host and port pair", and a client "MAY open multiple connections to the
    same IP address and TCP port using different Server Name Indication
    values or to provide different TLS client certificates but SHOULD avoid
    creating multiple connections with the same configuration". Two open
    connections for the same host and port with the same server_name and
    client certificate exist only when one of them is a replacement. -/
def ConnectionsDistinct (open_ : List OpenConnection) : Prop :=
  ∀ (i j : Nat) (a b : OpenConnection), i ≠ j → open_[i]? = some a → open_[j]? = some b →
    a.host = b.host → a.port = b.port → a.serverName = b.serverName →
    a.clientCertificate = b.clientCertificate →
    a.replacement = true ∨ b.replacement = true

/-- §10.7: "Intermediaries SHOULD retain padding for DATA frames but MAY drop
    padding for HEADERS and PUSH_PROMISE frames. A valid reason for an
    intermediary to change the amount of padding of frames is to improve the
    protections that padding provides." `received` is the DATA frames of one
    message an intermediary received and `forwarded` the DATA frames it
    forwards them as. Unless it changes the amount to improve the protection
    (`improves`), the padding forwarded is the padding received, Pad Length
    octets included (`paddingSize`). Padding of HEADERS and PUSH_PROMISE
    frames is not constrained. -/
def DataPaddingRetained (received forwarded : List Frame) (improves : Bool) : Prop :=
  let padding (fs : List Frame) : Nat :=
    (fs.map (fun f => match f with
      | .data _ _ p _ => paddingSize p
      | _ => 0)).sum
  improves = false → padding forwarded = padding received

/-- §8.5: what a proxy does on the TCP connection of a tunnel stream. -/
inductive TcpAction where
  | data (stream : Nat) (bytes : Bytes) (fin : Bool)
  | reset (stream : Nat)
  deriving DecidableEq, Repr

/-- §8.5: for every `tunnelReset` notice (a stream error on a tunnel, or an
    HTTP/2 connection error), the proxy sends a TCP segment with the RST bit on
    that tunnel's connection. -/
def TunnelResetsSent (events : List Notice) (tcp : List TcpAction) : Prop :=
  ∀ n ∈ events, ∀ id, n.event = .tunnelReset id → TcpAction.reset id ∈ tcp

/-- §10.6: where content given to a compressor comes from. -/
inductive Source where
  | confidential | attacker | unknown
  deriving DecidableEq, Repr

/-- §10.6: one compressor's input, as each segment's source and dictionary.
    Content of unknown source is never compressed. On a secure channel,
    confidential and attacker-controlled content never share a dictionary.
    Generic stream compression is excluded by `TlsCarries`. -/
def CompressionAllowed (secure : Bool) (segments : List (Source × Nat)) : Prop :=
  (∀ p ∈ segments, p.1 ≠ .unknown) ∧
  (secure = true → ∀ a ∈ segments, ∀ b ∈ segments,
    a.1 = .confidential → b.1 = .attacker → a.2 ≠ b.2)

namespace Examples

def session : TlsSession :=
  { version := 0x0303, offered := [h2, ascii "http/1.1"], selected := some h2, compression := 0,
    suite := "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256", keyExchange := .ecdhe 256,
    serverName := some (ascii "example.org") }

/-- §3.2, §9.2: an "h2" TLS 1.2 session without compression carries HTTP/2;
    one where the client also offered "h2c" does not. -/
example : TlsCarries session := by unfold TlsCarries ClientOffer ServerSelection; decide +kernel
example : ¬ TlsCarries { session with offered := [h2, h2c] } := by
  unfold TlsCarries ClientOffer ServerSelection; decide +kernel

/-- Appendix A has 276 entries; the suite §9.2.2 requires is not one of them,
    so it never justifies INADEQUATE_SECURITY, while a prohibited one does. -/
example : prohibitedSuites.length = 276 := by decide +kernel
example : securityInadequate session = false := by decide +kernel
example : securityInadequate { session with suite := "TLS_RSA_WITH_AES_128_GCM_SHA256" } = true := by
  decide +kernel
example : securityInadequate { session with keyExchange := .dhe 1024 } = true := by decide +kernel

/-- §9.2.1 restricts TLS 1.2 only: a TLS 1.2 client offering only ECDHE suites
    needs no DHE support, and a stack without TLS 1.2 needs only SNI. -/
def ecdheOnly : TlsSupport :=
  { serverName := true, dhe := fun _ => false, ecdhe := fun n => n == 256,
    suites := ["TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256"], groups := ["secp256r1"] }
example : Supports .client true ecdheOnly := by
  refine ⟨rfl, fun _ => ⟨?_, fun _ => ⟨256, by decide, rfl⟩, by simp [ecdheOnly], by simp [ecdheOnly]⟩⟩
  rintro ⟨n, hn, h⟩
  simp only [ecdheOnly, List.mem_singleton] at hn
  subst hn
  exact absurd h (by decide +kernel)
example : Supports .client false { ecdheOnly with suites := [], groups := [] } :=
  ⟨rfl, fun h => absurd h (by decide)⟩
/-- A TLS 1.2 client offering a DHE suite accepts DHE up to 4096 bits. -/
example : ¬ Supports .client true
    { ecdheOnly with suites := ecdheOnly.suites ++ ["TLS_DHE_RSA_WITH_AES_128_GCM_SHA256"],
                     dhe := fun n => n == 2048 } := by
  rintro ⟨_, h⟩
  have := ((h rfl).1 ⟨"TLS_DHE_RSA_WITH_AES_128_GCM_SHA256", by simp, by decide +kernel⟩).2
    rfl 3072 (by decide) (by decide)
  exact absurd this (by decide)

/-- §5.2.2: with a frame waiting, the driver reads it; a write is allowed only
    while output is queued, so feeding writes on an empty wire is not prompt. -/
example : PromptRead { engine := { role := .client } } [.settings false []] (.receive (.settings false []) none) :=
  Or.inl ⟨none, rfl⟩
example : ¬ PromptRead { engine := { role := .client } } [.settings false []] .drainWire := by simp [PromptRead]
/-- A run's states follow from each other, so writes cannot be fed forever
    while a frame waits: once the wire is empty, the next write is not prompt. -/
example (after : State) (rest : List (List Frame × Input × State)) :
    ¬ PromptReads { engine := { role := .client } } [.settings false []]
      (([], .drainWire, after) :: rest) := by
  simp [PromptReads, PromptRead]

/-- §9.2.1: anonymous ephemeral suites are DHE and ECDHE suites too. -/
example : dheSuite "TLS_DH_anon_WITH_AES_128_GCM_SHA256" = true ∧
    ecdheSuite "TLS_ECDH_anon_WITH_AES_128_CBC_SHA" = true ∧
    dheSuite "TLS_DH_RSA_WITH_AES_128_GCM_SHA256" = false := by decide +kernel

/-- §8.1.1: a queued request whose stream the engine has since reset with
    PROTOCOL_ERROR (for example a content-length mismatch on later DATA) is
    not forwarded; after a CANCEL reset it may be. -/
def getSection : List Field := [⟨ascii ":method", ascii "GET"⟩]
def getNotice : Notice := { event := .request 1, fields := some getSection }
def queuedThenReset (e : ErrorCode) : State :=
  { engine := { role := .server }, events := [getNotice, { event := .reset 1 e }] }
example : ¬ Forwardable (queuedThenReset .protocolError) getNotice [] := by
  rintro ⟨-, id, fs, hs, -, hr, -⟩
  simp only [getNotice, sectionStream, Option.some.injEq] at hs
  subst hs
  exact absurd (hr { event := .reset 1 .protocolError } (by simp [queuedThenReset])) (by decide)
example : Forwardable (queuedThenReset .cancel) getNotice [] :=
  ⟨rfl, 1, getSection, rfl, rfl, by decide +kernel, by decide +kernel, by simp⟩

/-- §8.1.1 with §5.4.1: a receiver that escalates the stream error fails the
    connection instead, queuing PROTOCOL_ERROR (or INTERNAL_ERROR in its place)
    and no reset; the queued request is still not forwarded. -/
def queuedThenFailed (e : ErrorCode) : State :=
  { engine := { role := .server }, events := [getNotice, { event := .error e }] }
example : ¬ Forwardable (queuedThenFailed .protocolError) getNotice [] := by
  rintro ⟨-, id, fs, -, -, hr, -⟩
  exact absurd (hr { event := .error .protocolError } (by simp [queuedThenFailed])) (by simp [malformedError])
example : ¬ Forwardable (queuedThenFailed .internalError) getNotice [] := by
  rintro ⟨-, id, fs, -, -, hr, -⟩
  exact absurd (hr { event := .error .internalError } (by simp [queuedThenFailed])) (by simp [malformedError])

/-- §10.3, RFC 9110 §5.1: a translation to HTTP/1.1 may recase a carried name. -/
example : carriedFrom [⟨ascii "content-type", ascii "text/plain"⟩]
    ⟨ascii "Content-Type", ascii "text/plain"⟩ = true := by decide +kernel

/-- §9.2.1, §9.2.3: renegotiation after the peer's preface, and a
    CertificateRequest at a client, are connection PROTOCOL_ERROR. -/
example : tlsReceived { engine := { role := .client, prefaceReceived := true } } .renegotiation =
    some (.decoderError .protocolError) := by decide +kernel
example : tlsReceived { engine := { role := .server } } .renegotiation = none := by decide +kernel
example : tlsReceived { engine := { role := .client } } .certificateRequest =
    some (.decoderError .protocolError) := by decide +kernel

/-- RFC 9110 §7.6.1 and RFC 9113 §8.2.2: "Connection: close, X-Hop" makes
    X-Hop connection-specific; "TE: trailers" is kept and "TE: gzip" is not. -/
def http1 : List Field :=
  [⟨ascii "Connection", ascii "close, X-Hop"⟩, ⟨ascii "X-Hop", ascii "1"⟩,
   ⟨ascii "Accept", ascii "*/*"⟩]
example : connectionSpecific http1 ⟨ascii "x-hop", ascii "1"⟩ = true ∧
    connectionSpecific http1 ⟨ascii "accept", ascii "*/*"⟩ = false ∧
    connectionSpecific http1 ⟨ascii "te", ascii "trailers"⟩ = false ∧
    connectionSpecific http1 ⟨ascii "te", ascii "gzip"⟩ = true := by decide +kernel

/-- §8.3.1: ":authority" takes precedence over Host; Host is used without it. -/
example : targetAuthority [⟨ascii ":authority", ascii "a.example"⟩, ⟨ascii "host", ascii "b.example"⟩] =
    some (ascii "a.example") ∧
    targetAuthority [⟨ascii "host", ascii "b.example"⟩] = some (ascii "b.example") := by decide +kernel

end Examples

end Http2Spec.Interface.Layers

/-! ## The engine an implementation provides

The engine as a Rust implementation offers it: a constructor from a
configuration, one step function over `Input`, the received octets turned
into inputs, and the queued transmissions turned into octets. The engine
owns the frame codec (`Http2.Interface`) and the two HPACK contexts, one per
direction (RFC 9113 §4.3; RFC 7541 §2.2), and uses the representation codec
(`Hpack.Interface`) inside them.

The driver around it:
* hands the received octets to `read` and steps the input it gives, until
  `read` asks for more octets (§5.2.2, `Layers.PromptReads`). After each
  input it drops the number of octets `read` gave: on a server, the client
  magic in front of the first frame (§3.4), then the whole frame. When that is
  more than it holds (a frame rejected from its header, §4.2), it also drops
  the rest of the frame as it arrives;
* calls `poll` and does what it gives: `octets` are written to the transport
  and `close` closes it, each followed by a `drainWire` step; `idle` means the
  wire queue is empty. On a client, the first octets are the client magic and
  then the SETTINGS frame (§3.4);
* hands each notice `event` gives to the application, then steps
  `drainEvent`; likewise each block `fields` gives, then `drainFields`;
* steps `tick` with the milliseconds that pass, and `settingsTimeout` when
  `timer` gives `some 0` (§6.5.3);
* submits the application's inputs, retaining ownership and retrying after
  output drains when the accepted result is false (section 10.5); transport
  facts are separate inputs and are not local submissions.

`Obligations`, the last structure in this file, is what such an
implementation proves. The theorems after it are consequences of it. -/

namespace Http2Spec.Interface

/-- The engine's configuration (Rust: the engine constructor's arguments): the
parameters of `initial`, and the HPACK decoder's integer limits (RFC 7541
§5.1, §7.4). -/
structure Config where
  role : Role
  ours : Settings
  authorities : List (Bytes × Bytes) := []
  rttMilliseconds : Nat := 100
  settingsProcessingMilliseconds : Nat := 5000
  reservedStreamLimit : Nat := 100
  queuedOutputLimit : Nat := 4096
  outstandingSettingsLimit : Nat := SettingsLimit
  fieldBlockLimit : Nat := 16 * 1024 * 1024
  storedStreamLimit : Nat := 4096
  receiveBufferLimit : Nat := 16 * 1024 * 1024
  queuedOutputByteLimit : Nat := 16 * 1024 * 1024
  encoderTableMax : Nat := Http2.defaultHeaderTableSize
  hpack : Hpack.Limits

/-- A local encoder policy cannot increase the peer's wire limit. -/
def Config.encoderLimit (cfg : Config) : Nat := min cfg.encoderTableMax (2^32 - 1)

/-- The state the configuration starts in, or `none` for invalid settings. -/
def Config.start (cfg : Config) : Option State :=
  initial cfg.role cfg.ours cfg.authorities cfg.rttMilliseconds
    cfg.settingsProcessingMilliseconds cfg.reservedStreamLimit cfg.queuedOutputLimit
    cfg.outstandingSettingsLimit cfg.fieldBlockLimit cfg.storedStreamLimit
    cfg.receiveBufferLimit cfg.queuedOutputByteLimit

/-- §3.4: a server expects the client magic in front of the peer's first frame:
while no SETTINGS frame has come and the connection is open. Any other first
frame fails the connection (`Advance`), so an open server past its first frame
has read the magic. -/
def expectsMagic (s : State) : Bool :=
  s.engine.role == .server && !s.engine.prefaceReceived && s.engine.failure.isNone &&
    !s.engine.transportClosed

/-- §3.4: the octets of client magic in front of the next frame: all 24 while a
server expects it, none otherwise. -/
def magicLength (s : State) : Nat := if expectsMagic s then Http2.clientMagic.length else 0

/-- §3.4: the received octets cannot start with the client magic the server
expects. That is an invalid connection preface: a connection PROTOCOL_ERROR. -/
def MagicRejected (s : State) (bs : Bytes) : Bool :=
  expectsMagic s && !bs.isPrefixOf Http2.clientMagic && !Http2.clientMagic.isPrefixOf bs

/-- §3.4: the octets a client writes in front of its first transmission (the
SETTINGS frame `initial` queued): the client magic, until the first
`drainWire`. -/
def opening (s : State) : Bytes :=
  if s.engine.role == .client && !s.prefaceDrained then Http2.clientMagic else []

/-- §6.5.3: the milliseconds until the oldest unacknowledged SETTINGS frame is
overdue (0 once it is), while the connection is open. `none` when no SETTINGS
frame waits for its acknowledgment or the connection is closed. -/
def settingsTimer (c : Connection) : Option Nat :=
  if c.transportClosed || c.failure.isSome then none
  else c.settingsSentAt.head?.map (fun sent => sent + c.rtt + c.settingsDelay - c.now)

/-- §6.5.3: the timer gives `some 0` exactly when the connection is open and
the oldest unacknowledged SETTINGS frame was sent at least the round trip plus
the processing allowance ago. -/
theorem settingsTimer_due (c : Connection) :
    settingsTimer c = some 0 ↔ c.failure.isNone = true ∧ c.transportClosed = false ∧
      c.settingsSentAt.head?.any (fun sent => sent + c.rtt + c.settingsDelay ≤ c.now) = true := by
  unfold settingsTimer
  by_cases hc : (c.transportClosed || c.failure.isSome) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.or_eq_true] at hc
    constructor
    · intro h
      cases h
    · rintro ⟨h1, h2, -⟩
      rcases hc with hc | hc
      · rw [hc] at h2
        cases h2
      · cases hf : c.failure <;> simp_all
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.or_eq_false_iff] at hc
    obtain ⟨h1, h2⟩ := hc
    have hn : c.failure.isNone = true := by cases hf : c.failure <;> simp_all
    simp only [hn, h1, true_and]
    cases c.settingsSentAt.head? with
    | none => simp
    | some sent =>
      simp only [Option.map_some, Option.any_some, Option.some.injEq, decide_eq_true_eq]
      omega

/-- §6.5.3: when the timer gives `some 0`, a `settingsTimeout` step fails the
connection with SETTINGS_TIMEOUT. -/
theorem settingsTimer_fails (ch : Choice) (c : Connection) (h : settingsTimer c = some 0) :
    Advance ch c .settingsTimeout = Fail c .settingsTimeout := by
  obtain ⟨hf, ht, hh⟩ := (settingsTimer_due c).1 h
  have hf' : c.failure = none := Option.isNone_iff_eq_none.1 hf
  unfold Advance
  simp [hf', ht, hh]

/-- §6.5.3: after `tick d` steps the clock by the `d` the timer gave, the timer
gives `some 0`. -/
theorem settingsTimer_tick (c : Connection) (d : Nat) (h : settingsTimer c = some d) :
    settingsTimer { c with now := c.now + d } = some 0 := by
  unfold settingsTimer at h ⊢
  dsimp only
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    cases hh : c.settingsSentAt.head? with
    | none =>
      rw [hh] at h
      cases h
    | some sent =>
      rw [hh] at h
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      omega

/-- What `poll` gives the driver to do on the transport (Rust: the result of
polling for the next transmission). -/
inductive Outgoing where
  | idle
  | octets (bs : Bytes)
  | close
  deriving DecidableEq, Repr

/-- §4.2, §5.4.1, §6.3: the input for a frame the codec rejected. A stream error
on DATA or PRIORITY (the only stream errors the codec reports are frame size
errors) is the engine's `frameSizeError` with the whole payload length; any
other violation is a connection error of its code. That includes a frame size
stream error on another frame type, which the engine has no input for: the
receiver treats it as a connection error, which §5.4.1 allows. -/
def violationInput (h : Http2.FrameHeader) (v : Http2.Violation) : Input :=
  match v.scope, Http2.FrameType.ofNat h.type with
  | .stream id, .data => .frameSizeError id (.data h.length)
  | .stream id, .priority => .frameSizeError id .priority
  | _, _ => .decoderError v.code

/-- §4.3, §4.3.1: the input a frame read by the codec becomes, and the decoding
context after it. A decoded frame is received with the field list
`Layers.DecoderReports` gives (decoded in the context `ctx`); a rejected frame
is `violationInput` and leaves the context. -/
def FrameInput (L : Hpack.Limits) (ctx : Hpack.Ctx) (s : State) (h : Http2.FrameHeader)
    (d : Except Http2.Violation Frame) (input : Input) (ctx' : Hpack.Ctx) : Prop :=
  match d with
  | .error v => input = violationInput h v ∧ ctx' = ctx
  | .ok f =>
    (Layers.ReceiveOverBudget L ctx s f ∧ input = .decoderError .enhanceYourCalm ∧ ctx' = ctx) ∨
    ∃ decoded, input = .receive f decoded ∧ Layers.DecoderReports L ctx s f decoded ctx' ∧
      ∀ fs ∈ decoded, fieldBytes fs ≤ s.blockLimit

/-- RFC 9113 sections 3.4, 4.1 and 4.2: a consumed prefix owns only octets
    actually supplied by the transport. A complete frame consumes its payload;
    rejection from its header consumes only that header. The former count
    included the advertised payload even when those octets had not arrived. -/
def ReadWire (limit magic : Nat) (bs : Bytes) (h : Http2.FrameHeader)
    (d : Except Http2.Violation Frame) (used : Nat) : Prop :=
  used ≤ bs.length ∧
    ((∃ p, used = magic + 9 + h.length ∧
        Http2.Interface.ReadAllowed limit (bs.drop magic) (.frame h p d (bs.drop used))) ∨
      ∃ v, used = magic + 9 ∧ d = .error v ∧
        Http2.Interface.ReadAllowed limit (bs.drop magic) (.early h v))

/-- The notices a step queued: the events after the ones kept from before
(`drainEvent` removes the first). -/
def newNotices (before after : State) (input : Input) : List Notice :=
  after.events.drop (if input = .drainEvent then before.events.length - 1 else before.events.length)

/-- §6.10: the CONTINUATION frames that carry the fragments after the first,
END_HEADERS on the last. -/
def continuations (id : Nat) : List Bytes → List Frame
  | [] => []
  | [x] => [.continuation id true x]
  | x :: y :: xs => .continuation id false x :: continuations id (y :: xs)

/-- §4.3, §6.2, §6.6, §6.10: a field block split into a HEADERS or PUSH_PROMISE
frame and CONTINUATION frames on the same stream, with nothing in between.
END_HEADERS is set on the last frame. Padding and the HEADERS priority fields
are the writer's choice, within the send rules: at most 255 padding octets, all
zero (§6.1, §6.2, §6.6, `Http2.padSendViolations`), and a dependency and weight
that fit their fields (§6.2, §6.3, `Http2.prioritySendViolations`). The engine
writer puts at least one block octet in every CONTINUATION. This local work
policy prevents an arbitrary number of empty frames for one queued block;
the receive relation still accepts legal empty fragments. -/
def BlockFrames : Transmission → Bytes → List Frame → Prop
  | .headers id last _, block, fs =>
    ∃ x xs padding priority, block = x ++ xs.flatten ∧
      Http2.padSendViolations padding = [] ∧
      (∀ p, priority = some p → Http2.prioritySendViolations p = []) ∧
      (∀ chunk ∈ xs, chunk ≠ []) ∧
      fs = .headers id last xs.isEmpty padding priority x :: continuations id xs
  | .pushPromise id promised _, block, fs =>
    ∃ x xs padding, block = x ++ xs.flatten ∧
      Http2.padSendViolations padding = [] ∧
      (∀ chunk ∈ xs, chunk ≠ []) ∧
      fs = .pushPromise id xs.isEmpty padding promised x :: continuations id xs
  | _, _, _ => False

/-- §4.1, §4.3, §6: the octets written for a queued transmission, and the
encoding context after it. A frame is its encoding. A field section is one
field block the HPACK encoder writes in context `ctx` (`Layers.EncoderWrites`),
split into frames (`BlockFrames`, with its padding and priority rules) each
within the peer's SETTINGS_MAX_FRAME_SIZE and valid to send
(`FrameHeader.sendValid`). Closing the transport is no octets: `Pending` gives
it as `close`. -/
def TransmissionOctets (s : State) (ctx : Hpack.Ctx) (t : Transmission) (bs : Bytes)
    (ctx' : Hpack.Ctx) : Prop :=
  match t with
  | .frame f => bs = Http2.encode f ∧ ctx' = ctx
  | .closeTransport => False
  | .headers .. | .pushPromise .. =>
    ∃ hs block fs, Layers.EncoderWrites ctx t hs block ctx' ∧ BlockFrames t block fs ∧
      (∀ f ∈ fs, f.header.sendValid s.engine.peerSettings.maxFrameSize = true) ∧
      bs = fs.flatMap Http2.encode

/-- §3.4, §4.1, §6.8: what `poll` gives for the wire queue, and the encoding
context after the `drainWire` that follows it. An empty queue is `idle`, and
the drain leaves the context (RFC 7541 §2.2, §3.2: the peer's decoding context
changes only by the field blocks it receives). Closing the transport is
`close`. Any other transmission is its octets (`TransmissionOctets`), after
the client magic while that is owed (`opening`). -/
def Pending (s : State) (ctx : Hpack.Ctx) (o : Outgoing) (ctx' : Hpack.Ctx) : Prop :=
  match s.wire with
  | [] => o = .idle ∧ ctx' = ctx
  | .closeTransport :: _ => o = .close ∧ ctx' = ctx
  | t :: _ => ∃ bs, o = .octets (opening s ++ bs) ∧ TransmissionOctets s ctx t bs ctx'

/-- The engine (Rust: the HTTP/2 engine type `σ`):
* `start`: the constructor; `none` for a configuration `initial` refuses.
* `step`: handle one input and return whether it was accepted. A local
  submission whose effects do not fit returns false, keeps its input with
  the caller and leaves the state unchanged. Every call returns.
* `view`: the spec state the implementation's state stands for. It is the
  proof's abstraction function, not part of the Rust API; every output the
  driver needs has its own field below.
* `decoder`, `encoder`: the HPACK contexts the engine keeps (also for the
  proof).
* `read s bs`: the next input the received octets `bs` give, and the number
  of octets it used: on a server, the client magic in front of the first
  frame, then the frame's 9 header octets and its payload when complete.
  Early rejection consumes only the header; an invalid magic consumes at
  most its 24 octets and at most the input supplied. The old counts consumed
  absent octets and could not be used for transport ownership transfer.
  `none` means that the reader waits for more octets.
* `poll s`: what to do next on the transport: nothing (`idle`), write the
  octets of the transmission at the head of the wire queue (`octets`), or
  close the transport (`close`).
* `event s`: the next notice for the application (the event with its fields
  or content octets, §8.1, §8.2.3), `none` when there is none.
* `fields s`: the payload octets of the next completed field block the
  engine has processed (§4.3), `none` when there is none.
* `timer s`: the milliseconds until `settingsTimeout` is due (§6.5.3), `none`
  when no timer runs. -/
structure Engine (σ : Type) where
  start : Config → Option σ
  step : σ → Input → Bool × σ
  view : σ → State
  decoder : σ → Hpack.Ctx
  encoder : σ → Hpack.Ctx
  read : σ → Bytes → Option (Input × Nat)
  poll : σ → Outgoing
  event : σ → Option Notice
  fields : σ → Option Nat
  timer : σ → Option Nat

/-- The states an engine reaches from a configuration. -/
inductive Engine.Reachable {σ : Type} (e : Engine σ) (cfg : Config) : σ → Prop
  | start (s : σ) : e.start cfg = some s → Engine.Reachable e cfg s
  | step (s : σ) (input : Input) : Engine.Reachable e cfg s → Engine.Reachable e cfg (e.step s input).2

/-- The engine run over a list of inputs. -/
def Engine.run {σ : Type} (e : Engine σ) (s : σ) : List Input → σ
  | [] => s
  | i :: is => e.run (e.step s i).2 is

/-- Spec states joined by `Step`s over a list of inputs. -/
inductive Steps : State → List Input → State → Prop
  | nil (s : State) : Steps s [] s
  | cons (s t u : State) (i : Input) (is : List Input) : Step s i t → Steps t is u →
      Steps s (i :: is) u

/-- §3.4: a new server expects the 24 octets of client magic; a client and a
server past the peer's SETTINGS frame expect none. -/
example : magicLength { engine := { role := .server } } = 24 ∧
    magicLength { engine := { role := .client } } = 0 ∧
    magicLength { engine := { role := .server, prefaceReceived := true } } = 0 := by decide +kernel
/-- §3.4: the client magic followed by a frame, and a partial client magic, are
not rejected; an HTTP/1.1 request line is an invalid preface. -/
example : MagicRejected { engine := { role := .server } } (Http2.clientMagic ++ [0, 0]) = false ∧
    MagicRejected { engine := { role := .server } } [0x50, 0x52, 0x49] = false ∧
    MagicRejected { engine := { role := .server } } (ascii "GET / HTTP/1.1") = true := by
  decide +kernel
/-- §3.4: a client owes the magic until its first transmission is drained; a
server never does. -/
example : opening { engine := { role := .client } } = Http2.clientMagic ∧
    opening { engine := { role := .client }, prefaceDrained := true } = [] ∧
    opening { engine := { role := .server } } = [] := by decide +kernel
/-- §6.5.3: a SETTINGS frame sent at 0 ms, with a 100 ms round trip and 5,000
ms to process, is due in 1,100 ms at 4,000 ms, and overdue at 6,000 ms. -/
example : settingsTimer { role := .client, settingsSentAt := [0], now := 4000 } = some 1100 ∧
    settingsTimer { role := .client, settingsSentAt := [0], now := 6000 } = some 0 ∧
    settingsTimer { role := .client, settingsSentAt := [], now := 6000 } = none := by
  decide +kernel
/-- §6.3: the codec's stream error for a four-octet PRIORITY frame on stream 3
is the engine's frame size error for that stream. -/
example : violationInput ⟨4, 2, 0, false, 3⟩ ⟨.priorityLength, .stream 3, .frameSizeError, true⟩ =
    .frameSizeError 3 .priority := by decide +kernel
/-- §4.2: a SETTINGS frame of seven octets is a connection FRAME_SIZE_ERROR. -/
example : violationInput ⟨7, 4, 0, false, 0⟩ ⟨.settingsLength, .connection, .frameSizeError, true⟩ =
    .decoderError .frameSizeError := by decide +kernel
/-- §6.10: a field block in three fragments: END_HEADERS only on the last. -/
example : continuations 1 [[1], [2]] = [.continuation 1 false [1], .continuation 1 true [2]] := by
  decide +kernel
/-- §6.2: a field block sent in one HEADERS frame with neither padding nor
priority. -/
example : BlockFrames (.headers 1 true []) [1, 2] [.headers 1 true true none none [1, 2]] :=
  ⟨[1, 2], [], none, none, rfl, rfl, by simp, by simp, rfl⟩
/-- §6.2: a HEADERS frame whose padding is not zero is not one the engine may
write. -/
example : ¬ BlockFrames (.headers 1 true []) [1] [.headers 1 true true (some [1]) none [1]] := by
  rintro ⟨x, xs, padding, priority, -, hpad, -, -, hfs⟩
  simp only [List.cons.injEq, Http2.Frame.headers.injEq] at hfs
  obtain ⟨⟨-, -, -, hp, -, -⟩, -⟩ := hfs
  subst hp
  simp [Http2.padSendViolations] at hpad

/-- What an HTTP/2 engine implementation must prove. Every obligation holds at
every state reachable from a configuration.
* `start`: the constructor starts in `Config.start`, and refuses exactly the
  configurations it refuses; both HPACK contexts start empty with 4,096 octets
  (RFC 9113 §4.3.1, RFC 7541 §2.3.2).
* `step`: every call is a `Submission`, including the accepted or busy
  result (the receiver's choices are the implementation's).
* `magic`: a server that expects the client magic and receives octets that
  cannot start with it reads a connection PROTOCOL_ERROR (§3.4). Its consumed
  count is bounded by both the available input and the magic length.
* `readMore`: `read` waits only while the octets do not hold the client magic
  the server expects (`magicLength`) followed by a complete frame (§3.4,
  §4.1).
* `read`: any other input `read` gives comes from one frame right after the
  expected client magic, as the frame codec may read it under the receive
  limit (`ReceiveLimits`, §4.2, §6.5.3): complete, or rejected from its header
  alone (`Http2.Interface.headerViolations`); turned into an input by
  `FrameInput`. `ReadWire` bounds consumption by available input: the expected
  magic and nine header octets, plus the payload only on a complete frame.
  The decoding context after the step is the one
  `FrameInput` leaves, with the table size changes of the notices the step
  queued (§4.3.1).
* `decoder`: any other step changes the decoding context only by the table
  size changes of the notices it queued.
* `poll`: what `poll` gives is `Pending` for the wire queue: `idle` when it is
  empty, `close` for closing the transport, otherwise the octets of its head
  (after the client magic a client owes), and the encoding context after
  `drainWire` is the one `Pending` leaves.
* `encoder`: any other step changes the encoding context only by the table
  size changes of the notices it queued.
* `event`: the next notice is the head of the notice queue (§8.1, §8.2.3).
* `fields`: the next completed field block is the head of that queue (§4.3).
* `timer`: the timer is `settingsTimer` of the connection (§6.5.3). -/
structure Obligations {σ : Type} (e : Engine σ) : Prop where
  start : ∀ cfg, (e.start cfg).map e.view = cfg.start
  contexts : ∀ cfg s, e.start cfg = some s →
    e.decoder s = Hpack.Ctx.initial Http2.defaultHeaderTableSize ∧
    e.encoder s = Layers.encoderInitial cfg.encoderLimit
  step : ∀ cfg s input, e.Reachable cfg s →
    Submission (e.view s) input (e.step s input).1 (e.view (e.step s input).2)
  /- RFC 9113 section 3.4: the former count of 24 consumed absent input
     after a single wrong octet. Rejection consumes only available octets. -/
  magic : ∀ cfg s bs, e.Reachable cfg s → MagicRejected (e.view s) bs = true →
    e.read s bs = some (.decoderError .protocolError, min bs.length Http2.clientMagic.length)
  readMore : ∀ cfg s bs, e.Reachable cfg s → e.read s bs = none →
    MagicRejected (e.view s) bs = false ∧
      Http2.splitFrame (bs.drop (magicLength (e.view s))) = none
  /- RFC 9113 sections 4.1 and 4.2: the former early-rejection count included
     an unreceived payload. ReadWire separates header and full-frame counts. -/
  read : ∀ cfg s bs input n, e.Reachable cfg s → MagicRejected (e.view s) bs = false →
    e.read s bs = some (input, n) →
    ∃ h d ctx, ReadWire (ReceiveLimits (e.view s).engine).maxFrameSize
        (magicLength (e.view s)) bs h d n ∧
      FrameInput cfg.hpack (e.decoder s) (e.view s) h d input ctx ∧
      e.decoder (e.step s input).2 =
        (newNotices (e.view s) (e.view (e.step s input).2) input).foldl Layers.decoderAfter ctx
  decoder : ∀ cfg s input, e.Reachable cfg s → (∀ f d, input ≠ .receive f d) →
    e.decoder (e.step s input).2 =
      (newNotices (e.view s) (e.view (e.step s input).2) input).foldl Layers.decoderAfter
        (e.decoder s)
  /- RFC 7541 sections 3.2 and 4: a receive may run the HPACK instructions
     in its field block, or retain the old context when it is not decoded.
     This applies to direct typed inputs too. The former obligations left
     decoder state unconstrained whenever step was called without read. -/
  decoderReceive : ∀ cfg s f decoded, e.Reachable cfg s →
    ∃ ctx, (ctx = e.decoder s ∨ ∃ fields,
      Hpack.Decodes cfg.hpack true (e.decoder s) (Layers.blockBytes (e.view s) f) fields ctx) ∧
      e.decoder (e.step s (.receive f decoded)).2 =
        (newNotices (e.view s) (e.view (e.step s (.receive f decoded)).2)
          (.receive f decoded)).foldl Layers.decoderAfter ctx
  poll : ∀ cfg s, e.Reachable cfg s →
    Pending (e.view s) (e.encoder s) (e.poll s) (e.encoder (e.step s .drainWire).2)
  encoder : ∀ cfg s input, e.Reachable cfg s → input ≠ .drainWire →
    e.encoder (e.step s input).2 =
      (newNotices (e.view s) (e.view (e.step s input).2) input).foldl
        (Layers.encoderAfter cfg.encoderLimit)
        (e.encoder s)
  event : ∀ cfg s, e.Reachable cfg s → e.event s = (e.view s).events.head?
  fields : ∀ cfg s, e.Reachable cfg s → e.fields s = (e.view s).processFields.head?
  timer : ∀ cfg s, e.Reachable cfg s → e.timer s = settingsTimer (e.view s).engine

/-- Every run of an engine that meets the obligations, from a reachable state,
is a run of the spec: its views are joined by `Step`s. -/
theorem Obligations.run_steps {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config) :
    ∀ (s : σ) (inputs : List Input), e.Reachable cfg s →
      Steps (e.view s) inputs (e.view (e.run s inputs))
  | _, [], _ => .nil _
  | s, i :: is, hs =>
    .cons _ _ _ i is
      (let ⟨options, _, step⟩ := h.step cfg s i hs; ⟨options, step⟩)
      (Obligations.run_steps h cfg (e.step s i).2 is (.step s i hs))

/-- An engine that meets the obligations runs, from its start, as the spec does
from `Config.start`. -/
theorem Obligations.start_steps {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (hs : e.start cfg = some s) (inputs : List Input) :
    ∃ s₀, cfg.start = some s₀ ∧ Steps s₀ inputs (e.view (e.run s inputs)) := by
  have hst := h.start cfg
  rw [hs] at hst
  exact ⟨e.view s, hst.symm, h.run_steps cfg s inputs (.start s hs)⟩

/-- `poll` is `idle` exactly when the wire queue is empty, so the driver can
tell that nothing is left to write without the spec state. -/
theorem Obligations.poll_idle {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (hs : e.Reachable cfg s) : e.poll s = .idle ↔ (e.view s).wire = [] := by
  have hp := h.poll cfg s hs
  rcases hw : (e.view s).wire with _ | ⟨t, more⟩
  · simp only [Pending, hw] at hp
    simp [hp.1]
  · cases t <;> simp only [Pending, hw] at hp
    all_goals first
      | (obtain ⟨bs, hpo, -⟩ := hp; simp [hpo])
      | simp [hp.1]

/-- §6.8: `poll` is `close` exactly when the head of the wire queue closes the
transport, so the driver can tell closing from having nothing to write. -/
theorem Obligations.poll_close {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (hs : e.Reachable cfg s) :
    e.poll s = .close ↔ (e.view s).wire.head? = some .closeTransport := by
  have hp := h.poll cfg s hs
  rcases hw : (e.view s).wire with _ | ⟨t, more⟩
  · simp only [Pending, hw] at hp
    simp [hp.1]
  · cases t <;> simp only [Pending, hw] at hp
    all_goals first
      | (obtain ⟨bs, hpo, -⟩ := hp; simp [hpo])
      | simp [hp.1]

/-- §3.2 to §3.4: what `poll` gives at the start is the connection preface
`Layers.PrefaceOctets` requires: the client magic for a client, then the
SETTINGS frame `initial` queued. -/
theorem Obligations.opening_preface {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (hs : e.start cfg = some s) :
    ∃ bs, e.poll s = .octets bs ∧ Layers.PrefaceOctets (e.view s) bs := by
  have hst := h.start cfg
  rw [hs] at hst
  have hp := h.poll cfg s (.start s hs)
  simp only [Option.map_some, Config.start, initial] at hst
  split at hst
  · simp only [Option.some.injEq] at hst
    rw [hst] at hp ⊢
    simp only [Pending, TransmissionOctets] at hp
    obtain ⟨bs, hpo, hbs, -⟩ := hp
    refine ⟨_, hpo, _, [], rfl, ?_⟩
    rw [hbs, List.append_nil]
    simp [opening]
  · cases hst

end Http2Spec.Interface
