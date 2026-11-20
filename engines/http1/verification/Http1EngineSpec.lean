import Http1ProtoSpec
import Http1EngineSpec.Connection
import Http1EngineSpec.Readers
import Http1ByteStream

/-!
# HTTP/1 connection engine

## MUST and MUST NOT coverage

Rows name existing `HttpSpec` definitions. Per-message requirements are in
`Http1ProtoSpec` and the codec contracts below. TLS operations use the ordered
transport contract; authentication, resource semantics and intermediary duties
remain with the owners specified below.

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 9112 3 | Answer a diagnosed overlong request-target with 414. | `ErrorStatus`, `Move.serverRejected`, `Move.sendError`, `ErrorLive` |
| 9112 3.2, 5.1, 5.2 | Answer diagnosed invalid Host, field-name whitespace and unrepaired obs-fold with 400. | `ErrorStatus`, `Move.serverRejected`, `Move.sendError`, `ErrorLive` |
| 9112 6.1 | Close after answering a request with both Transfer-Encoding and Content-Length. | `faultyReuse`, `exchange`, `closesResponse`, `finishSending` |
| 9112 6.1 | Close after processing HTTP/1.0 Transfer-Encoding as faulty framing. | `faultyReuse`, `exchange`, `receiveResponse` |
| 9112 6.3 item 2 | A successful CONNECT hands over the connection as a tunnel and ignores length and coding fields. | `TunnelKind`, `Move.clientTunnel`, `Move.serverTunnel`, `handOver` |
| 9112 6.3 item 4 | A request without final chunked after Transfer-Encoding receives 400 and closure. | `ErrorStatus`, `ErrorCloses`, `Move.sendError` |
| 9112 6.3 item 5 | Invalid Content-Length requires request 400 and closure, or client closure and response discard. | `ErrorStatus`, `ErrorCloses`, `Move.serverRejected`, `Move.clientRejected` |
| 9112 6.3 item 6 | A truncated fixed-length message is incomplete and the connection closes. | `CanEnd`, `Move.bodyEof`, `failBody` |
| 9112 6.3 | Extra bytes after the final outstanding response cannot become a new response. | `Move.extra`, `Move.clientFinal` |
| 9112 7.1.2 | Retained trailers remain separate from headers unless their definitions permit merging. | `Move.receiveEnd`, `Move.receiveEndSelected`, `finishReceive` |
| 9112 8 | Record premature response closure, failed chunked decoding and a response the decoder stopped reading as incomplete. | `stoppedInBody`, `Move.bodyFailure`, `Move.bodyEof`, `Move.clientEof`, `failBody`, `abandonResponse` |
| 9112 9.2 | Keep requests in transmission order; associate each response with the first request without a final response. | `beginRequest`, `decoderMethod`, `Move.clientInterim`, `Move.clientFinal` |
| 9112 9.2 | With no outstanding request, data is not a valid response. | `Move.extra`, `Move.clientFinal` |
| 9112 9.3 | A client without persistence sends close on every request. | codec sender contract: `Http1Spec.RequestSendOk` |
| 9110 2.3 | Parse and process element lengths at least as long as those generated in other messages. | `SendFacts.ownLimits`, `Interface.Obligations.ownLimits`, `Interface.RequestCtxOk`, `Interface.ResponseCtxOk`; codec sender contract: `Http1Spec.SectionWithin` |
| 9110 4.2.2 | A client secures its requests for an https resource before they are communicated. | `SendFacts.secured`, `Interface.RequestCtxOk`; codec sender contract: `Http1Spec.RequestSendOk` |
| 9112 9.3 | A server without persistence sends close on every noninformational response. | codec sender contract: `Http1Spec.ResponseSendOk`; `withClose`, `startResponse` |
| 9112 9.3 | Read the full request or close after responding; read the full response before connection reuse. | `Move.serverHead`, `Move.clientFinal`, `finishReceive`, `Move.serverFinal` |
| 9112 9.3.2 | Send responses in request order. | `Move.serverInterim`, `Move.serverFinal`, `Move.sendError` |
| 9112 9.3.2 | Do not immediately pipeline retries after a failed pipeline. | `initial`, `CanPipeline`, `RetrySequence` |
| 9112 9.3.2 | (SHOULD) A client that pipelined retries the unanswered requests it may retry after the connection closes. | `MayRetry`, `Move.clientRetry`, `RetryLive`, `RetrySequence` |
| 9112 9.6 | A client sending close sends no further requests. | `beginRequest`, `CanSendRequest` |
| 9112 9.6 | That client closes after reading the corresponding final response. | `receiveResponse`, `finishReceive`, `close` |
| 9112 9.6 | A server receiving close closes after that request's final response. | `exchange`, `closesResponse`, `startResponse`, `finishSending`, `ClosureLive` |
| 9112 9.6 | That server processes no later requests. | `receiveRequest`, `CanProcess` |
| 9112 9.6 | A server sending close initiates closure after that response. | `startResponse`, `finishSending`, `ClosureLive` |
| 9112 9.6 | That server processes no later requests. | `startResponse`, `CanProcess` |
| 9112 9.6 | A client receiving close ceases sending and closes after reading that response. | `receiveResponse`, `stopBody`, `finishReceive`, `close` |
| 9112 9.7 | HTTP over TLS uses application data. | `TransportOut`, `emit`, `tlsActions`, `TlsRefines` (to be proved: `Http1SpecDone`) |
| 9112 9.8 | Clients send closure alerts before closure; servers attempt an exchange of alerts. | `TransportOut.halfClose`, `TransportOut.close`, `halfClose`, `tlsActions`, `TlsRefines` (to be proved: `Http1SpecDone`) |
| 9110 2.4 | Interpret received elements, including extensions, by their defined semantics, unless experience or configuration establishes that the sender implements them incorrectly. | Every received element is interpreted by its definition, and the permitted sender-specific exception is never taken. Codec contract: protocol `Http1Spec.Framing`, `Http1Spec.ReadBody`; connection control: `exchange`, `receiveRequest`, `receiveResponse`, `expects100`, `effectiveStatus`, `UpgradeReceived`, `Move`. The semantics of extensions come from their definitions, as parameters: `Config.extensionStatusKnown`, `ApplicationFacts`, `Interface.SendFacts`, protocol `FieldDefs` and `understood`. |
| 9110 3.3 | Do not assume requests on one connection share a user agent unless the connection is secured and specific to that agent. | No request enters the handling of another, on any connection, secured or not: `exchange_of_request_alone`, `receiveRequest_delivers`, `Interface.ResponseCtxOk.of_request_alone`. Only connection control crosses requests (order, closure): `Move`. |
| 9110 5.4 | Answer diagnosed oversized request fields with an appropriate 4xx. | `ErrorStatus`, `Move.serverRejected`, `Move.sendError`, `ErrorLive` |
| 9110 6.1 | Retain request knowledge while interpreting its response. | `Exchange`, `decoderMethod`, `Move.clientFinal` |
| 9110 7.4 | Unless the connection is from a trusted gateway, reject requests failing the target URI's scheme requirements, including https requests without a connection secured by a certificate valid for that origin. | Codec contract: protocol `Http1Spec.RequestError.misdirected` with the connection facts of `Http1Spec.Interface.DecoderConfig.connection`; `Interface.ErrorFor`, `ErrorStatus` (421), `Move.serverRejected`, `Move.sendError` |
| 9110 7.8 | Switch only to protocols offered by the client and honoring its request. | `UpgradeAllowed`, `UpgradeReceived`, `Move.serverUpgrade`, `Move.clientUpgrade` |
| 9110 7.8 | List switched protocol layers in ascending order. | codec sender contract: `Http1Spec.ResponseSendOk` |
| 9110 7.8 | Ignore Upgrade in HTTP/1.0; send 100 before 101 when Expect accompanies Upgrade. | `UpgradeAllowed`, `Move.serverInterim`, `Move.continueNow` |
| 9110 9.3.6 | CONNECT success switches immediately after the head. | `Move.clientTunnel`, `Move.serverTunnel`, `handOver` |
| 9110 10.1.1 | A waiting client sends Expect; no Expect without actual content. | `CanSendRequest`, `Move.sendEnd`, codec sender contract |
| 9110 10.1.1 | Ignore 100-continue in HTTP/1.0 requests. | `expects100`, `exchange` |
| 9110 10.1.1 | Send an immediate final response or 100 for HTTP/1.1 Expect; do not wait for content. | `exchange`, `Move.continueNow`, `Move.serverFinal`, `ContinueLive` |
| 9110 10.1.1 | After 100, send a final response once content is received and processed, unless the connection closes prematurely. | `FinalLive` |
| 9110 15.3.6 | Generate no content in a 205; frame it with a zero length, an empty chunked body or the close. | `Sending.contentAllowed`, `Move.serverFinal`, `Move.sendData` |
| 9110 15.5, 15.6 | (SHOULD) An engine-made error response carries a representation that explains the error and says whether it is temporary or permanent, except to HEAD. | `errorRepresentation`, `Move.sendError` |
| 9112 6.3 item 6 | A message the recipient stops reading by a timeout, a local close or a lost transport is incomplete. | `abandonResponse`, `Move.timeout`, `Move.applicationClose`, `Move.transportFailed` |
| 9110 15 | Interpret unrecognized valid status codes as the x00 of their class. | `effectiveStatus`, `receiveResponse`, `receiveInterim` |
| 9110 15.2 | Do not send informational responses to HTTP/1.0; accept informational responses before the final one. | `Move.serverInterim`, `Move.clientInterim` |

RFC 9112 and the connection-dependent rules of RFC 9110. Section numbers
below always include the RFC number. This is a client (user agent) or origin
server, including an origin that accepts CONNECT. A proxy's forwarding,
second connection, authentication, caching and target selection are not the
work of this endpoint. They belong to the corresponding intermediary or
application (RFC 9110 3.3, 7.3, 7.6, 9.3.6; RFC 9111).

## INTERFACE

* Below: an established reliable ordered duplex stream, optionally TLS.
  Transport output is a FIFO; halfClose and close occur AFTER preceding
  writes. Over TLS both operations send close_notify before transport
  closure, and server close attempts the closure-alert exchange. The
  transport reports EOF only after delivering all preceding data, and says
  whether closure was clean (RFC 9112 9.1, 9.5, 9.6, 9.8).
* Between stream and engine: the HTTP/1 protocol codec specified in
  protocols/http1/verification/spec/Http1ProtoSpec.lean. It supplies decoded Request
  and Response heads (content and trailers initially empty), BodyKind, content Bytes, end-of-body with trailers, and diagnosed errors. It gets
  the oldest outstanding request's method from decoderMethod when framing
  a response. It must stop at every head/body boundary until the engine
  supplies the next context, including when bytes and EOF arrive together.
  Bytes after a switch are retained for the new protocol, never discarded
  or speculatively interpreted as another HTTP message.
  Handoff transfers that same codec and its buffered stream, after queued
  HTTP writes. A server that sends an early 101 transfers its still-active
  HTTP request-body context too: the adapter must finish that HTTP body
  before treating subsequent incoming bytes as the new protocol. The new
  protocol still owes the original request's response (RFC 9110 7.8).
* Above: request/response heads, content, finish with trailers, processing
  notifications, optional decisions about an early final response, and
  connection closure. User outputs are a FIFO. Numbers identifying local
  exchanges are local handles, never wire fields (RFC 9112 9.2).
  Actual resource execution uses process/processed; merely parsing or
  delivering a head is not processing. A final response ends that request's
  processing. This distinguishes safe parallel execution from pipelined I/O.
* Request, Response, Version, Target, Authority, AbsUri, Field, TransferCoding
  and BodyKind import the corresponding Http1Spec types. Body input/output is
  a streaming projection of Request.content/Response.content and their trailers.
* Codec contract: incoming heads and bodies satisfy RecvRequestHead, RecvResponse, Framing and ReadBody for their current context, or yield the
  applicable RequestError/FramingError instead. In particular the codec
  enforces Host, target forms, limits, exact numeral conversion, chunking, field syntax and all allowed repairs. Content is the actual ordered
  content after removing final chunked, with other transfer codings retained.
  A chunked end is emitted only after the last chunk AND the complete
  trailer section. Limits are fixed for the connection and support at least
  8000-octet request lines. Errors cannot be invented for valid in-limit
  messages. An engine must consume every codec event as described here.
  EOF follows all complete body-end events, even when no further octets were
  needed to detect the boundary. TLS errors cannot revoke completed messages.
* Codec sender contract: a writeRequest/writeResponse plus its following
  data and finish satisfy RequestSendOk/ResponseSendOk and the SHOULD-level
  sender rules in the protocol spec. Sender context is supplied from this
  state, not chosen to excuse a violation: peer version, original request, chosen body kind, actual content size when known, representation lengths
  for HEAD/304, acceptable transfer codings from TE, and trailers. This
  includes Host identity even for origin-form, valid fields with no reserved
  Close field, Connection options for connection-specific fields and no
  end-to-end options, Content-Length/Transfer-Encoding exclusivity, no 1xx
  to HTTP/1.0, no forbidden framing fields on 1xx/204/CONNECT success, chunked exactly once and final where required, TE weights and no chunked
  in TE, Upgrade in Connection, and trailer restrictions. Invalid application
  messages are rejected by that codec before submission; invalid-command
  handling has no wire effect. Per-message grammar is intentionally not
  duplicated in this engine (RFC 9112 2-7; RFC 9110 2.2, 5, 6.5, 7.2, 7.6.1, 7.8, 8.6, 10.1.1, 10.1.4, 15).

The boundary is not permission to pass arbitrary framing flags: incoming
BodyKind must be the protocol Framing result for the actual head and oldest
method. Outgoing BodyKind describes the codec's validated SendBody plan.
For example, invalid Content-Length cannot become a length, requests cannot
be close-delimited, HEAD/1xx/204/304 have no body, and CONNECT switches only
at the successful response boundary. RFC 9112 6.3 precedence is the codec's
job; connection consequences of that result are the engine's job.

MUST and MUST NOT are premises or fixed results. SHOULD is required here.
MAY and unspecified policies remain choices: pipelining, HTTP/1.0 keep-alive,
early responses with drain or closure, Upgrade, timeout durations or no idle
timeout, waiting for 100 or sending immediately, selective trailer retention,
and arbitrary application closure. Ticks advance milliseconds; no wall clock
or network I/O occurs here. Internal drive steps service already-enabled
obligations, never wait for request content before sending a required 100.

RFC 9112 3.3 URI reconstruction and RFC 9110 resource semantics, Date, content
negotiation and representation metadata need the application. The engine
delivers the protocol Request.hostInfo (absolute-form overrides Host) without
rewriting it. The application supplies real resource facts for Upgrade and
retry safety; a Boolean invented by an implementation is not such a fact.
Connection establishment and concurrency across connections are the owner's
job (RFC 9112 9.1, 9.4). Recovery below states the rules that owner must carry
across connections. TLS initiation and alerts are the TLS engine's job;
HTTP data goes only in TLS application data (RFC 9112 9.7-9.8). Media types
message/http and application/http are content, not connection framing
(RFC 9112 10). Registration procedures in RFC 9112 7.3 and RFC 9110 16 apply
to specification authors, not this endpoint.
-/

namespace HttpSpec

set_option autoImplicit false

/-! ## Protocol values, without wire grammar -/

abbrev Bytes := Http1Spec.Bytes
abbrev bytes := Http1Spec.str

abbrev Version := Http1Spec.Version
abbrev Authority := Http1Spec.Authority
abbrev AbsUri := Http1Spec.AbsUri
abbrev Target := Http1Spec.Target
abbrev Field := Http1Spec.Field
abbrev TransferCoding := Http1Spec.TransferCoding
abbrev BodyKind := Http1Spec.BodyKind
abbrev Request := Http1Spec.Request
abbrev Response := Http1Spec.Response

/-! ## Connection-relevant field semantics -/

abbrev lower := Http1Spec.lowerByte
abbrev ci := Http1Spec.ciEq

/-- RFC 9110 5.2-5.3: all field lines, in order. -/
def valuesOf (fs : List Field) (name : String) : List Bytes :=
  (fs.filter (fun f => ci f.name (bytes name))).map (·.value)

def present (fs : List Field) (name : String) : Bool := !(valuesOf fs name).isEmpty

/-- RFC 9110 5.6.3: OWS has no semantic content at the ends of a member. -/
def trim (v : Bytes) : Bytes :=
  ((v.dropWhile (fun x => x == 32 || x == 9)).reverse.dropWhile
    (fun x => x == 32 || x == 9)).reverse

/-- RFC 9110 5.6.1, 5.6.4: separate list members only outside quoted strings.
This interprets already-delimited field values; it is not a wire parser. -/
def membersAux : Bool → Bool → Bytes → Bytes → List Bytes
  | _, _, acc, [] => [trim acc.reverse]
  | quoted, escaped, acc, x :: xs =>
    if quoted then
      if escaped then membersAux true false (x :: acc) xs
      else if x == 92 then membersAux true true (x :: acc) xs
      else if x == 34 then membersAux false false (x :: acc) xs
      else membersAux true false (x :: acc) xs
    else if x == 44 then trim acc.reverse :: membersAux false false [] xs
    else membersAux (x == 34) false (x :: acc) xs

def members (fs : List Field) (name : String) : List Bytes :=
  ((valuesOf fs name).flatMap (membersAux false false [])).filter (· != [])

/-- RFC 9110 7.6.1: Connection options are case-insensitive tokens. This is the
protocol spec's reader, `Http1Spec.hasConnectionOption`: the combined value of
the Connection lines, read as `#connection-option` (RFC 9110 5.2, 5.3, 5.6.1).
A value that is not such a list has no options. The engine had its own reader
(a split of each line at its commas), which read "keep-alive" out of a value
the grammar rejects and so kept an HTTP/1.0 connection the protocol spec
closes (RFC 9112 9.3; `Http1SpecDone.RefinesReaders`). -/
def option (fs : List Field) (name : String) : Bool :=
  decide (Http1Spec.hasConnectionOption fs (bytes name))

/-- RFC 9110 10.1.1: 100-continue has no parameters. This is the protocol
spec's reader, `Http1Spec.hasExpect100`: the combined value of the Expect lines,
read as `#expectation`. The engine's own reader split each line by itself, so
it missed a "100-continue" after a quoted string that two lines share. -/
def expects100 (r : Request) : Bool := decide (Http1Spec.hasExpect100 r.headers)

/-- RFC 9110 7.8: protocol-name comparison ignores case; version is exact. -/
def sameProtocol (a b : Bytes) : Bool :=
  let an := a.takeWhile (· != 47)
  let bn := b.takeWhile (· != 47)
  ci an bn && a.drop an.length == b.drop bn.length

/-- RFC 9110 15: invalid codes are processed as 500. Known extensions may
be added by the application, but all codes defined in RFC 9110 stay known. -/
def effectiveStatus (extensionKnown : Nat → Bool) (s : Nat) : Nat :=
  if s < 100 || 599 < s then 500
  else if [100, 101, 200, 201, 202, 203, 204, 205, 206, 300, 301, 302, 303,
      304, 305, 306, 307, 308, 400, 401, 402, 403, 404, 405, 406, 407,
      408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 421, 422,
      426, 500, 501, 502, 503, 504, 505].contains s || extensionKnown s then s
  else s / 100 * 100

/-- RFC 9110 15.2: informational responses do not consume the request. -/
def informational (s : Nat) : Bool := 100 ≤ s && s < 200

/-- RFC 9110 9.3.6: every successful CONNECT switches connection behavior.
RFC 9112 6.3 item 1 still gives 204 no HTTP message body; tunnel octets are
not an HTTP message body. The two rules are therefore applied separately. -/
def connectSuccess (request : Request) (status : Nat) : Bool :=
  request.method == bytes "CONNECT" && 200 ≤ status && status < 300

/-- RFC 9112 6.3 items 1-2: the framing result supplied by the codec for
a successful CONNECT, including the no-HTTP-body case of 204. -/
def TunnelKind (status : Nat) (kind : BodyKind) : Prop :=
  200 ≤ status ∧ status < 300 ∧ kind = .tunnel

/-- RFC 9112 6.3: these kinds have no ordinary content. -/
def emptyBody : BodyKind → Bool
  | .none | .length 0 => true
  | _ => false

def closeDelimited : BodyKind → Bool
  | .untilClose _ | .untilCloseOpaque => true
  | _ => false

/-- RFC 9112 6.1: even a processed HTTP/1.0 Transfer-Encoding or a request
with both framing fields forbids further reuse. Derived from actual fields. -/
def faultyReuse (v : Version) (fs : List Field) (request : Bool) : Bool :=
  present fs "transfer-encoding" &&
    (v.minor == 0 || (request && present fs "content-length"))

/-- RFC 9112 9.3: choice exists only for HTTP/1.0 with keep-alive. -/
def Persists (v : Version) (fs : List Field) (keep : Bool) : Prop :=
  if option fs "close" then keep = false
  else if v.atLeast11 then keep = true
  else if v.major = 1 ∧ v.minor = 0 ∧ option fs "keep-alive" = true then True
  else keep = false

/-! ## Time, errors, and local exchanges -/

/-- Local capacity, fixed before establishing HTTP: how many descriptors the
engine holds (pending exchanges, queued application events, queued transport
commands) and how many content octets its two queues hold (`UserOut.octets`,
`TransportOut.octets`, `QueueFits`). RFC 9112 9.5 permits flow control under
temporary overload; it does not permit inventing a syntax error when an output
queue is full. The old interface had no admission rule and required every
pipelined head to grow these queues, and its limits counted descriptors only,
so one content event could hold any number of octets
(`Http1Satisfiable.Octets`: `descriptor_only_holds_any_octets`).

The room conditions are what a usable configuration needs, so that an engine
with empty queues and a free pending slot takes every head the lower layer can
give, and some piece of any content (`Http1Satisfiable.Octets`: `head_room`,
`content_cut_has_room`):

* `pendingRoom`: one exchange.
* `userRoom`: a head queues at most six application events (`head_room_of`).
  Six are reached: a client that is still sending a body gets a closing final
  417 with no content (`stoppedBody`, `responseHead`, `repeatWithoutExpect`,
  `endMessage`, `recovery`, `closed`; RFC 9112 9.5, 9.6; RFC 9110 10.1.1;
  `closing_417_queues_six`). The old bound, `pending + 4`, let `pending = 1`
  and `user = 5`, and with it that 417 never fit, also in an empty queue. The
  `pending` term is for the end of the stream under a client's pipeline, which
  queues one error for each pending exchange, the recovery record and the
  closure (`Move.clientEof`; RFC 9112 8, 9.3.1).
* `transportRoom`: a closing write sequence: an error response's head, its
  representation, its end, the half-close and the close (`Move.sendError`).
* `userOctetsRoom`: one octet of content, the smallest piece `CanTakeData`
  takes.
* `transportOctetsRoom`: the representation of an engine-made error response,
  at most 256 octets (`ErrorRepresentationFits`). -/
structure QueueLimits where
  pending : Nat
  user : Nat
  transport : Nat
  /-- Content octets held in the application queue. -/
  userOctets : Nat
  /-- Content octets held in the transport queue. -/
  transportOctets : Nat
  pendingRoom : 1 ≤ pending
  userRoom : pending + 5 ≤ user
  transportRoom : 5 ≤ transport
  userOctetsRoom : 1 ≤ userOctets
  transportOctetsRoom : 256 ≤ transportOctets

instance : Inhabited QueueLimits where
  default := ⟨64, 128, 128, 65536, 65536, by decide, by decide, by decide, by decide, by decide⟩

/-- RFC 9110 5.6.7, 6.6.1: a UTC service returns a semantically valid date,
not arbitrary rendered bytes. The old byte-valued service could supply an
unrenderable Date, leaving a mandatory generated error without a sender
context. Actual UTC accuracy remains the clock provider's responsibility. -/
structure ClockReading where
  date : Http1Spec.HttpDate
  valid : date.Valid

/-- RFC 9112 9.5: idle timeout existence and duration are unrestricted.
RFC 9110 10.1.1: waiting for 100 has a finite deadline, including zero. -/
structure Config where
  queues : QueueLimits := default
  idleTimeout : Option Nat := none
  continueWait : Nat := 1000
  peerKnown11 : Bool := false
  extensionStatusKnown : Nat → Bool := fun _ => false
  /-- RFC 9110 6.6.1: real UTC service supplied by the owner. none means
  the origin lacks a clock, not permission to suppress an available Date. -/
  dateAt : Nat → Option ClockReading := fun _ => none

/-- RFC 9110 5.6.7, 6.6.1: generated dates use IMF-fixdate, and a server
without a clock generates none. Rendering occurs here rather than trusting
an unchecked service string. -/
def Config.dateFields (cfg : Config) (now : Nat) : List Field :=
  match cfg.dateAt now with
  | some utc => [⟨bytes "Date", utc.date.renderImf⟩]
  | none => []

/-- RFC 9112 2.2-8: diagnoses from the protocol codec, not application
choices. redirect includes the correctly encoded target, not an arbitrary
Location. badTargetPort is RFC 9110 9.3.6. -/
inductive Error where
  | malformed | badHost | badTargetPort | invalidLength | nonfinalChunked
  | bothFraming | oldTransferEncoding | repeatedLength | codingParameters
  | unknownCoding | repeatedChunked | methodTooLong | targetTooLong
  | fieldsTooLarge | extensionsTooLarge | contentTooLarge | brokenChunked
  | unsupportedVersion | incomplete | unsolicited | invalidSwitch
  | lengthRequired | expectationFailed | misdirected
  | redirect (location : Bytes)
  deriving DecidableEq, Repr

/-- RFC 9112 2.2, 3, 3.2, 5.1-5.2, 6.1, 6.3, 7.1.1, 8 and RFC 9110
5.4, 9.3.6, 15.5.14, 15.6.6. Protocol RequestError determines applicability;
this relation determines which status the engine may place in the FIFO. -/
def ErrorStatus : Error → Nat → Prop
  | .lengthRequired, s => s = 411
  | .expectationFailed, s => s = 417
  | .methodTooLong, s | .unknownCoding, s => s = 501
  | .targetTooLong, s => s = 414
  | .fieldsTooLarge, s | .extensionsTooLarge, s => 400 ≤ s ∧ s < 500
  | .contentTooLarge, s => s = 413
  | .unsupportedVersion, s => s = 400 ∨ s = 505
  | .misdirected, s => s = 421
  | .redirect _, s => s = 301
  | _, s => s = 400

/-- RFC 9112 2.2, 6.1, 6.3: faulty framing and unrepairable syntax cannot
leave a reusable stream. Other rejections may drain a reliably framed body. -/
def ErrorCloses : Error → Bool
  | .malformed | .invalidLength | .repeatedLength | .nonfinalChunked | .bothFraming
  | .oldTransferEncoding | .brokenChunked | .repeatedChunked => true
  | _ => false

/-- RFC 9110 15.5, 15.6: "Except when responding to a HEAD request, the server
SHOULD send a representation containing an explanation of the error situation,
and whether it is a temporary or permanent condition." What the engine says
for each diagnosis. RFC 9110 15.6.6 for an unsupported version: "describes why
that version is not supported and what other protocols are supported by that
server". -/
def errorExplanation : Error → String
  | .malformed => "The request is not a valid HTTP/1.1 message."
  | .badHost => "The request has no valid Host or target host."
  | .badTargetPort => "The CONNECT target has no valid port."
  | .invalidLength => "The Content-Length of the request is not valid."
  | .nonfinalChunked => "The Transfer-Encoding of the request does not end in chunked."
  | .bothFraming => "The request has both Content-Length and Transfer-Encoding."
  | .oldTransferEncoding => "The HTTP/1.0 request has a Transfer-Encoding."
  | .repeatedLength => "The Content-Length of the request is a repeated list."
  | .codingParameters => "A transfer coding of the request has parameters it does not define."
  | .unknownCoding => "The request uses a transfer coding this server does not implement."
  | .repeatedChunked => "The request applies the chunked coding more than once."
  | .methodTooLong => "The request method is longer than any this server implements."
  | .targetTooLong => "The request target is longer than this server reads."
  | .fieldsTooLarge => "The fields of the request are larger than this server reads."
  | .extensionsTooLarge => "The chunk extensions of the request are longer than this server reads."
  | .contentTooLarge => "The content of the request is larger than this server takes."
  | .brokenChunked => "The chunked body of the request is not valid."
  | .unsupportedVersion =>
    "The request uses an HTTP major version this connection does not carry. This server supports HTTP/1.1 and HTTP/1.0 here."
  | .incomplete => "The request ended before it was complete."
  | .unsolicited => "The message was not asked for."
  | .invalidSwitch => "The protocol switch does not match the request."
  | .lengthRequired => "The request needs a Content-Length."
  | .expectationFailed => "The request has an expectation this server does not meet."
  | .misdirected => "This connection is not secured for the origin of the request target."
  | .redirect _ => "The request target is not properly encoded. The Location field has it encoded."

/-- RFC 9110 15.5: only a request cut short by the stream can succeed when sent
again as it is; every other diagnosis is of the request itself or of this
server's fixed limits. -/
def errorTemporary : Error → Bool
  | .incomplete => true
  | _ => false

/-- The representation an engine-made error response carries (text/plain): the
explanation, then whether the condition is temporary or permanent. -/
def errorRepresentation (reason : Error) : Bytes :=
  bytes (errorExplanation reason ++
    (if errorTemporary reason then " This is temporary: the request can be sent again.\n"
     else " This is permanent: the same request will be refused again.\n"))

/-- Every representation fits the transport queue's octet room
(`QueueLimits.transportOctetsRoom`). To be proved with the memory bound. -/
def ErrorRepresentationFits : Prop := ∀ reason : Error, (errorRepresentation reason).length ≤ 256

/-- RFC 9112 9.3.2: parsing a pipeline is distinct from processing it. -/
inductive Work where
  | waiting | running | finished
  deriving DecidableEq, Repr

/-- RFC 9112 9.2, 9.3, RFC 9110 10.1.1: retain the request head until a
final response starts. Content passes through the output queues; replayable
content belongs to the owner's source, not to connection history. -/
structure Exchange where
  number : Nat
  request : Request
  body : BodyKind
  persistent : Bool
  mustClose : Bool
  received : Bool
  work : Work := .waiting
  continueDue : Bool := false
  sent100 : Bool := false
  automaticRetry : Bool := false
  error : Option (Error × Nat) := none
  deriving DecidableEq, Repr

/-- RFC 9112 6.3, 8: active reception remains attached to its exchange even
after an early final response removes that exchange from the pending queue. -/
structure Receiving where
  exchange : Exchange
  kind : BodyKind
  count : Nat := 0
  closeAfter : Bool := false
  response : Option Response := none
  discardContent : Bool := false
  deriving DecidableEq, Repr

/-- RFC 9112 9.5-9.6 and RFC 9110 7.8: both directions have independent
progress. paused retains bytes pending an Upgrade or CONNECT decision. -/
inductive ReadState where
  | head | body (r : Receiving) | paused | discard | ended
  deriving DecidableEq, Repr

/-- RFC 9112 6.3, 9.5: an outgoing message can overlap reception. waiting
is advisory to the body producer; sending immediately is always permitted. -/
structure Sending where
  exchange : Exchange
  kind : BodyKind
  count : Nat := 0
  closing : Bool := false
  waiting : Option Nat := none
  finalResponse : Bool := false
  /-- RFC 9110 15.3.6: 205 cannot carry content, even with body framing. Its
  body is chunked and ends with no content, or runs to the close; a nonzero
  fixed length is not started (`Move.serverFinal`). -/
  contentAllowed : Bool := true
  deriving DecidableEq, Repr

inductive WriteState where
  | ready | body (w : Sending) | ended
  deriving DecidableEq, Repr

/-- RFC 9110 7.8, 9.3.6: transfer ownership including any still-framed
request content; the upgraded protocol must honor the original semantics. -/
inductive Handoff where
  | upgrade (protocols : List Bytes) (request : Request)
  | tunnel (request : Request)
  deriving DecidableEq, Repr

/-- RFC 9112 9.3.1-9.3.2 and RFC 9110 9.2.2: enough history for the
connection owner to recover without replaying a known final response. -/
structure Recovery where
  unanswered : List Exchange
  wasPipelined : Bool
  failedPipeline : Bool
  explicitlyClosed : Bool
  deriving DecidableEq, Repr

/-- RFC 9112 2-9: these commands go to the protocol codec/transport in order.
No data length stands in place of actual content bytes. -/
inductive TransportOut where
  | writeRequest (r : Request) (kind : BodyKind)
  | writeResponse (r : Response) (kind : BodyKind)
  | data (content : Bytes)
  | finish (trailers : List Field)
  | halfClose | close
  deriving DecidableEq, Repr

/-- RFC 9112 8-9 and RFC 9110 15: applications see raw and effective status,
and always know when a response is incomplete or a connection is lost. -/
inductive UserOut where
  | requestHead (number : Nat) (r : Request)
  | responseHead (number : Nat) (r : Response) (effective : Nat)
  | interim (number : Nat) (r : Response) (effective : Nat)
  | content (number : Nat) (data : Bytes)
  | endMessage (number : Nat) (trailers : List Field)
  | error (number : Nat) (reason : Error)
  | bodyMayProceed (number : Nat)
  | stoppedBody (number : Nat)
  /-- RFC 9112 6.3: surplus bytes may be inspected as possible excess
  content of the previous message, never as a separate response. -/
  | extraData (data : Bytes)
  | handedOff (h : Handoff) (reading : ReadState) (writing : WriteState)
  | recovery (r : Recovery)
  | repeatWithoutExpect (number : Nat) (original : Request)
  | closed
  deriving DecidableEq, Repr

/-- RFC 9112 9: one established connection. A close barrier stops new
processing immediately, while previously owed responses remain ordered. -/
structure State where
  server : Bool
  read : ReadState := .head
  write : WriteState := .ready
  pending : List Exchange := []
  nextNumber : Nat := 0
  stopRequests : Bool := false
  /-- Receiving close still allows its own and earlier requests to be
  processed; sending close stops all new processing (RFC 9112 9.6). -/
  processLimit : Option Nat := none
  stopProcessing : Bool := false
  peer11 : Bool := false
  peerEnded : Bool := false
  live : Bool := true
  handoff : Option Handoff := none
  pendingHandoff : Option Handoff := none
  now : Nat := 0
  lastActivity : Nat := 0
  transport : List TransportOut := []
  user : List UserOut := []
  /-- Recovery from a failed pipeline: wait for the first final response
  before pipelining again (RFC 9112 9.3.2). -/
  recoveryGate : Bool := false
  sourceRecovery : Option Recovery := none
  /-- RFC 9112 8: incomplete responses whose request left pending when
  their final status arrived. -/
  abandoned : List Exchange := []
  lastCompleteClosed : Bool := false
  /-- Whether this connection has ever pipelined (RFC 9112 9.3.2). -/
  pipelined : Bool := false
  deriving DecidableEq, Repr

/-- The content octets a queued application event holds: received content, and
the surplus octets a client may inspect (RFC 9112 6.3). Heads, trailer sections
and the other events count as descriptors, not octets: the decoder bounds each
(see `QueueFits`). -/
def UserOut.octets : UserOut → Nat
  | .content _ data => data.length
  | .extraData data => data.length
  | _ => 0

/-- The content octets a queued transport command holds: content the
application submitted. Heads and trailer sections count as descriptors. -/
def TransportOut.octets : TransportOut → Nat
  | .data content => content.length
  | _ => 0

/-- Content octets held in the application queue. -/
def State.userOctets (s : State) : Nat := (s.user.map UserOut.octets).sum

/-- Content octets held in the transport queue. -/
def State.transportOctets (s : State) : Nat := (s.transport.map TransportOut.octets).sum

/-- The state fits its configured capacity: the descriptor counts, and the
content octets held in each queue. RFC 9112 9.5: queues do not grow merely
because the peer keeps presenting another legal message, or more content.

Everything in `State` that holds octets or lists, who can make it grow, and
what bounds it (the owner's rule: bound what an untrusted peer can grow, at the
protocol's own refusals; our own side gets busy; configuration is unlimited):

| Field | Holds | Grown by | Bound |
| --- | --- | --- | --- |
| `pending` | one `Exchange` per unanswered request: its head, and its trailer fields once received | server: the peer; client: the application | count: `queues.pending` (the peer's next head stays below; the application gets busy). Each head and trailer section: the decoder (`Http1Spec.Limits`, RFC 9112 3; RFC 9110 5.4). No content: `Move.receiveData` passes content on and keeps none. |
| `user` | application events | the peer's messages, and the engine's own notices | count: `queues.user`. Content octets (`content`, `extraData`): `queues.userOctets`. Heads and trailer sections in events: the decoder, as above. A `recovery` event lists a client's own requests, at most `pending + 2`. |
| `transport` | transport commands | the application; the engine's 100 and error responses, one per request | count: `queues.transport`. Content octets (`data`): `queues.transportOctets`. Heads and trailers: the application's own. |
| `read` (`Receiving`) | one exchange; on a client the response head being read | the peer | one message; its head: the decoder. `count` is a number. |
| `write` (`Sending`) | one exchange | the application | one message. |
| `handoff`, `pendingHandoff` | one request head and the selected protocols | one exchange | one each; the protocols are members of one head's Upgrade field. |
| `abandoned` | a client's own request whose response it stopped reading | the application's local close, never the peer | the application's own request heads. `abandonResponse` adds an exchange only while a response body is being read, and the local close that calls it ends reading. No count is proved here. |
| `sourceRecovery` | the owner's recovery record | configuration at construction | only shrinks (`Move.clientRetry`). |
| `Exchange.error` | a diagnosis; `redirect` carries a Location | the decoder | no decoder event maps to `redirect` (`Interface.ErrorFor`). A rejected head keeps only its method, which the decoder bounds. |
| the counters and flags | numbers and Booleans | | no octets. |

So the octets a peer makes the engine hold are: content in `user`, bounded by
`queues.userOctets`; and heads and trailer sections, one for each pending
exchange and each queued event, and one each in `read`, `write` and the
handoff, each bounded by the decoder. For a request that is the decoder's
`Http1Spec.Limits`. For a response the decoder has RFC 9112 9.5 (close) and
RFC 9110 5.4 (discard or truncate field lines it will not process). -/
def QueueFits (cfg : Config) (s : State) : Prop :=
  s.pending.length ≤ cfg.queues.pending ∧ s.user.length ≤ cfg.queues.user ∧
    s.transport.length ≤ cfg.queues.transport ∧
    s.userOctets ≤ cfg.queues.userOctets ∧ s.transportOctets ≤ cfg.queues.transportOctets

/-- RFC 9112 9.1: construction after establishment; recoveryGate comes only
from Recovery.failedPipeline, not an application-selected bypass. -/
def initial (server : Bool) (recovery : Option Recovery := none) : State :=
  { server, recoveryGate := recovery.any (·.failedPipeline), sourceRecovery := recovery }

/-- RFC 9112 9.2: response decoder context is the first unanswered method. -/
def decoderMethod (s : State) : Option Bytes :=
  if s.server then none else s.pending.head?.map (·.request.method)

/-- RFC 9112 9.2: update only the exchange named by body/processing state. -/
def update (s : State) (n : Nat) (f : Exchange → Exchange) : State :=
  { s with pending := s.pending.map (fun e => if e.number = n then f e else e) }

/-- Queuing is lossless and preserves order (RFC 9112 9). -/
def emit (s : State) (wire : List TransportOut := []) (user : List UserOut := []) : State :=
  { s with transport := s.transport ++ wire, user := s.user ++ user }

/-- RFC 9112 9.5: activity is transport activity, including writes to its FIFO. -/
def active (s : State) : State := { s with lastActivity := s.now }

/-- RFC 9112 9.5-9.6: on client cancellation, bytes that the transport
has already taken cannot be recalled; unsent HTTP writes are canceled. -/
def cancelRequests (s : State) : State :=
  { s with transport := s.transport.filter (fun out => match out with
    | .writeRequest _ _ | .data _ | .finish _ => false
    | _ => true) }

/-- RFC 9112 9.6: retain already queued writes before transport closure.
Every unanswered client exchange is exposed to the owner for recovery. -/
def close (s : State) : State :=
  let s := if s.server then s else cancelRequests s
  let current := if s.server then [] else match s.read with
    | .body rd => [rd.exchange]
    | _ => []
  let recovery := if s.server then [] else
    [UserOut.recovery {
      unanswered := s.abandoned ++ current ++ s.pending
      wasPipelined := s.pipelined
      failedPipeline := s.pipelined && !s.lastCompleteClosed
      explicitlyClosed := s.lastCompleteClosed }]
  emit { s with live := false, read := .ended, write := .ended, pending := [], stopRequests := true }
    [.close] (recovery ++ [.closed])

/-- RFC 9112 9.6: initiate graceful closure, then keep draining peer bytes.
This also blocks processing already parsed later requests immediately. -/
def halfClose (s : State) : State :=
  emit { s with write := .ended, read := if s.peerEnded then .ended else .discard, stopRequests := true, stopProcessing := true }
    (if s.write == .ended then [] else [.halfClose])

/-- RFC 9112 9.6: graceful closure may finish after peer EOF or after the
transport confirms delivery of all final-response data to the peer. -/
def finishClosure (s : State) : State :=
  if s.peerEnded && s.write == .ended then close s else s

/-! ## Request admission and body accounting -/

/-- RFC 9110 9.2.1: the safe methods defined by that RFC. An extension's
semantics belongs to its defining specification and application. -/
def safe (m : Bytes) : Bool :=
  [bytes "GET", bytes "HEAD", bytes "OPTIONS", bytes "TRACE"].contains m

/-- RFC 9110 9.2.2: standard idempotent methods. -/
def idempotent (m : Bytes) : Bool := safe m || m == bytes "PUT" || m == bytes "DELETE"

/-- RFC 9112 9.3.2: application-proved extension safety can justify the
optional wider policies. The knowledge is about the actual request's
semantics, never an unconstrained wire or parser flag. -/
structure ApplicationFacts where
  safeRequest : Request → Prop
  idempotentRequest : Request → Prop
  partialFailureRecovery : List Request → Prop
  notApplied : Exchange → Prop
  upgradeHonors : Request → List Bytes → Prop

/-- RFC 9112 9.3.2: standard method classification cannot be weakened by
application facts; extra safe methods must have safe semantics. -/
def SafeRequest (facts : ApplicationFacts) (r : Request) : Prop :=
  safe r.method = true ∨
    (¬ [bytes "POST", bytes "PUT", bytes "DELETE", bytes "CONNECT"].contains r.method = true ∧
      facts.safeRequest r)

def IdempotentRequest (facts : ApplicationFacts) (r : Request) : Prop :=
  idempotent r.method = true ∨ facts.idempotentRequest r

def CanPipeline (facts : ApplicationFacts) (s : State) : Prop :=
  (s.recoveryGate = true → s.pending = []) ∧
  ((∀ e ∈ s.pending, IdempotentRequest facts e.request) ∨
    facts.partialFailureRecovery (s.pending.map (·.request)))

/-- RFC 9112 9.3.2: overlap only safe processing; replies still use the FIFO. -/
def CanProcess (facts : ApplicationFacts) (s : State) (e : Exchange) : Prop :=
  s.stopProcessing = false ∧ (∀ limit, s.processLimit = some limit → e.number ≤ limit) ∧
  e.work = .waiting ∧ e.error = none ∧
  (∀ earlier ∈ s.pending, earlier.number < e.number →
    earlier.work = .finished ∨
      (SafeRequest facts earlier.request ∧ SafeRequest facts e.request)) ∧
  (∀ other ∈ s.pending, other.work = .running →
    SafeRequest facts other.request ∧ SafeRequest facts e.request)

/-- RFC 9112 6.3: content events cannot cross a fixed boundary or occur
for a head-only message. Chunk validation belongs to the protocol codec. -/
def CanTakeData (kind : BodyKind) (count size : Nat) : Prop :=
  0 < size ∧ match kind with
  | .length n => count + size ≤ n
  | .chunked _ | .untilClose _ | .untilCloseOpaque => True
  | _ => False

/-- RFC 9112 6.3, 7.1.2: fixed messages have exactly their length and no
trailers; chunked end means its final trailer section was fully decoded. -/
def CanEnd (kind : BodyKind) (count : Nat) (trailers : List Field) : Prop :=
  match kind with
  | .length n => count = n ∧ trailers = []
  | .none => count = 0 ∧ trailers = []
  | .chunked _ => True
  | _ => False

/-- RFC 9112 9.3, 9.6: framing and the request determine reuse. -/
def exchange (s : State) (r : Request) (kind : BodyKind) (persist : Bool) : Exchange :=
  { number := s.nextNumber
    request := r
    body := kind
    persistent := persist
    mustClose := faultyReuse r.version r.headers true || !persist
    received := emptyBody kind
    continueDue := r.version.atLeast11 && expects100 r && !emptyBody kind }

/-- RFC 9112 3.2, 6.3, 8: a rejection without a recoverable head retains
only the actual method needed to frame its error response. The synthetic
request below is never delivered, processed, or sent as a request. -/
def rejectedExchange (s : State) (method : Bytes) (reason : Error) (status : Nat) : Exchange :=
  { number := s.nextNumber
    request := {
      method, target := .asterisk, version := ⟨1, 1⟩, headers := []
      content := [], codings := [], trailers := [], hostInfo := none }
    body := .none
    persistent := false
    mustClose := true
    received := true
    error := some (reason, status) }

/-- RFC 9110 9.3.6: do not parse a possible tunnel as another request. An
Upgrade offer may be ignored, so ordinary subsequent requests remain legal. -/
def afterRequest (e : Exchange) : ReadState :=
  if e.mustClose || option e.request.headers "close" then .discard
  else if e.request.method == bytes "CONNECT" then .paused else .head

/-- RFC 9112 9.3: read the whole request before reusing its bytes. -/
def receiveRequest (s : State) (r : Request) (kind : BodyKind) (persist : Bool) : State :=
  let e := exchange s r kind persist
  emit (active { s with
    pending := s.pending ++ [e]
    nextNumber := s.nextNumber + 1
    peer11 := s.peer11 || r.version.atLeast11
    read := if emptyBody kind then afterRequest e else .body { exchange := e, kind }
    processLimit := if e.mustClose || option r.headers "close" then some e.number else s.processLimit
    stopRequests := s.stopRequests || e.mustClose || option r.headers "close" }) []
    ([.requestHead e.number r] ++ if emptyBody kind then [.endMessage e.number []] else [])

/-- RFC 9110 3.3: "a server MUST NOT assume that two requests on the same
connection are from the same user agent unless the connection is secured and
specific to that agent." What the engine records for a request is a function of
that request, its framing and its local number: no field, target or credential
of another request on the connection enters, on any connection. Two states that
differ in every earlier request record the same exchange. -/
theorem exchange_of_request_alone (s t : State) (r : Request) (kind : BodyKind) (persist : Bool)
    (number : s.nextNumber = t.nextNumber) : exchange s r kind persist = exchange t r kind persist := by
  simp [exchange, number]

/-- RFC 9110 3.3: what the application is told about a received request is that
request and its local number, whatever requests came before it. -/
theorem receiveRequest_delivers (s : State) (r : Request) (kind : BodyKind) (persist : Bool) :
    (receiveRequest s r kind persist).user = s.user ++
      ([.requestHead s.nextNumber r] ++
        if emptyBody kind then [.endMessage s.nextNumber []] else []) := by
  simp [receiveRequest, emit, active, exchange]

/-- RFC 9112 9.6: adding close preserves all other connection options. -/
def withClose (r : Response) : Response :=
  if option r.headers "close" then r
  else { r with headers := r.headers ++ [⟨bytes "Connection", bytes "close"⟩] }

/-- RFC 9112 6.1, 9.3, 9.6: closure obligation is fixed before the body. -/
def closesResponse (e : Exchange) (r : Response) (kind : BodyKind) : Bool :=
  e.mustClose || option e.request.headers "close" || option r.headers "close" ||
    closeDelimited kind || faultyReuse r.version r.headers false

/-- RFC 9110 7.8: selected protocols were offered (case-insensitive names,
exact versions). Layer order and honoring semantics belong to the actual
new protocol, captured by upgradeHonors, not a freely supplied success bit. -/
def UpgradeAllowed (facts : ApplicationFacts) (e : Exchange) (r : Response) : Prop :=
  e.request.version.atLeast11 = true ∧ r.status = 101 ∧
  option e.request.headers "upgrade" = true ∧ option r.headers "upgrade" = true ∧
  members r.headers "upgrade" ≠ [] ∧
  (∀ p ∈ members r.headers "upgrade", ∃ q ∈ members e.request.headers "upgrade", sameProtocol p q = true) ∧
  facts.upgradeHonors e.request (members r.headers "upgrade") ∧
  (expects100 e.request = true → e.sent100 = true)

/-- RFC 9110 7.8: received switches must select only protocols actually
offered. The client verifies negotiation; the server owes honored semantics. -/
def UpgradeReceived (e : Exchange) (r : Response) : Prop :=
  r.status = 101 ∧ option e.request.headers "upgrade" = true ∧
  option r.headers "upgrade" = true ∧ members r.headers "upgrade" ≠ [] ∧
  ∀ p ∈ members r.headers "upgrade", ∃ q ∈ members e.request.headers "upgrade", sameProtocol p q = true

/-- RFC 9112 9.3.1-9.3.2, RFC 9110 9.2.2: the owner may automatically
retry only an actually unanswered request with idempotent semantics or
evidence it was never applied. A failed automatic retry is not automatically
retried again. The content source must replay the complete original request,
not merely the prefix the old connection managed to send. -/
def MayRetry (facts : ApplicationFacts) (r : Recovery) (e : Exchange) : Prop :=
  e ∈ r.unanswered ∧ e.automaticRetry = false ∧
  (IdempotentRequest facts e.request ∨ facts.notApplied e)

/-! ## Sending, receiving, and closure helpers -/

/-- RFC 9110 15.2.1: 100 has no framing fields or content. -/
def continueResponse : Response :=
  { version := ⟨1, 1⟩, status := 100, reason := [], headers := [], content := [], codings := some [], trailers := [] }

/-- RFC 9110 10.1.1: expectation can be fulfilled without application input. -/
def sendContinue (s : State) (e : Exchange) : State :=
  emit (active (update s e.number (fun x => { x with continueDue := false, sent100 := true })))
    [.writeResponse continueResponse .none]

/-- RFC 9110 7.8: after an early 101 the client still finishes the original
request before the new protocol can write; ownership includes that state. -/
def handOver (s : State) (h : Handoff) : State :=
  emit { s with live := false, handoff := some h, stopRequests := true }
    [] ((if !s.server && !s.pending.isEmpty then
      [.recovery { unanswered := s.pending, wasPipelined := s.pipelined, failedPipeline := false, explicitlyClosed := true }]
      else []) ++ [.handedOff h s.read s.write])

/-- RFC 9110 7.8: an early 101 cannot make the client switch its sending
direction in the middle of the HTTP request. Incoming upgraded bytes wait. -/
def acceptUpgrade (s : State) (h : Handoff) : State :=
  let s := { s with read := .paused, stopRequests := true, pendingHandoff := some h }
  if s.write == .ready then handOver s h else s

/-- RFC 9110 9.3.6 and RFC 9112 9.3: a non-successful CONNECT response
does not establish a tunnel. Once its request is drained, ordinary HTTP
reading resumes unless closure was already announced. The old error path
left a head-only rejected CONNECT paused forever, unlike serverFinal.
An active body remains attached to its existing receive cursor. -/
def resumeAfterConnect (s : State) (e : Exchange) : State :=
  if s.read = .paused && e.request.method = bytes "CONNECT" then
    { s with read := if s.stopRequests then .discard else .head }
  else s

/-- RFC 9112 9.6: close responses stop later processing as soon as their
head is sent, not when their content eventually finishes. -/
def startResponse (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) : State :=
  let cl := closesResponse e r kind
  let response := if cl then withClose r else r
  let base := active { s with pending := rest, stopRequests := s.stopRequests || cl, stopProcessing := s.stopProcessing || cl, read := if cl then .discard else s.read }
  let written := emit base [.writeResponse response kind]
  if emptyBody kind then
    if cl then finishClosure (halfClose written) else written
  else { written with write := .body { exchange := e, kind, closing := cl, finalResponse := true, contentAllowed := r.status != 205 } }

/-- RFC 9112 9.3: an early final response may keep the connection only by
continuing to drain its exact request body before parsing another request. -/
def finishReceive (s : State) (rd : Receiving) (trailers : List Field) : State :=
  let s := update s rd.exchange.number (fun e =>
    { e with received := true, continueDue := false, request := { e.request with trailers } })
  let next := if s.server then
      if s.stopRequests then .discard
      else if rd.exchange.request.method == bytes "CONNECT" &&
          !(s.pending.any (fun e => e.number == rd.exchange.number)) then .head
      else afterRequest { rd.exchange with received := true }
    else if rd.closeAfter then .ended else .head
  let explicitClose := if s.server then s.lastCompleteClosed
    else rd.response.any (fun r => option r.headers "close")
  let done := emit { s with read := next, lastCompleteClosed := explicitClose } []
    (if rd.discardContent then [] else [.endMessage rd.exchange.number trailers])
  if !s.server && rd.closeAfter then close done else done

/-- RFC 9112 8: client body failure is always recorded as incomplete, even
when its specific cause has another name. A server cannot send a second
final response to a request it already answered. -/
def failBody (s : State) (rd : Receiving) (reason : Error) (status : Nat) : State :=
  if s.server then
    let s := update s rd.exchange.number (fun e =>
      { e with
        mustClose := true
        continueDue := false
        error := if e.error.isSome then e.error else some (reason, status) })
    emit { s with read := .discard, stopRequests := true } [] [.error rd.exchange.number reason]
  else
    let diagnosed := if reason = .incomplete then [] else [.error rd.exchange.number reason]
    close (emit s [] (diagnosed ++ [.error rd.exchange.number .incomplete]))

/-- RFC 9112 9.5: a closing early final response stops the outgoing body
immediately, but the client keeps reading the response to its actual end. -/
def stopBody (s : State) : State :=
  let s := cancelRequests s
  match s.write with
  | .body w => emit { s with write := .ended } [.halfClose] [.stoppedBody w.exchange.number]
  | _ => s

/-- RFC 9112 6.3 item 6, 8-9: a message whose reading stops before its end is
incomplete, on either side: "If the sender closes the connection or the recipient
times out before the indicated number of octets are received, the recipient MUST
consider the message to be incomplete and close the connection." Stopping by a
local close, a timeout or a lost transport cannot silently turn a partial
message into a complete one. A client also keeps the exchange for its recovery
record. A rejected request being drained (`discardContent`) was never delivered
to the application, so there is nothing to mark. The transport still closes
gracefully. -/
def abandonResponse (s : State) : State :=
  match s.read with
  | .body rd =>
    if s.server then
      if rd.discardContent then s else emit s [] [.error rd.exchange.number .incomplete]
    else emit { s with abandoned := s.abandoned ++ [rd.exchange] }
      [] [.error rd.exchange.number .incomplete]
  | _ => s

/-- RFC 9112 9.2: a final response consumes exactly the oldest exchange.
The current response remains active until its whole content is received. -/
def receiveResponse (cfg : Config) (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (kind : BodyKind) (persist : Bool) : State :=
  let cl := e.mustClose || option e.request.headers "close" || !persist ||
    option r.headers "close" || closeDelimited kind || faultyReuse r.version r.headers false
  let base := active { s with pending := rest, recoveryGate := false, stopRequests := s.stopRequests || cl, peer11 := s.peer11 || r.version.atLeast11 }
  let base := if cl then stopBody base else base
  let repeatAdvice := if r.status == 417 && expects100 e.request then
      [.repeatWithoutExpect e.number e.request] else []
  let base := emit base []
    ([.responseHead e.number r (effectiveStatus cfg.extensionStatusKnown r.status)] ++ repeatAdvice)
  let rd : Receiving := { exchange := e, kind, closeAfter := cl, response := some r }
  if emptyBody kind then finishReceive base rd [] else { base with read := .body rd }

/-- RFC 9110 10.1.1, 15.2.1: 100 releases any wait for that request even if
the application chooses not to display informational responses. -/
def receiveInterim (cfg : Config) (s : State) (e : Exchange) (r : Response)
    (display : Bool) : State :=
  let s := if r.status = 100 then
      match s.write with
      | .body w => if w.exchange.number = e.number then
          emit { s with write := .body { w with waiting := none } } [] [.bodyMayProceed e.number]
        else s
      | _ => s
    else s
  emit (active { s with peer11 := s.peer11 || r.version.atLeast11, stopRequests := s.stopRequests || option r.headers "close" }) []
    (if display then [.interim e.number r (effectiveStatus cfg.extensionStatusKnown r.status)] else [])

/-- RFC 9112 9.5 and RFC 9110 10.1.1: tick advances time, releasing a
finite 100 wait. Idle expiration enables graceful closure, not a reset. -/
def tick (s : State) (elapsed : Nat) : State :=
  let s := { s with now := s.now + elapsed }
  match s.write with
  | .body w => match w.waiting with
    | some deadline => if deadline ≤ s.now then
        emit { s with write := .body { w with waiting := none } } [] [.bodyMayProceed w.exchange.number]
      else s
    | none => s
  | _ => s

/-- RFC 9112 9.5: the optional configured idle timeout has expired. -/
def TimedOut (cfg : Config) (s : State) : Prop :=
  ∃ duration, cfg.idleTimeout = some duration ∧ s.lastActivity + duration ≤ s.now

/-- RFC 9112 3.2, 6.3: discretionary local closure cannot cancel a known
mandatory error response. A real transport failure is a distinct event. -/
def MayCloseLocally (s : State) : Prop :=
  s.server = false ∨ ∀ e ∈ s.pending, e.error = none

/-- RFC 9112 6.1, 6.3, 9.2-9.3.2 and RFC 9110 10.1.1: every request,
including an automatic retry, passes the same connection-history guards.
Pipelining may overlap reading a response, but response parsing itself
cannot advance to the next response until its current body is consumed. -/
def CanSendRequest (cfg : Config) (facts : ApplicationFacts) (s : State)
    (r : Request) (kind : BodyKind) (wait : Bool) : Prop :=
  s.server = false ∧ s.write = .ready ∧
  (s.read = .head ∨ ∃ rd, s.read = .body rd) ∧ s.stopRequests = false ∧
  CanPipeline facts s ∧ r.content = [] ∧ r.trailers = [] ∧
  kind ≠ .tunnel ∧ kind ≠ .switched ∧ closeDelimited kind = false ∧
  (wait = true → expects100 r = true) ∧
  (expects100 r = true → emptyBody kind = false) ∧
  (present r.headers "transfer-encoding" = true → cfg.peerKnown11 = true ∨ s.peer11 = true)

/-- RFC 9112 9.2: one local exchange is created for each transmitted head. -/
def beginRequest (cfg : Config) (s : State) (r : Request) (kind : BodyKind)
    (wait automatic : Bool) : State :=
  let e := { exchange s r kind true with automaticRetry := automatic }
  let w : Sending := { exchange := e, kind, waiting := if wait then some (s.now + cfg.continueWait) else none }
  emit (active { s with
    pending := s.pending ++ [e]
    nextNumber := s.nextNumber + 1
    stopRequests := option r.headers "close"
    pipelined := s.pipelined || !s.pending.isEmpty || (match s.read with | .body _ => true | _ => false)
    write := if emptyBody kind then .ready else .body w }) [.writeRequest r kind]

/-- RFC 9110 9.2.2: a replay uses the same operation. The owner retains a
replayable original content source; recovery retains its head, not a copy of
content already passed to the transport. -/
def ReplayHead (previous : Exchange) (r : Request) : Prop :=
  r.method = previous.request.method ∧ r.target = previous.request.target ∧
  r.headers = previous.request.headers ∧ r.codings = previous.request.codings ∧
  r.hostInfo = previous.request.hostInfo

/-- RFC 9112 6.3, 7.1.2, 9.6: ending an outgoing message initiates any
announced close or completes a pending client Upgrade. finish has no wire
octets for fixed-length content; for chunked it emits the final trailer section. -/
def finishSending (s : State) (w : Sending) (trailers : List Field) : State :=
  let sent := emit (active (if s.server then s else update s w.exchange.number (fun e =>
    { e with received := true, request := { e.request with trailers } }))) [.finish trailers]
  if w.closing then finishClosure (halfClose sent) else
    let ready := { sent with write := .ready }
    match ready.pendingHandoff with
    | some h => handOver ready h
    | none => ready

/-- RFC 9112 6.3, 9.6: the final fixed-length octet completes a message
without needing an additional application finish command. In particular,
closure cannot wait for such a command after the response is complete. -/
def sendContent (s : State) (w : Sending) (data : Bytes) : State :=
  let count := w.count + data.length
  let next := emit (active { s with
    write := .body { w with count, waiting := none } }) [.data data]
  match w.kind with
  | .length n => if count = n then finishSending next { w with count } [] else next
  | _ => next

/-! ## Application commands and lower-layer events -/

/-- RFC 9112 9: process/processed let implementations express safe parallel
work without treating parsing as execution. EarlyFinal says whether the
server drains unread content or explicitly stops reading it and closes. -/
inductive Command where
  | request (r : Request) (kind : BodyKind) (waitFor100 : Bool)
  | retry (previous : Nat) (r : Request) (kind : BodyKind) (waitFor100 : Bool)
  | response (r : Response) (kind : BodyKind) (drainRequest : Bool)
  | content (data : Bytes)
  | finish (trailers : List Field)
  | process (number : Nat)
  | processed (number : Nat)
  | close
  deriving DecidableEq, Repr

/-- RFC 9112 2.2, 6.3, 8-9: codec events are facts about the ordered stream.
EOF.leftover means unfinished head bytes remain, not a freely chosen flag.
deliveredAll is transport evidence that prior writes reached the peer.
The engine never obtains this evidence from the application. -/
inductive Input where
  | requestHead (r : Request) (kind : BodyKind)
  /-- A rejected head for which protocol headFrames still determines the
  exact request boundary; used only when the rejection permits reuse. -/
  | rejectedRequest (r : Request) (kind : BodyKind) (reason : Error)
  | responseHead (r : Response) (kind : BodyKind)
  | content (data : Bytes)
  | endBody (trailers : List Field)
  | rejectedHead (reason : Error) (method : Bytes)
  | brokenBody (reason : Error)
  | blank
  | extra (data : Bytes)
  | eof (clean leftover : Bool)
  | deliveredAll
  /-- An actual unrecoverable transport failure, not a local policy choice. -/
  | transportFailed
  | tick (elapsed : Nat)
  | app (command : Command)
  | drive
  | drainTransport
  | drainUser
  deriving DecidableEq, Repr

/-- RFC 9112 9: draining one FIFO does not acknowledge or erase the other. -/
inductive Observation where
  | silent
  | transport (o : Option TransportOut)
  | user (o : Option UserOut)
  deriving DecidableEq, Repr

/-! ## Transitions

All head inputs and application write commands obey the codec contract in
INTERFACE; this relation adds every rule that depends on connection history.
No transition consumes a later head while an earlier body is being framed.
-/

/-- RFC 9112 9.2-9.6, RFC 9110 7.8, 10.1.1: ordinary live HTTP moves.
FIFO draining is separate below, including after closure/handoff. -/
inductive Move (cfg : Config) (facts : ApplicationFacts) : State → Input → State → Prop
  | serverHead (s : State) (r : Request) (kind : BodyKind) (persist : Bool) :
      s.server = true → s.read = .head → s.stopRequests = false →
      r.content = [] → r.trailers = [] → Persists r.version r.headers persist →
      kind ≠ .tunnel → kind ≠ .switched → closeDelimited kind = false →
      Move cfg facts s (.requestHead r kind) (receiveRequest s r kind persist)

  /- RFC 9112 2.2: ignore leading empty request lines; do not invent errors. -/
  | serverBlank (s : State) : s.server = true → s.read = .head →
      Move cfg facts s .blank (active s)

  /- RFC 9112 3.2, 5.1, 5.2, 6.3: errors wait behind earlier responses. -/
  | serverRejected (s : State) (reason : Error) (method : Bytes) (status : Nat) :
      s.server = true → s.read = .head → s.stopRequests = false → ErrorStatus reason status →
      Move cfg facts s (.rejectedHead reason method)
        { s with
          read := .discard
          stopRequests := true
          nextNumber := s.nextNumber + 1
          pending := s.pending ++ [rejectedExchange s method reason status] }

  /- RFC 9112 9.3: a reliably framed rejected request can be drained when
     its error permits reuse. Its content is not application resource work. -/
  | serverRejectedFramed (s : State) (r : Request) (kind : BodyKind)
      (reason : Error) (status : Nat) (persist closing : Bool) :
      s.server = true → s.read = .head → s.stopRequests = false →
      ErrorStatus reason status → Persists r.version r.headers persist →
      (ErrorCloses reason = true → closing = true) →
      kind ≠ .tunnel → kind ≠ .switched → closeDelimited kind = false →
      Move cfg facts s (.rejectedRequest r kind reason)
        (let e := { exchange s r kind persist with
           mustClose := closing || !persist || faultyReuse r.version r.headers true, continueDue := false, error := some (reason, status) }
         { s with pending := s.pending ++ [e], nextNumber := s.nextNumber + 1, read := if emptyBody kind then afterRequest e else
             .body { exchange := e, kind, discardContent := true }, processLimit := if e.mustClose then some e.number else s.processLimit, stopRequests := e.mustClose })

  /- RFC 9112 9.3.2: parsing is unrestricted; processing overlap is guarded. -/
  | process (s : State) (e : Exchange) :
      s.server = true → e ∈ s.pending → CanProcess facts s e →
      Move cfg facts s (.app (.process e.number))
        (update s e.number (fun x => { x with work := .running }))
  /- RFC 9112 9.6: after the server sends "close" or begins closing, it
     processes no further requests; work on them is void and is not reported. -/
  | processed (s : State) (e : Exchange) :
      s.server = true → e ∈ s.pending → e.work = .running → s.stopProcessing = false →
      Move cfg facts s (.app (.processed e.number))
        (update s e.number (fun x => { x with work := .finished }))

  /- RFC 9112 6.3, 9.3; RFC 9110 10.1.1: only content receipt can remove
     the immediate-100 obligation. A chunk size line alone cannot do so. -/
  | receiveData (s : State) (rd : Receiving) (data : Bytes) :
      s.read = .body rd → CanTakeData rd.kind rd.count data.length →
      Move cfg facts s (.content data)
        (emit (active { (update s rd.exchange.number (fun e =>
          { e with continueDue := false }))
          with read := .body { rd with count := rd.count + data.length } })
          [] (if rd.discardContent then [] else [.content rd.exchange.number data]))
  | receiveEnd (s : State) (rd : Receiving) (trailers : List Field) :
      s.read = .body rd → CanEnd rd.kind rd.count trailers →
      Move cfg facts s (.endBody trailers) (finishReceive (active s) rd trailers)

  /- RFC 9112 7.1.2: retention can be selective; delivery remains separate
     from headers and in received order. The complete raw list is what
     the protocol decoder supplied to endBody. -/
  | receiveEndSelected (s : State) (rd : Receiving) (trailers kept : List Field) :
      s.read = .body rd → CanEnd rd.kind rd.count trailers → kept.Sublist trailers →
      Move cfg facts s (.endBody trailers) (finishReceive (active s) rd kept)

  /- RFC 9112 8: malformed chunking or trailer syntax is an incomplete
     response; server errors never target an unrelated earlier request. -/
  | bodyFailure (s : State) (rd : Receiving) (reason : Error) (status : Nat) :
      s.read = .body rd → ErrorStatus reason status →
      Move cfg facts s (.brokenBody reason) (failBody s rd reason status)

  /- RFC 9112 8, 9.6: EOF never delimits a request; prior complete requests
     are still owed responses. Error response for a leftover head is MAY. -/
  | serverEof (s : State) (clean leftover : Bool) :
      s.server = true → s.read = .head →
      Move cfg facts s (.eof clean leftover)
        { s with read := .ended, peerEnded := true, stopRequests := true }
  | serverPartialError (s : State) (clean : Bool) :
      s.server = true → s.read = .head →
      Move cfg facts s (.eof clean true)
        { s with
          read := .ended
          peerEnded := true
          stopRequests := true
          nextNumber := s.nextNumber + 1
          pending := s.pending ++ [rejectedExchange s (bytes "HEAD") .incomplete 400] }
  | bodyEof (s : State) (rd : Receiving) (clean leftover : Bool) :
      s.read = .body rd → closeDelimited rd.kind = false →
      Move cfg facts s (.eof clean leftover)
        { failBody s rd .incomplete 400 with read := .ended, peerEnded := true }
  | serverBodyEofWithoutError (s : State) (rd : Receiving) (clean leftover : Bool) :
      s.server = true → s.read = .body rd →
      (∀ e ∈ s.pending, e.number = rd.exchange.number → e.error = none) →
      /- RFC 9112 9.3.2: a request being processed is not dropped: its
         processing ends with `processed` or its final response (`bodyEof`). -/
      (∀ e ∈ s.pending, e.number = rd.exchange.number → e.work ≠ .running) →
      Move cfg facts s (.eof clean leftover)
        (emit { s with read := .ended, peerEnded := true, stopRequests := true, pending := s.pending.filter (fun e => e.number != rd.exchange.number) }
          [] [.error rd.exchange.number .incomplete])
  | closeBodyEof (s : State) (rd : Receiving) :
      s.server = false → s.read = .body rd → closeDelimited rd.kind = true →
      Move cfg facts s (.eof true false)
        (close (emit { s with peerEnded := true, read := .ended }
          [] [.endMessage rd.exchange.number []]))
  | closeBodyBroken (s : State) (rd : Receiving) :
      s.server = false → s.read = .body rd → closeDelimited rd.kind = true →
      Move cfg facts s (.eof false false)
        (failBody { s with peerEnded := true } rd .incomplete 400)

  /- RFC 9112 9.6: drain without processing after the closure barrier. -/
  | discard (s : State) (data : Bytes) : s.read = .discard →
      Move cfg facts s (.content data) (active s)
  | discardEof (s : State) (clean leftover : Bool) : s.read = .discard →
      Move cfg facts s (.eof clean leftover)
        (finishClosure { s with read := .ended, peerEnded := true })
  | pausedEof (s : State) (clean leftover : Bool) : s.read = .paused →
      Move cfg facts s (.eof clean leftover)
        { s with read := .ended, peerEnded := true, stopRequests := true }

  /- RFC 9112 9.2, 9.3.2: client pipelining preserves the entire request FIFO.
     A prior response body must be completely read before ordinary reuse;
     requests pipelined before that response began are already in pending. -/
  | clientRequest (s : State) (r : Request) (kind : BodyKind) (wait : Bool) :
      CanSendRequest cfg facts s r kind wait →
      Move cfg facts s (.app (.request r kind wait))
        (beginRequest cfg s r kind wait false)

  /- RFC 9112 9.3.2, RFC 9110 9.2.2: retry provenance survives replacement
     connections, so a failed automatic retry cannot become fresh history. -/
  | clientRetry (s : State) (previous : Exchange) (recovery : Recovery)
      (r : Request) (kind : BodyKind) (wait : Bool) :
      s.sourceRecovery = some recovery → MayRetry facts recovery previous →
      (∀ earlier ∈ recovery.unanswered, earlier.number < previous.number →
        ¬ MayRetry facts recovery earlier) →
      ReplayHead previous r → CanSendRequest cfg facts s r kind wait →
      Move cfg facts s (.app (.retry previous.number r kind wait))
        (beginRequest cfg { s with sourceRecovery := some { recovery with
          unanswered := recovery.unanswered.filter (fun e => e.number != previous.number) } }
          r kind wait true)

  /- RFC 9110 15.2: unexpected 1xx may be hidden, never mis-associated.
     RFC 9112 9.3: persistence is decided from "the most recently received
     message", so a 1xx after which the connection does not persist (an
     HTTP/1.0 one without an honored "keep-alive") closes it, as
     `Http1Spec.RecvResponse` says of every response. -/
  | clientInterim (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (display persist : Bool) :
      s.server = false → s.read = .head → s.pending = e :: rest →
      informational r.status = true → r.status ≠ 101 →
      Persists r.version r.headers persist →
      Move cfg facts s (.responseHead r .none)
        (if faultyReuse r.version r.headers false || option r.headers "close" || !persist then
          close (emit { receiveInterim cfg s e r display with
            lastCompleteClosed := option r.headers "close" } [] [.error e.number .incomplete])
         else receiveInterim cfg s e r display)

  /- RFC 9112 6.3, 9.2, 9.3, 9.5-9.6: the final response has its own
     lifetime, distinct from the request whose final status just arrived. -/
  | clientFinal (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (kind : BodyKind) (persist : Bool) :
      s.server = false → s.read = .head → s.pending = e :: rest →
      informational r.status = false → kind ≠ .tunnel → kind ≠ .switched →
      connectSuccess e.request r.status = false →
      r.content = [] → r.trailers = [] → Persists r.version r.headers persist →
      Move cfg facts s (.responseHead r kind) (receiveResponse cfg s e rest r kind persist)

  /- RFC 9110 7.8: a received 101 waits for completion of the request's
     sending direction. The handoff records that obligation explicitly. -/
  | clientUpgrade (s : State) (e : Exchange) (rest : List Exchange) (r : Response) :
      s.server = false → s.read = .head → s.pending = e :: rest → UpgradeReceived e r →
      Move cfg facts s (.responseHead r .switched)
        (acceptUpgrade (emit { s with pending := rest } []
          [.interim e.number r 101]) (.upgrade (members r.headers "upgrade") e.request))
  | clientInvalidUpgrade (s : State) (e : Exchange) (rest : List Exchange) (r : Response) :
      s.server = false → s.read = .head → s.pending = e :: rest → r.status = 101 →
      ¬ UpgradeReceived e r →
      Move cfg facts s (.responseHead r .switched)
        (close (emit s [] [.error e.number .invalidSwitch]))

  /- RFC 9110 9.3.6: framing fields on a CONNECT success are ignored by
     the protocol decoder; all bytes after the head belong to the tunnel. -/
  | clientTunnel (s : State) (e : Exchange) (rest : List Exchange) (r : Response) (kind : BodyKind) :
      s.server = false → s.read = .head → s.pending = e :: rest →
      e.request.method = bytes "CONNECT" → 200 ≤ r.status → r.status < 300 →
      TunnelKind r.status kind →
      Move cfg facts s (.responseHead r kind)
        (handOver (emit { s with pending := rest, read := .paused } []
          [.responseHead e.number r r.status]) (.tunnel e.request))

  /- RFC 9112 6.3 rule 5, 8: reject/discard faulty responses and close;
     do not continue parsing attacker-controlled later bytes as responses. -/
  | clientRejected (s : State) (e : Exchange) (rest : List Exchange)
      (reason : Error) (method : Bytes) :
      s.server = false → s.read = .head → s.pending = e :: rest →
      Move cfg facts s (.rejectedHead reason method) (close (emit s [] [.error e.number reason]))
  | clientEof (s : State) (clean leftover : Bool) :
      s.server = false → s.read = .head →
      Move cfg facts s (.eof clean leftover)
        (close (emit { s with peerEnded := true } []
          (s.pending.map (fun e => .error e.number .incomplete))))
  | clientBlank (s : State) : s.server = false → s.read = .head →
      Move cfg facts s .blank (active s)
  | extra (s : State) (data : Bytes) (inspect : Bool) :
      s.server = false → s.read = .head → s.pending = [] →
      Move cfg facts s (.extra data)
        (close (emit s [] (if inspect then [.extraData data] else [])))

  /- RFC 9110 10.1.1, 15.2: informational responses are ordered and never
     sent to an HTTP/1.0 client. Sending close takes effect immediately. -/
  | serverInterim (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (drain : Bool) :
      s.server = true → s.write = .ready → s.pending = e :: rest → e.error = none →
      e.request.version.atLeast11 = true → informational r.status = true → r.status ≠ 101 →
      (option r.headers "close" = true → MayCloseLocally s) →
      Move cfg facts s (.app (.response r .none drain))
        (let base := update s e.number (fun x =>
           { x with sent100 := x.sent100 || r.status == 100, continueDue := x.continueDue && r.status != 100 })
         let written := emit (active base) [.writeResponse r .none]
         if option r.headers "close" then finishClosure (halfClose written) else written)

  /- RFC 9110 10.1.1: an origin server sends immediate 100 or an early
     final response. drive never waits for application processing/content. -/
  | continueNow (s : State) (e : Exchange) (rest : List Exchange) :
      s.server = true → s.write = .ready → s.pending = e :: rest →
      e.continueDue = true → e.error = none →
      Move cfg facts s .drive (sendContinue s e)

  /- RFC 9112 9.2, 9.3, 9.6: final responses are strictly ordered. Early
     responses either keep draining the request or announce and perform close. -/
  | serverFinal (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (kind : BodyKind) (drain : Bool) :
      s.server = true → s.write = .ready → s.pending = e :: rest → e.error = none →
      informational r.status = false → kind ≠ .tunnel → kind ≠ .switched →
      connectSuccess e.request r.status = false →
      ((closesResponse e r kind = true ∨ (drain = false ∧ e.received = false)) →
        MayCloseLocally s) →
      /- RFC 9110 15.3.6: a 205 is framed with Content-Length 0, with chunked and
         a zero-length chunk, or by the close. With a nonzero fixed length its
         body could neither take content nor end (`Http1SpecDone.Fixes`). -/
      (r.status = 205 → ∀ n, kind = .length n → n = 0) →
      Move cfg facts s (.app (.response r kind drain))
        (let e := if !drain && !e.received then { e with mustClose := true } else e
         startResponse (resumeAfterConnect s e) e rest r kind)

  /- RFC 9110 7.8: 100 precedes 101 even if body receipt made the ordinary
     100 obligation optional. Server handoff retains any unread request body. -/
  | serverUpgrade (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (drain : Bool) :
      s.server = true → s.write = .ready → s.pending = e :: rest → e.error = none →
      UpgradeAllowed facts e r →
      MayCloseLocally s →
      Move cfg facts s (.app (.response r .switched drain))
        (handOver (emit { s with pending := rest } [.writeResponse r .switched])
          (.upgrade (members r.headers "upgrade") e.request))
  | serverTunnel (s : State) (e : Exchange) (rest : List Exchange)
      (r : Response) (kind : BodyKind) (drain : Bool) :
      s.server = true → s.write = .ready → s.pending = e :: rest → e.error = none →
      e.request.method = bytes "CONNECT" → 200 ≤ r.status → r.status < 300 →
      TunnelKind r.status kind →
      MayCloseLocally s →
      Move cfg facts s (.app (.response r kind drain))
        (handOver (emit { s with pending := rest } [.writeResponse r kind]) (.tunnel e.request))

  /- RFC 9112 6.3: actual bytes are written, never padded or silently lost.
     The producer may proceed before receiving 100 (RFC 9110 10.1.1 MAY). -/
  | sendData (s : State) (w : Sending) (data : Bytes) :
      s.write = .body w → w.contentAllowed = true → CanTakeData w.kind w.count data.length →
      Move cfg facts s (.app (.content data)) (sendContent s w data)
  | sendEnd (s : State) (w : Sending) (trailers : List Field) :
      s.write = .body w → CanEnd w.kind w.count trailers →
      (s.server = false → expects100 w.exchange.request = true → 0 < w.count) →
      Move cfg facts s (.app (.finish trailers)) (finishSending s w trailers)
  | sendCloseDelimitedEnd (s : State) (w : Sending) :
      s.server = true → s.write = .body w → closeDelimited w.kind = true →
      Move cfg facts s (.app (.finish [])) (finishClosure (halfClose s))

  /- RFC 9112 9.5: discretionary closure does not wait for an application
     to manufacture more content. It cannot erase an already-triggered
     required error response (RFC 9112 3.2, 6.3). -/
  | applicationClose (s : State) : MayCloseLocally s →
      Move cfg facts s (.app .close) (finishClosure (halfClose (abandonResponse s)))
  | timeout (s : State) : TimedOut cfg s → MayCloseLocally s →
      s.write ≠ .ended →
      Move cfg facts s .drive (finishClosure (halfClose (abandonResponse s)))
  | time (s : State) (elapsed : Nat) :
      Move cfg facts s (.tick elapsed) (tick s elapsed)

  /- RFC 9112 9.6: no response remains after a half-closed peer's pipeline
     is answered, or after an early answered body subsequently fails. -/
  | finishServer (s : State) : s.server = true → s.write = .ready →
      s.pending = [] → (s.peerEnded = true ∨ s.read = .discard) →
      Move cfg facts s .drive (finishClosure (halfClose s))
  | finishTransport (s : State) : s.write = .ended →
      Move cfg facts s .deliveredAll (close s)
  | transportFailed (s : State) :
      Move cfg facts s .transportFailed
        (close { abandonResponse s with read := .ended, transport := [] })

  /- RFC 9112 3.2, 6.3; RFC 9110 15.5, 15.6: an engine-generated error response
     carries a representation that explains the error and says whether it is
     temporary or permanent (`errorRepresentation`), except to HEAD, where the
     same fields go without it (RFC 9110 9.3.2); redirect keeps its true Location. -/
  | sendError (s : State) (e : Exchange) (rest : List Exchange) (reason : Error) (status : Nat) :
      s.server = true → s.write = .ready → s.pending = e :: rest → e.error = some (reason, status) →
      Move cfg facts s .drive
        (let location := match reason with
           | .redirect uri => [Http1Spec.Field.mk (bytes "Location") uri]
           | _ => []
         let r : Response := {
           version := ⟨1, 1⟩, status, reason := []
           headers := [⟨bytes "Content-Type", bytes "text/plain"⟩,
             ⟨bytes "Content-Length", bytes (toString (errorRepresentation reason).length)⟩] ++
             location ++ cfg.dateFields s.now
           content := [], codings := some [], trailers := [] }
         let started := startResponse (resumeAfterConnect s e) e rest r
           (if e.request.method == bytes "HEAD" then .none
            else .length (errorRepresentation reason).length)
         match started.write with
         | .body w => sendContent started w (errorRepresentation reason)
         | _ => started)

/-- RFC 9112 9: outputs are FIFO queues and remain drainable after closure
or transfer of protocol ownership. Only live HTTP admits ordinary moves. -/
inductive Transition (cfg : Config) (facts : ApplicationFacts) :
    State → Input → Observation → State → Prop
  | move (s t : State) (i : Input) : s.live = true → Move cfg facts s i t →
      Transition cfg facts s i .silent t
  | drainTransport (s : State) :
      Transition cfg facts s .drainTransport (.transport s.transport.head?)
        { s with transport := s.transport.drop 1 }
  | drainUser (s : State) :
      Transition cfg facts s .drainUser (.user s.user.head?) { s with user := s.user.drop 1 }

/-- RFC 9112 9.5: a bounded call is an ordinary HTTP transition with storage
for all its effects, in descriptors and in content octets (`QueueFits`). The
reference transition relation retains its RFC meanings; this relation controls
which calls transfer ownership now. -/
def Admitted (cfg : Config) (facts : ApplicationFacts) (s : State) (i : Input)
    (o : Observation) (t : State) : Prop := Transition cfg facts s i o t ∧ QueueFits cfg t

/-- Reserve enough descriptors and content octets for every permitted effect
of a lower input before taking it. The universal form intentionally remains
true when a transition is missing: it cannot excuse an engine that fails to
handle a legal decoder event. RFC 9112 9.5 allows delaying a pull, not dropping
it. A content input with more octets than the application queue has room for
has no room; it is not the cut the engine takes. The lower layer also offers
every shorter piece (`Offered`, `Recut`), and a piece that fits has room
(`Http1Satisfiable.Octets`: `content_cut_has_room`). -/
def InputRoom (cfg : Config) (facts : ApplicationFacts) (s : State) (i : Input) : Prop :=
  ∀ o t, Transition cfg facts s i o t → QueueFits cfg t

/-- Finite schedules after admission. The implementation must refine these
runs; an unbounded reference history is not a runtime queue. RFC 9112 9.5. -/
inductive AdmittedRun (cfg : Config) (facts : ApplicationFacts) :
    State → List (Input × Observation) → State → Prop where
  | nil (s : State) : AdmittedRun cfg facts s [] s
  | cons {s t u : State} {i : Input} {o : Observation} {xs : List (Input × Observation)} :
      Admitted cfg facts s i o t → AdmittedRun cfg facts t xs u →
      AdmittedRun cfg facts s ((i, o) :: xs) u

/-! ## Recovery across connection boundaries -/

/-- RFC 9110 10.1.1: 417 on an Expect request is specifically retried
without 100-continue. This is a response-directed repeat, not an assertion
that arbitrary failures of non-idempotent requests are safe to replay. -/
def RepeatWithoutExpect (original : Request) (response : Response) (again : Request) : Prop :=
  expects100 original = true ∧ response.status = 417 ∧ expects100 again = false ∧
  again.method = original.method ∧ again.target = original.target ∧
  again.content = original.content ∧ again.codings = original.codings ∧
  again.trailers = original.trailers ∧ again.hostInfo = original.hostInfo ∧
  (again.headers.filter (fun f => !ci f.name (bytes "Expect"))) =
    original.headers.filter (fun f => !ci f.name (bytes "Expect"))

/-- RFC 9112 9.3.2: retry unanswered requests in order; the first request
on a replacement for a failed pipeline must get its final response before
more requests are pipelined. The owner uses initial false (some r), marks
every retried Exchange.automaticRetry true, and enforces MayRetry for each.
It SHOULD retry eligible unanswered pipelined requests, and report the rest
to the application instead of silently dropping them. RFC 9112 9.4 leaves
the connection limit unspecified; the owner applies a finite chosen limit. -/
def RetrySequence (facts : ApplicationFacts) (r : Recovery) (chosen : List Exchange) : Prop :=
  chosen.Sublist r.unanswered ∧ (∀ e ∈ chosen, MayRetry facts r e) ∧
  (r.wasPipelined = true → ∀ e ∈ r.unanswered, MayRetry facts r e → e ∈ chosen)

/-! ## Runs and progress obligations -/

/-- RFC 9112 9: execution starts on one established connection and records
every input, state and FIFO observation. The stream/codec contract above is
required of the environment, rather than re-proving the wire parser here. -/
structure Run (cfg : Config) (facts : ApplicationFacts) where
  state : Nat → State
  input : Nat → Input
  observation : Nat → Observation
  start : ∃ server recovery, state 0 = initial server recovery
  step : ∀ n, Transition cfg facts (state n) (input n) (observation n) (state (n + 1))

/-- RFC 9112 9.5: open connections are monitored; the environment must
deliver stream events/EOF and advance time, and drain outputs it wants sent.
The engine cannot make a peer send content or make an application read.
Weak fairness means an enabled internal obligation is eventually serviced
or made unnecessary by a real intervening event. -/
def InternalLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n, (r.state n).live = true →
    (∃ t, Move cfg facts (r.state n) .drive t) →
    ∃ m, n ≤ m ∧ (r.input m = .drive ∨ (r.state m).live = false ∨
      ¬ ∃ t, Move cfg facts (r.state m) .drive t)

/-- RFC 9110 10.1.1: 100 or an immediate final response never depends on
the application finishing a request whose body the client is withholding.
An earlier response already in progress must finish before this response
can be sent (RFC 9112 9.2). Only that producer progress is an assumption. -/
def ContinueLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n e rest, (r.state n).server = true → (r.state n).pending = e :: rest →
    e.continueDue = true →
    ∃ m, n ≤ m ∧ ((r.state m).live = false ∨
      ∀ x ∈ (r.state m).pending, x.number = e.number → x.continueDue = false)

/-- RFC 9110 10.1.1: after sending 100 and receiving/processing content,
the origin ultimately sends a final response unless prematurely closed.
Application processing is an origin-server obligation, not a loophole that
can be satisfied by never beginning to process a completely received request. -/
def FinalLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n e, e ∈ (r.state n).pending → e.sent100 = true → e.received = true →
    ∃ m, n ≤ m ∧ ((r.state m).live = false ∨
      ∀ x ∈ (r.state m).pending, x.number ≠ e.number)

/-- RFC 9112 3.2, 6.3: an applicable error is answered in order when the
connection remains open; an earlier application response must make progress. -/
def ErrorLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n e reason status, e ∈ (r.state n).pending → e.error = some (reason, status) →
    ∃ m, n ≤ m ∧ ((r.state m).live = false ∨
      ∀ x ∈ (r.state m).pending, x.number ≠ e.number)

/-- RFC 9112 9.6: after announcing close, finishing its body must initiate
closure. The body producer must finish or explicitly abandon its send. -/
def ClosureLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n w, (r.state n).write = .body w → w.closing = true →
    ∃ m, n ≤ m ∧ ((r.state m).write = .ended ∨ (r.state m).live = false)

/-- RFC 9112 9.3.2: "A client that pipelines requests SHOULD retry unanswered
requests if the connection closes before it receives all of the corresponding
responses." On a connection built from the record of a pipelined connection,
every unanswered request that may be retried (`MayRetry`: RFC 9112 9.3.1, RFC
9110 9.2.2) is retried, unless this connection ends or stops taking requests
first. `Move.clientRetry` is the retry and takes them in order; the owner that
holds the replayable content issues it, as the application issues the final
response of `FinalLive`. `RetrySequence` is the same duty as a set. -/
def RetryLive {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  ∀ n recovery e, (r.state n).server = false →
    (r.state n).sourceRecovery = some recovery → recovery.wasPipelined = true →
    MayRetry facts recovery e →
    ∃ m, n ≤ m ∧ ((r.state m).live = false ∨ (r.state m).stopRequests = true ∨
      ∀ later, (r.state m).sourceRecovery = some later → e ∉ later.unanswered)

/-- RFC 9112 9.5 and RFC 9110 10.1.1: progress required of an implementation.
These are obligations on runs, not claims proved from fairness of an
unrelated application operation. Timers need time to advance; output
delivery needs transport/application FIFO draining; neither is fabricated. -/
def Live {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Prop :=
  InternalLive r ∧ ContinueLive r ∧ FinalLive r ∧ ErrorLive r ∧ ClosureLive r ∧ RetryLive r

/-! ## Executable boundary scenarios

These check interactions that have previously been easy to confuse: receiving
close versus sending it, final status versus completed response, a peer's
half-close versus cancellation, and safe parsing versus safe processing.
-/

/-- RFC 9112 3.2.1: an ordinary request used in the scenarios below. -/
private def getRequest : Request :=
  { method := bytes "GET"
    target := .origin (bytes "/") none
    version := ⟨1, 1⟩
    headers := [⟨bytes "Host", bytes "example.test"⟩]
    content := [], codings := [], trailers := []
    hostInfo := some (bytes "example.test") }

/-- RFC 9112 4: an ordinary response used in the scenarios below. -/
private def okResponse : Response :=
  { version := ⟨1, 1⟩, status := 200, reason := [], headers := [], content := [], codings := some [], trailers := [] }

/-- RFC 9110 9.2.1-9.2.2, 7.8: no extension knowledge is needed for
standard safe/idempotent methods; none is invented for other operations. -/
private def noFacts : ApplicationFacts :=
  { safeRequest := fun _ => False, idempotentRequest := fun _ => False, partialFailureRecovery := fun _ => False, notApplied := fun _ => False, upgradeHonors := fun _ _ => False }

/-- RFC 9112 9.6: the request carrying close still gets processed, while
further heads cannot be accepted. -/
example :
    let request := { getRequest with headers := getRequest.headers ++
      [⟨bytes "Connection", bytes "close"⟩] }
    let s := receiveRequest (initial true) request .none false
    s.stopRequests = true ∧ s.read = .discard ∧
      CanProcess noFacts s (exchange (initial true) request .none false) := by
  dsimp only
  simp +decide [CanProcess, SafeRequest, noFacts]

/-- RFC 9112 6.1: processing a TE/CL request does not authorize processing
the octets after its chunked body as another request. -/
example :
    let request := { getRequest with headers := getRequest.headers ++
      [⟨bytes "Transfer-Encoding", bytes "chunked"⟩, ⟨bytes "Content-Length", bytes "1"⟩] }
    let s := receiveRequest (initial true) request (.chunked []) true
    s.stopRequests = true ∧ (exchange (initial true) request (.chunked []) true).mustClose = true := by
  decide

/-- RFC 9112 9.3.2: an unprocessed unsafe request cannot be overtaken by
processing a later safe request. Parsing both heads is still permitted. -/
example :
    let first := { getRequest with method := bytes "POST" }
    let s := receiveRequest (receiveRequest (initial true) first .none true) getRequest .none true
    ¬ CanProcess noFacts s { exchange (initial true) getRequest .none true with number := 1 } := by
  dsimp only
  simp +decide [CanProcess, SafeRequest, noFacts]

/-- RFC 9112 9.6: sending a closing head forbids more processing before
the response's still-unfinished body has been written. -/
example :
    let first := exchange (initial true) getRequest .none true
    let later := { first with number := 1 }
    let s := startResponse { initial true with pending := [first, later] } first [later]
      (withClose okResponse) (.length 20)
    s.stopProcessing = true ∧ ¬ CanProcess noFacts s later := by
  dsimp only
  simp +decide [CanProcess, SafeRequest, noFacts]

/-- RFC 9112 9.6: EOF from a half-closed client preserves a server's
unfinished response instead of closing the transport underneath it. -/
example :
    let e := exchange (initial true) getRequest .none true
    let s := { initial true with peerEnded := true, write := .body { exchange := e, kind := .length 20, finalResponse := true } }
    (finishClosure s).live = true ∧ (finishClosure s).transport = [] := by
  decide

/-- RFC 9112 8, 9.3.1: a response cut after its final head remains eligible
for recovery, before later unanswered requests. -/
example :
    let e := exchange (initial false) getRequest .none true
    let later := { e with number := 1 }
    let s := { initial false with read := .body { exchange := e, kind := .length 20 }, pending := [later], pipelined := true }
    (close s).user.head? = some (.recovery { unanswered := [e, later], wasPipelined := true, failedPipeline := true, explicitlyClosed := false }) := by
  decide

/-- RFC 9110 10.1.1: hiding 100 from the application does not prevent it
from releasing the actual request-body producer. -/
example :
    let e := exchange (initial false) getRequest (.length 20) true
    let s := { initial false with write := .body { exchange := e, kind := .length 20, waiting := some 1000 } }
    let next := receiveInterim {} s e continueResponse false
    next.user = [.bodyMayProceed e.number] ∧ next.write =
      .body { exchange := e, kind := .length 20, waiting := none } := by
  decide

/-- RFC 9110 7.8: an early 101 does not let a client send upgraded bytes
before it finishes the outstanding HTTP request body. -/
example :
    let e := exchange (initial false) getRequest (.length 20) true
    let s := { initial false with write := .body { exchange := e, kind := .length 20 } }
    let next := acceptUpgrade s (.upgrade [bytes "example"] getRequest)
    next.live = true ∧ next.read = .paused ∧ next.handoff = none := by
  decide

/-- RFC 9112 9.3.2: retrying the first member of a failed pipeline does
not allow immediately queuing its second member. -/
example :
    let e := exchange (initial false) getRequest .none true
    let recovery : Recovery := { unanswered := [e], wasPipelined := true, failedPipeline := true, explicitlyClosed := false }
    let s := beginRequest {} (initial false (some recovery)) getRequest .none false true
    ¬ CanPipeline noFacts s := by
  dsimp only
  simp +decide [CanPipeline, IdempotentRequest, noFacts]

/-- RFC 9110 9.2.2: failed automatic retries are not retried automatically
again, even when their method is idempotent. -/
example :
    let e := { exchange (initial false) getRequest .none true with automaticRetry := true }
    let recovery : Recovery := { unanswered := [e], wasPipelined := false, failedPipeline := false, explicitlyClosed := false }
    ¬ MayRetry noFacts recovery e := by
  dsimp only
  simp +decide [MayRetry, IdempotentRequest, noFacts]

/-- RFC 9112 6.3, 7.1.2: fixed content cannot exceed its boundary, and
close-delimited content cannot finish on an application-created body marker. -/
example : ¬ CanTakeData (.length 10) 9 2 ∧ ¬ CanEnd (.untilClose []) 10 [] := by
  simp +decide [CanTakeData, CanEnd]

/-- RFC 9110 15: status interpretation is explicit, not inferred just from
the framing rules for ordinary final responses. -/
example : effectiveStatus (fun _ => false) 471 = 400 ∧
    effectiveStatus (fun _ => false) 99 = 500 := by
  decide

/-- RFC 9112 6.3 item 1 and RFC 9110 9.3.6: CONNECT 204 has no HTTP
message body and still switches the connection to tunnel behavior. -/
example :
    connectSuccess { getRequest with method := bytes "CONNECT" } 204 = true ∧
      TunnelKind 204 .tunnel := by
  simp +decide [TunnelKind]

/-- RFC 9112 9.5: ceasing a body cancels pending content writes while
retaining the receive direction for the closing response. -/
example :
    let e := exchange (initial false) getRequest (.length 20) true
    let s := { initial false with read := .body { exchange := e, kind := .length 10 }, write := .body { exchange := e, kind := .length 20 }, transport := [.data (bytes "unsent")] }
    (stopBody s).transport = [.halfClose] ∧ (stopBody s).read = s.read := by
  decide

/-- RFC 9110 10.1.1: waiting for 100 cannot persist after its finite
deadline even if the server has sent no informational response. -/
example :
    let e := exchange (initial false) getRequest (.length 20) true
    let s := { initial false with write := .body { exchange := e, kind := .length 20, waiting := some 10 } }
    (tick s 10).user = [.bodyMayProceed e.number] := by
  decide

/-- RFC 9112 9.6: writing the last fixed-length response octet immediately
initiates announced closure, preserving data-before-shutdown ordering. -/
example :
    let e := exchange (initial true) getRequest .none true
    let w : Sending := { exchange := e, kind := .length 3, closing := true, finalResponse := true }
    let s := { initial true with write := .body w }
    let next := sendContent s w (bytes "abc")
    next.write = .ended ∧ next.transport = [.data (bytes "abc"), .finish [], .halfClose] := by
  decide

/-- RFC 9112 3.2: once invalid Host has been diagnosed, a discretionary
local close cannot erase its required 400 response. -/
example :
    let s := { initial true with pending :=
      [rejectedExchange (initial true) (bytes "GET") .badHost 400] }
    ¬ MayCloseLocally s := by
  dsimp only
  simp +decide [MayCloseLocally]

/-! ## RFC exchanges as transition checks

The codec supplies heads at its validated boundaries. These examples check
the engine relation on those heads, rather than checking a separate model.
-/

private def helloRequest : Request :=
  { getRequest with target := .origin (bytes "/hello.txt") none, headers :=
      [⟨bytes "User-Agent", bytes "curl/7.64.1"⟩,
       ⟨bytes "Host", bytes "www.example.com"⟩,
       ⟨bytes "Accept-Language", bytes "en, mi"⟩], hostInfo := some (bytes "www.example.com") }

private def helloResponse : Response :=
  { okResponse with reason := bytes "OK", headers :=
      [⟨bytes "Date", bytes "Mon, 27 Jul 2009 12:28:53 GMT"⟩,
       ⟨bytes "Server", bytes "Apache"⟩,
       ⟨bytes "Last-Modified", bytes "Wed, 22 Jul 2009 19:15:56 GMT"⟩,
       ⟨bytes "ETag", bytes "\"34aa387-d-1568eb00\""⟩,
       ⟨bytes "Accept-Ranges", bytes "bytes"⟩,
       ⟨bytes "Content-Length", bytes "51"⟩,
       ⟨bytes "Vary", bytes "Accept-Encoding"⟩,
       ⟨bytes "Content-Type", bytes "text/plain"⟩] }

private def helloSent : State := beginRequest {} (initial false) helloRequest .none false false

private def helloExchange : Exchange := exchange (initial false) helloRequest .none true

private def helloContent : Bytes := bytes "Hello World! My content includes a trailing CRLF.\r\n"

private def helloReading (count : Nat) : Receiving :=
  { exchange := helloExchange, kind := .length 51, count, response := some helloResponse }

private def helloHead : State :=
  receiveResponse {} helloSent helloExchange [] helloResponse (.length 51) true

private def helloBody : State :=
  emit { helloHead with read := .body (helloReading 51) } [] [.content 0 helloContent]

private def helloComplete : State := finishReceive (active helloBody) (helloReading 51) []

/-- RFC 9110 3.9: the GET is admitted and its response begins on the oldest exchange. -/
example :
    Transition {} noFacts (initial false) (.app (.request helloRequest .none false)) .silent helloSent ∧
    Transition {} noFacts helloSent (.responseHead helloResponse (.length 51)) .silent
      (receiveResponse {} helloSent (exchange (initial false) helloRequest .none true)
        [] helloResponse (.length 51) true) := by
  constructor
  · apply Transition.move _ _ _ (by decide)
    apply Move.clientRequest
    simp +decide [CanSendRequest, CanPipeline, initial]
  · apply Transition.move _ _ _ (by decide)
    exact Move.clientFinal _ _ [] _ _ true (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl rfl (by dsimp [Persists]; decide)

/-- RFC 9110 3.9: the literal response content occupies exactly its declared length. -/
example : CanEnd (.length 51)
    (bytes "Hello World! My content includes a trailing CRLF.\r\n").length [] := by
  simp +decide [CanEnd]

/-- RFC 9110 3.9: a complete named run receives the literal content and
finishes its message before returning to idle blank-line handling. -/
private def helloRun : Run {} noFacts where
  state
    | 0 => initial false
    | 1 => helloSent
    | 2 => helloHead
    | 3 => helloBody
    | _ => helloComplete
  input
    | 0 => .app (.request helloRequest .none false)
    | 1 => .responseHead helloResponse (.length 51)
    | 2 => .content helloContent
    | 3 => .endBody []
    | _ => .blank
  observation := fun _ => .silent
  start := ⟨false, none, rfl⟩
  step n := by
    match n with
    | 0 =>
      apply Transition.move _ _ _ (by decide)
      apply Move.clientRequest
      simp +decide [CanSendRequest, CanPipeline, initial]
    | 1 =>
      apply Transition.move _ _ _ (by decide)
      exact Move.clientFinal _ _ [] _ _ true (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl (by dsimp [Persists]; decide)
    | 2 =>
      apply Transition.move _ _ _ (by decide)
      exact Move.receiveData helloHead (helloReading 0) helloContent (by decide)
        (by dsimp [CanTakeData, helloReading]; decide)
    | 3 =>
      apply Transition.move _ _ _ (by decide)
      exact Move.receiveEnd helloBody (helloReading 51) [] (by decide)
        (by dsimp [CanEnd, helloReading]; decide)
    | _ + 4 =>
      simp only [Nat.add_comm]
      change Transition {} noFacts helloComplete .blank .silent helloComplete
      apply Transition.move _ _ _ (by decide)
      exact Move.clientBlank helloComplete (by decide) (by decide)

example : helloRun.state 4 = helloComplete ∧
    (helloRun.state 4).read = .head ∧
    (helloRun.state 4).user =
      [.responseHead 0 helloResponse 200, .content 0 helloContent, .endMessage 0 []] := by
  decide

private def expectRequest : Request :=
  { getRequest with
    method := bytes "PUT", target := .origin (bytes "/somewhere/fun") none
    headers := [⟨bytes "Host", bytes "origin.example.com"⟩,
      ⟨bytes "Content-Type", bytes "video/h264"⟩,
      ⟨bytes "Content-Length", bytes "1234567890987"⟩,
      ⟨bytes "Expect", bytes "100-continue"⟩]
    hostInfo := some (bytes "origin.example.com") }

private def expectReceived : State :=
  receiveRequest (initial true) expectRequest (.length 1234567890987) true

/-- RFC 9110 10.1.1: the example PUT enables immediate 100 without any content input. -/
example :
    Transition {} noFacts (initial true) (.requestHead expectRequest (.length 1234567890987))
      .silent expectReceived ∧
    Transition {} noFacts expectReceived .drive .silent
      (sendContinue expectReceived (exchange (initial true) expectRequest (.length 1234567890987) true)) := by
  constructor
  · apply Transition.move _ _ _ (by decide)
    exact Move.serverHead _ _ _ true (by decide) (by decide) (by decide) rfl rfl
      (by dsimp [Persists]; decide) (by decide) (by decide) (by decide)
  · apply Transition.move _ _ _ (by decide)
    exact Move.continueNow _ _ [] (by decide) (by decide) (by decide) (by decide) rfl

private def upgradeRequest : Request :=
  { getRequest with
    target := .origin (bytes "/hello") none
    headers := [⟨bytes "Host", bytes "www.example.com"⟩,
      ⟨bytes "Connection", bytes "upgrade"⟩,
      ⟨bytes "Upgrade", bytes "websocket, IRC/6.9, RTA/x11"⟩]
    hostInfo := some (bytes "www.example.com") }

private def upgradeResponse : Response :=
  { okResponse with
    status := 101, reason := bytes "Switching Protocols"
    headers := [⟨bytes "Connection", bytes "upgrade"⟩, ⟨bytes "Upgrade", bytes "websocket"⟩] }

/-- RFC 9110 7.8: the example selects the offered websocket protocol. -/
example : UpgradeReceived (exchange (initial false) upgradeRequest .none true) upgradeResponse := by
  dsimp only [UpgradeReceived]
  decide

/-- RFC 9110 7.8: an unoffered protocol cannot be selected instead. -/
example : ¬ UpgradeReceived (exchange (initial false) upgradeRequest .none true)
    { upgradeResponse with headers :=
      [⟨bytes "Connection", bytes "upgrade"⟩, ⟨bytes "Upgrade", bytes "unoffered"⟩] } := by
  dsimp only [UpgradeReceived]
  decide

private theorem response_needs_pending {cfg : Config} {facts : ApplicationFacts}
    {s t : State} {r : Response} {k : BodyKind} (h : Move cfg facts s (.responseHead r k) t) :
    s.pending ≠ [] := by
  cases h <;> simp_all

/-- RFC 9112 9.2: the hello response without its request is a rejected run. -/
private theorem unsolicited_hello_rejected : ¬ ∃ t, Transition {} noFacts (initial false)
    (.responseHead helloResponse (.length 51)) .silent t := by
  rintro ⟨t, h⟩
  cases h with
  | move _ _ _ hm => exact response_needs_pending hm rfl

private def unsolicitedHello : Nat → Input
  | 0 => .responseHead helloResponse (.length 51)
  | _ => .blank

example : ¬ ∃ r : Run {} noFacts, r.state 0 = initial false ∧
    r.input = unsolicitedHello ∧ r.observation 0 = .silent := by
  rintro ⟨r, hs, hi, ho⟩
  apply unsolicited_hello_rejected
  exact ⟨r.state 1, by simpa [hs, hi, ho, unsolicitedHello] using r.step 0⟩

/-! ## HTTP over TLS (RFC 9112 9.7, 9.8)

RFC 9112 9.7: "All HTTP data MUST be sent as TLS \"application data\"". RFC 9112
9.8: "Clients MUST send a closure alert before closing the connection." and
"Servers MUST attempt to initiate an exchange of closure alerts with the client
before closing the connection." The engine reaches TLS only through its
transport FIFO, so the rule is on the order of the commands the transport
takes.
-/

/-- The command a transition hands to the transport, if any. -/
def taken : Observation → List TransportOut
  | .transport (some x) => [x]
  | _ => []

/-- The commands the transport takes along a run of transitions, in order. -/
inductive Takes (cfg : Config) (facts : ApplicationFacts) :
    State → List TransportOut → State → Prop where
  | nil (s : State) : Takes cfg facts s [] s
  | step {s t u : State} {i : Input} {o : Observation} {outs : List TransportOut} :
      Takes cfg facts s outs t → Transition cfg facts t i o u →
      Takes cfg facts s (outs ++ taken o) u

/-- The TLS actions behind the commands, as INTERFACE gives the layer below: a
write is sent as application data (`octets` is its encoding); a half-close
sends the closure alert; a close sends the closure alert unless one went
already, then closes the transport without waiting for the peer's (RFC 9112
9.8). `alerted`: a closure alert was sent. -/
def tlsActions (octets : TransportOut → Bytes) :
    Bool → List TransportOut → List Http1Spec.TlsEvent
  | _, [] => []
  | alerted, .halfClose :: rest =>
    (if alerted then [] else [.sendClosureAlert]) ++ tlsActions octets true rest
  | alerted, .close :: rest =>
    (if alerted then [] else [.sendClosureAlert]) ++ .close :: tlsActions octets true rest
  | alerted, x :: rest => .sendHttpApplicationData (octets x) :: tlsActions octets alerted rest

/-- RFC 9112 9.7, 9.8: on every run from construction, over a TLS connection
whose handshake is complete, the TLS actions behind the commands the transport
takes meet the protocol's `Http1Spec.TlsTraceOk`, for a client and for a
server: every HTTP octet goes as application data before any closure alert,
and no close comes without one. This is the engine's part: it queues no write
after a half-close or a close, and nothing after a close. That the layer below
does send the alert (`tlsActions`) is the TLS engine's. -/
def TlsRefines (cfg : Config) (facts : ApplicationFacts) : Prop :=
  ∀ (server : Bool) (recovery : Option Recovery) (t : State) (outs : List TransportOut)
    (octets : TransportOut → Bytes),
    Takes cfg facts (initial server recovery) outs t →
    Http1Spec.TlsTraceOk (!server) (.handshakeComplete :: tlsActions octets false outs)

/-! ## INTERFACE in Lean

The boundary of INTERFACE above, as definitions. Inputs are `Input`; outputs
are `Observation`: `TransportOut` goes to the codec's encoder, `UserOut` to the
application. Configuration is `Config` with `ApplicationFacts`, plus the
codec's `Http1Spec.Interface.DecoderConfig`.

* Below: the codec of `Http1ProtoSpec`. `CodecFeeds` gives the inputs for a
  message from the decoder's report: `CodecInput` turns its events into
  inputs, `EofInput` the end of the stream, `stoppedInBody` a response body the
  decoder stopped reading; `.blank` and `.extra` come from
  skipped empty lines and from octets a client gets with no request
  outstanding. `Offered` says which input the lower layer gives next in a
  state, also mid-message after the engine stops decoding (`.discard`), and
  `Fed` interleaves them with the other inputs. The engine writes through an
  encoder (`Encodes`), with the sender context `RequestCtxOk` and
  `ResponseCtxOk` fix from this state, `Config`, `ApplicationFacts` and
  `SendFacts`. `Obligations.consumes` takes
  `Http1Spec.Interface.CodecObligations` as its premise, which the reference
  codec meets (`Http1Satisfiable.Joint`: `http1_joint`); `requestHeadTaken` and
  `responseHeadTaken` give that the encoder takes the head of every message
  the RFC lets the sender send.
* Above: the application's `Command`s and the `UserOut` FIFO, as `Transition`
  states them.

`Obligations`, at the end, is what an engine implementation proves.
-/

namespace Interface

/-- The engine diagnosis for a protocol request error (RFC 9112 2.2-8; RFC 9110
4.2, 5.4, 9.3.6, 10.1.1, 15). Whitespace before a colon and a rejected obs-fold
are answered as RFC 9112 2.2 recommends: 400, then closure. No protocol error
maps to `oldTransferEncoding` or `repeatedChunked`: the protocol delivers an
HTTP/1.0 request with Transfer-Encoding and requires closing after it
(`Http1Spec.closeRequired`, here `faultyReuse`), and has no error for chunked
applied twice. Chunk extensions over the limit are `extensionsTooLarge` (RFC
9112 7.1.1), and a request for an https resource on a connection not secured
for its origin is `misdirected`, answered 421 (RFC 9110 7.4, 15.5.20).

An invalid request-line is answered 400, then closure, one of the two answers
RFC 9112 3 recommends. No protocol error maps to `redirect`: RFC 9112 3 allows a
301 only "with the request-target properly encoded", the decoder's
`rejectedHead` carries no request-target, and the protocol spec defines no
encoding of an invalid one, so the interface has no Location it could tie to
the request. -/
inductive ErrorFor : Http1Spec.RequestError → Error → Prop where
  | wsBeforeColon : ErrorFor .wsBeforeColon .malformed
  | obsFold : ErrorFor .obsFold .malformed
  | host : ErrorFor .host .badHost
  | targetTooLong : ErrorFor .targetTooLong .targetTooLong
  | headerTooLarge : ErrorFor .headerTooLarge .fieldsTooLarge
  | trailerTooLarge : ErrorFor .trailerTooLarge .fieldsTooLarge
  | methodTooLong : ErrorFor .methodTooLong .methodTooLong
  | connectPort : ErrorFor .connectPort .badTargetPort
  | httpEmptyHost : ErrorFor .httpEmptyHost .badHost
  | userinfo : ErrorFor .userinfo .badHost
  | expectationFailed : ErrorFor .expectationFailed .expectationFailed
  | teNotChunkedFinal : ErrorFor (.framing .teNotChunkedFinal) .nonfinalChunked
  | invalidContentLength : ErrorFor (.framing .invalidContentLength) .invalidLength
  | bothClTe : ErrorFor (.framing .bothClTe) .bothFraming
  | repeatedClRejected : ErrorFor (.framing .repeatedClRejected) .repeatedLength
  | invalidTransferEncoding : ErrorFor (.framing .invalidTransferEncoding) .nonfinalChunked
  | unknownCoding : ErrorFor .unknownCoding .unknownCoding
  | chunkedParams : ErrorFor .chunkedParams .codingParameters
  | compressionParams : ErrorFor .compressionParams .codingParameters
  | badChunked : ErrorFor .badChunked .brokenChunked
  | badRequestLine : ErrorFor .badRequestLine .malformed
  | versionNotSupported : ErrorFor .versionNotSupported .unsupportedVersion
  | lengthRequired : ErrorFor .lengthRequired .lengthRequired
  | contentTooLarge : ErrorFor .contentTooLarge .contentTooLarge
  | chunkExtTooLarge : ErrorFor .chunkExtTooLarge .extensionsTooLarge
  | misdirected : ErrorFor .misdirected .misdirected
  | malformed : ErrorFor .malformed .malformed

/-- Every status the engine may send for the diagnosis is one the protocol
allows for the error. -/
theorem ErrorFor.status {e : Http1Spec.RequestError} {x : Error} {s : Nat}
    (h : ErrorFor e x) (hs : ErrorStatus x s) : Http1Spec.ErrorStatusOk e s := by
  cases h <;>
    simp_all [ErrorStatus, Http1Spec.ErrorStatusOk, Http1Spec.isClientError,
      Http1Spec.isErrorStatus] <;> omega

/-- An error after which the protocol requires closure gets a diagnosis the
engine closes after. -/
theorem ErrorFor.closes {e : Http1Spec.RequestError} {x : Error} (h : ErrorFor e x) :
    Http1Spec.ErrorMustClose e = true → ErrorCloses x = true := by
  cases h <;> simp [Http1Spec.ErrorMustClose, ErrorCloses]

/-- The engine diagnosis for a response the client discards (RFC 9112 6.3
items 3 and 5; RFC 9110 5.5, 8.6). -/
def responseError : Option Http1Spec.FramingError → Error
  | some .invalidContentLength => .invalidLength
  | some .bothClTe => .bothFraming
  | some .repeatedClRejected => .repeatedLength
  | some .teNotChunkedFinal => .nonfinalChunked
  | some .invalidTransferEncoding | none => .malformed

/-- How a decoder event becomes an engine input, for the side being read. -/
inductive CodecInput : Http1Spec.Interface.Side → Http1Spec.Interface.Event → Input → Prop where
  | requestHead (r : Request) (kind : BodyKind) :
      CodecInput .request (.requestHead r kind) (.requestHead r kind)
  | rejectedRequest (r : Request) (kind : BodyKind) (e : Http1Spec.RequestError) (x : Error) :
      ErrorFor e x → CodecInput .request (.rejectedRequest r kind e) (.rejectedRequest r kind x)
  | rejectedHead (e : Http1Spec.RequestError) (method : Bytes) (x : Error) :
      ErrorFor e x → CodecInput .request (.rejectedHead e method) (.rejectedHead x method)
  | unsafeRequest (method : Bytes) :
      CodecInput .request (.unsafeRequest method) (.rejectedHead .malformed method)
  | brokenRequest (e : Http1Spec.RequestError) (x : Error) :
      ErrorFor e x → CodecInput .request (.brokenBody e) (.brokenBody x)
  | responseHead (method : Bytes) (fields : List Field) (r : Response) (kind : BodyKind) :
      CodecInput (.response method fields) (.responseHead r kind) (.responseHead r kind)
  | rejectedResponse (method : Bytes) (fields : List Field)
      (framing : Option Http1Spec.FramingError) :
      CodecInput (.response method fields) (.rejectedResponse framing)
        (.rejectedHead (responseError framing) method)
  | brokenResponse (method : Bytes) (fields : List Field) (e : Http1Spec.RequestError) :
      CodecInput (.response method fields) (.brokenBody e) (.brokenBody .brokenChunked)
  /-- RFC 9110 5.5: the message is dropped after its head was delivered; the
  server answers 400 and closes, the client records an error and closes. -/
  | unsafeTrailers (side : Http1Spec.Interface.Side) :
      CodecInput side .unsafeTrailers (.brokenBody .malformed)
  | content (side : Http1Spec.Interface.Side) (data : Bytes) :
      CodecInput side (.content data) (.content data)
  | endBody (side : Http1Spec.Interface.Side) (trailers : List Field) :
      CodecInput side (.endBody trailers) (.endBody trailers)

/-- RFC 9112 8, 9.8: the end of the stream, after the events of every message
completed before it. Over TLS, `closed` means a valid closure alert arrived.
`leftover` says octets of an unfinished head remain. -/
inductive EofInput : Http1Spec.ConnEnd → Bool → Input → Prop where
  | closed (leftover : Bool) : EofInput .closed leftover (.eof true leftover)
  | closedWithError (leftover : Bool) : EofInput .closedWithError leftover (.eof false leftover)

/-- The decoder's head-only kinds are the engine's empty bodies, plus the
switches, which hand the connection over (RFC 9112 6.3; RFC 9110 7.8, 9.3.6). -/
theorem headOnly_of_emptyBody (k : BodyKind) :
    emptyBody k = true → Http1Spec.Interface.headOnly k = true := by
  cases k <;> (try rename_i n; cases n) <;> simp [emptyBody, Http1Spec.Interface.headOnly]

theorem emptyBody_of_headOnly (k : BodyKind) : Http1Spec.Interface.headOnly k = true →
    k ≠ .tunnel → k ≠ .switched → emptyBody k = true := by
  cases k <;> (try rename_i n; cases n) <;> simp [emptyBody, Http1Spec.Interface.headOnly]

/-- A body that runs to the close is the same notion on both sides. -/
theorem closeDelimited_eq_toClose (k : BodyKind) :
    closeDelimited k = Http1Spec.Interface.toClose k := by
  cases k <;> rfl

/-- What the encoder's sender context needs that `State`, `Config` and
`ApplicationFacts` do not hold. The owner and the application supply it once
per connection (Rust: the encoder's configuration). It is a parameter of
`Obligations`, so no message chooses its own value to excuse a violation.

* `listBased`, `connectionSpecific`, `endToEnd`, `trailerAllowed`: field
  definitions beyond the ones the protocol spec knows (RFC 9110 5.3, 6.5.1,
  7.6.1).
* `toProxy`, `otherDefaultPort`: a client's connection goes to a proxy (RFC
  9112 3.2.2), and the default ports of schemes other than http and https.
* `serverRejectedHigherVersion`: a client learned, from an earlier response,
  that the server mishandles HTTP/1.1 (RFC 9110 6.2).
* `sensitiveField`: application-sensitive fields a TRACE must not carry (RFC
  9110 9.3.8).
* `getLength`: for a request, the content length a GET of its target would get
  (RFC 9110 8.6), from the application's resources. It is fixed for the
  connection: the response command carries no length, so a representation that
  changes during the connection is not described (see the report).
* `layerBelow`, `prefers`, `upgradeAcceptable`: the server's protocol order and
  the protocols it accepts (RFC 9110 7.8, 15.5.22).
* `clientNeedsDowngrade`: the server knows or suspects that the client of this
  request cannot process HTTP/1.1 responses (RFC 9112 2.3).
* `ownLimits`: the size limits of this endpoint's own decoder (RFC 9110 2.3).
  `Obligations.ownLimits` holds it to the decoder configuration, so the
  encoder generates no field line, header section or trailer section longer
  than the decoder of the same endpoint holds.
* `secured`: a client's connection is secured for the origin of the requests
  sent on it, TLS below with the server authenticated, before any request is
  written (RFC 9110 4.2.2, 4.3.4). From the owner that established the
  connection.
* `requestLengthKnown`, `originAcceptsContent`, `anticipatesContent`: for a
  request, its body length is known in advance (RFC 9112 6.3); the origin
  server has indicated that content in this GET, HEAD or DELETE request has a
  purpose (RFC 9110 9.3.1, 9.3.2, 9.3.5); the methods beyond POST and PUT that
  give content a meaning (RFC 9110 8.6).
* `challengeApplies`, `allowedMethods`: for the request a 401 or 405 answers,
  the WWW-Authenticate values that hold a challenge applicable to its target
  resource (RFC 9110 15.5.2) and the methods that resource supports (15.5.6).
* `fieldsIn200`, `representationHeader`, `multipleParts`, `singleRangeRequest`,
  `boundaryParam`: for a 206 or 304, the names of the fields the 200 (OK)
  response to the same request would carry, the representation header fields
  beyond the known ones, whether the 206 transfers multiple parts, whether the
  request asked for a single range, and the Content-Type values that carry a
  boundary parameter (RFC 9110 15.3.7, 15.3.7.1, 15.3.7.2, 15.4.5, 14.6).
* `putSavedUnchanged`: the representation data of this PUT request was saved
  without transformation (RFC 9110 9.3.4).
* `responseLengthKnown`: the length of the content of the application's
  response to this request is known when its head is generated (RFC 9112 6.3).
* `fieldsAsGet`: for a HEAD request, the header fields with these names are
  the ones the server would send for GET, less those determined only while
  generating the content (RFC 9110 9.3.2). -/
structure SendFacts where
  listBased : Bytes → Bool
  connectionSpecific : Bytes → Bool
  endToEnd : Bytes → Bool
  trailerAllowed : Bytes → Bool
  toProxy : Bool
  otherDefaultPort : Bytes → Option Bytes
  serverRejectedHigherVersion : Bool
  sensitiveField : Field → Bool
  getLength : Request → Option Nat
  layerBelow : Bytes → Bytes → Bool
  prefers : Bytes → Bytes → Bool
  upgradeAcceptable : List Bytes
  clientNeedsDowngrade : Request → Bool
  ownLimits : Http1Spec.Limits
  secured : Bool
  requestLengthKnown : Request → Bool
  originAcceptsContent : Request → Bool
  anticipatesContent : Bytes → Bool
  challengeApplies : Request → Bytes → Bool
  allowedMethods : Request → List Bytes
  fieldsIn200 : Request → List Bytes
  representationHeader : Bytes → Bool
  multipleParts : Request → Bool
  singleRangeRequest : Request → Bool
  boundaryParam : Bytes → Bool
  putSavedUnchanged : Request → Bool
  responseLengthKnown : Request → Bool
  fieldsAsGet : Request → List Bytes → Bool

/-- RFC 9112 3.2, 6.1, 6.3, 9.3; RFC 9110 6.2, 6.5.1, 7.6.1, 9.3.8, 10.1.1: the
context a request is encoded in comes from this connection, not chosen to
excuse a violation. `wait` is the command's `waitFor100`. This engine supports
persistent connections (`Persists`, `closesResponse`), so `persistent` is true
(RFC 9112 9.3). Only `targetUri` and `serverWide` are left to the encoder: the
request's own Host and request-target determine them up to what the wire does
not show (RFC 9112 3.2-3.2.4), so no choice of them admits a request that
another choice would not. `r` is the request being encoded.

* `secured`, `ownLimits`: the connection's (RFC 9110 4.2.2, 2.3).
* `closesAfter`: false. This engine intends no closure that a request does
  not state: it closes after a response only where the request or the response
  says so (`closesResponse`), and any other closure (timeout, the
  application's close, an error) has a cause that arises after the request was
  generated (RFC 9112 9.6).
* `lengthKnown`, `originAcceptsContent`, `anticipatesContent`: the
  application's facts for this request (RFC 9112 6.3; RFC 9110 8.6, 9.3.1,
  9.3.2, 9.3.5). -/
def RequestCtxOk (cfg : Config) (sf : SendFacts) (s : State) (wait : Bool) (r : Request)
    (ctx : Http1Spec.ClientSendCtx) : Prop :=
  ctx.peerIs11 = (cfg.peerKnown11 || s.peer11) ∧ ctx.waitsFor100 = wait ∧
  ctx.persistent = true ∧ ctx.toProxy = sf.toProxy ∧
  ctx.otherDefaultPort = sf.otherDefaultPort ∧ ctx.listBased = sf.listBased ∧
  ctx.trailerAllowed = sf.trailerAllowed ∧ ctx.connectionSpecific = sf.connectionSpecific ∧
  ctx.endToEnd = sf.endToEnd ∧
  ctx.serverRejectedHigherVersion = sf.serverRejectedHigherVersion ∧
  ctx.sensitiveField = sf.sensitiveField ∧
  ctx.secured = sf.secured ∧ ctx.ownLimits = sf.ownLimits ∧ ctx.closesAfter = false ∧
  ctx.lengthKnown = sf.requestLengthKnown r ∧
  ctx.originAcceptsContent = sf.originAcceptsContent r ∧
  ctx.anticipatesContent = sf.anticipatesContent

/-- RFC 9112 2.3, 9.3; RFC 9110 6.5.1, 6.6.1, 7.6.1, 7.8, 8.6, 10.1.1, 15.2: the
context a response is encoded in is the request it answers, this connection's
clock, the application's facts and `SendFacts`; every field is fixed.

* The clock: `clockNow` is exactly the validated UTC reading returned by
  `cfg.dateAt s.now`. Generated error responses render that same date as IMF
  (RFC 9110 5.6.7, 6.6.1). The old byte equality could be unsatisfiable for a
  malformed clock string; no sender context can render such a string.
* `getLength`: an engine error response to a GET carries `errorRepresentation`,
  so its length; otherwise the application's `SendFacts.getLength` (RFC 9110 8.6).
* `honorsRequest`: the application's `upgradeHonors` for this request (RFC 9110
  7.8), as `UpgradeAllowed` uses it.
* `persistent`: true, as for requests (RFC 9112 9.3).
* `ownLimits`: the connection's (RFC 9110 2.3).
* `challengeApplies`, `allowedMethods`, `fieldsIn200`, `representationHeader`,
  `multipleParts`, `singleRangeRequest`, `boundaryParam`, `putSavedUnchanged`:
  the application's facts for the request answered (RFC 9110 9.3.4, 15.3.7,
  15.4.5, 15.5.2, 15.5.6).
* `lengthKnown`: an engine error response has no content, so its length is
  known; otherwise the application's `responseLengthKnown` (RFC 9112 6.3).
* `fieldsAsGet`: an engine error response has the same fields whatever the
  method; otherwise the application's `fieldsAsGet` (RFC 9110 9.3.2). -/
def ResponseCtxOk (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts) (s : State)
    (e : Exchange) (ctx : Http1Spec.ServerSendCtx) : Prop :=
  ctx.method = e.request.method ∧ ctx.requestVersion = e.request.version ∧
  ctx.requestFields = e.request.headers ∧ ctx.beforeContentRead = !e.received ∧
  ctx.hasClock = (cfg.dateAt s.now).isSome ∧
  ctx.clockNow = (cfg.dateAt s.now).map (·.date) ∧
  ctx.getLength = (match e.error with
    | some (reason, _) => some (errorRepresentation reason).length
    | none => sf.getLength e.request) ∧
  ctx.persistent = true ∧ ctx.listBased = sf.listBased ∧
  ctx.trailerAllowed = sf.trailerAllowed ∧ ctx.connectionSpecific = sf.connectionSpecific ∧
  ctx.endToEnd = sf.endToEnd ∧ ctx.layerBelow = sf.layerBelow ∧ ctx.prefers = sf.prefers ∧
  ctx.upgradeAcceptable = sf.upgradeAcceptable ∧
  ctx.clientNeedsDowngrade = sf.clientNeedsDowngrade e.request ∧
  (∀ ps, ctx.honorsRequest ps = true ↔ facts.upgradeHonors e.request ps) ∧
  ctx.ownLimits = sf.ownLimits ∧
  ctx.challengeApplies = sf.challengeApplies e.request ∧
  ctx.allowedMethods = sf.allowedMethods e.request ∧
  ctx.fieldsIn200 = sf.fieldsIn200 e.request ∧
  ctx.representationHeader = sf.representationHeader ∧
  ctx.multipleParts = sf.multipleParts e.request ∧
  ctx.singleRangeRequest = sf.singleRangeRequest e.request ∧
  ctx.boundaryParam = sf.boundaryParam ∧
  ctx.putSavedUnchanged = sf.putSavedUnchanged e.request ∧
  ctx.lengthKnown = (e.error.isSome || sf.responseLengthKnown e.request) ∧
  ∀ ns, ctx.fieldsAsGet ns = (e.error.isSome || sf.fieldsAsGet e.request ns)

/-- RFC 9110 3.3: the context a response is encoded in comes from the request it
answers and the clock. Two states that differ in every other request, earlier or
later, give the same context. -/
theorem ResponseCtxOk.of_request_alone {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {s t : State} {e : Exchange} {ctx : Http1Spec.ServerSendCtx} (now : t.now = s.now)
    (h : ResponseCtxOk cfg facts sf s e ctx) : ResponseCtxOk cfg facts sf t e ctx := by
  unfold ResponseCtxOk at h ⊢
  rw [now]
  exact h

/-- The states a connection reaches from construction by transitions of this
spec (RFC 9112 9.1). -/
inductive Reachable (cfg : Config) (facts : ApplicationFacts) : State → Prop where
  | start (server : Bool) (recovery : Option Recovery) :
      Reachable cfg facts (initial server recovery)
  | step {s t : State} {i : Input} {o : Observation} :
      Reachable cfg facts s → Transition cfg facts s i o t → Reachable cfg facts t

/-- The message the decoder reads next in this state (RFC 9112 9.2): a request
for a server; for a client, the response to the oldest outstanding request,
with that request's method and fields (`decoderMethod`). A client with no
outstanding request has none. -/
def DecoderSide (s : State) : Option Http1Spec.Interface.Side :=
  if s.server then some .request
  else s.pending.head?.map (fun e => .response e.request.method e.request.headers)

/-- The same events with the content cut differently: the two lists are equal
once adjacent content is joined (`Http1Spec.Interface.joinContent`), and no
content event of `cut` is empty. Content is a sequence of octets, and where a
chunk, a segment or a report cuts it carries no meaning (RFC 9112 2.2, 6.3,
7.1), so the lower layer may hand the engine the content of a report in any
nonempty pieces. An empty piece is never given: it carries no octet, and
`CanTakeData` takes none. -/
def Recut (evs cut : List Http1Spec.Interface.Event) : Prop :=
  Http1Spec.Interface.joinContent cut = Http1Spec.Interface.joinContent evs ∧
    ∀ d, Http1Spec.Interface.Event.content d ∈ cut → d ≠ []

/-- A client's decoder stopped inside a response body: its report is a response
head with a body, then content only, with no event that ends or breaks the
body. With `stop = some .close` and the stream still open this is a decoder
that gave up on the body (`Http1Spec.ClientOutcome.abort`: a trailer section or
a size it will not hold; RFC 9112 9.5, RFC 9110 5.4), or one that found the
chunked coding broken and reported no event for it (RFC 9112 8). Either way the
response is incomplete. A server's report never has this shape with the stream
open (`Http1Spec.Interface.RequestBodyOk`). -/
def stoppedInBody : Http1Spec.Interface.Side → List Http1Spec.Interface.Event → Bool
  | .response _ _, .responseHead _ kind :: evs =>
    !Http1Spec.Interface.headOnly kind &&
      evs.all (fun ev => match ev with | .content _ => true | _ => false)
  | _, _ => false

/-- The inputs the lower layer gives the engine for `bytes`, read from the first
octet of a message on this side (`DecoderSide` when the message starts), with
the stream's end `conn` so far (RFC 9112 2.2, 6.3, 8, 9.2):

* `.blank` for empty lines the decoder skips before the start-line, at most as
  many as it ignores (RFC 9112 2.2, 9.2; `Move.serverBlank`, `Move.clientBlank`);
* then the image under `CodecInput` of each event the decoder reports, with the
  content in any cut (`Recut`; RFC 9112 2.2, 6.3, 7.1). The earlier form took
  the report's own cut and no other. A decoder's report is a function of all the
  octets so far, so a decoder fed whole segments re-cuts the content between two
  reports, and inputs taken from its earlier report were no prefix of the later
  one (`Http1Satisfiable.Cuts`: `codecFeeds_of_exact`,
  `exact_feeds_reject_recut`);
* then, when the stream has ended and the report stops the connection, the end
  of the stream (`EofInput`), with `leftover` when octets came but no event did.
  A report that ends at a message boundary leaves the end to the next message.
* then, when the stream is still open and a client's decoder has stopped inside
  a response body (`stoppedInBody`), `.brokenBody .incomplete`: the response is
  incomplete and the client closes (RFC 9112 8, 9.5; `Move.bodyFailure`). The
  earlier form gave nothing here, so the engine stayed in the body of a
  response its decoder had stopped reading (`Http1SpecDone.Fixes`:
  `old_feed_gives_nothing`).
* A client with no outstanding request reads no message: any nonempty prefix
  of the available octets can be `.extra` (RFC 9112 6.3, 9.2; `Move.extra`), and
  an end with no octets is the end of the stream. A surplus-data inspection
  must fit its output queue too: insisting on the whole accumulated buffer
  prevented pulling a smaller segment under flow control (RFC 9112 9.5). -/
def CodecFeeds (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (server : Bool) (side : Option Http1Spec.Interface.Side) (bytes : Bytes)
    (conn : Http1Spec.ConnEnd) (inputs : List Input) : Prop :=
  match side with
  | some side =>
    let rep := dec.read dcfg side bytes conn
    ∃ blanks cut evs eof, blanks ≤ dcfg.choices.emptyLinesBefore server ∧
      Recut rep.events cut ∧ Http1Spec.Each2 (CodecInput side) cut evs ∧
      (if conn ≠ .open ∧ rep.stop = some .close then
        ∃ i, EofInput conn (rep.events.isEmpty && !bytes.isEmpty) i ∧ eof = [i]
       else if rep.stop = some .close ∧ stoppedInBody side rep.events = true then
        eof = [.brokenBody .incomplete]
       else eof = []) ∧
      inputs = List.replicate blanks .blank ++ evs ++ eof
  | none =>
    (∃ data, data ≠ [] ∧ data <+: bytes ∧ inputs = [.extra data]) ∨
    (bytes = [] ∧ conn ≠ .open ∧ ∃ i, EofInput conn false i ∧ inputs = [i])

/-- The inputs only the lower layer gives: decoder events and the end of the
stream. The others come from the application (`.app`), the clock (`.tick`), the
transport's write side (`.deliveredAll`, `.transportFailed`) and the driver
(`.drive` and the drains). -/
def fromBelow : Input → Bool
  | .requestHead _ _ | .rejectedRequest _ _ _ | .responseHead _ _ | .content _ | .endBody _
  | .rejectedHead _ _ | .brokenBody _ | .blank | .extra _ | .eof _ _ => true
  | _ => false

/-- Where the lower layer is in the octet stream it reads for the engine. -/
structure Wire where
  /-- The octets received since the first octet of the current message. -/
  input : Bytes
  /-- How the stream has ended so far. -/
  conn : Http1Spec.ConnEnd
  /-- The current message's side, fixed when its first input is given. -/
  side : Option Http1Spec.Interface.Side
  /-- The inputs given to the engine since the current message started. -/
  taken : List Input

/-- The side the current message is read on: `DecoderSide` when it starts. -/
def Wire.sideIn (w : Wire) (s : State) : Option Http1Spec.Interface.Side :=
  if w.taken = [] then DecoderSide s else w.side

/-- An input the lower layer may give next in state `s` (RFC 9112 6.3, 8, 9.3,
9.6):

* While the engine reads a head or a body: the next input of the decoder's
  report on the octets so far (`CodecFeeds`), after those already given. The
  report's content comes in any cut (`Recut`): after the inputs already given,
  `.content d` is offered for every nonempty `d` that starts the content the
  report has beyond them, and the end of the body only once all of it was given
  (RFC 9112 2.2, 6.3, 7.1). So an engine with room for fewer octets than the
  report holds is offered a shorter piece (`Http1Satisfiable.Cuts`:
  `offered_shorter_cut`).
* In `.discard` the engine drains without decoding, so the lower layer gives
  the octets that arrive as `.content`, then the end of the stream (RFC 9112
  9.3: read the whole body or close; 9.6: read on after closing). This holds
  however the engine got there, also in the middle of a message: after a
  closing early final response, a body error or a local close.
* In `.paused` (a pending CONNECT or Upgrade) the octets wait for the
  connection's next owner; only the end of the stream is given
  (`Move.pausedEof`).
* In `.ended`, nothing. -/
def Offered (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (s : State) (w : Wire) (i : Input) : Prop :=
  match s.read with
  | .head | .body _ => ∃ ins, CodecFeeds dcfg dec s.server (w.sideIn s) w.input w.conn ins ∧
      w.taken ++ [i] <+: ins
  | .discard => (∃ d, d ≠ [] ∧ d <:+: w.input ∧ i = .content d) ∨
      (w.conn ≠ .open ∧ ∃ l, EofInput w.conn l i)
  | .paused => w.conn ≠ .open ∧ ∃ l, EofInput w.conn l i
  | .ended => False

/-- The engine's state and the lower layer's position, from construction (RFC
9112 9.1). Octets arrive; the lower layer gives an offered input; the
application, the clock, the transport or the driver give any other input, in
any order between them (RFC 9110 10.1.1: a 100 goes out before the content it
asks for arrives); and once a message's report ends at a boundary with every
input given, the next message starts at the octets after it. "Every input
given" is up to the cut of the content: the inputs taken are the inputs of the
report with its content in some cut (`CodecFeeds`, `Recut`). -/
inductive Fed (cfg : Config) (facts : ApplicationFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder) :
    State → Wire → Prop where
  | start (server : Bool) (recovery : Option Recovery) :
      Fed cfg facts dcfg dec (initial server recovery) ⟨[], .open, none, []⟩
  | arrive {s : State} {w : Wire} (more : Bytes) (conn : Http1Spec.ConnEnd) :
      Fed cfg facts dcfg dec s w → w.conn = .open →
      Fed cfg facts dcfg dec s { w with input := w.input ++ more, conn }
  | lower {s t : State} {w : Wire} {i : Input} {o : Observation} :
      Fed cfg facts dcfg dec s w → Offered dcfg dec s w i → Transition cfg facts s i o t →
      Fed cfg facts dcfg dec t { w with side := w.sideIn s, taken := w.taken ++ [i] }
  | other {s t : State} {w : Wire} {i : Input} {o : Observation} :
      Fed cfg facts dcfg dec s w → fromBelow i = false → Transition cfg facts s i o t →
      Fed cfg facts dcfg dec t w
  | next {s : State} {w : Wire} {side : Http1Spec.Interface.Side} {rest : Bytes} :
      Fed cfg facts dcfg dec s w → w.side = some side → w.taken ≠ [] →
      (dec.read dcfg side w.input w.conn).stop = some (.next rest) →
      CodecFeeds dcfg dec s.server w.side w.input w.conn w.taken →
      Fed cfg facts dcfg dec s { w with input := rest, taken := [] }

/-- Whether the server closes after this response, as the encoder is told:
the `Connection: close` option of an interim response, and `closesResponse`
for a final one (RFC 9112 9.3, 9.6). -/
def ResponseCloses (e : Exchange) (r : Response) (kind : BodyKind) : Bool :=
  if informational r.status then option r.headers "close" else closesResponse e r kind

/-- The `waitFor100` of a request command; no other input writes a request. -/
def commandWait : Input → Bool
  | .app (.request _ _ wait) | .app (.retry _ _ _ wait) => wait
  | _ => false

/-- The transport outputs a step from `s` to `t` queued: what follows the
longest part of `t`'s FIFO kept, in order, from `s`'s, which a step only drains
or cancels (`cancelRequests`). -/
def NewWrites (s t : State) (outs : List TransportOut) : Prop :=
  ∃ kept, t.transport = kept ++ outs ∧ kept.Sublist s.transport ∧
    ∀ kept' outs', t.transport = kept' ++ outs' → kept'.Sublist s.transport →
      kept'.length ≤ kept.length

/-- The encoder calls behind transport outputs queued in state `s`, from the
encoder state of the message being written (`none`: between messages). A head
is encoded in the context `RequestCtxOk` or `ResponseCtxOk` gives from `s`, a
response for the oldest pending request; content and the end of the body in the
message's encoder state. No call is refused. A head is a head: its content and
trailers are empty, since the encoder's obligations describe only such heads
and the content goes through `.data` and `.finish` (INTERFACE: heads with
"content and trailers initially empty"). So an engine refuses an application
response or request that carries content in its head. Closing ends the
message: a body that runs to the close has no end of its own (RFC 9112 2-7,
6.3 item 8, 9.6; RFC 9110 5-8). -/
inductive Encodes {ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (enc : Http1Spec.Interface.Encoder ε) (s : State)
    (wait : Bool) : Option ε → List TransportOut → Option ε → Prop where
  | nil (w : Option ε) : Encodes cfg facts sf enc s wait w [] w
  | request {r : Request} {kind : BodyKind} {ctx : Http1Spec.ClientSendCtx} {h : Bytes}
      {w w' : Option ε} {outs : List TransportOut} :
      r.content = [] → r.trailers = [] →
      RequestCtxOk cfg sf s wait r ctx → enc.request ctx r kind = some (h, w) →
      Encodes cfg facts sf enc s wait w outs w' →
      Encodes cfg facts sf enc s wait none (.writeRequest r kind :: outs) w'
  | response {e : Exchange} {rest : List Exchange} {r : Response} {kind : BodyKind}
      {ctx : Http1Spec.ServerSendCtx} {h : Bytes} {w w' : Option ε} {outs : List TransportOut} :
      s.pending = e :: rest → r.content = [] → r.trailers = [] →
      ResponseCtxOk cfg facts sf s e ctx →
      enc.response ctx r kind (ResponseCloses e r kind) = some (h, w) →
      Encodes cfg facts sf enc s wait w outs w' →
      Encodes cfg facts sf enc s wait none (.writeResponse r kind :: outs) w'
  | data {st st' : ε} {data out : Bytes} {w' : Option ε} {outs : List TransportOut} :
      enc.content st data = some (out, st') → Encodes cfg facts sf enc s wait (some st') outs w' →
      Encodes cfg facts sf enc s wait (some st) (.data data :: outs) w'
  | finish {st : ε} {trailers : List Field} {out : Bytes} {w' : Option ε}
      {outs : List TransportOut} :
      enc.finish st trailers = some out → Encodes cfg facts sf enc s wait none outs w' →
      Encodes cfg facts sf enc s wait (some st) (.finish trailers :: outs) w'
  | halfClose {w w' : Option ε} {outs : List TransportOut} :
      Encodes cfg facts sf enc s wait none outs w' → Encodes cfg facts sf enc s wait w (.halfClose :: outs) w'
  | close {w w' : Option ε} {outs : List TransportOut} :
      Encodes cfg facts sf enc s wait none outs w' → Encodes cfg facts sf enc s wait w (.close :: outs) w'

/-- A call either transfers the input or leaves its ownership with the
caller. Local application pressure is `busy`; a lower or internal port is
`blocked` and stops pulling. Neither is an HTTP error or a silent drop.
RFC 9112 9.5; invalid local messages have no wire effect (RFC 9112 2-7). -/
inductive Submission (σ : Type) where
  | accepted (state : σ) (observation : Observation)
  | busy (returned : Input)
  | blocked (returned : Input)
  | invalid (returned : Input)
  | closed (returned : Input)

/-- RFC 9112 9.5: only an accepted call transfers its input. -/
def Submission.isAccepted {σ : Type} : Submission σ → Bool
  | .accepted _ _ => true
  | _ => false

/-- RFC 9112 9.5: a refused call returns the exact offered value. Merely
tagging a call busy did not specify what happened to its owned input.
For a Source port this is the item left below; a value API returns it. -/
def Submission.returned {σ : Type} : Submission σ → Option Input
  | .accepted _ _ => none
  | .busy input | .blocked input | .invalid input | .closed input => some input

/-- RFC 9112 2-7: the existing sender requirement, before resource admission.
It remains tied to every newly queued write and its actual encoder state. -/
def WritesPossible {ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε)
    (s : State) (i : Input) (t : State) : Prop :=
  ∀ outs, NewWrites s t outs →
    ∃ w, Encodes cfg facts sf enc s (commandWait i) writing outs w

/-- RFC 9112 2-7, 9.5: distinguish invalid local calls from capacity pressure.
The old Option result could not express the reason for nonacceptance. -/
def Viable {ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) (s : State) (i : Input) : Prop :=
  ∃ o t, Transition cfg facts s i o t ∧ WritesPossible cfg facts sf enc writing s i t

/-- RFC 9112 9.5: at least one semantic transition fits. An HTTP error cannot
stand in for the previously missing resource admission decision. -/
def Admissible (cfg : Config) (facts : ApplicationFacts) (s : State) (i : Input) : Prop :=
  ∃ o t, Admitted cfg facts s i o t

/-- Admission and encoding must describe the same permitted effect. RFC 9112
9.5 does not require choosing an unencodable alternative merely because that
alternative uses fewer descriptors. -/
def WritableAdmission {ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) (s : State) (i : Input) : Prop :=
  ∃ o t, Admitted cfg facts s i o t ∧ WritesPossible cfg facts sf enc writing s i t

/-- RFC 9112 9.5: local submissions receive busy; lower input stays below.
The old single refusal result obscured this ownership distinction. -/
def applicationInput : Input → Bool
  | .app _ => true
  | _ => false

/-- RFC 9112 9.5: busy and blocked require capacity pressure on an otherwise
permitted transition: no transition for the input fits, in descriptors or in
content octets. Pressure is never an HTTP error. Content the application
submits with more octets than the transport queue has room for is busy; the
application submits a shorter piece or drains. Peer content with more octets
than the application queue has room for is blocked and stays below.
Encoder validation may wait until there is room.
Invalid and closed do not take a command or publish bytes. The acceptance
obligation below still requires every encodable admitted call to succeed. -/
def RefusalOk {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (enc : Http1Spec.Interface.Encoder ε) (writing : Option ε) (s : State) (i : Input) :
    Submission σ → Prop
  | .accepted _ _ => True
  | .busy returned => returned = i ∧ applicationInput i = true ∧ (∃ o t, Transition cfg facts s i o t) ∧
      (¬ Admissible cfg facts s i ∨
        (Viable cfg facts sf enc writing s i ∧
          ¬ WritableAdmission cfg facts sf enc writing s i))
  | .blocked returned => returned = i ∧ applicationInput i = false ∧ (∃ o t, Transition cfg facts s i o t) ∧
      (¬ Admissible cfg facts s i ∨
        (Viable cfg facts sf enc writing s i ∧
          ¬ WritableAdmission cfg facts sf enc writing s i))
  | .invalid returned => returned = i ∧ ¬ Viable cfg facts sf enc writing s i
  | .closed returned => returned = i ∧ s.live = false ∧ i ≠ .drainUser ∧ i ≠ .drainTransport

/-- An engine implementation over its own state `σ`, writing through an encoder
with state `ε`: construction on an established connection (RFC 9112 9.1), one
step per input, which accepts it or refuses it with no effect, the view of its
state as `State`, and the encoder state of the message it is writing. Rust: the
engine calls the encoder when it takes an application message, so the encoder
refusing a message refuses the command (INTERFACE: "Invalid application
messages are rejected by that codec before submission"). -/
structure Engine (σ ε : Type) where
  start : Bool → Option Recovery → σ
  step : σ → Input → Submission σ
  view : σ → State
  writing : σ → Option ε

/-- A codec that meets its obligations does not refuse the head of a request a
user agent may send, framed as its kind says. With `Obligations.accepts`, a
valid application request gets through. -/
theorem requestHeadTaken {dec : Http1Spec.Interface.Decoder}
    {dcfg : Http1Spec.Interface.DecoderConfig} {server : Bool} {ε : Type}
    {enc : Http1Spec.Interface.Encoder ε}
    (h : Http1Spec.Interface.CodecObligations dec dcfg server enc)
    {ctx : Http1Spec.ClientSendCtx} {r : Request} {kind : BodyKind} {pieces : List Bytes}
    {trailers : List Field} {bytes : Bytes} (hc : r.content = []) (ht : r.trailers = [])
    (hp : ∀ p ∈ pieces, p ≠ [])
    (ho : Http1Spec.Interface.headOnly kind = true → pieces = [] ∧ trailers = [])
    (hf : Http1Spec.Framing Http1Spec.strictChoices ⟨true, [], 0, r.headers⟩ (.ok kind))
    (hs : Http1Spec.RequestSendRecommended ctx
      { r with content := Http1Spec.concat pieces, trailers } bytes) :
    enc.request ctx r kind ≠ none := by
  intro hn
  exact h.requestComplete ctx r kind pieces trailers bytes hc ht hp ho hf hs
    (by rw [hn]; cases pieces <;> cases trailers <;> rfl)

/-- A codec that meets its obligations does not refuse the head of a response
an origin server may send, framed as its kind says. -/
theorem responseHeadTaken {dec : Http1Spec.Interface.Decoder}
    {dcfg : Http1Spec.Interface.DecoderConfig} {server : Bool} {ε : Type}
    {enc : Http1Spec.Interface.Encoder ε}
    (h : Http1Spec.Interface.CodecObligations dec dcfg server enc)
    {ctx : Http1Spec.ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    {pieces : List Bytes} {trailers : List Field} {bytes : Bytes} (hc : r.content = [])
    (ht : r.trailers = []) (hp : ∀ p ∈ pieces, p ≠ [])
    (ho : Http1Spec.Interface.headOnly kind = true → pieces = [] ∧ trailers = [])
    (hf : Http1Spec.Framing Http1Spec.strictChoices ⟨false, ctx.method, r.status, r.headers⟩
      (.ok kind))
    (hs : Http1Spec.ResponseSendRecommended ctx
      { r with content := Http1Spec.concat pieces, trailers } bytes closes) :
    enc.response ctx r kind closes ≠ none := by
  intro hn
  exact h.responseComplete ctx r kind closes pieces trailers bytes hc ht hp ho hf hs
    (by rw [hn]; cases pieces <;> cases trailers <;> rfl)

/-- The obligations of an engine implementation for a configuration, the
application's facts, the sender facts, the decoder below with its
configuration, and the encoder it writes through. -/
structure Obligations (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) {σ : Type} (impl : Engine σ ε) : Prop where
  /-- RFC 9110 2.3: "a recipient MUST be able to parse and process protocol
  element lengths that are at least as long as the values that it generates for
  those same protocol elements in other messages." The limits every head and
  trailer section is encoded within (`RequestCtxOk`, `ResponseCtxOk`,
  `Http1Spec.SectionWithin`) are the limits of this endpoint's own decoder. -/
  ownLimits : sf.ownLimits = dcfg.limits
  /-- RFC 9112 9.1: construction after establishment, for either side, with
  any recovery the owner carries over, between messages. -/
  start : ∀ server recovery, impl.view (impl.start server recovery) = initial server recovery ∧
    impl.writing (impl.start server recovery) = none ∧
    QueueFits cfg (impl.view (impl.start server recovery))
  /-- Every call has its specified outcome, including local busy refusal;
  accepted inputs preserve bounded queues, in descriptors and in content
  octets. RFC 9112 9.5. -/
  step : ∀ st i, match impl.step st i with
    | .accepted st' o => Admitted cfg facts (impl.view st) i o (impl.view st')
    | refused => RefusalOk cfg facts sf enc (impl.writing st) (impl.view st) i refused
  /-- Above the encoder: every transport output a step queues is encoded, in
  the context this state gives, and the encoder refuses none of them. -/
  writes : ∀ st i st' o outs, Reachable cfg facts (impl.view st) →
    impl.step st i = .accepted st' o → NewWrites (impl.view st) (impl.view st') outs →
    Encodes cfg facts sf enc (impl.view st) (commandWait i) (impl.writing st) outs (impl.writing st')
  /-- An allowed input whose complete effects fit and whose writes the
  encoder takes is accepted. Both FIFOs drain, and enabled internal work
  happens on `drive` when its effects fit (RFC 9112 9.5; RFC 9110 10.1.1).
  The old unconditional demand allowed an undrained pipeline to force
  arbitrary queue growth. Pressure retains the call instead. -/
  accepts : ∀ st i o t, Reachable cfg facts (impl.view st) →
    Transition cfg facts (impl.view st) i o t →
    QueueFits cfg t →
    (∀ outs, NewWrites (impl.view st) t outs →
      ∃ w, Encodes cfg facts sf enc (impl.view st) (commandWait i) (impl.writing st) outs w) →
    (impl.step st i).isAccepted = true
  /-- Above the decoder: every legal offered input is taken while live when
  its complete effects have room. Otherwise HTTP leaves it below and stops
  pulling; it neither drops input nor invents an HTTP error. The provider
  retains ownership and controls flow (RFC 9112 9.5). Offered inputs can
  occur at any point between application, timer and internal work (RFC 9112
  2.2, 6.3, 8, 9.2-9.3, 9.6; RFC 9110 10.1.1). After closure or handoff,
  the lower layer gives this HTTP instance nothing more. -/
  consumes : ∀ st w i, Http1Spec.Interface.CodecObligations dec dcfg (impl.view st).server enc →
    Fed cfg facts dcfg dec (impl.view st) w → (impl.view st).live = true →
    Offered dcfg dec (impl.view st) w i → InputRoom cfg facts (impl.view st) i →
    (impl.step st i).isAccepted = true

end Interface

end HttpSpec
