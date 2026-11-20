import HttpSemantics.Endpoint
import HttpSemantics.Exchange
import HttpSemantics.Examples

/-!
# Shared HTTP semantics

## MUST and MUST NOT table

| RFC section | Rule in this package | Definition |
| --- | --- | --- |
| 9110 2.2, 5.1, 5.5 | Generate syntactically valid field names and values | `fieldName`, `fieldValue`, `sentField` |
| 9110 2.3 | Parse actual generated field/method element lengths; process generated Content-Length numerals exactly | `generatedElements`, `ElementLengths`, `Obligations.generatedLengths` |
| 9110 5.1 | Forward unknown fields except explicit connection/configuration removal | `ForwardFields`, `ForwardedFields` |
| 9110 5.3 | Preserve same-name order; repeat only list-based fields, with Set-Cookie exception | `values`, `SendRepeats`, `SameFields`, `ForwardFields` |
| 9110 5.3 | Do not apply a request until its whole header section is received | `ApplyRequest` |
| 9110 5.4 | Respond with appropriate 4xx for request fields exceeding the server's limits | `RequestFieldLimit` |
| 9110 5.5 | Exclude surrounding whitespace before field evaluation | `trim`, `ReceiveValue`, `evaluated` |
| 9110 5.5 | Reject CR/LF/NUL or replace every occurrence with SP before processing/forwarding | `dangerous`, `repair`, `ReceiveValue`, `ForwardedFields` |
| 9110 5.6.1.1 | Never generate empty list members | `SendList`, `SendListTail` |
| 9110 5.6.1.2 | Parse and ignore reasonable empty list members; count only nonempty members | `ReceiveList`, `ReceiveListTail`, `Conforms.commonLists` |
| 9110 5.6.3 | Never generate BWS; parse and remove received BWS | `SendBws`, `ReceiveBws` |
| 9110 5.6.4 | Interpret quoted-pair as the octet following the backslash | `QuotedBody`, `Quoted` |
| 9110 6.5.1; 9112 7.1.2 | Generate trailers only with field-definition permission and HTTP/1 chunked framing; merge only by explicitly defined safe merge | `SendTrailers`, `SendMessage`, `SentMessageValid`, `MergeTrailer` |
| 9110 6.5.1, 10.1.4; 9112 7.1.2 | Retain advertised trailers; otherwise allow independent trailer discard without removing same-name headers | `ForwardContext`, `ForwardFields`, `ForwardedFields` |
| 9110 6.5.2 | Repeatedly generated trailers have list-based definitions | `RepeatedTrailerDefinition` |
| 9110 7.6.1, 10.1.4 | Name connection-control fields including TE in the actual HTTP/1 Connection; never name end-to-end fields | `SendConnectionOptions`, `SentMessageValid` |
| 9110 7.6.1 | Parse Connection and remove it and all fields it names before forwarding | `ConnectionSyntax`, `ForwardFields` |
| 9110 8.6 | HEAD/304 lengths match hypothetical GET/200; no length in 1xx/204/successful CONNECT | `SendLength` |
| 9112 6.1; 9110 9.3.6 | No Transfer-Encoding in 1xx/204/successful CONNECT responses | `SendTransferEncoding` |
| 9110 8.6 | Exact decimal lengths without overflow or loss of precision; explicit capacity refusal | `decimal`, `contentLength`, `ParseLength` |
| 9110 8.6 | Do not forward known incorrect or invalid lengths; duplicate recovery replaces by one value | `ForwardLength`, `ReceiveLength` |
| 9110 9.1, 15 | Generate token methods and valid status codes on the actual complete message | `method`, `statusValid`, `SentMessageValid` |
| 9110 9.1 | General-purpose servers support GET and HEAD | `GeneralPurposeServer`, `ServerMethods` |
| 9110 9.2.1 | Disable URI-selected unsafe actions when accessed using safe methods | `ResourceAction` |
| 9110 9.2.2 | Proxies do not automatically retry non-idempotent requests | `ProxyRetry` |
| 9110 9.3.2, 9.3.6, 9.3.8, 15.3.6 | HEAD responses, CONNECT requests, TRACE requests and 205 responses have no generated content | `SendContent`, `MethodSend` |
| 9110 9.3.6 | Explicit valid CONNECT port; reject empty or invalid port; ignore successful response length/coding | `connectAuthority`, `ConnectTargetReceived`, `http1Framing` |
| 9110 9.3.7 | OPTIONS content has valid Content-Type on the actual request | `MethodSend`, `SentMessageValid` |
| 9110 9.3.8 | TRACE requests do not disclose sensitive fields | `MethodSend` |
| 9110 15 | Understand classes and treat unknown valid status as class x00 | `statusClass`, `StatusTreatment` |
| 9110 15.2 | Do not send 1xx to the actual HTTP/1.0 peer; clients parse received unsolicited interim sequences | `InterimSend`, `SentMessageValid`, `ResponseSequence`, `ParseResponses`, `Obligations.responseOrder` |
| 9110 15.2 | Proxies forward informational responses unless they requested their generation | `ForwardInterim`, `Obligations.interimForwarding` |
| 9112 6.1, 6.3 items 4, 6, 7 | HTTP/1 request content requires valid Content-Length or final chunked; declared request transfer coding ends in chunked even for empty content | `FinalChunked`, `RequestBodyFramed`, `SendMessage`, `Obligations.sentMessages` |
| 9112 6.1, 6.2 | Do not generate both length and transfer coding; close after answering a request with both | `NoLengthWithTransfer`, `RequestMustClose` |
| 9112 6.1 | Treat an HTTP/1.0 message with Transfer-Encoding as faulty framing and close after processing it, in either role | `OldTransferMustClose`, `Obligations.closeAfterOldTransfer` |
| 9112 6.3 items 2 to 8 | Ordered body-length determination; tunnel ignores length/coding | `http1Framing` |
| 9112 6.3 items 3 to 6 | Remove length when forwarding transfer-coded messages; required error, discard, closure and incomplete actions | `NoLengthWithTransfer`, `FramingFailure`, `ShortBody` |
| 9113 8.2, 8.2.1; 9114 4.2, 10.3 | Lowercase names, mandatory receiver name/value validation; no surrounding whitespace in HTTP/2 | `receivedField`, `sentField`, `sectionFields` |
| 9113 8.2.2; 9114 4.2 | No connection-specific fields; TE only in request headers with sole value trailers | `connectionSpecific`, `sectionFields`, `teValid` |
| 9113 8.2.2; 9114 4.2 | Translating intermediaries remove connection-specific fields | `ToMultiplex` |
| 9113 8.2.3; 9114 4.2.1 | Join split Cookie lines with semicolon SP before leaving HTTP/2 or HTTP/3 context | `cookieValue`, `CookiesDelivered` |
| 9113 8.3; 9114 4.3 | Defined pseudo-headers only, in correct context, before ordinary fields, never in trailers | `pseudoAllowed`, `pseudoOrder`, `sectionFields` |
| 9113 8.3 | Do not repeat a pseudo-header name | `pseudoUnique` |
| 9113 8.3.1; 9114 4.3.1 | Exactly one valid method/scheme/path, except CONNECT; http(s) authority has no userinfo, path nonempty | `requestPseudo`, `RequestControlSent` |
| 9113 8.3.1 | Target authority overrides Host; convey original authority, clients generate matching Host, intermediaries may retain Host and replace it when generating | `targetAuthority`, `AuthorityConveyed`, `RequestControlSent`, `HostFromAuthority` |
| 9113 8.3.1; 9114 4.3.1 | Required authority or Host for a scheme with a mandatory authority, both nonempty; equal when both (HTTP/3); omit method-specific translated authority | `requestPseudo`, `RequestControlSent`, `HostFromAuthority` |
| 9114 4.3.1 | If the target has no authority, omit both :authority and Host; optional-authority schemes allow Host alone when the target has authority | `TargetAuthorityOmitted`, `ReceivedMessageValid`, `RequestControlSent` |
| 9113 8.3.2; 9114 4.3.2 | One valid status in every response, including interim responses | `responsePseudo` |
| 9113 8.5; 9114 4.4 | CONNECT carries authority host/port and omits scheme/path | `requestPseudo` |
| 9113 8.1, 8.1.1; 9114 4.1, 4.1.2 | One header section, DATA, optional terminal trailers; interim before final; length equals content DATA octets except no-content messages | `MessageTail`, `MultiplexMessage`, `ResponseSequence` |
| 9113 8.1.1, 5.4; 9114 4.1.2, 8 | Every malformed message requires version's error; never accept or forward, even after field repair; generic HTTP/2 substitution and connection escalation remain choices | `ReceivedMessageValid`, `ReceiveMessage`, `ForwardedFields`, `MalformedHandling`, `Obligations.receivedMessages` |

## Scope

Generic field syntax (9110 5.1 to 5.6.6), method syntax and common properties
(9.1 to 9.2), status syntax/classes (15 to 15.2), content and framing semantics,
and the unextended HTTP/2 and HTTP/3 control fields. Individual field grammars
(dates, authentication, media types, etc.), resource execution (PUT state changes,
conditional requests, etc.), caching algorithms, URI routing, version negotiation,
compression, frames, stream state, tunnel transport and extension negotiation stay
with their own specifications. This package supplies shared rules those owners
compose with, rather than asserting their implementation obligations are proved.

SHOULDs are separate from MUSTs. The resource-selected empty-list bound, field
limits, extension method properties, extension connection fields, non-http scheme
requirements and field-defined trailer permissions are explicit inputs. None can
override a fixed rule. There is no finite field/method registry, length cap,
implicit Unicode normalization, or implementation translation in this package.

## INTERFACE

Input bytes are exactly `Wire.Bytes`. `Field` carries decoded field-line octets in
order, before generic whitespace evaluation; pseudo-header values stay untouched.
Transport adapters supply complete decompressed sections, unpadded DATA bytes and
explicit termination evidence. They must prove their wire parsing separately.
`Http1FramingInput` is the result of HTTP/1's length and transfer-coding grammars;
it is not permission for conversion glue to implement those grammars. RFC 9112
chunking and HTTP/2/3 frame ordering/error scopes remain in their wire specs.

The resource/application layer supplies which extension methods are safe,
idempotent or cacheable, field-specific safe contexts and trailer/merge permission,
target URI control data, and hypothetical representation lengths. Such information
is outside a generic field parser, and is an argument, never an axiom. HTTP/2
authority normalization is represented by the RFC 3986 relation in `Authority`;
an origin server's additional normalization remains an explicit permitted choice.
`ParseLength` distinguishes a valid numeral exceeding a declared implementation
capacity from an invalid numeral. The semantic value is unbounded Nat; a fixed
machine integer may safely report `exceedsCapacity`, and may never wrap or round.
Actual resource refusal and its response remain visible in the owning engine.

`Implementation` is an observable API for this shared portion. `Conforms` states
its helper obligations. `Obligations`, at the end, also states the requirements on
observable endpoint behavior over every input, including malformed inputs. A future
Rust proof must instantiate those operations with translated functions and pure
type conversion, and discharge each field; this spec does not claim such a proof.
`EndpointInput` and `EndpointResult` separate actual inputs from results. The
total `Implementation.endpoint` operation returns a complete result for every
call, including received malformed messages. Obligations quantify over every
call directly; no independently supplied event list can omit observations.
Generation refusal means no bytes were sent; forwarding refusal means no bytes
were forwarded. A refinement instantiates these results from actual translated
outputs with conversion only. Transport progress remains the engine's duty.

`SendContext` supplies URI provenance, the actual peer's HTTP/1.0 status and
field-specific semantics to the same
`sendMessage` call whose complete output satisfies `SentMessageValid`; it is not
an independent successful helper call. Connection-control and end-to-end metadata
classify the actual generated fields. `forwardFields` supplies the source version,
known length error and `ForwardContext` to `ForwardedFields` on its actual output.
That context records the original message's kind, URI authority, content and
remaining message parts, plus whether this recipient advertised trailer retention
to its source. These are observations of the same message and connection, never
substituted valid input. HTTP/2 and HTTP/3 forwarding requires validity of that
original complete source before cleaning fields. Without advertised retention,
trailers may be discarded independently of same-name headers; retained trailers
remain separate unless an explicit field-defined merge operation is applied.
`completeResponse` consumes the received status octets and returns the parsed
sequence, before an application may ignore unsolicited interim responses.
`Implementation.role` is the actual endpoint configuration. It is not inferred
from a capability result. `receiveElement` is the actual field/method parsing
operation, returning processed octets or refusal, never a synthetic capacity
query. `generatedElements` extracts its length obligations from emitted results;
field-specific and URI parsing capacities remain with those grammar owners.
-/

namespace HttpSemantics

/-- RFC 9110 section 5.3: incomplete headers never authorize application. -/
def ApplyRequest (headerComplete applied : Bool) : Prop := applied = true → headerComplete = true
/-- RFC 9110 section 5.4: configured resource limits require an appropriate
client error, never silently ignoring an oversized request field. -/
def RequestFieldLimit (tooLarge : Bool) (response : Option Nat) : Prop :=
  tooLarge = true → ∃ n, response = some n ∧ statusClass n = some .clientError
/-- RFC 9110 section 6.5.2: definitions allowing repeat generation in
trailers are list-based, even when members are processed one per line. -/
def RepeatedTrailerDefinition (repeated listBased : Bool) : Prop := repeated = true → listBased = true
/-- RFC 9113 section 8.2.2; RFC 9114 section 4.2: translation removes fixed,
Connection-nominated and extension-defined connection fields from both sections.
TE survives only in request headers and only with its permitted value. -/
def ToMultiplex (listBased extra : Bytes → Bool) (site : Section) (source out : List Field) : Prop :=
  SameFields listBased ((source.filter (fun f => !connectionSpecific f.name &&
    !(connectionOptions source).contains (lower f.name) && !extra (lower f.name) &&
    (!sameName f.name (ascii "te") || (site == .request &&
      teValid site [f])))).map (fun f => ⟨lower f.name, trim f.value⟩)) out ∧
  out.all (fun f => f.name == lower f.name) = true
/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: Cookie has a special
delimiter and is not a comma-list recombination. -/
def cookieValue (fs : List Field) : Option Bytes :=
  match evaluatedValues fs (ascii "cookie") with
  | [] => none
  | first :: rest => some (rest.foldl (fun acc v => acc ++ ascii "; " ++ v) first)
/-- RFC 9113 section 8.2.3; RFC 9114 section 4.2.1: the application/HTTP/1
context receives one Cookie string while all other fields retain their order. -/
def CookiesDelivered (fs out : List Field) : Prop :=
  values out (ascii "cookie") = (cookieValue fs).toList ∧
  ∀ n, sameName n (ascii "cookie") = false → values out n = values fs n
/-- RFC 9110 section 9.3.6: reject an empty or invalid CONNECT port.
The typically recommended 400 is not the only permitted rejection status. -/
def ConnectTargetReceived (target : Bytes) (rejected : Bool) : Prop :=
  connectAuthority target = false → rejected = true
/-- RFC 9110 sections 5, 8.6, 9 and 15, and the shared version rules above:
operations whose translated implementations must discharge `Conforms`. -/
structure Implementation where
  role : EndpointRole
  endpoint : (input : EndpointInput) → EndpointResult input
  nameValid : Bytes → Bool
  valueValid : Bytes → Bool
  equalName : Bytes → Bytes → Bool
  receiveValue : Bool → Bytes → Option Bytes
  listEmptyLimit : Nat
  receiveList : (Bytes → Bool) → Nat → Option Nat → Bytes → Option (List Bytes)
  lengthCapacity : Option Nat
  length : Version → List Field → ParsedLength
  safeMethod : (Bytes → Bool) → Bytes → Bool
  idempotentMethod : (Bytes → Bool) → (Bytes → Bool) → Bytes → Bool
  cacheableMethod : (Bytes → Bool) → Bytes → Bool
  status : Bytes → Option Nat
  classOf : Nat → Option StatusClass
  treatment : (Nat → Bool) → Nat → Nat
  sectionChoices : SectionChoices
  checkSection : Version → Section → (Bytes → Bool) → (Bytes → Bool) → List Field → Bool
  framing : FramingChoices → Http1FramingInput → Except FramingError BodyFraming
  isComplete : BodyFraming → Completion → Bool
  isStreamComplete : Completion → Bool

/-- RFC 9110 sections 5, 6, 8.6, 9 and 15; RFC 9112 section 6.3;
RFC 9113 section 8; RFC 9114 section 4. These are the implementation's
obligations, not hypotheses on valid input. Relational alternatives preserve
RFC-permitted choices, while list completeness rules out rejecting everything. -/
structure Conforms (impl : Implementation) : Prop where
  names : ∀ raw, impl.nameValid raw = fieldName raw
  values : ∀ raw, impl.valueValid raw = fieldValue raw
  caseInsensitive : ∀ a b, impl.equalName a b = sameName a b
  receivedValues : ∀ safeContext raw, ReceiveValue safeContext raw (impl.receiveValue safeContext raw)
  listSound : ∀ element minimum maximum raw items,
    impl.receiveList element minimum maximum raw = some items →
    ReceiveList (fun s => element s = true) minimum maximum impl.listEmptyLimit raw items
  listComplete : ∀ element minimum maximum raw,
    (∃ items, ReceiveList (fun s => element s = true) minimum maximum impl.listEmptyLimit raw items) →
    ∃ items, impl.receiveList element minimum maximum raw = some items
  commonLists : ∀ raw ∈ [ascii "foo,bar", ascii "foo ,bar,", ascii "foo , ,bar,charlie"],
    ∃ items, impl.receiveList fieldName 1 none raw = some items
  lengths : ∀ version fs, ParseLength impl.lengthCapacity (contentLength version fs) (impl.length version fs)
  safeMethods : ∀ extension m, impl.safeMethod extension m = safe extension m
  idempotentMethods : ∀ es ei m, impl.idempotentMethod es ei m = idempotent es ei m
  cacheMethods : ∀ extension m, impl.cacheableMethod extension m = cacheSemantics extension m
  statuses : ∀ raw, impl.status raw = parseStatus raw
  classes : ∀ n, impl.classOf n = statusClass n
  unknownStatuses : ∀ known n, StatusTreatment known n (impl.treatment known n)
  sections : ∀ version site extra mandatory fs,
    impl.checkSection version site extra mandatory fs =
      sectionDecision impl.sectionChoices version site extra mandatory fs
  bodyFraming : ∀ choice input, impl.framing choice input = http1Framing choice input
  completeness : ∀ framing evidence, impl.isComplete framing evidence = complete framing evidence
  streamCompleteness : ∀ evidence, impl.isStreamComplete evidence = streamComplete evidence

/-- RFC 9110 sections named in the MUST table, RFC 9112 section 6.3,
RFC 9113 section 8, and RFC 9114 section 4: the full shared contract.
There is no well-formed-input precondition. The endpoint refinement must supply
the actual helper operations and a complete observation of its behavior, and
prove its own progress; this structure supplies no decoder, protocol logic in
conversion glue, or already-correct behavior hypothesis. -/
structure Obligations (impl : Implementation) : Prop extends Conforms impl where
  generatedFields : ∀ v listBased,
    let out := impl.endpoint (.generateFields v listBased)
    (out.1 ++ out.2).all (sentField v) = true ∧ SendRepeatsFor v listBased (out.1 ++ out.2)
  generatedSections : ∀ v site extra other fs,
    impl.endpoint (.generateSection v site extra other) = some fs →
      sectionValid v site extra other fs = true ∧ fs.all (sentField v) = true ∧ teSendValid fs = true
  generatedLists : ∀ element minimum maximum raw items,
    impl.endpoint (.generateList element minimum maximum) = some (raw, items) →
      SendList element minimum maximum raw items
  generatedWhitespace : SendBws (impl.endpoint .generateBws)
  receivedWhitespace : ∀ raw,
    match impl.endpoint (.receiveBws raw) with
    | none => ows raw = false
    | some meaning => ReceiveBws raw meaning
  quotedPairs : ∀ raw,
    (∀ meaning, impl.endpoint (.receiveQuoted raw) = some meaning → Quoted raw meaning) ∧
    ((∃ meaning, Quoted raw meaning) → ∃ meaning, impl.endpoint (.receiveQuoted raw) = some meaning)
  lengthSupport : ElementLengths impl.endpoint
  generatedLengths : ∀ v ctx kind representation out n,
    impl.endpoint (.sendMessage v ctx kind representation) = some out →
    contentLength v out.headers = .value n → impl.length v out.headers = .accepted (some n)
  parsedElements : ∀ element raw out,
    impl.endpoint (.receiveElement element raw) = some out →
      ElementSyntax element raw = true ∧ out = raw
  requestApplication : ∀ complete, ApplyRequest complete (impl.endpoint (.applyRequest complete))
  oversizedRequests : ∀ tooLarge, RequestFieldLimit tooLarge (impl.endpoint (.requestFieldLimit tooLarge))
  forwarding : ∀ v source listBased configured limit incorrect hs ts outHs outTs,
    impl.endpoint (.forwardFields v source listBased configured limit incorrect hs ts) = some (outHs, outTs) →
      ForwardedFields v source listBased configured limit incorrect hs ts outHs outTs
  connectionOptions : ∀ control endToEnd,
    let out := impl.endpoint (.sendConnectionOptions control endToEnd)
    SendConnectionOptions control endToEnd out.1 out.2
  trailerGeneration : ∀ permitted, SendTrailers permitted (impl.endpoint (.generateTrailers permitted))
  trailerDefinitions : let out := impl.endpoint .repeatedTrailerDefinition
    RepeatedTrailerDefinition out.1 out.2
  trailerMerging : ∀ merge h t out,
    impl.endpoint (.mergeTrailer merge h t) = some out → MergeTrailer merge h t out
  translation : ∀ listBased extra site source,
    ToMultiplex listBased extra site source (impl.endpoint (.translateFields listBased extra site source))
  cookies : ∀ source, CookiesDelivered source (impl.endpoint (.deliverCookies source))
  lengthForwarding : ∀ v source incorrect out,
    impl.endpoint (.forwardLength v source incorrect) = some out → ForwardLength v source out incorrect
  serverMethods : ServerMethods impl.role (impl.endpoint .serverSupport)
  safeActions : ∀ extension m unsafeAction,
    ResourceAction extension m unsafeAction (impl.endpoint (.resourceAction extension m unsafeAction))
  retries : ∀ es ei m known, ProxyRetry es ei m known (impl.endpoint (.proxyRetry es ei m known))
  methodContent : ∀ m contentType sensitive content,
    impl.endpoint (.sendMethodContent m contentType sensitive) = some content →
      MethodSend m content contentType sensitive
  connectTargets : ∀ target, ConnectTargetReceived target (impl.endpoint (.receiveConnectTarget target))
  requestControl : ∀ v other target fs,
    impl.endpoint (.sendRequestControl v other target) = some fs → RequestControlSent v other target fs
  authoritySelection : ∀ fs, impl.endpoint (.selectAuthority fs) = targetAuthority fs
  hostTranslation : ∀ v source changed,
    HostFromAuthority v source (impl.endpoint (.translateHost v source changed)) changed
  sentMessages : ∀ v ctx kind representation out,
    impl.endpoint (.sendMessage v ctx kind representation) = some out →
      SentMessageValid v ctx kind representation out
  interimResponses : ∀ http10 status,
    impl.endpoint (.sendInterim http10) = some status →
      InterimSend http10 status ∧ informational status = true
  interimForwarding : ∀ status requested,
    ForwardInterim status requested (impl.endpoint (.forwardInterim status requested))
  responseOrder : impl.role = .client ∨ impl.role = .proxy → ∀ received,
    ParseResponses received (impl.endpoint (.completeResponse received))
  receivedMessages : ∀ v kind target extra other parts content ts,
    v ≠ .http1 → ReceiveMessage v kind target extra other parts content ts
      (impl.endpoint (.receiveMessage v kind target extra other parts content ts))
  framingErrors : ∀ role error,
    let out := impl.endpoint (.framingFailure role error)
    FramingFailure role error out.1 out.2.1 out.2.2
  closeAfterAmbiguity : ∀ framing,
    RequestMustClose framing = true → impl.endpoint (.answerRequest framing) = true
  closeAfterOldTransfer : ∀ http10 framing,
    OldTransferMustClose http10 framing = true →
      impl.endpoint (.afterMessage http10 framing) = true
  incompleteBodies : ∀ expected received ended,
    let out := impl.endpoint (.shortBody expected received ended)
    ShortBody expected received ended out.1 out.2

end HttpSemantics
