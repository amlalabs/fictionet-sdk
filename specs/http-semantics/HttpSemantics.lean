import HttpSemantics.Authority
import HttpSemantics.Examples

/-!
# Shared HTTP semantics

## MUST and MUST NOT table

| RFC section | Rule in this package | Definition |
| --- | --- | --- |
| 9110 2.2, 5.1, 5.5 | Generate syntactically valid field names and values | `fieldName`, `fieldValue`, `sentField` |
| 9110 2.3 | Receive element lengths at least as long as those generated | `ElementLengths` |
| 9110 5.1 | Forward unknown fields except explicit connection/configuration removal | `ForwardFields` |
| 9110 5.3 | Preserve same-name order; repeat only list-based fields, with Set-Cookie exception | `values`, `SendRepeats`, `SameFields`, `ForwardFields` |
| 9110 5.3 | Do not apply a request until its whole header section is received | `ApplyRequest` |
| 9110 5.4 | Respond with appropriate 4xx for request fields exceeding the server's limits | `RequestFieldLimit` |
| 9110 5.5 | Exclude surrounding whitespace before field evaluation | `trim`, `ReceiveValue`, `evaluated` |
| 9110 5.5 | Reject CR/LF/NUL or replace every occurrence with SP before processing/forwarding | `dangerous`, `repair`, `ReceiveValue` |
| 9110 5.6.1.1 | Never generate empty list members | `SendList`, `SendListTail` |
| 9110 5.6.1.2 | Parse and ignore reasonable empty list members; count only nonempty members | `ReceiveList`, `ReceiveListTail`, `Conforms.commonLists` |
| 9110 5.6.3 | Never generate BWS; parse and remove received BWS | `SendBws`, `ReceiveBws` |
| 9110 5.6.4 | Interpret quoted-pair as the octet following the backslash | `QuotedBody`, `Quoted` |
| 9110 6.5.1 | Generate trailers only with field-definition permission; merge only by explicitly defined safe merge | `SendTrailers`, `MergeTrailer` |
| 9110 6.5.2 | Repeatedly generated trailers have list-based definitions | `RepeatedTrailerDefinition` |
| 9110 7.6.1 | Name connection-control fields in Connection; never name end-to-end fields | `SendConnectionOptions` |
| 9110 7.6.1 | Parse Connection and remove it and all fields it names before forwarding | `ConnectionSyntax`, `ForwardFields` |
| 9110 8.6 | HEAD/304 lengths match hypothetical GET/200; no length in 1xx/204/successful CONNECT | `SendLength` |
| 9112 6.1; 9110 9.3.6 | No Transfer-Encoding in 1xx/204/successful CONNECT responses | `SendTransferEncoding` |
| 9110 8.6 | Exact decimal lengths without overflow or loss of precision; explicit capacity refusal | `decimal`, `contentLength`, `ParseLength` |
| 9110 8.6 | Do not forward known incorrect or invalid lengths; duplicate recovery replaces by one value | `ForwardLength`, `ReceiveLength` |
| 9110 9.1 | General-purpose servers support GET and HEAD | `GeneralPurposeServer` |
| 9110 9.2.1 | Disable URI-selected unsafe actions when accessed using safe methods | `ResourceAction` |
| 9110 9.2.2 | Proxies do not automatically retry non-idempotent requests | `ProxyRetry` |
| 9110 9.3.2, 9.3.6, 9.3.8, 15.3.6 | HEAD responses, CONNECT requests, TRACE requests and 205 responses have no generated content | `SendContent`, `MethodSend` |
| 9110 9.3.6 | Explicit valid CONNECT port; reject empty or invalid port; ignore successful response length/coding | `connectAuthority`, `ConnectTargetReceived`, `http1Framing` |
| 9110 9.3.7 | OPTIONS content has valid Content-Type | `MethodSend` |
| 9110 9.3.8 | TRACE requests do not disclose sensitive fields | `MethodSend` |
| 9110 15 | Understand classes and treat unknown valid status as class x00 | `statusClass`, `StatusTreatment` |
| 9110 15.2 | Do not send 1xx to HTTP/1.0; clients parse any number of interim responses | `InterimSend`, `ResponseSequence` |
| 9112 6.1, 6.2 | Do not generate both length and transfer coding; close after answering a request with both | `NoLengthWithTransfer`, `RequestMustClose` |
| 9112 6.3 items 2 to 8 | Ordered body-length determination; tunnel ignores length/coding | `http1Framing` |
| 9112 6.3 items 3 to 6 | Remove length when forwarding transfer-coded messages; required error, discard, closure and incomplete actions | `NoLengthWithTransfer`, `FramingFailure`, `ShortBody` |
| 9113 8.2, 8.2.1; 9114 4.2, 10.3 | Lowercase names, mandatory receiver name/value validation; no surrounding whitespace in HTTP/2 | `receivedField`, `sentField`, `sectionFields` |
| 9113 8.2.2; 9114 4.2 | No connection-specific fields; TE only in request headers with sole value trailers | `connectionSpecific`, `sectionFields`, `teValid` |
| 9113 8.2.2; 9114 4.2 | Translating intermediaries remove connection-specific fields | `ToMultiplex` |
| 9113 8.2.3; 9114 4.2.1 | Join split Cookie lines with semicolon SP before leaving HTTP/2 or HTTP/3 context | `cookieValue`, `CookiesDelivered` |
| 9113 8.3; 9114 4.3 | Defined pseudo-headers only, in correct context, before ordinary fields, never in trailers | `pseudoAllowed`, `pseudoOrder`, `sectionFields` |
| 9113 8.3 | Do not repeat a pseudo-header name | `pseudoUnique` |
| 9113 8.3.1; 9114 4.3.1 | Exactly one valid method/scheme/path, except CONNECT; http(s) authority has no userinfo, path nonempty | `requestPseudo`, `RequestControlSent` |
| 9113 8.3.1 | Target authority overrides Host; generation/forwarding conveys original authority and replaces generated Host | `targetAuthority`, `AuthorityConveyed`, `HostFromAuthority` |
| 9114 4.3.1 | Required authority or Host, nonempty, equal when both; omit method-specific translated authority | `requestPseudo`, `RequestControlSent`, `HostFromAuthority` |
| 9113 8.3.2; 9114 4.3.2 | One valid status in every response, including interim responses | `responsePseudo` |
| 9113 8.5; 9114 4.4 | CONNECT carries authority host/port and omits scheme/path | `requestPseudo` |
| 9113 8.1, 8.1.1; 9114 4.1, 4.1.2 | One header section, DATA, optional terminal trailers; interim before final; length equals content DATA octets except no-content messages | `MessageTail`, `MultiplexMessage`, `ResponseSequence` |
| 9113 8.1.1, 5.4; 9114 4.1.2, 8 | Detected malformed message requires version's error; never accept or forward; generic HTTP/2 substitution and connection escalation remain choices | `MalformedHandling` |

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
`SemanticEvent` records behavior and its actual context, never a claim that the
behavior is correct. An engine's own refinement and progress obligations must
connect all its observable actions to these events; empty traces are not a proof
of engine progress or successful delivery.
-/

namespace HttpSemantics

/-- RFC 9110 section 2.3: across messages, the implementation can process
element lengths at least as long as the same elements it generates. These are
lengths of the same grammar element, not a new protocol-wide size limit. -/
def ElementLengths (generated accepted : Nat → Prop) : Prop :=
  ∀ n, generated n → accepted n

/-- RFC 9110 section 5.3: incomplete headers never authorize application. -/
def ApplyRequest (headerComplete applied : Bool) : Prop := applied = true → headerComplete = true
/-- RFC 9110 section 5.4: configured resource limits require an appropriate
client error, never silently ignoring an oversized request field. -/
def RequestFieldLimit (tooLarge : Bool) (response : Option Nat) : Prop :=
  tooLarge = true → ∃ n, response = some n ∧ statusClass n = some .clientError
/-- RFC 9110 section 6.5.2: definitions allowing repeat generation in
trailers are list-based, even when members are processed one per line. -/
def RepeatedTrailerDefinition (repeated listBased : Bool) : Prop := repeated = true → listBased = true
/-- RFC 9110 section 7.6.1: parse the complete combined list before removal. -/
def ConnectionSyntax (emptyLimit : Nat) (fs : List Field) : Prop :=
  ∀ raw, combined fs (ascii "connection") = some raw →
    ∃ options, ReceiveList (fun s => fieldName s = true) 0 none emptyLimit raw options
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
/-- RFC 9110 sections 9.3.6 to 9.3.8: field-specific facts (Content-Type
grammar and sensitivity) come from their respective owners, not a name check. -/
def MethodSend (m : Bytes) (content : Bytes) (validContentType sensitiveFields : Bool) : Prop :=
  (m = ascii "OPTIONS" → content ≠ [] → validContentType = true) ∧
  (m = ascii "TRACE" → content = [] ∧ sensitiveFields = false) ∧
  (m = ascii "CONNECT" → content = [])
/-- RFC 9110 section 9.3.6: reject an empty or invalid CONNECT port.
The typically recommended 400 is not the only permitted rejection status. -/
def ConnectTargetReceived (target : Bytes) (rejected : Bool) : Prop :=
  connectAuthority target = false → rejected = true
/-- RFC 9110 section 15.2: HTTP/1.0 has no interim responses. -/
def InterimSend (http10 : Bool) (status : Nat) : Prop := http10 = true → informational status = false

/-- RFC 9110 sections 2.3, 5, 6, 7.6.1, 8.6, 9 and 15; RFC 9112 section 6.3;
RFC 9113 section 8; RFC 9114 section 4: semantic observations an endpoint's
refinement must account for. Context is the real resource/field/target context,
supplied by the owner named in the interface, not an assumption of conformance.
Frame transmission, timers, transport shutdown and resource execution are still
observed by their owning engine specifications. -/
inductive SemanticEvent where
  | generatedFields (v : Version) (listBased : Bytes → Bool) (fields : List Field)
  | generatedSection (v : Version) (site : Section) (extraConnection otherMandatory : Bytes → Bool)
      (fields : List Field)
  | generatedList (element : Language) (minimum : Nat) (maximum : Option Nat)
      (raw : Bytes) (items : List Bytes)
  | generatedBws (raw : Bytes)
  | receivedBws (raw meaning : Bytes)
  | receivedQuoted (raw meaning : Bytes)
  | elementLengths (generated accepted : Nat → Prop)
  | appliedRequest (headerComplete : Bool)
  | requestFieldLimit (tooLarge : Bool) (response : Option Nat)
  | forwardedFields (listBased configured : Bytes → Bool) (emptyLimit : Nat)
      (headers trailers outHeaders outTrailers : List Field)
  | sentConnectionOptions (control endToEnd : Bytes → Bool) (headers trailers : List Field)
  | generatedTrailers (permitted : Bytes → Bool) (fields : List Field)
  | repeatedTrailerDefinition (repeated listBased : Bool)
  | mergedTrailer (merge : Bytes → Bytes → Bytes → Option Bytes) (header trailer out : Field)
  | translatedFields (listBased extra : Bytes → Bool) (site : Section) (source out : List Field)
  | deliveredCookies (source out : List Field)
  | forwardedLength (source out : List Field) (knownIncorrect : Bool)
  | serverSupport (supports : Bytes → Bool)
  | resourceAction (extensionSafe : Bytes → Bool) (m : Bytes) (unsafeAction allowed : Bool)
  | proxyRetry (extensionSafe extensionIdempotent : Bytes → Bool) (m : Bytes)
      (requestKnownIdempotent automatic : Bool)
  | sentMethodContent (m content : Bytes) (validContentType sensitiveFields : Bool)
  | receivedConnectTarget (target : Bytes) (rejected : Bool)
  | sentRequestControl (v : Version) (otherMandatory : Bytes → Bool)
      (target : TargetControl) (fields : List Field)
  | selectedAuthority (fields : List Field) (selected : Option Bytes)
  | translatedHost (v : Version) (source out : List Field) (targetChanged : Bool)
  | sentMessage (kind : MessageKind) (representationLength : Option Nat)
      (headers : List Field) (content : Bytes) (trailers : List Field)
  | sentInterim (http10 : Bool) (status : Nat)
  | responseStatuses (statuses : List Nat)
  | receivedMessage (v : Version) (kind : MessageKind) (extraConnection otherMandatory : Bytes → Bool)
      (parts : List MessagePart) (content : Bytes) (trailers : List Field)
  | detectedMalformed (v : Version) (error : MessageError) (accepted forwarded : Bool)
  | framingFailure (role : Recipient) (error : FramingError) (closed discarded : Bool) (status : Option Nat)
  | answeredRequest (input : Http1FramingInput) (closed : Bool)
  | shortBody (expected received : Nat) (endedOrTimedOut incomplete closed : Bool)

/-- RFC 9110 sections 5, 8.6, 9 and 15, and the shared version rules above:
operations whose translated implementations must discharge `Conforms`. -/
structure Implementation where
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
structure Obligations (impl : Implementation) (events : Bytes → List SemanticEvent)
    : Prop extends Conforms impl where
  generatedFields : ∀ input v listBased fs,
    .generatedFields v listBased fs ∈ events input →
      fs.all (sentField v) = true ∧ SendRepeatsFor v listBased fs
  generatedSections : ∀ input v site extra other fs,
    .generatedSection v site extra other fs ∈ events input →
      sectionValid v site extra other fs = true ∧ fs.all (sentField v) = true ∧ teSendValid fs = true
  generatedLists : ∀ input element minimum maximum raw items,
    .generatedList element minimum maximum raw items ∈ events input →
      SendList element minimum maximum raw items
  generatedWhitespace : ∀ input raw, .generatedBws raw ∈ events input → SendBws raw
  receivedWhitespace : ∀ input raw meaning,
    .receivedBws raw meaning ∈ events input → ReceiveBws raw meaning
  quotedPairs : ∀ input raw meaning,
    .receivedQuoted raw meaning ∈ events input → Quoted raw meaning
  lengthSupport : ∀ input generated accepted,
    .elementLengths generated accepted ∈ events input → ElementLengths generated accepted
  requestApplication : ∀ input complete,
    .appliedRequest complete ∈ events input → complete = true
  oversizedRequests : ∀ input tooLarge response,
    .requestFieldLimit tooLarge response ∈ events input → RequestFieldLimit tooLarge response
  forwarding : ∀ input listBased configured limit hs ts outHs outTs,
    .forwardedFields listBased configured limit hs ts outHs outTs ∈ events input →
      ConnectionSyntax limit hs ∧ ForwardFields listBased configured hs ts outHs outTs
  connectionOptions : ∀ input control endToEnd hs ts,
    .sentConnectionOptions control endToEnd hs ts ∈ events input → SendConnectionOptions control endToEnd hs ts
  trailerGeneration : ∀ input permitted fs,
    .generatedTrailers permitted fs ∈ events input → SendTrailers permitted fs
  trailerDefinitions : ∀ input repeated listBased,
    .repeatedTrailerDefinition repeated listBased ∈ events input → RepeatedTrailerDefinition repeated listBased
  trailerMerging : ∀ input merge h t out,
    .mergedTrailer merge h t out ∈ events input → MergeTrailer merge h t out
  translation : ∀ input listBased extra site source out,
    .translatedFields listBased extra site source out ∈ events input → ToMultiplex listBased extra site source out
  cookies : ∀ input source out,
    .deliveredCookies source out ∈ events input → CookiesDelivered source out
  lengthForwarding : ∀ input source out incorrect,
    .forwardedLength source out incorrect ∈ events input → ForwardLength source out incorrect
  serverMethods : ∀ input supports,
    .serverSupport supports ∈ events input → GeneralPurposeServer supports
  safeActions : ∀ input extension m unsafeAction allowed,
    .resourceAction extension m unsafeAction allowed ∈ events input → ResourceAction extension m unsafeAction allowed
  retries : ∀ input es ei m known automatic,
    .proxyRetry es ei m known automatic ∈ events input → ProxyRetry es ei m known automatic
  methodContent : ∀ input m content contentType sensitive,
    .sentMethodContent m content contentType sensitive ∈ events input → MethodSend m content contentType sensitive
  connectTargets : ∀ input target rejected,
    .receivedConnectTarget target rejected ∈ events input → ConnectTargetReceived target rejected
  requestControl : ∀ input v other target fs,
    .sentRequestControl v other target fs ∈ events input → RequestControlSent v other target fs
  authoritySelection : ∀ input fs selected,
    .selectedAuthority fs selected ∈ events input → selected = targetAuthority fs
  hostTranslation : ∀ input v source out changed,
    .translatedHost v source out changed ∈ events input → HostFromAuthority v source out changed
  sentMessages : ∀ input kind representation hs content ts,
    .sentMessage kind representation hs content ts ∈ events input →
      SendMessage kind representation hs content ts ∧ NoLengthWithTransfer hs
  interimResponses : ∀ input http10 status,
    .sentInterim http10 status ∈ events input → InterimSend http10 status
  responseOrder : ∀ input statuses,
    .responseStatuses statuses ∈ events input → ResponseSequence statuses
  receivedMessages : ∀ input v kind extra other parts content ts,
    .receivedMessage v kind extra other parts content ts ∈ events input →
      MultiplexMessage v kind extra other parts content ts
  malformedMessages : ∀ input v error accepted forwarded,
    .detectedMalformed v error accepted forwarded ∈ events input → MalformedHandling v error accepted forwarded
  framingErrors : ∀ input role error closed discarded status,
    .framingFailure role error closed discarded status ∈ events input → FramingFailure role error closed discarded status
  closeAfterAmbiguity : ∀ input framing closed,
    .answeredRequest framing closed ∈ events input → RequestMustClose framing = true → closed = true
  incompleteBodies : ∀ input expected received ended incomplete closed,
    .shortBody expected received ended incomplete closed ∈ events input →
      ShortBody expected received ended incomplete closed

end HttpSemantics
