import HttpSemantics.Authority

namespace HttpSemantics

/-- RFC 9110 section 7.6.1: parse the complete combined list before removal. -/
def ConnectionSyntax (emptyLimit : Nat) (fs : List Field) : Prop :=
  ∀ raw, combined fs (ascii "connection") = some raw →
    ∃ options, ReceiveList (fun s => fieldName s = true) 0 none emptyLimit raw options

/-- RFC 9110 sections 9.3.6 to 9.3.8: field-specific facts are evaluated on
the actual request's fields and content, not a separate generation operation. -/
def MethodSend (m : Bytes) (content : Bytes) (validContentType sensitiveFields : Bool) : Prop :=
  (m = ascii "OPTIONS" → content ≠ [] → validContentType = true) ∧
  (m = ascii "TRACE" → content = [] ∧ sensitiveFields = false) ∧
  (m = ascii "CONNECT" → content = [])

/-- RFC 9110 section 15.2: proxies forward interim responses unless the
proxy itself requested their generation. The exception permits either action. -/
def ForwardInterim (status : Nat) (requestedByProxy forwarded : Bool) : Prop :=
  informational status = true → requestedByProxy = false → forwarded = true

/-- RFC 9110 sections 6 and 8.6: complete generated message observations. -/
structure SentMessage where
  headers : List Field
  content : Bytes
  trailers : List Field

/-- RFC 9110 sections 5.3, 6.5.1, 7.6.1, 9.3.7, 9.3.8 and 15.2; RFC 9113 section 8.3.1;
RFC 9114 section 4.3.1: application and field-owner context for the actual send.
Content-Type validity is evaluated on the actual headers; sensitivity is evaluated
on actual fields. The request target comes from the URI owner; peerHttp10 is
the actual peer version observed by the connection owner. -/
structure SendContext where
  listBased : Bytes → Bool
  extraConnection : Bytes → Bool
  endToEnd : Bytes → Bool
  peerHttp10 : Bool
  otherMandatory : Bytes → Bool
  trailerPermitted : Bytes → Bool
  contentTypeValid : List Field → Bool
  sensitive : Field → Bool
  target : TargetControl

/-- RFC 9110 section 15.2: HTTP/1.0 has no interim responses. -/
def InterimSend (http10 : Bool) (status : Nat) : Prop := http10 = true → informational status = false

/-- RFC 9110 sections 6.5.1, 8.6, 9 and 15; RFC 9113 sections 8.2 and 8.3;
RFC 9114 sections 4.2 and 4.3: all duties constrain this one complete output.
Refusing an independent helper operation cannot authorize an invalid send. -/
def SentMessageValid (v : Version) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (out : SentMessage) : Prop :=
  SendMessage v kind representation out.headers out.content out.trailers ∧
  NoLengthWithTransfer out.headers ∧
  SendRepeatsFor v ctx.listBased (out.headers ++ out.trailers) ∧
  (out.headers ++ out.trailers).all (sentField v) = true ∧
  SendTrailers ctx.trailerPermitted out.trailers ∧
  (v ≠ .http1 →
    sectionValid v (match kind with | .request _ => .request | _ => .response)
      ctx.extraConnection ctx.otherMandatory out.headers = true ∧
    sectionValid v .trailers ctx.extraConnection ctx.otherMandatory out.trailers = true ∧
    teSendValid out.headers = true ∧
    (match kind with
    | .request m => ctx.target.method = m ∧
        RequestControlSent v ctx.otherMandatory ctx.target out.headers
    | .response _ s => ∃ raw, evaluatedValues out.headers (ascii ":status") = [raw] ∧
        parseStatus raw = some s)) ∧
  (match kind with
  | .request m => method m = true ∧
      MethodSend m out.content
        (!(evaluatedValues out.headers (ascii "content-type")).isEmpty && ctx.contentTypeValid out.headers)
        ((out.headers ++ out.trailers).any ctx.sensitive)
  | .response _ s => statusValid s = true) ∧
  (v = .http1 →
    SendConnectionOptions ctx.extraConnection ctx.endToEnd out.headers out.trailers ∧
    (match kind with
    | .request _ => True
    | .response _ s => InterimSend ctx.peerHttp10 s))

/-- RFC 9110 section 5.5: when forwarding is chosen, replace every dangerous
octet with SP and exclude surrounding whitespace before field interpretation. -/
def cleanFields (fs : List Field) : List Field :=
  fs.map (fun f => ⟨f.name, trim (repair f.value)⟩)

/-- RFC 9110 section 15.2: parse the received statuses, including unsolicited
interim responses, and return every parsed code in order. Ignoring an interim
response at the application layer does not permit failing to parse it. -/
def ParseResponses (raw : List Bytes) (out : Option (List Nat)) : Prop :=
  (∀ parsed, out = some parsed → raw.mapM parseStatus = some parsed ∧ ResponseSequence parsed) ∧
  (∀ parsed, raw.mapM parseStatus = some parsed → ResponseSequence parsed → out = some parsed)

/-- RFC 9110 sections 2.3 and 9.1: actual endpoint configuration, not the
result of a capability query. A proxy also acts as a client when forwarding. -/
inductive EndpointRole where
  | client | specializedServer | generalPurposeServer | proxy
  deriving DecidableEq, Repr

/-- RFC 9110 section 9.1: only general-purpose servers have mandatory GET
and HEAD capabilities. Specialized servers, clients and proxies retain choices. -/
def ServerMethods (role : EndpointRole) (supports : Bytes → Bool) : Prop :=
  role = .generalPurposeServer → GeneralPurposeServer supports

/-- RFC 9110 section 2.3: shared field and method grammar elements. URI
component and field-specific grammars retain their owners' corresponding duties. -/
inductive Element where
  | name (v : Version) | value | method
  deriving DecidableEq, Repr

/-- RFC 9110 sections 5.1, 5.5 and 9.1; RFC 9113 section 8.2; RFC 9114
section 4.2: syntax for an actual element parser, before resource policy. -/
def ElementSyntax : Element → Bytes → Bool
  | .name .http1 => fieldName
  | .name _ => multiplexName
  | .value => fieldValue
  | .method => method

/-- RFC 9110 section 2.3: grammar elements present in actual emitted fields. -/
def fieldElements (v : Version) (fs : List Field) : List (Element × Bytes) :=
  fs.flatMap (fun f => [(.name v, f.name), (.value, f.value)])

/-- RFC 9113 section 8.1.1; RFC 9114 section 4.1.2: actual acceptance,
forwarding and protocol-error output for processing one complete message.
An HTTP response alone is not a protocol-error observation. -/
structure MessageResult where
  accepted : Bool
  forwarded : Bool
  error : Option MessageError
  deriving DecidableEq, Repr

/-- RFC 9114 section 4.3.1: the actual target URI context is required for
the authority-absent rule. Responses have no request pseudo-header fields. -/
def ReceivedMessageValid (v : Version) (kind : MessageKind) (targetAuthority : Option Bytes)
    (extra other : Bytes → Bool) (parts : List MessagePart)
    (content : Bytes) (trailers : List Field) : Prop :=
  MultiplexMessage v kind extra other parts content trailers ∧
  (match kind with
  | .request _ => ∀ headers tail, parts = .headers headers :: tail →
      TargetAuthorityOmitted v targetAuthority headers
  | .response _ _ => True)

/-- RFC 9113 section 8.1.1 and RFC 9114 section 4.1.2: actual received
message context for forwarding its complete fields. The tail and content are
observations of the same source message. RFC 9110 section 6.5.1: retention
records whether this recipient advertised TE trailers to the source. -/
structure ForwardContext where
  kind : MessageKind
  targetAuthority : Option Bytes
  extraConnection : Bytes → Bool
  otherMandatory : Bytes → Bool
  tail : List MessagePart
  content : Bytes
  retainTrailers : Bool

/-- RFC 9110 sections 5.5, 7.6.1 and 8.6; RFC 9112 section 6.3 item 3:
repair HTTP/1 values before interpreting Connection or Content-Length, normalize
lengths, then remove hop fields. RFC 9113 sections 8.1.1 and 8.2.1 and RFC 9114
sections 4.1.2 and 10.3 require validation of the original multiplexed source;
repairing an invalid source cannot authorize forwarding it. -/
def ForwardedFields (v : Version) (source : ForwardContext)
    (listBased configured : Bytes → Bool) (limit : Nat)
    (incorrect : Bool) (hs ts outHs outTs : List Field) : Prop :=
  (outHs ++ outTs).all (fun f => !(f.value.any dangerous)) = true ∧
  (hs ++ ts).all (fun f => fieldChars (repair f.value)) = true ∧
  ConnectionSyntax limit (cleanFields hs) ∧
  (∃ framed,
    (if v = .http1 ∧ values (cleanFields hs) (ascii "transfer-encoding") ≠ [] then
      framed = (cleanFields hs).filter (fun f => !sameName f.name (ascii "content-length")) ∧
      values outHs (ascii "content-length") = []
     else ForwardLength v (cleanFields hs) framed incorrect) ∧
    ForwardFields listBased configured source.retainTrailers framed (cleanFields ts) outHs outTs) ∧
  (v ≠ .http1 → ReceivedMessageValid v source.kind source.targetAuthority
    source.extraConnection source.otherMandatory (.headers hs :: source.tail) source.content ts)

/-- RFC 9113 section 8.1.1; RFC 9114 sections 4.1.2 and 4.3.1: validity is computed
from the supplied complete message, never from an implementation's claim to have
detected an error. Every malformed input requires an actual error disposition. -/
def ReceiveMessage (v : Version) (kind : MessageKind) (targetAuthority : Option Bytes)
    (extra other : Bytes → Bool) (parts : List MessagePart)
    (content : Bytes) (trailers : List Field) (out : MessageResult) : Prop :=
  (out.accepted = true ∨ out.forwarded = true →
    ReceivedMessageValid v kind targetAuthority extra other parts content trailers) ∧
  (¬ ReceivedMessageValid v kind targetAuthority extra other parts content trailers →
    ∃ error, out.error = some error ∧ MalformedHandling v error out.accepted out.forwarded)

/-- RFC 9110 sections 5 to 9 and 15; RFC 9112 section 6.3; RFC 9113 section 8;
RFC 9114 section 4: calls at the shared semantic boundary. Context and received
octets are inputs; generated octets, decisions and error signals are results.
Calls cover all inputs, including malformed messages. There is no event filter.
An optional generation result means refusal to send; an optional forwarding
result means refusal to forward. Neither hides an action that actually occurred. -/
inductive EndpointInput where
  | generateFields (v : Version) (listBased : Bytes → Bool)
  | generateSection (v : Version) (site : Section) (extra other : Bytes → Bool)
  | generateList (element : Language) (minimum : Nat) (maximum : Option Nat)
  | generateBws
  | receiveBws (raw : Bytes)
  | receiveQuoted (raw : Bytes)
  | receiveElement (element : Element) (raw : Bytes)
  | applyRequest (headerComplete : Bool)
  | requestFieldLimit (tooLarge : Bool)
  | forwardFields (v : Version) (source : ForwardContext)
      (listBased configured : Bytes → Bool) (emptyLimit : Nat)
      (knownIncorrect : Bool) (headers trailers : List Field)
  | sendConnectionOptions (control endToEnd : Bytes → Bool)
  | generateTrailers (permitted : Bytes → Bool)
  | repeatedTrailerDefinition
  | mergeTrailer (merge : Bytes → Bytes → Bytes → Option Bytes) (header trailer : Field)
  | translateFields (listBased extra : Bytes → Bool) (site : Section) (source : List Field)
  | deliverCookies (source : List Field)
  | forwardLength (v : Version) (source : List Field) (knownIncorrect : Bool)
  | serverSupport
  | resourceAction (extensionSafe : Bytes → Bool) (method : Bytes) (unsafeAction : Bool)
  | proxyRetry (extensionSafe extensionIdempotent : Bytes → Bool) (method : Bytes)
      (requestKnownIdempotent : Bool)
  | sendMethodContent (method : Bytes) (validContentType sensitiveFields : Bool)
  | receiveConnectTarget (target : Bytes)
  | sendRequestControl (v : Version) (other : Bytes → Bool) (target : TargetControl)
  | selectAuthority (fields : List Field)
  | translateHost (v : Version) (source : List Field) (targetChanged : Bool)
  | sendMessage (v : Version) (context : SendContext) (kind : MessageKind)
      (representationLength : Option Nat)
  | sendInterim (http10 : Bool)
  | forwardInterim (status : Nat) (requestedByProxy : Bool)
  | completeResponse (received : List Bytes)
  | receiveMessage (v : Version) (kind : MessageKind) (targetAuthority : Option Bytes) (extra other : Bytes → Bool)
      (parts : List MessagePart) (content : Bytes) (trailers : List Field)
  | framingFailure (role : Recipient) (error : FramingError)
  | answerRequest (input : Http1FramingInput)
  | afterMessage (http10 : Bool) (input : Http1FramingInput)
  | shortBody (expected received : Nat) (endedOrTimedOut : Bool)

/-- RFC sections cited by `EndpointInput`: each call has exactly one complete
result. In particular, message processing cannot return an empty observation list.
Function-valued metadata is supplied by the resource/field owner at this boundary. -/
def EndpointResult : EndpointInput → Type
  | .generateFields _ _ | .sendConnectionOptions _ _ => List Field × List Field
  | .generateSection _ _ _ _ | .sendRequestControl _ _ _ => Option (List Field)
  | .generateList _ _ _ => Option (Bytes × List Bytes)
  | .generateBws => Bytes
  | .receiveBws _ | .receiveQuoted _ | .sendMethodContent _ _ _ => Option Bytes
  | .receiveElement _ _ => Option Bytes
  | .applyRequest _ | .resourceAction _ _ _ | .proxyRetry _ _ _ _ |
      .receiveConnectTarget _ | .forwardInterim _ _ | .answerRequest _ | .afterMessage _ _ => Bool
  | .requestFieldLimit _ | .sendInterim _ => Option Nat
  | .forwardFields _ _ _ _ _ _ _ _ => Option (List Field × List Field)
  | .generateTrailers _ | .translateFields _ _ _ _ | .deliverCookies _ |
      .translateHost _ _ _ => List Field
  | .repeatedTrailerDefinition | .shortBody _ _ _ => Bool × Bool
  | .mergeTrailer _ _ _ => Option Field
  | .forwardLength _ _ _ => Option (List Field)
  | .serverSupport => Bytes → Bool
  | .selectAuthority _ => Option Bytes
  | .sendMessage _ _ _ _ => Option SentMessage
  | .completeResponse _ => Option (List Nat)
  | .receiveMessage _ _ _ _ _ _ _ _ => MessageResult
  | .framingFailure _ _ => Bool × Bool × Option Nat

/-- RFC 9110 section 2.3: generation evidence comes from the complete result
of each sending operation. Callers cannot substitute a claimed generated-length
predicate. Forwarded fields count too, since this endpoint emits them. -/
def generatedElements : (input : EndpointInput) → EndpointResult input → List (Element × Bytes)
  | .generateFields v _, (hs, ts) => fieldElements v (hs ++ ts)
  | .generateSection v _ _ _, fs | .sendRequestControl v _ _, fs =>
      fieldElements v (fs.toList.flatten)
  | .forwardFields v _ _ _ _ _ _ _, fs =>
      fieldElements v (fs.toList.flatMap (fun p => p.1 ++ p.2))
  | .sendConnectionOptions _ _, (hs, ts) => fieldElements .http1 (hs ++ ts)
  | .generateTrailers _, fs | .translateHost _ _ _, fs => fieldElements .http1 fs
  | .mergeTrailer _ _ _, fs => fieldElements .http1 fs.toList
  | .translateFields _ _ _ _, fs => fieldElements .http2 fs
  | .forwardLength v _ _, fs => fieldElements v fs.toList.flatten
  | .sendMessage v _ kind _, out => out.toList.flatMap (fun msg =>
      fieldElements v (msg.headers ++ msg.trailers) ++
      (match kind with | .request m => [(.method, m)] | _ => []))
  | _, _ => []

/-- RFC 9110 section 2.3: actual parsing must succeed for syntactically valid
elements up to the length of an actual generated element of the same kind.
The parser's result is the processed octets, not a capacity declaration. -/
def ElementLengths (endpoint : (input : EndpointInput) → EndpointResult input) : Prop :=
  ∀ input element sent, (element, sent) ∈ generatedElements input (endpoint input) →
    ∀ raw, ElementSyntax element raw = true → raw.length ≤ sent.length →
      endpoint (.receiveElement element raw) = some raw

end HttpSemantics
