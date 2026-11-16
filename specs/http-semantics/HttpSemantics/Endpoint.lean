import HttpSemantics.Authority

namespace HttpSemantics

/-- RFC 9110 section 15.2: proxies forward interim responses unless the
proxy itself requested their generation. The exception permits either action. -/
def ForwardInterim (status : Nat) (requestedByProxy forwarded : Bool) : Prop :=
  informational status = true → requestedByProxy = false → forwarded = true

/-- RFC 9110 sections 6 and 8.6: complete generated message observations. -/
structure SentMessage where
  headers : List Field
  content : Bytes
  trailers : List Field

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
  | elementLengths
  | applyRequest (headerComplete : Bool)
  | requestFieldLimit (tooLarge : Bool)
  | forwardFields (listBased configured : Bytes → Bool) (emptyLimit : Nat)
      (headers trailers : List Field)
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
  | sendMessage (v : Version) (listBased : Bytes → Bool) (kind : MessageKind)
      (representationLength : Option Nat)
  | sendInterim (http10 : Bool)
  | forwardInterim (status : Nat) (requestedByProxy : Bool)
  | completeResponse
  | receiveMessage (v : Version) (kind : MessageKind) (targetAuthority : Option Bytes) (extra other : Bytes → Bool)
      (parts : List MessagePart) (content : Bytes) (trailers : List Field)
  | framingFailure (role : Recipient) (error : FramingError)
  | answerRequest (input : Http1FramingInput)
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
  | .elementLengths => (Nat → Prop) × (Nat → Prop)
  | .applyRequest _ | .resourceAction _ _ _ | .proxyRetry _ _ _ _ |
      .receiveConnectTarget _ | .forwardInterim _ _ | .answerRequest _ => Bool
  | .requestFieldLimit _ | .sendInterim _ => Option Nat
  | .forwardFields _ _ _ _ _ => Option (List Field × List Field)
  | .generateTrailers _ | .translateFields _ _ _ _ | .deliverCookies _ |
      .translateHost _ _ _ => List Field
  | .repeatedTrailerDefinition | .shortBody _ _ _ => Bool × Bool
  | .mergeTrailer _ _ _ => Option Field
  | .forwardLength _ _ _ => Option (List Field)
  | .serverSupport => Bytes → Bool
  | .selectAuthority _ => Option Bytes
  | .sendMessage _ _ _ _ => Option SentMessage
  | .completeResponse => List Nat
  | .receiveMessage _ _ _ _ _ _ _ _ => MessageResult
  | .framingFailure _ _ => Bool × Bool × Option Nat

end HttpSemantics
