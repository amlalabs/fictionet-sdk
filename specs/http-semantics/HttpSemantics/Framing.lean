import HttpSemantics.Control

namespace HttpSemantics

/-- RFC 9110 section 8.6: absence, exact decimal, recoverable duplicate,
or invalid/conflicting declarations. Recovery always replaces the invalid value. -/
inductive ContentLength where
  | absent | value (n : Nat) | repeated (n : Nat) | invalid
  deriving DecidableEq, Repr
/-- RFC 9110 section 8.6; RFC 9112 section 6.3 item 5: unbounded length
classification. Only HTTP/1's explicit list-recovery grammar ignores empty list
elements; HTTP/2 and HTTP/3 retain the narrower repeated-decimal exception. -/
def contentLength (v : Version) (fs : List Field) : ContentLength :=
  let lines := evaluatedValues fs (ascii "content-length")
  match lines with
  | [] => .absent
  | _ =>
    let allParts := lines.flatMap (fun line => (line.splitOn (Wire.byte 44)).map trim)
    let parts := if v == .http1 then allParts.filter (fun p => !p.isEmpty) else allParts
    match parts with
    | [] => .invalid
    | first :: rest =>
      match decimal first with
      | none => .invalid
      | some n => if rest.all (fun p => decimal p == some n) then
          if lines.length == 1 && allParts.length == 1 then .value n else .repeated n
        else .invalid
/-- RFC 9110 section 8.6: recover or reject a repeated declaration, without
treating conflicting declarations as a choice. -/
def ReceiveLength (cl : ContentLength) (result : Option (Option Nat)) : Prop :=
  match cl with
  | .absent => result = some none
  | .value n => result = some (some n)
  | .repeated n => result = none ∨ result = some (some n)
  | .invalid => result = none
/-- RFC 9110 sections 2.3 and 8.6: a bounded implementation distinguishes
resource refusal from invalid syntax and optional duplicate rejection. A large
valid numeral is never classified as an invalid numeral or silently truncated. -/
inductive ParsedLength where
  | accepted (length : Option Nat)
  | invalid | rejectedDuplicate | exceedsCapacity
  deriving DecidableEq, Repr
/-- RFC 9110 sections 2.3 and 8.6: exact bounded conversion. `capacity` is
the implementation's declared representable/processable length bound, not an HTTP
wire limit. `none` specifies an unbounded implementation. Refusal above a bound
is explicit, while every accepted numeral retains its exact mathematical value. -/
def ParseLength (capacity : Option Nat) (cl : ContentLength) (out : ParsedLength) : Prop :=
  let accepted := fun n =>
    out = if capacity.any (fun maximum => maximum < n) then .exceedsCapacity else .accepted (some n)
  match cl with
  | .absent => out = .accepted none
  | .invalid => out = .invalid
  | .value n => accepted n
  | .repeated n => out = .rejectedDuplicate ∨ accepted n
/-- RFC 9110 section 8.6: forwarding must use a single syntactically valid
declaration consistent with the known framing. HEAD/304 use representation length. -/
def ForwardLength (sourceVersion : Version) (fs out : List Field) (knownIncorrect : Bool) : Prop :=
  knownIncorrect = false ∧
  (match contentLength sourceVersion fs with
  | .absent => evaluatedValues out (ascii "content-length") = []
  | .invalid => False
  | .value n | .repeated n =>
    ∃ raw, evaluatedValues out (ascii "content-length") = [raw] ∧ decimal raw = some n) ∧
  (∀ fname, sameName fname (ascii "content-length") = false → values out fname = values fs fname)

/-- RFC 9110 section 6.4.1: the request/response context for content semantics. -/
inductive MessageKind where
  | request (method : Bytes)
  | response (requestMethod : Bytes) (status : Nat)
  deriving DecidableEq, Repr
/-- RFC 9110 sections 6.4.1, 9.3.2, 9.3.6 and 15.3.6: semantic content
permission. 205 forbids generated content but does not override wire framing. -/
def contentPermitted : MessageKind → Bool
  | .request m => m != ascii "CONNECT" && m != ascii "TRACE"
  | .response m s => m != ascii "HEAD" && !informational s && s != 204 && s != 304 &&
      s != 205 && !(m == ascii "CONNECT" && successful s)
/-- RFC 9113 section 8.1.1; RFC 9114 section 4.1.2; RFC 9110 section 6.4.1:
the Content-Length equality exemption concerns messages defined as having no
content in multiplexed reception. A 205 still has framing; HTTP/1 request lengths
are checked independently of method in `SendMessage` and `http1Framing`.
TRACE's sender prohibition is separate from receiver framing. -/
def lengthApplies : MessageKind → Bool
  | .request m => m != ascii "CONNECT"
  | .response m s => m != ascii "HEAD" && !informational s && s != 204 && s != 304 &&
      !(m == ascii "CONNECT" && successful s)
/-- RFC 9110 section 8.6: context-dependent Content-Length generation.
`representationLength` is the hypothetical GET/200 length for HEAD/304; `none`
means it is unknown, which does not permit inventing a declaration. -/
def SendLength (kind : MessageKind) (representationLength : Option Nat) (fs : List Field) : Prop :=
  match contentLength .http3 fs with
  | .absent => True
  | .value n =>
    match kind with
    | .request _ => True
    | .response m s => informational s = false ∧ s ≠ 204 ∧
      (m = ascii "CONNECT" → successful s = false) ∧
      (m = ascii "HEAD" ∨ s = 304 → representationLength = some n)
  | _ => False
/-- RFC 9112 section 6.1; RFC 9110 section 9.3.6: no Transfer-Encoding in
1xx, 204 or successful CONNECT responses, even when Content-Length is absent. -/
def SendTransferEncoding (kind : MessageKind) (fs : List Field) : Prop :=
  match kind with
  | .request _ => True
  | .response m s =>
    informational s = true ∨ s = 204 ∨ (m = ascii "CONNECT" ∧ successful s = true) →
      values fs (ascii "transfer-encoding") = []
/-- RFC 9110 sections 6.4.1, 9.3.2, 9.3.6, 9.3.8 and 15.3.6: sender
content restrictions, including no trailers on responses ended by their headers. -/
def SendContent (kind : MessageKind) (content : Bytes) (trailers : List Field) : Prop :=
  (contentPermitted kind = false → content = []) ∧
  (lengthApplies kind = false → trailers = [])

/-- RFC 9112 sections 6.1, 6.3 and 7.1: the last declared coding is chunked.
The HTTP/1 owner additionally checks the complete coding grammar and encoding. -/
def FinalChunked (headers : List Field) : Prop :=
  ∃ raw, combined headers (ascii "transfer-encoding") = some raw ∧
    ((raw.splitOn (Wire.byte 44)).getLast?).any
      (fun coding => sameName (trim coding) (ascii "chunked")) = true

/-- RFC 9112 section 6.3 items 4, 6 and 7: a declared request transfer coding
ends in chunked even for empty content; otherwise content requires a length. -/
def RequestBodyFramed (headers : List Field) (content : Bytes) : Prop :=
  (content ≠ [] → contentLength .http1 headers = .value content.length ∨ FinalChunked headers) ∧
  (values headers (ascii "transfer-encoding") ≠ [] → FinalChunked headers)

/-- RFC 9110 sections 6.4.1 and 8.6; RFC 9112 section 6.3: generated Content-Length agrees with
the actual content unless it describes a hypothetical representation. In
particular, a 205 cannot declare nonzero content and then send no content. -/
def SendMessage (v : Version) (kind : MessageKind) (representationLength : Option Nat)
    (headers : List Field) (content : Bytes) (trailers : List Field) : Prop :=
  SendContent kind content trailers ∧ SendLength kind representationLength headers ∧
  SendTransferEncoding kind headers ∧
  (v = .http1 → match kind with
    | .request _ => RequestBodyFramed headers content
    | .response _ _ => True) ∧
  ((match v, kind with
    | .http1, .request _ => true
    | _, _ => lengthApplies kind) = true →
      ∀ n, contentLength .http3 headers = .value n → content.length = n) ∧
  (v = .http1 → trailers ≠ [] → FinalChunked headers)

/-- RFC 9112 section 6.3: input from the transfer-coding grammar owned by
the HTTP/1 wire specification. `.invalid` means present but no valid coding list,
and cannot be confused with absence. No parser is assumed to implement this type. -/
inductive TransferInfo where
  | absent | codings (names : List Bytes) | invalid
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3: body length and protocol handoff are distinct outcomes.
Chunk lengths, padding and trailer syntax are never included in HTTP content. -/
inductive BodyFraming where
  | none | tunnel | switched | length (n : Nat) | chunked | untilClose
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3 items 3 to 5: unrecoverable framing failures. -/
inductive FramingError where
  | transferNotFinalChunked | invalidLength | rejectedDuplicate | bothLengthAndTransfer
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3: only the RFC-permitted recipient choices. -/
structure FramingChoices where
  rejectBoth : Bool
  rejectRepeated : Bool
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3: metadata required by the version's framing rule.
`length` is the classification of Content-Length; `transfer` comes from the
HTTP/1 transfer-coding grammar. Their connection to octets remains a wire-spec
obligation, not an assumption granted to an implementation refinement proof. -/
structure Http1FramingInput where
  kind : MessageKind
  length : ContentLength
  transfer : TransferInfo
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3, in precedence order. A 204 answering CONNECT has
no HTTP body and still switches to a tunnel, as required by RFC 9110 9.3.6.
205 is deliberately absent from the header-terminated cases. -/
def http1Framing (choice : FramingChoices) (input : Http1FramingInput) : Except FramingError BodyFraming :=
  let response := match input.kind with | .request _ => false | .response _ _ => true
  let noBody := !lengthApplies input.kind && response
  let connect := match input.kind with
    | .response m s => m == ascii "CONNECT" && successful s
    | _ => false
  let switched := match input.kind with | .response _ s => s == 101 | _ => false
  if noBody then .ok (if switched then .switched else if connect then .tunnel else .none)
  else if connect then .ok .tunnel
  else match input.transfer with
  | .absent =>
    match input.length with
    | .invalid => .error .invalidLength
    | .repeated n => if choice.rejectRepeated then .error .rejectedDuplicate else .ok (.length n)
    | .value n => .ok (.length n)
    | .absent => .ok (if response then .untilClose else .none)
  | transfer =>
    if input.length != .absent && choice.rejectBoth then .error .bothLengthAndTransfer
    else
      let finalChunked := match transfer with
        | .codings names => names.getLast?.any (fun n => sameName n (ascii "chunked"))
        | _ => false
      if finalChunked then .ok .chunked else
        if response then .ok .untilClose else .error .transferNotFinalChunked
/-- RFC 9112 sections 6.1 and 6.3: processing a request with both length
and coding always closes the connection after its response. -/
def RequestMustClose (input : Http1FramingInput) : Bool :=
  (match input.kind with | .request _ => true | _ => false) &&
  input.transfer != .absent && input.length != .absent
/-- RFC 9112 section 6.1: "A server or client that receives an HTTP/1.0 message
containing a Transfer-Encoding header field MUST treat the message as if the
framing is faulty, even if a Content-Length is present, and close the connection
after processing the message." `http10` is the version of the received message,
a request or a response. -/
def OldTransferMustClose (http10 : Bool) (input : Http1FramingInput) : Bool :=
  http10 && input.transfer != .absent
/-- RFC 9112 section 6.3 items 4 and 5: error duties of each recipient role. -/
inductive Recipient where
  | server | userAgent | proxy
  deriving DecidableEq, Repr
/-- RFC 9112 section 6.3 items 4 and 5: errors mandate closure and the
appropriate response/discard action, not just a parser failure. -/
def FramingFailure (role : Recipient) (error : FramingError)
    (closed discarded : Bool) (status : Option Nat) : Prop :=
  closed = true ∧
  if error = .bothLengthAndTransfer then True else match role with
  | .server => status = some 400
  | .userAgent => discarded = true ∧ status = none
  | .proxy => discarded = true ∧ status = some 502
/-- RFC 9112 sections 6.2 and 6.3 item 3: a sender never combines length
with transfer coding. A forwarding intermediary removes length before forwarding
a transfer-coded message, rather than propagating the ambiguity. -/
def NoLengthWithTransfer (fs : List Field) : Prop :=
  values fs (ascii "transfer-encoding") = [] ∨ values fs (ascii "content-length") = []

/-- RFC 9110 section 6.1; RFC 9112 sections 6.3 and 8: available framing
evidence. A transport error is not a clean close. Chunk decoding lives in HTTP/1. -/
structure Completion where
  contentOctets : Nat
  chunkTerminator : Bool
  streamEnd : Bool
  cleanClose : Bool
  transportError : Bool
  deriving DecidableEq, Repr
/-- RFC 9110 section 6.1; RFC 9112 sections 6.3 and 8: whether the selected
framing is complete. For length framing, additional octets are the next message;
for close framing a clean close completes it even if the sender intended more. -/
def complete (framing : BodyFraming) (evidence : Completion) : Bool :=
  match framing with
  | .none | .tunnel | .switched => true
  | .length n => n ≤ evidence.contentOctets
  | .chunked => evidence.chunkTerminator
  | .untilClose => evidence.cleanClose && !evidence.transportError
/-- RFC 9113 section 8.1; RFC 9114 section 4.1: explicit END_STREAM/FIN,
after any field block is fully decompressed, ends a multiplexed message.
Content-Length consistency is separately required by `MultiplexMessage`.
A later transport failure does not revoke completion already witnessed. -/
def streamComplete (evidence : Completion) : Bool := evidence.streamEnd
/-- RFC 9112 section 6.3 item 6 and section 8: premature close or timeout
of length framing must record incompleteness and close the connection. -/
def ShortBody (expected received : Nat) (endedOrTimedOut incomplete closed : Bool) : Prop :=
  received < expected → endedOrTimedOut = true → incomplete = true ∧ closed = true

/-- RFC 9113 section 8.1; RFC 9114 section 4.1: message semantics after
HEADERS decompression and DATA unpadding. Continuations, flow control, QPACK
blocking, allowed extension frames and CONNECT tunnel data belong to wire/engine
specs, not this alphabet of HTTP content events. -/
inductive MessagePart where
  | headers (fields : List Field)
  | data (content : Bytes)
  | trailers (fields : List Field)
  deriving DecidableEq, Repr
/-- RFC 9113 section 8.1; RFC 9114 section 4.1: one initial section, DATA,
at most one terminal trailer section, and no DATA after trailers. -/
inductive MessageTail : List MessagePart → Bytes → List Field → Prop where
  | nil : MessageTail [] [] []
  | data {chunk parts body trailers} : MessageTail parts body trailers →
      MessageTail (.data chunk :: parts) (chunk ++ body) trailers
  | trailers (fs) : MessageTail [.trailers fs] [] fs
/-- RFC 9113 sections 8.1 and 8.1.1; RFC 9114 sections 4.1 and 4.1.2:
content length counts DATA content octets only, never padding or encoded frames.
No-content responses cannot carry DATA content even when their length is nonzero. -/
def MultiplexMessage (v : Version) (kind : MessageKind)
    (extraConnection otherMandatory : Bytes → Bool) (parts : List MessagePart)
    (body : Bytes) (trailers : List Field) : Prop :=
  ∃ headers tail,
    parts = .headers headers :: tail ∧ MessageTail tail body trailers ∧
    sectionValid v (match kind with | .request _ => .request | _ => .response)
      extraConnection otherMandatory headers = true ∧
    (match kind with
    | .request m => evaluatedValues headers (ascii ":method") = [m]
    | .response _ s => ∃ raw, evaluatedValues headers (ascii ":status") = [raw] ∧ parseStatus raw = some s) ∧
    sectionValid v .trailers extraConnection otherMandatory trailers = true ∧
    (lengthApplies kind = false → body = [] ∧ trailers = []) ∧
    (lengthApplies kind = true →
      ReceiveLength (contentLength v headers) (some (some body.length)) ∨
      contentLength v headers = .absent)
/-- RFC 9110 sections 15 and 15.2; RFC 9113 section 8.1; RFC 9114 section 4.1:
any number of interim responses then exactly one final response, in that order.
Interim responses have no content or trailers. A protocol switch is separate. -/
def ResponseSequence (statuses : List Nat) : Prop :=
  ∃ interim final, statuses = interim ++ [final] ∧
    interim.all informational = true ∧ statusValid final = true ∧ informational final = false
/-- RFC 9113 section 5.4; RFC 9114 section 8: stream errors can be promoted
to connection errors. Frame/transport owners implement the error signal. -/
inductive ErrorScope where
  | stream | connection
  deriving DecidableEq, Repr
/-- RFC 9113 sections 5.4 and 8.1.1; RFC 9114 sections 4.1.2 and 8:
observable error disposition, with connection closure explicit on escalation. -/
structure MessageError where
  scope : ErrorScope
  code : Nat
  connectionClosed : Bool
  deriving DecidableEq, Repr
/-- RFC 9113 sections 5.4, 5.4.1 and 8.1.1; RFC 9114 sections 4.1.2 and 8:
detected malformed messages require the version's error; clients neither accept
nor forward them. HTTP/2 permits generic INTERNAL_ERROR substitution. Both
versions permit escalation to connection failure; its transport must close.
An optional HTTP error response before termination is not a substitute. -/
def MalformedHandling (v : Version) (error : MessageError) (accepted forwarded : Bool) : Prop :=
  v ≠ .http1 ∧
  (v = .http2 → error.code = 1 ∨ error.code = 2) ∧
  (v = .http3 → error.code = 0x10e) ∧
  (error.scope = .connection → error.connectionClosed = true) ∧
  accepted = false ∧ forwarded = false

end HttpSemantics
