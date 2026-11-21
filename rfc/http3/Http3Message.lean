import Http3Fields

/-!
HTTP/3 message summaries and the shared HTTP meaning.

RFC 9114 sections 4.1 through 4.4 and RFC 9110 sections 5, 6, 8.6, 9 and 15.
The checks below are executable decisions for shared predicates. Grammar stays
in HttpSemantics.
-/

namespace Http3Spec.Message

open HttpSemantics

def lengthCheck (kind : MessageKind) (representation : Option Nat) (headers : List Field) : Bool :=
  match contentLength .http3 headers with
  | .absent => true
  | .value n => match kind with
    | .request _ => true
    | .response method status =>
      !informational status && status != 204 &&
      (method != ascii "CONNECT" || !successful status) &&
      (!(method == ascii "HEAD" || status == 304) || representation == some n)
  | _ => false

theorem lengthCheck_meaning (kind : MessageKind) (representation : Option Nat) (headers : List Field) :
    lengthCheck kind representation headers = true ↔ SendLength kind representation headers := by
  unfold lengthCheck SendLength
  cases contentLength .http3 headers <;> cases kind <;> simp [or_iff_not_imp_left]

def transferCheck (kind : MessageKind) (headers : List Field) : Bool :=
  match kind with
  | .request _ => true
  | .response method status =>
    !(informational status || status == 204 || (method == ascii "CONNECT" && successful status)) ||
      (values headers (ascii "transfer-encoding")).isEmpty

theorem transferCheck_meaning (kind : MessageKind) (headers : List Field) :
    transferCheck kind headers = true ↔ SendTransferEncoding kind headers := by
  cases kind <;> simp [transferCheck, SendTransferEncoding, or_iff_not_imp_left]

def repeatsCheck (listBased : Wire.Bytes → Bool) (fields : List Field) : Bool :=
  let regular := fields.filter (fun field => !sameName field.name (ascii "cookie"))
  regular.all (fun field => decide ((values regular field.name).length ≤ 1) ||
    MayRepeat (listBasedField listBased) field.name)

theorem repeatsCheck_meaning (listBased : Wire.Bytes → Bool) (fields : List Field) :
    repeatsCheck listBased fields = true ↔ SendRepeatsFor .http3 listBased fields := by
  simp only [repeatsCheck, SendRepeatsFor, SendRepeats,
    show (Version.http3 = .http1) ↔ False by simp, ite_false,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

def trailersCheck (permitted : Wire.Bytes → Bool) (fields : List Field) : Bool :=
  fields.all (fun field => !headerOnly field.name && permitted (HttpSemantics.lower field.name))

theorem trailersCheck_meaning (permitted : Wire.Bytes → Bool) (fields : List Field) :
    trailersCheck permitted fields = true ↔ SendTrailers permitted fields := by
  simp [trailersCheck, SendTrailers, List.all_eq_true]

/- RFC 9114 §4.3.1, verbatim:

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.
-/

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

def targetCheck (other : Wire.Bytes → Bool) (target : TargetControl) (headers : List Field) : Bool :=
  HttpSemantics.requestPseudo .http3 other headers &&
  (!httpScheme target.scheme || target.authority.any (fun authorityValue =>
    authority authorityValue && !authorityValue.contains (Wire.byte 64) &&
      (hostPort authorityValue).any (fun hp => !hp.1.isEmpty))) &&
  (evaluatedValues headers (ascii ":method") == [target.method]) &&
  (if target.method == ascii "CONNECT" then
    target.authority.any (fun value => evaluatedValues headers (ascii ":authority") == [value])
   else
    (evaluatedValues headers (ascii ":scheme") == [target.scheme]) &&
    (evaluatedValues headers (ascii ":path") == [targetPath target]) &&
    (target.source != .http1MethodSpecific || (evaluatedValues headers (ascii ":authority")).isEmpty) &&
    (target.source == .http1MethodSpecific ||
      (evaluatedValues headers (ascii ":authority")).all (fun value => target.authority == some value)) &&
    (target.authority.isSome || ((evaluatedValues headers (ascii ":authority")).isEmpty &&
      (evaluatedValues headers (ascii "host")).isEmpty)) &&
    (!(evaluatedValues headers (ascii ":authority")).isEmpty ||
      evaluatedValues headers (ascii "host") == target.authority.toList))

theorem targetCheck_meaning (other : Wire.Bytes → Bool) (target : TargetControl) (headers : List Field) :
    targetCheck other target headers = true ↔ RequestControlSent .http3 other target headers := by
  unfold targetCheck RequestControlSent TargetAuthorityOmitted
  cases target.authority <;>
    by_cases connect : target.method = ascii "CONNECT" <;>
    simp [connect, List.all_eq_true, or_iff_not_imp_left]

def statusCheck (status : Nat) (headers : List Field) : Bool :=
  match evaluatedValues headers (ascii ":status") with
  | [raw] => HttpSemantics.parseStatus raw == some status
  | _ => false

theorem statusCheck_meaning (status : Nat) (headers : List Field) :
    statusCheck status headers = true ↔
      ∃ raw, evaluatedValues headers (ascii ":status") = [raw] ∧ HttpSemantics.parseStatus raw = some status := by
  unfold statusCheck
  cases evaluatedValues headers (ascii ":status") with
  | nil => simp
  | cons first rest => cases rest <;> simp

def contentCheck (kind : MessageKind) (count : Nat) (trailers : List Field) : Bool :=
  (contentPermitted kind || count == 0) && (lengthApplies kind || trailers.isEmpty)

theorem contentCheck_meaning (kind : MessageKind) (content : Wire.Bytes) (trailers : List Field) :
    contentCheck kind content.length trailers = true ↔ SendContent kind content trailers := by
  simp [contentCheck, SendContent, or_iff_not_imp_left]

def countCheck (kind : MessageKind) (headers : List Field) (count : Nat) : Bool :=
  !lengthApplies kind || match contentLength .http3 headers with
    | .value expected => count == expected
    | _ => true

theorem countCheck_meaning (kind : MessageKind) (headers : List Field) (count : Nat) :
    countCheck kind headers count = true ↔
      (lengthApplies kind = true → ∀ n, contentLength .http3 headers = .value n → count = n) := by
  unfold countCheck
  cases contentLength .http3 headers <;> simp [or_iff_not_imp_left]

def methodCheck (method : Wire.Bytes) (count : Nat) (validType sensitiveFields : Bool) : Bool :=
  (method != ascii "OPTIONS" || count == 0 || validType) &&
  (method != ascii "TRACE" || (count == 0 && !sensitiveFields)) &&
  (method != ascii "CONNECT" || count == 0)

theorem methodCheck_meaning (method : Wire.Bytes) (content : Wire.Bytes) (validType sensitiveFields : Bool) :
    methodCheck method content.length validType sensitiveFields = true ↔
      MethodSend method content validType sensitiveFields := by
  simp [methodCheck, MethodSend, or_iff_not_imp_left]

/-- All complete-message obligations except exact content length. This is also
the prefix check at zero content bytes. HTTP/3 framing has its own sequence
check; this decision owns only the common HTTP semantics. -/
def structuralCheck (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (count : Nat) (trailers : List Field) : Bool :=
  contentCheck kind count trailers && lengthCheck kind representation headers &&
  transferCheck kind headers &&
  ((values headers (ascii "transfer-encoding")).isEmpty ||
    (values headers (ascii "content-length")).isEmpty) &&
  repeatsCheck ctx.listBased (headers ++ trailers) &&
  (headers ++ trailers).all (sentField .http3) &&
  trailersCheck ctx.trailerPermitted trailers &&
  sectionValid .http3 (match kind with | .request _ => .request | _ => .response)
    ctx.extraConnection ctx.otherMandatory headers &&
  sectionValid .http3 .trailers ctx.extraConnection ctx.otherMandatory trailers &&
  teSendValid headers &&
  (match kind with
  | .request methodValue =>
    (ctx.target.method == methodValue) && targetCheck ctx.otherMandatory ctx.target headers &&
    method methodValue && methodCheck methodValue count
      (!(evaluatedValues headers (ascii "content-type")).isEmpty && ctx.contentTypeValid headers)
      ((headers ++ trailers).any ctx.sensitive)
  | .response _ status => statusCheck status headers && statusValid status)

def sendCheck (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (count : Nat) (trailers : List Field) : Bool :=
  structuralCheck ctx kind representation headers count trailers && countCheck kind headers count

/-- The actual byte content is used here. Equal counts are enough for these
shared rules. -/
theorem sendCheck_meaning (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (content : Wire.Bytes) (trailers : List Field) :
    sendCheck ctx kind representation headers content.length trailers = true ↔
      SentMessageValid .http3 ctx kind representation ⟨headers, content, trailers⟩ := by
  cases kind <;>
    simp only [sendCheck, structuralCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.isEmpty_iff, contentCheck_meaning, lengthCheck_meaning, transferCheck_meaning,
      repeatsCheck_meaning, trailersCheck_meaning, targetCheck_meaning, statusCheck_meaning,
      methodCheck_meaning, countCheck_meaning, SentMessageValid, SendMessage, NoLengthWithTransfer,
      show (Version.http3 = .http1) ↔ False by simp, false_implies, and_true]
  all_goals tauto

theorem send_count_ext (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (left right : Wire.Bytes) (trailers : List Field)
    (count : left.length = right.length) :
    SentMessageValid .http3 ctx kind representation ⟨headers, left, trailers⟩ ↔
      SentMessageValid .http3 ctx kind representation ⟨headers, right, trailers⟩ := by
  rw [← sendCheck_meaning, ← sendCheck_meaning, count]

/- RFC 9110 §15.2, verbatim:

   A 1xx response is terminated by the end of the header section; it
   cannot contain content or trailers.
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

def receiveLengthCheck (kind : MessageKind) (headers : List Field) (count : Nat)
    (trailers : List Field) : Bool :=
  if lengthApplies kind then match contentLength .http3 headers with
    | .absent => true
    | .value expected | .repeated expected => count == expected
    | .invalid => false
  else count == 0 && trailers.isEmpty

theorem receiveLengthCheck_meaning (kind : MessageKind) (headers : List Field)
    (content : Wire.Bytes) (trailers : List Field) :
    receiveLengthCheck kind headers content.length trailers = true ↔
      ((lengthApplies kind = false → content = [] ∧ trailers = []) ∧
       (lengthApplies kind = true →
         ReceiveLength (contentLength .http3 headers) (some (some content.length)) ∨
           contentLength .http3 headers = .absent)) := by
  unfold receiveLengthCheck
  cases lengthApplies kind <;> cases contentLength .http3 headers <;> simp [ReceiveLength]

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

def omittedCheck (targetAuthority : Option Wire.Bytes) (headers : List Field) : Bool :=
  targetAuthority.isSome ||
    ((evaluatedValues headers (ascii ":authority")).isEmpty &&
      (evaluatedValues headers (ascii "host")).isEmpty)

theorem omittedCheck_meaning (targetAuthority : Option Wire.Bytes) (headers : List Field) :
    omittedCheck targetAuthority headers = true ↔ TargetAuthorityOmitted .http3 targetAuthority headers := by
  cases targetAuthority <;> simp [omittedCheck, TargetAuthorityOmitted]

/- RFC 9110 §15.2, verbatim:

   A 1xx response is terminated by the end of the header section; it
   cannot contain content or trailers.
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

def receiveCheck (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (count : Nat) (trailers : List Field) : Bool :=
  sectionValid .http3 (match kind with | .request _ => .request | _ => .response) extra other headers &&
  (match kind with
   | .request methodValue => evaluatedValues headers (ascii ":method") == [methodValue]
   | .response _ status => statusCheck status headers) &&
  sectionValid .http3 .trailers extra other trailers &&
  receiveLengthCheck kind headers count trailers &&
  (match kind with | .request _ => omittedCheck targetAuthority headers | .response _ _ => true)

/-- The caller's trace has the actual headers, content chunks and trailers in
message order. Frame sequencing supplies `shape`; it supplies no field or
length validity. The Boolean decision still checks every shared receive rule. -/
theorem receiveCheck_meaning (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (tail : List MessagePart)
    (content : Wire.Bytes) (trailers : List Field) (shape : MessageTail tail content trailers) :
    receiveCheck kind targetAuthority extra other headers content.length trailers = true ↔
      ReceivedMessageValid .http3 kind targetAuthority extra other
        (.headers headers :: tail) content trailers := by
  cases kind <;>
    simp [receiveCheck, Bool.and_eq_true, receiveLengthCheck_meaning, omittedCheck_meaning,
      statusCheck_meaning, ReceivedMessageValid, MultiplexMessage, shape]

/-- This reference chooses to accept syntactically valid repeated lengths.
Rejection remains a separate permitted policy. A malformed complete message
has an actual H3_MESSAGE_ERROR disposition, never an HTTP response substitute. -/
def receiveResult (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (count : Nat) (trailers : List Field) : MessageResult :=
  if receiveCheck kind targetAuthority extra other headers count trailers then
    ⟨true, false, none⟩
  else ⟨false, false, some ⟨.stream, 0x10e, false⟩⟩

theorem receiveResult_meets (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (tail : List MessagePart)
    (content : Wire.Bytes) (trailers : List Field) (shape : MessageTail tail content trailers) :
    ReceiveMessage .http3 kind targetAuthority extra other (.headers headers :: tail) content trailers
      (receiveResult kind targetAuthority extra other headers content.length trailers) := by
  have meaning := receiveCheck_meaning kind targetAuthority extra other headers tail content trailers shape
  unfold receiveResult ReceiveMessage
  split
  · rename_i accepted
    have valid := meaning.mp accepted
    simp only [valid, true_or, true_implies, not_true_eq_false, false_implies, and_self]
  · rename_i rejected
    have invalid : ¬ ReceivedMessageValid .http3 kind targetAuthority extra other
        (.headers headers :: tail) content trailers := fun valid => rejected (meaning.mpr valid)
    simp [invalid, MalformedHandling]

namespace Examples

def field (identifier value : String) : Qpack.FieldLine := ⟨Qpack.ascii identifier, Qpack.ascii value, false⟩

def request (methodValue : String) : List HttpSemantics.Field :=
  Fields.projectFields [field ":method" methodValue, field ":scheme" "https",
    field ":authority" "example.com", field ":path" "/"]

def response (status : String) : List HttpSemantics.Field :=
  Fields.projectFields [field ":status" status]

def context (methodValue : String) : SendContext :=
  { listBased := fun _ => false
    extraConnection := fun _ => false
    endToEnd := fun _ => false
    peerHttp10 := false
    otherMandatory := fun _ => false
    trailerPermitted := fun identifier => identifier == ascii "x-check"
    contentTypeValid := fun headers => evaluatedValues headers (ascii "content-type") == [ascii "text/plain"]
    sensitive := fun header => sameName header.name (ascii "authorization")
    target := ⟨ascii methodValue, ascii "https", some (ascii "example.com"), ascii "/", .direct⟩ }

def lengthField (value : String) : List HttpSemantics.Field := Fields.projectFields [field "content-length" value]

example : sendCheck (context "POST") (.request (ascii "POST")) none
    (request "POST" ++ lengthField "2") 2 [] = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ lengthField "2") 1 [] = false := by decide +kernel

example : sendCheck (context "HEAD") (.response (ascii "HEAD") 200) (some 123)
    (response "200" ++ lengthField "123") 0 [] = true ∧
    sendCheck (context "HEAD") (.response (ascii "HEAD") 200) none
      (response "200" ++ lengthField "123") 0 [] = false ∧
    sendCheck (context "HEAD") (.response (ascii "HEAD") 200) (some 123)
      (response "200" ++ lengthField "123") 1 [] = false := by decide +kernel

example : sendCheck (context "GET") (.response (ascii "GET") 304) (some 123)
    (response "304" ++ lengthField "123") 0 [] = true ∧
    sendCheck (context "GET") (.response (ascii "GET") 205) none
      (response "205" ++ lengthField "1") 0 [] = false := by decide +kernel

example : sendCheck (context "TRACE") (.request (ascii "TRACE")) none (request "TRACE") 0 [] = true ∧
    sendCheck (context "TRACE") (.request (ascii "TRACE")) none (request "TRACE") 1 [] = false ∧
    sendCheck (context "TRACE") (.request (ascii "TRACE")) none
      (request "TRACE" ++ Fields.projectFields [field "authorization" "secret"]) 0 [] = false := by decide +kernel

example : sendCheck (context "OPTIONS") (.request (ascii "OPTIONS")) none (request "OPTIONS") 1 [] = false ∧
    sendCheck (context "OPTIONS") (.request (ascii "OPTIONS")) none
      (request "OPTIONS" ++ Fields.projectFields [field "content-type" "text/plain"]) 1 [] = true := by decide +kernel

example : sendCheck (context "POST") (.request (ascii "POST")) none (request "POST") 0
    (Fields.projectFields [field "x-check" "ok"]) = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none (request "POST") 0
      (lengthField "0") = false ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ Fields.projectFields [field "x-check" "before"]) 0
      (Fields.projectFields [field "x-check" "after"]) = false := by decide +kernel

example : receiveCheck (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2, 02") 2 [] = true ∧
    sendCheck (context "POST") (.request (ascii "POST")) none
      (request "POST" ++ lengthField "2, 02") 2 [] = false ∧
    receiveCheck (.request (ascii "POST")) (some (ascii "example.com"))
      (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2,,2") 2 [] = false := by decide +kernel

example : receiveCheck (.request (ascii "GET")) none (fun _ => false) (fun _ => false)
    (request "GET") 0 [] = false ∧
    receiveCheck (.response (ascii "GET") 101) none (fun _ => false) (fun _ => false)
      (response "101") 0 [] = false := by decide +kernel

example : (receiveResult (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2") 1 []).error =
      some ⟨.stream, 0x10e, false⟩ := by decide +kernel

example : ReceiveMessage .http3 (.request (ascii "POST")) (some (ascii "example.com"))
    (fun _ => false) (fun _ => false)
    [.headers (request "POST" ++ lengthField "2"), .data [Wire.byte 1], .data [Wire.byte 2]]
    [Wire.byte 1, Wire.byte 2] []
    (receiveResult (.request (ascii "POST")) (some (ascii "example.com"))
      (fun _ => false) (fun _ => false) (request "POST" ++ lengthField "2") 2 []) := by
  exact receiveResult_meets _ _ _ _ _ _ _ _ (.data (.data .nil))

example : ¬ MessageTail [.trailers [], .data [Wire.byte 1]] [Wire.byte 1] [] := by
  intro impossible
  cases impossible

end Examples

#print axioms sendCheck_meaning
#print axioms send_count_ext
#print axioms receiveCheck_meaning
#print axioms receiveResult_meets

end Http3Spec.Message
