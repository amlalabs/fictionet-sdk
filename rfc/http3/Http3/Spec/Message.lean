import Http3.Spec.Fields

section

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

def transferCheck (kind : MessageKind) (headers : List Field) : Bool :=
  match kind with
  | .request _ => true
  | .response method status =>
    !(informational status || status == 204 || (method == ascii "CONNECT" && successful status)) ||
      (values headers (ascii "transfer-encoding")).isEmpty

def repeatsCheck (listBased : Wire.Bytes → Bool) (fields : List Field) : Bool :=
  let regular := fields.filter (fun field => !sameName field.name (ascii "cookie"))
  regular.all (fun field => decide ((values regular field.name).length ≤ 1) ||
    MayRepeat (listBasedField listBased) field.name)

def trailersCheck (permitted : Wire.Bytes → Bool) (fields : List Field) : Bool :=
  fields.all (fun field => !headerOnly field.name && permitted (HttpSemantics.lower field.name))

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

def statusCheck (status : Nat) (headers : List Field) : Bool :=
  match evaluatedValues headers (ascii ":status") with
  | [raw] => HttpSemantics.parseStatus raw == some status
  | _ => false

def contentCheck (kind : MessageKind) (count : Nat) (trailers : List Field) : Bool :=
  (contentPermitted kind || count == 0) && (lengthApplies kind || trailers.isEmpty)

def countCheck (kind : MessageKind) (headers : List Field) (count : Nat) : Bool :=
  !lengthApplies kind || match contentLength .http3 headers with
    | .value expected => count == expected
    | _ => true

def methodCheck (method : Wire.Bytes) (count : Nat) (validType sensitiveFields : Bool) : Bool :=
  (method != ascii "OPTIONS" || count == 0 || validType) &&
  (method != ascii "TRACE" || (count == 0 && !sensitiveFields)) &&
  (method != ascii "CONNECT" || count == 0)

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

/-- This reference chooses to accept syntactically valid repeated lengths.
Rejection remains a separate permitted policy. A malformed complete message
has an actual H3_MESSAGE_ERROR disposition, never an HTTP response substitute. -/
def receiveResult (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (count : Nat) (trailers : List Field) : MessageResult :=
  if receiveCheck kind targetAuthority extra other headers count trailers then
    ⟨true, false, none⟩
  else ⟨false, false, some ⟨.stream, 0x10e, false⟩⟩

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

end Examples
end Http3Spec.Message

end
