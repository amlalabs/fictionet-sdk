import Http3.Spec.ProtoSpec.Uri

section

namespace Http3Spec

/- RFC 9114 §4.3.1, verbatim:

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of / (ASCII 0x2f).  An OPTIONS request that
      does not include a path component includes the value * (ASCII
      0x2a) for the :path pseudo-header field; see Section 7.1 of
      [HTTP].
-/

/-- A valid :path value (RFC 9114 §4.3.1): it “Contains the path and query parts of
the target URI (the "path-absolute" production and optionally a ? character (ASCII
0x3f) followed by the "query" production”; “This pseudo-header field MUST NOT be empty
for "http" or "https" URIs”; "An OPTIONS request that does not include a path
component includes the value *" (RFC 9114 §4.3.1). That is the asterisk-form, which
RFC 9110 §7.1 allows only for OPTIONS. `http` says the scheme is http or https. -/
def validPath (http : Bool) (method p : Bytes) : Bool :=
  HttpSemantics.requestPath .http3 http (semanticsBytes method) (semanticsBytes p)

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.
-/

/- RFC 9110 §16.2.1, verbatim:

   Values to be added to the HTTP status code namespace require IETF
   Review (see [RFC8126], Section 4.8).
-/

/-- A :status value: "the HTTP status code" (RFC 9114 §4.3.2), a three-digit integer (RFC 9110
§15). -/
def parseStatus (v : Bytes) : Option Nat :=
  if v.length == 3 then HttpSemantics.decimal (semanticsBytes v) else none

/- RFC 9110 §15, verbatim:

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.
-/

/- RFC 9114 §4.5, verbatim:

   HTTP/3 does not support the HTTP Upgrade mechanism (Section 7.8 of
   [HTTP]) or the 101 (Switching Protocols) informational status code
   (Section 15.2.2 of [HTTP]).
-/

/-- A valid status code in HTTP/3: in 100 to 599 (RFC 9110 §15: "Values outside the range
100..599 are invalid"), and not 101, since "HTTP/3 does not support ... the 101
(Switching Protocols) informational status code" (RFC 9114 §4.5). -/
def validStatus (n : Nat) : Bool := HttpSemantics.statusValid n && n != 101

/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).

   HTTP/3 does not define a way to carry the version or reason phrase
   that is included in an HTTP/1.1 status line.  HTTP/3 responses
   implicitly have a protocol version of "3.0".
-/

/- RFC 9110 §15, verbatim:

   The status code of a response is a three-digit integer code that
   describes the result of the request and the semantics of the
   response, including whether the request was successful and what
   content is enclosed (if any).  All valid status codes are within the
   range of 100 to 599, inclusive.

   The first digit of the status code defines the class of response.
   The last two digits do not have any categorization role.  There are
   five values for the first digit:

   *  1xx (Informational): The request was received, continuing process

   *  2xx (Successful): The request was successfully received,
      understood, and accepted

   *  3xx (Redirection): Further action needs to be taken in order to
      complete the request

   *  4xx (Client Error): The request contains bad syntax or cannot be
      fulfilled

   *  5xx (Server Error): The server failed to fulfill an apparently
      valid request

   HTTP status codes are extensible.  A client is not required to
   understand the meaning of all registered status codes, though such
   understanding is obviously desirable.  However, a client MUST
   understand the class of any status code, as indicated by the first
   digit, and treat an unrecognized status code as being equivalent to
   the x00 status code of that class.

   For example, if a client receives an unrecognized status code of 471,
   it can see from the first digit that there was something wrong with
   its request and treat the response as if it had received a 400 (Bad
   Request) status code.  The response message will usually contain a
   representation that explains the status.

   Values outside the range 100..599 are invalid.  Implementations often
   use three-digit integer values outside of that range (i.e., 600..999)
   for internal communication of non-HTTP status (e.g., library errors).
   A client that receives a response with an invalid status code SHOULD
   process the response as if it had a 5xx (Server Error) status code.

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

/-- The status of a response header section with exactly one valid-syntax :status
(§4.3.2; RFC 9110 §15). -/
def statusOf (fs : FieldList) : Option Nat :=
  match valuesOf fs ":status" with
  | [v] => parseStatus v
  | _ => none

/- RFC 9114 §4.1.2, verbatim:

   A malformed request or response is one that is an otherwise valid
   sequence of frames but is invalid due to:

   *  the presence of prohibited fields or pseudo-header fields,

   *  the absence of mandatory pseudo-header fields,

   *  invalid values for pseudo-header fields,

   *  pseudo-header fields after fields,

   *  an invalid sequence of HTTP messages,

   *  the inclusion of uppercase field names, or

   *  the inclusion of invalid characters in field names or values.

   A request or response that is defined as having content when it
   contains a Content-Length header field (Section 8.6 of [HTTP]) is
   malformed if the value of the Content-Length header field does not
   equal the sum of the DATA frame lengths received.  A response that is
   defined as never having content, even when a Content-Length is
   present, can have a non-zero Content-Length header field even though
   no content is included in DATA frames.

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error of type H3_MESSAGE_ERROR.

   For malformed requests, a server MAY send an HTTP response indicating
   the error prior to closing or resetting the stream.  Clients MUST NOT
   accept a malformed response.  Note that these requirements are
   intended to protect against several types of common attacks against
   HTTP; they are deliberately strict because being permissive can
   expose implementations to these vulnerabilities.
-/

/-- Whether a field section is malformed: `must` when a MUST rule makes it malformed,
`may` when the RFC leaves the receiver a choice (§4.1.2). -/
structure Malformed where
  must : Bool := false
  may : Bool := false
  deriving DecidableEq, Repr

/- RFC 9114 §4.3.1, verbatim:

   ":authority":  Contains the authority portion of the target URI
      (Section 3.2 of [URI]).  The authority MUST NOT include the
      deprecated userinfo subcomponent for URIs of scheme "http" or
      "https".
-/

/-- The pseudo-header fields defined for requests (§4.3.1). -/
def requestPseudo : List Bytes := [lit ":method", lit ":scheme", lit ":authority", lit ":path"]

/- RFC 3986 §3.1, verbatim:

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.

   When presented with a URI that violates one or more scheme-specific
   restrictions, the scheme-specific resolution process should flag the
   reference as an error rather than ignore the unused parts; doing so
   reduces the number of equivalent URIs and helps detect abuses of the
   generic syntax, which might indicate that the URI has been
   constructed to mislead the user (Section 7.6).
-/

/- RFC 9114 §4.3.1, verbatim:

   ":authority":  Contains the authority portion of the target URI
      (Section 3.2 of [URI]).  The authority MUST NOT include the
      deprecated userinfo subcomponent for URIs of scheme "http" or
      "https".

      To ensure that the HTTP/1.1 request line can be reproduced
      accurately, this pseudo-header field MUST be omitted when
      translating from an HTTP/1.1 request that has a request target in
      a method-specific form; see Section 7.1 of [HTTP].  Clients that
      generate HTTP/3 requests directly SHOULD use the :authority
      pseudo-header field instead of the Host header field.  An
      intermediary that converts an HTTP/3 request to HTTP/1.1 MUST
      create a Host field if one is not present in a request by copying
      the value of the :authority pseudo-header field.

      This pseudo-header field MUST NOT be empty for "http" or "https"
      URIs; "http" or "https" URIs that do not contain a path component
      MUST include a value of / (ASCII 0x2f).  An OPTIONS request that
      does not include a path component includes the value * (ASCII
      0x2a) for the :path pseudo-header field; see Section 7.1 of
      [HTTP].

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.

   If the :scheme pseudo-header field identifies a scheme that has a
   mandatory authority component (including "http" and "https"), the
   request MUST contain either an :authority pseudo-header field or a
   Host header field.  If these fields are present, they MUST NOT be
   empty.  If both fields are present, they MUST contain the same value.
   If the scheme does not have a mandatory authority component and none
   is provided in the request target, the request MUST NOT contain the
   :authority pseudo-header or Host header fields.
-/

/-- Whether a scheme is "http" or "https" (compared case-insensitively, RFC 3986 §3.1).
These are the schemes §4.3.1 names as having "a mandatory authority component". -/
def isHttpScheme (s : Bytes) : Bool := HttpSemantics.httpScheme (semanticsBytes s)

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- RFC 9114 §4.3.1, verbatim:

   All HTTP/3 requests MUST include exactly one value for the :method,
   :scheme, and :path pseudo-header fields, unless the request is a
   CONNECT request; see Section 4.4.
-/

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/- RFC 9114 §4.4, verbatim:

   The request stream remains open at the end of the request to carry
   the data to be transferred.  A CONNECT request that does not conform
   to these restrictions is malformed.
-/

/-- A request header section (§4.1.2, §4.2, §4.3, §4.3.1, §4.4).

Every request:
* field characters and uppercase names (`badFieldLines`), pseudo-header fields after
  regular ones (`pseudoAfterRegular`), pseudo-header fields that are not defined for
  requests ("Endpoints MUST treat a request or response that contains undefined or
  invalid pseudo-header fields as malformed"; response pseudo-headers "MUST NOT appear
  in requests", §4.3), connection-specific fields and TE other than "trailers" (§4.2);
* exactly one :method: required for every request, CONNECT included (§4.3.1, §4.4).

A CONNECT request (:method "CONNECT", case-sensitive as methods are, RFC 9110 §9.1).
RFC 9114 §4.4: "The :scheme and :path pseudo-header fields are omitted", and "The
:authority pseudo-header field contains the host and port to connect to"
(`isAuthorityForm`); "A CONNECT request that does not conform to these restrictions
is malformed".

Any other request:
* "exactly one value for the :method, :scheme, and :path pseudo-header fields"
  (RFC 9114 §4.3.1); the method is a token (RFC 9110 §9.1), the scheme a scheme
  (RFC 3986 §3.1), the path per `validPath`; ":authority" is an authority
  (RFC 3986 §3.2), and for http and https has no userinfo ("MUST NOT include the
  deprecated userinfo subcomponent" (RFC 9114 §4.3.1)) and a host (RFC 9110 §4.2.1); "An HTTP request
  that omits mandatory pseudo-header fields or contains invalid values for those
  pseudo-header fields is malformed" (RFC 9114 §4.3.1).
* A scheme with a mandatory authority requires nonempty :authority or Host and
  equal values if both occur. The shared rule fixes this for http and https.
  Other schemes supply their requirement through `otherMandatory`. It is not a
  receiver MAY. Absence in the actual target forbids both fields, through the
  separate contextual `HttpSemantics.TargetAuthorityOmitted` obligation.
  The old check inferred target absence from missing :authority. That was wrong:
  Host alone can convey an authority present in the actual target.
* A repeated :authority: §4.3.1 requires "exactly one value" only for :method, :scheme
  and :path, so a receiver may treat two :authority fields as an invalid value or
  not (`may`). -/
def requestHeaderCheckWith (extraConnection otherMandatory : Bytes → Bool)
    (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .request
      (fun b => extraConnection (protocolBytes b))
      (fun b => otherMandatory (protocolBytes b)) (semanticsFields fs)
    may := decide (1 < (valuesOf fs ":authority").length) }

/-- Base HTTP/3 field grammar with no additional scheme or connection-field
rules. Endpoints that support an extension scheme use `requestHeaderCheckWith`
with its semantics. Complete target duties are stated by the shared message
contract; this field-only check does not invent a target URI. -/
def requestHeaderCheck (fs : FieldList) : Malformed :=
  requestHeaderCheckWith (fun _ => false) (fun _ => false) fs

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/- RFC 9114 §4.3.2, verbatim:

   For responses, a single ":status" pseudo-header field is defined that
   carries the HTTP status code; see Section 15 of [HTTP].  This pseudo-
   header field MUST be included in all responses; otherwise, the
   response is malformed (see Section 4.1.2).
-/

/-- A response header section, interim or final (§4.1.2, §4.2, §4.3, §4.3.2, §4.5):
field characters and uppercase names, pseudo-header fields after regular ones, any
pseudo-header field other than :status (undefined ones, and request pseudo-headers,
which "MUST NOT appear in responses", §4.3), connection-specific fields, and TE, which
is allowed only in a request header (§4.2). "a single ':status' pseudo-header field
... MUST be included in all responses; otherwise, the response is malformed"
(§4.3.2); its value must be a valid status (`validStatus`). -/
def responseHeaderCheckWith (extraConnection : Bytes → Bool) (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .response
      (fun b => extraConnection (protocolBytes b)) (fun _ => false) (semanticsFields fs) }

/- RFC 9114 §4.2, verbatim:

   HTTP messages carry metadata as a series of key-value pairs called
   "HTTP fields"; see Sections 6.3 and 6.5 of [HTTP].  For a listing of
   registered HTTP fields, see the "Hypertext Transfer Protocol (HTTP)
   Field Name Registry" maintained at <https://www.iana.org/assignments/
   http-fields/>.  Like HTTP/2, HTTP/3 has additional considerations
   related to the use of characters in field names, the Connection
   header field, and pseudo-header fields.

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.

   HTTP/3 does not use the Connection header field to indicate
   connection-specific fields; in this protocol, connection-specific
   metadata is conveyed by other means.  An endpoint MUST NOT generate
   an HTTP/3 field section containing connection-specific fields; any
   message containing connection-specific fields MUST be treated as
   malformed.

   The only exception to this is the TE header field, which MAY be
   present in an HTTP/3 request header; when it is, it MUST NOT contain
   any value other than "trailers".

   An intermediary transforming an HTTP/1.x message to HTTP/3 MUST
   remove connection-specific header fields as discussed in
   Section 7.6.1 of [HTTP], or their messages will be treated by other
   HTTP/3 endpoints as malformed.
-/

/-- Base response field grammar. Extension-defined connection fields are
supplied to `responseHeaderCheckWith` (RFC 9114 section 4.2). -/
def responseHeaderCheck (fs : FieldList) : Malformed :=
  responseHeaderCheckWith (fun _ => false) fs

/- RFC 9114 §4.1, verbatim:

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.
-/

/- RFC 9114 §4.3, verbatim:

   Pseudo-header fields are only valid in the context in which they are
   defined.  Pseudo-header fields defined for requests MUST NOT appear
   in responses; pseudo-header fields defined for responses MUST NOT
   appear in requests.  Pseudo-header fields MUST NOT appear in trailer
   sections.  Endpoints MUST treat a request or response that contains
   undefined or invalid pseudo-header fields as malformed.
-/

/-- A trailer section (§4.1.2, §4.2, §4.3): field characters and uppercase names,
connection-specific fields and TE, and any pseudo-header field: "Pseudo-header fields
MUST NOT appear in trailer sections" (§4.3). A second request, or a response after a
final response, arrives as a HEADERS frame after the header section and so as a
trailer section with pseudo-header fields: "receipt of multiple requests or receipt of
an additional HTTP response following a final HTTP response MUST be treated as
malformed" (§4.1). -/
def trailersCheckWith (extraConnection : Bytes → Bool) (fs : FieldList) : Malformed :=
  { must := !HttpSemantics.sectionValid .http3 .trailers
      (fun b => extraConnection (protocolBytes b)) (fun _ => false) (semanticsFields fs) }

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

/-- Base trailer grammar. The full shared message contract also checks
trailer permissions and content semantics (RFC 9110 section 6.5). -/
def trailersCheck (fs : FieldList) : Malformed :=
  trailersCheckWith (fun _ => false) fs

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- What the Content-Length field lines of a header section declare (RFC 9110 §8.6,
Content-Length = 1*DIGIT): absent; one value; the same value repeated (in several
field lines or a comma-separated list), which, by RFC 9110 §8.6, "a recipient of a
Content-Length header field value consisting of the same decimal value repeated as a
comma-separated list ... MAY either reject the message as invalid or replace that invalid field value
with a single instance of the decimal value" (repeated field lines are combined into
such a list, RFC 9110 §5.3); or invalid (a non-number, or
different values). -/
abbrev ContentLength := HttpSemantics.ContentLength

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- Parse Content-Length as described by `ContentLength` (RFC 9110 §8.6). -/
def contentLengthOf (fs : FieldList) : ContentLength :=
  HttpSemantics.contentLength .http3 (semanticsFields fs)

/- RFC 9114 §4.1, verbatim:

   A client sends an HTTP request on a request stream, which is a
   client-initiated bidirectional QUIC stream; see Section 6.1.  A
   client MUST send only a single request on a given stream.  A server
   sends zero or more interim HTTP responses on the same stream as the
   request, followed by a single final HTTP response, as detailed below.
   See Section 15 of [HTTP] for a description of interim and final HTTP
   responses.

   On a given stream, receipt of multiple requests or receipt of an
   additional HTTP response following a final HTTP response MUST be
   treated as malformed.

   Receipt of an invalid sequence of frames MUST be treated as a
   connection error of type H3_FRAME_UNEXPECTED.  In particular, a DATA
   frame before any HEADERS frame, or a HEADERS or DATA frame after the
   trailing HEADERS frame, is considered invalid.  Other frame types,
   especially unknown frame types, might be permitted subject to their
   own rules; see Section 9.

   A server MAY send one or more PUSH_PROMISE frames before, after, or
   interleaved with the frames of a response message.  These
   PUSH_PROMISE frames are not part of the response; see Section 4.6 for
   more details.  PUSH_PROMISE frames are not permitted on push streams;
   a pushed response that includes PUSH_PROMISE frames MUST be treated
   as a connection error of type H3_FRAME_UNEXPECTED.

   Frames of unknown types (Section 9), including reserved frames
   (Section 7.2.8) MAY be sent on a request or push stream before,
   after, or interleaved with other frames described in this section.

   Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for
   HTTP/3; the Transfer-Encoding header field MUST NOT be used.

   A response MAY consist of multiple messages when and only when one or
   more interim responses (1xx; see Section 15.2 of [HTTP]) precede a
   final response to the same request.  Interim responses do not contain
   content or trailer sections.

   An HTTP request/response exchange fully consumes a client-initiated
   bidirectional QUIC stream.  After sending a request, a client MUST
   close the stream for sending.  Unless using the CONNECT method (see
   Section 4.4), clients MUST NOT make stream closure dependent on
   receiving a response to their request.  After sending a final
   response, the server MUST close the stream for sending.  At this
   point, the QUIC stream is fully closed.

   When a stream is closed, this indicates the end of the final HTTP
   message.  Because some messages are large or unbounded, endpoints
   SHOULD begin processing partial HTTP messages once enough of the
   message has been received to make progress.  If a client-initiated
   stream terminates without enough of the HTTP message to provide a
   complete response, the server SHOULD abort its response stream with
   the error code H3_REQUEST_INCOMPLETE.

   A server can send a complete response prior to the client sending an
   entire request if the response does not depend on any portion of the
   request that has not been sent and received.  When the server does
   not need to receive the remainder of the request, it MAY abort
   reading the request stream, send a complete response, and cleanly
   close the sending part of the stream.  The error code H3_NO_ERROR
   SHOULD be used when requesting that the client stop sending on the
   request stream.  Clients MUST NOT discard complete responses as a
   result of having their request terminated abruptly, though clients
   can always discard responses at their discretion for other reasons.
   If the server sends a partial or complete response but does not abort
   reading the request, clients SHOULD continue sending the content of
   the request and close the stream normally.
-/

/- RFC 9114 §6.1, verbatim:

   All client-initiated bidirectional streams are used for HTTP requests
   and responses.  A bidirectional stream ensures that the response can
   be readily correlated with the request.  These streams are referred
   to as request streams.

   This means that the client's first request occurs on QUIC stream 0,
   with subsequent requests on streams 4, 8, and so on.  In order to
   permit these streams to open, an HTTP/3 server SHOULD configure non-
   zero minimum values for the number of permitted streams and the
   initial stream flow-control window.  So as to not unnecessarily limit
   parallelism, at least 100 request streams SHOULD be permitted at a
   time.

   HTTP/3 does not use server-initiated bidirectional streams, though an
   extension could define a use for these streams.  Clients MUST treat
   receipt of a server-initiated bidirectional stream as a connection
   error of type H3_STREAM_CREATION_ERROR unless such an extension has
   been negotiated.
-/

/- RFC 9114 §6.2.2, verbatim:

   Server push is an optional feature introduced in HTTP/2 that allows a
   server to initiate a response before a request has been made.  See
   Section 4.6 for more details.

   A push stream is indicated by a stream type of 0x01, followed by the
   push ID of the promise that it fulfills, encoded as a variable-length
   integer.  The remaining data on this stream consists of HTTP/3
   frames, as defined in Section 7.2, and fulfills a promised server
   push by zero or more interim HTTP responses followed by a single
   final HTTP response, as defined in Section 4.1.  Server push and push
   IDs are described in Section 4.6.

   Only servers can push; if a server receives a client-initiated push
   stream, this MUST be treated as a connection error of type
   H3_STREAM_CREATION_ERROR.

   Push Stream Header {
     Stream Type (i) = 0x01,
     Push ID (i),
   }

                        Figure 2: Push Stream Header

   A client SHOULD NOT abort reading on a push stream prior to reading
   the push stream header, as this could lead to disagreement between
   client and server on which push IDs have already been consumed.

   Each push ID MUST only be used once in a push stream header.  If a
   client detects that a push stream header includes a push ID that was
   used in another push stream header, the client MUST treat this as a
   connection error of type H3_ID_ERROR.
-/

/-- What a request or push stream carries (§4.1, §6.1, §6.2.2). -/
inductive MsgKind where
  /-- A request, on a request stream (§4.1). -/
  | request
  /-- A response, on a request stream (§4.1). -/
  | response
  /-- A pushed response, on a push stream (§4.1, §6.2.2). -/
  | push
  deriving DecidableEq, Repr

/- RFC 9110 §9.3.6, verbatim:

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,
-/

/- RFC 9110 §9.3.6, verbatim:

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.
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

/-- Whether a message "is defined as having content when it contains a Content-Length
header field" (§4.1.2): `none` when this depends on a request method that is not
known. A request is, except CONNECT: "A CONNECT request message does not have content"
(RFC 9110 §9.3.6). A response is not when it answers HEAD, is 1xx, 204 or 304, or is a
2xx answering CONNECT (RFC 9110 §6.4.1). `method` is the request's method; `status`
the response's. -/
def definedWithContent (k : MsgKind) (method : Option Bytes) (status : Option Nat) :
    Option Bool :=
  match k with
  | .request => some (method != some (lit "CONNECT"))
  | .response | .push =>
    let byStatus := match status with
      | some s => s < 200 || s == 204 || s == 304
      | none => false
    if byStatus then some false
    else
      match method with
      | none => none
      | some m =>
        some !(m == lit "HEAD" ||
               (m == lit "CONNECT" &&
                (match status with | some s => 200 ≤ s && s < 300 | none => false)))

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

     Content-Length = 1*DIGIT
-/

/- RFC 9110 §8.6, verbatim:

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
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

/-- The Content-Length rule at the header section (§4.1.2): whether the declaration is
malformed now (`must`, `may`), the length the DATA frames must add up to, and whether
a mismatch is required to be an error (`strict`). A message defined as having no
content may carry any Content-Length ("can have a non-zero Content-Length header
field"). For one defined as having content, an invalid value never equals the sum of
the DATA lengths, and a repeated value may be rejected (RFC 9110 §8.6). When the
receiver does not know whether the message is defined as having content, each of these
errors is permitted, not required. -/
def contentLengthRule (defined : Option Bool) (cl : ContentLength) :
    Malformed × Option Nat × Bool :=
  match defined, cl with
  | some false, _ => ({}, none, false)
  | _, .absent => ({}, none, false)
  | some true, .invalid => ({ must := true }, none, false)
  | some true, .value n => ({}, some n, true)
  | some true, .repeated n => ({ may := true }, some n, true)
  | none, .invalid => ({ may := true }, none, false)
  | none, .value n => ({}, some n, false)
  | none, .repeated n => ({ may := true }, some n, false)


end Http3Spec

end
