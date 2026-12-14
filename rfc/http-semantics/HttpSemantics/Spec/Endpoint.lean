import HttpSemantics.Spec.Endpoint.Part2

section

namespace HttpSemantics

/- RFC 9112 §6.3, verbatim:

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.
-/

/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/- RFC 9110 §7.6.1, verbatim:

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)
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

/- RFC 9113 §8.1.1, verbatim:

   A request or response that includes message content can include a
   content-length header field.  A request or response is also malformed
   if the value of a content-length header field does not equal the sum
   of the DATA frame payload lengths that form the content, unless the
   message is defined as having no content.  For example, 204 or 304
   responses contain no content, as does the response to a HEAD request.
   A response that is defined to have no content, as described in
   Section 6.4.1 of [HTTP], MAY have a non-zero content-length header
   field, even though no content is included in DATA frames.
-/

/- RFC 9113 §8.2.1, verbatim:

   The definitions of field names and values in HTTP prohibit some
   characters that HPACK might be able to convey.  HTTP/2
   implementations SHOULD validate field names and values according to
   their definitions in Sections 5.1 and 5.5 of [HTTP], respectively,
   and treat messages that contain prohibited characters as malformed
   (Section 8.1.1).

   Failure to validate fields can be exploited for request smuggling
   attacks.  In particular, unvalidated fields might enable attacks when
   messages are forwarded using HTTP/1.1 [HTTP/1.1], where characters
   such as carriage return (CR), line feed (LF), and COLON are used as
   delimiters.  Implementations MUST perform the following minimal
   validation of field names and values:

   *  A field name MUST NOT contain characters in the ranges 0x00-0x20,
      0x41-0x5a, or 0x7f-0xff (all ranges inclusive).  This specifically
      excludes all non-visible ASCII characters, ASCII SP (0x20), and
      uppercase characters ('A' to 'Z', ASCII 0x41 to 0x5a).

   *  With the exception of pseudo-header fields (Section 8.3), which
      have a name that starts with a single colon, field names MUST NOT
      include a colon (ASCII COLON, 0x3a).

   *  A field value MUST NOT contain the zero value (ASCII NUL, 0x00),
      line feed (ASCII LF, 0x0a), or carriage return (ASCII CR, 0x0d) at
      any position.

   *  A field value MUST NOT start or end with an ASCII whitespace
      character (ASCII SP or HTAB, 0x20 or 0x09).

      |  Note: An implementation that validates fields according to the
      |  definitions in Sections 5.1 and 5.5 of [HTTP] only needs an
      |  additional check that field names do not include uppercase
      |  characters.

   A request or response that contains a field that violates any of
   these conditions MUST be treated as malformed (Section 8.1.1).  In
   particular, an intermediary that does not process fields when
   forwarding messages MUST NOT forward fields that contain any of the
   values that are listed as prohibited above.

   When a request message violates one of these requirements, an
   implementation SHOULD generate a 400 (Bad Request) status code (see
   Section 15.5.1 of [HTTP]), unless a more suitable status code is
   defined or the status code cannot be sent (e.g., because the error
   occurs in a trailer field).

      |  Note: Field values that are not valid according to the
      |  definition of the corresponding field do not cause a request to
      |  be malformed; the requirements above only apply to the generic
      |  syntax for fields as defined in Section 5 of [HTTP].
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

/- RFC 9114 §10.3, verbatim:

   The HTTP/3 field encoding allows the expression of names that are not
   valid field names in the syntax used by HTTP (Section 5.1 of [HTTP]).
   Requests or responses containing invalid field names MUST be treated
   as malformed.  Therefore, an intermediary cannot translate an HTTP/3
   request or response containing an invalid field name into an HTTP/1.1
   message.

   Similarly, HTTP/3 can transport field values that are not valid.
   While most values that can be encoded will not alter field parsing,
   carriage return (ASCII 0x0d), line feed (ASCII 0x0a), and the null
   character (ASCII 0x00) might be exploited by an attacker if they are
   translated verbatim.  Any request or response that contains a
   character not permitted in a field value MUST be treated as
   malformed.  Valid characters are defined by the "field-content" ABNF
   rule in Section 5.5 of [HTTP].
-/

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

/- RFC 9113 §8.1.1, verbatim:

   Intermediaries that process HTTP requests or responses (i.e., any
   intermediary not acting as a tunnel) MUST NOT forward a malformed
   request or response.  Malformed requests or responses that are
   detected MUST be treated as a stream error (Section 5.4.2) of type
   PROTOCOL_ERROR.

   Endpoints that progressively process messages might have performed
   some processing before identifying a request or response as
   malformed.  For instance, it might be possible to generate an
   informational or 404 status code without having received a complete
   request.  Similarly, intermediaries might forward incomplete messages
   before detecting errors.  A server MAY generate a final response
   before receiving an entire request when the response does not depend
   on the remainder of the request being correct.
-/

/- RFC 9114 §4.1.2, verbatim:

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

/- RFC 9114 §4.3.1, verbatim:

   The following pseudo-header fields are defined for requests:

   ":method":  Contains the HTTP method (Section 9 of [HTTP])

   ":scheme":  Contains the scheme portion of the target URI
      (Section 3.1 of [URI]).

      The :scheme pseudo-header is not restricted to URIs with scheme
      "http" and "https".  A proxy or gateway can translate requests for
      non-HTTP schemes, enabling the use of HTTP to interact with non-
      HTTP services.

      See Section 3.1.2 for guidance on using a scheme other than
      "https".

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

   ":path":  Contains the path and query parts of the target URI (the
      "path-absolute" production and optionally a ? character (ASCII
      0x3f) followed by the "query" production; see Sections 3.3 and 3.4
      of [URI].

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

   An HTTP request that omits mandatory pseudo-header fields or contains
   invalid values for those pseudo-header fields is malformed.

   HTTP/3 does not define a way to carry the version identifier that is
   included in the HTTP/1.1 request line.  HTTP/3 requests implicitly
   have a protocol version of "3.0".
-/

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

/- RFC 9112 §6.3, verbatim:

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   5.  If a message is received without Transfer-Encoding and with an
       invalid Content-Length header field, then the message framing is
       invalid and the recipient MUST treat it as an unrecoverable
       error, unless the field value can be successfully parsed as a
       comma-separated list (Section 5.6.1 of [HTTP]), all values in the
       list are valid, and all values in the list are the same (in which
       case, the message is processed with that single value used as the
       Content-Length field value).  If the unrecoverable error is in a
       request message, the server MUST respond with a 400 (Bad Request)
       status code and then close the connection.  If it is in a
       response message received by a proxy, the proxy MUST close the
       connection to the server, discard the received response, and send
       a 502 (Bad Gateway) response to the client.  If it is in a
       response message received by a user agent, the user agent MUST
       close the connection to the server and discard the received
       response.

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.

   If the final response to the last request on a connection has been
   completely received and there remains additional data to read, a user
   agent MAY discard the remaining data or attempt to determine if that
   data belongs as part of the prior message body, which might be the
   case if the prior message's Content-Length value is incorrect.  A
   client MUST NOT process, cache, or forward such extra data as a
   separate response, since such behavior would be vulnerable to cache
   poisoning.
-/

/- RFC 9110 §5, verbatim:

   HTTP uses "fields" to provide data in the form of extensible name/
   value pairs with a registered key namespace.  Fields are sent and
   received within the header and trailer sections of messages
   (Section 6).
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
-/

/- RFC 9113 §8, verbatim:

   HTTP/2 is an instantiation of the HTTP message abstraction (Section 6
   of [HTTP]).
-/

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

/- RFC 9110 §2.3, verbatim:

   A recipient SHOULD parse a received protocol element defensively,
   with only marginal expectations that the element will conform to its
   ABNF grammar and fit within a reasonable buffer size.

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
-/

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

/- RFC 9110 §2.3, verbatim:

   HTTP does not have specific length limitations for many of its
   protocol elements because the lengths that might be appropriate will
   vary widely, depending on the deployment context and purpose of the
   implementation.  Hence, interoperability between senders and
   recipients depends on shared expectations regarding what is a
   reasonable length for each protocol element.  Furthermore, what is
   commonly understood to be a reasonable length for some protocol
   elements has changed over the course of the past three decades of
   HTTP use and is expected to continue changing in the future.

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.

   Many received protocol elements are only parsed to the extent
   necessary to identify and forward that element downstream.  For
   example, an intermediary might parse a received field into its field
   name and field value components, but then forward the field without
   further parsing inside the field value.
-/

/-- RFC 9110 section 2.3: actual parsing must succeed for syntactically valid
elements up to the length of an actual generated element of the same kind.
The parser's result is the processed octets, not a capacity declaration. -/
def ElementLengths (endpoint : (input : EndpointInput) → EndpointResult input) : Prop :=
  ∀ input element sent, (element, sent) ∈ generatedElements input (endpoint input) →
    ∀ raw, ElementSyntax element raw = true → raw.length ≤ sent.length →
      endpoint (.receiveElement element raw) = some raw

end HttpSemantics

end
