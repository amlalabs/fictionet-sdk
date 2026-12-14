import Http1ProtoSpec

namespace Http1Spec

/- RFC 9110 §15.3.7, verbatim:

   A server that generates a 206 response MUST generate the following
   header fields, in addition to those required in the subsections
   below, if the field would have been sent in a 200 (OK) response to
   the same request: Date, Cache-Control, ETag, Expires,
   Content-Location, and Vary.
-/

/- RFC 9110 §15.4.5, verbatim:

   The server generating a 304 response MUST generate any of the
   following header fields that would have been sent in a 200 (OK)
   response to the same request:

   *  Content-Location, Date, ETag, and Vary

   *  Cache-Control and Expires (see [CACHING])
-/

/-- RFC 9110 15.3.7, 15.4.5: the header fields a 206 and a 304 response carry
whenever the 200 (OK) response to the same request would: "Date, Cache-Control,
ETag, Expires, Content-Location, and Vary" (15.3.7); "Content-Location, Date,
ETag, and Vary", "Cache-Control and Expires" (15.4.5). -/
def sameAsIn200 (n : Bytes) : Bool :=
  ciEq n (str "Date") || ciEq n (str "Cache-Control") || ciEq n (str "ETag") ||
    ciEq n (str "Expires") || ciEq n (str "Content-Location") || ciEq n (str "Vary")

/- RFC 9110 §8.3, verbatim:

   The "Content-Type" header field indicates the media type of the
   associated representation: either the representation enclosed in the
   message content or the selected representation, as determined by the
   message semantics.  The indicated media type defines both the data
   format and how that data is intended to be processed by a recipient,
   within the scope of the received message semantics, after any content
   codings indicated by Content-Encoding are decoded.

   A sender that generates a message containing content SHOULD generate
   a Content-Type header field in that message unless the intended media
   type of the enclosed representation is unknown to the sender.  If a
   Content-Type header field is not present, the recipient MAY either
   assume a media type of "application/octet-stream" ([RFC2046],
   Section 4.5.1) or examine the data to determine its type.

   In practice, resource owners do not always properly configure their
   origin server to provide the correct Content-Type for a given
   representation.  Some user agents examine the content and, in certain
   cases, override the received type (for example, see [Sniffing]).
   This "MIME sniffing" risks drawing incorrect conclusions about the
   data, which might expose the user to additional security risks (e.g.,
   "privilege escalation").  Furthermore, distinct media types often
   share a common data format, differing only in how the data is
   intended to be processed, which is impossible to distinguish by
   inspecting the data alone.  When sniffing is implemented,
   implementers are encouraged to provide a means for the user to
   disable it.
-/

/- RFC 9110 §8.8, verbatim:

   Resource metadata is referred to as a "validator" if it can be used
   within a precondition (Section 13.1) to make a conditional request
   (Section 13).  Validator fields convey a current validator for the
   selected representation (Section 3.2).

   In responses to safe requests, validator fields describe the selected
   representation chosen by the origin server while handling the
   response.  Note that, depending on the method and status code
   semantics, the selected representation for a given response is not
   necessarily the same as the representation enclosed as response
   content.

   In a successful response to a state-changing request, validator
   fields describe the new representation that has replaced the prior
   selected representation as a result of processing the request.
-/

/-- Representation header fields (RFC 9110 8.3 to 8.8): Content-Type,
Content-Encoding, Content-Language, Content-Location and the validators
Last-Modified and ETag. Content-Length (8.6) is left out: in a 206 it is the
length of the content sent, not the selected representation's (15.3.7), and a
206 may be chunked. Other fields: the caller says. -/
def representationHeaderKnown (other : Bytes → Bool) (n : Bytes) : Bool :=
  ciEq n (str "Content-Type") || ciEq n (str "Content-Encoding") ||
    ciEq n (str "Content-Language") || ciEq n (str "Content-Location") ||
    ciEq n (str "Last-Modified") || ciEq n (str "ETag") || other n

/- RFC 9110 §8.3.1, verbatim:

     media-type = type "/" subtype parameters
     type       = token
     subtype    = token
-/

/-- The media type of this Content-Type value (media-type = type "/" subtype
parameters, RFC 9110 8.3.1) is "multipart/byteranges" (14.6); type and subtype
are case-insensitive, and the subtype ends where the tokens end. -/
def isMultipartByteranges (v : Bytes) : Bool :=
  ciEq (v.take 20) (str "multipart/byteranges") && !((v.drop 20).head?.any isTchar)

/- RFC 9112 §2.3, verbatim:

   HTTP uses a "<major>.<minor>" numbering scheme to indicate versions
   of the protocol.  This specification defines version "1.1".
   Section 2.5 of [HTTP] specifies the semantics of HTTP version
   numbers.

   When an HTTP/1.1 message is sent to an HTTP/1.0 recipient [HTTP/1.0]
   or a recipient whose version is unknown, the HTTP/1.1 message is
   constructed such that it can be interpreted as a valid HTTP/1.0
   message if all of the newer features are ignored.  This specification
   places recipient-version requirements on some new features so that a
   conformant sender will only use compatible features until it has
   determined, through configuration or the receipt of a message, that
   the recipient supports HTTP/1.1.

   Intermediaries that process HTTP messages (i.e., all intermediaries
   other than those acting as tunnels) MUST send their own HTTP-version
   in forwarded messages, unless it is purposefully downgraded as a
   workaround for an upstream issue.  In other words, an intermediary is
   not allowed to blindly forward the start-line without ensuring that
   the protocol version in that message matches a version to which that
   intermediary is conformant for both the receiving and sending of
   messages.  Forwarding an HTTP message without rewriting the HTTP-
   version might result in communication errors when downstream
   recipients use the message sender's version to determine what
   features are safe to use for later communication with that sender.

   A server MAY send an HTTP/1.0 response to an HTTP/1.1 request if it
   is known or suspected that the client incorrectly implements the HTTP
   specification and is incapable of correctly processing later version
   responses, such as when a client fails to parse the version number
   correctly or when an intermediary is known to blindly forward the
   HTTP-version even when it doesn't conform to the given minor version
   of the protocol.  Such protocol downgrades SHOULD NOT be performed
   unless triggered by specific client attributes, such as when one or
   more of the request header fields (e.g., User-Agent) uniquely match
   the values sent by a client known to be in error.
-/

/- RFC 9112 §4, verbatim:

   The first line of a response message is the status-line, consisting
   of the protocol version, a space (SP), the status code, and another
   space and ending with an OPTIONAL textual phrase describing the
   status code.

   Although the status-line grammar rule requires that each of the
   component elements be separated by a single SP octet, recipients MAY
   instead parse on whitespace-delimited word boundaries and, aside from
   the line terminator, treat any form of whitespace as the SP separator
   while ignoring preceding or trailing whitespace; such whitespace
   includes one or more of the following octets: SP, HTAB, VT (%x0B), FF
   (%x0C), or bare CR.  However, lenient parsing can result in response
   splitting security vulnerabilities if there are multiple recipients
   of the message and each has its own unique interpretation of
   robustness (see Section 11.1).

   The status-code element is a 3-digit integer code describing the
   result of the server's attempt to understand and satisfy the client's
   corresponding request.  A recipient parses and interprets the
   remainder of the response message in light of the semantics defined
   for that status code, if the status code is recognized by that
   recipient, or in accordance with the class of that status code when
   the specific code is unrecognized.

   HTTP's core status codes are defined in Section 15 of [HTTP], along
   with the classes of status codes, considerations for the definition
   of new status codes, and the IANA registry for collecting such
   definitions.

   The reason-phrase element exists for the sole purpose of providing a
   textual description associated with the numeric status code, mostly
   out of deference to earlier Internet application protocols that were
   more frequently used with interactive text clients.
-/

/- RFC 9112 §6.1, verbatim:

   The Transfer-Encoding header field lists the transfer coding names
   corresponding to the sequence of transfer codings that have been (or
   will be) applied to the content in order to form the message body.
   Transfer codings are defined in Section 7.

   Transfer-Encoding is analogous to the Content-Transfer-Encoding field
   of MIME, which was designed to enable safe transport of binary data
   over a 7-bit transport service ([RFC2045], Section 6).  However, safe
   transport has a different focus for an 8bit-clean transfer protocol.
   In HTTP's case, Transfer-Encoding is primarily intended to accurately
   delimit dynamically generated content.  It also serves to distinguish
   encodings that are only applied in transit from the encodings that
   are a characteristic of the selected representation.

   A recipient MUST be able to parse the chunked transfer coding
   (Section 7.1) because it plays a crucial role in framing messages
   when the content size is not known in advance.  A sender MUST NOT
   apply the chunked transfer coding more than once to a message body
   (i.e., chunking an already chunked message is not allowed).  If any
   transfer coding other than chunked is applied to a request's content,
   the sender MUST apply chunked as the final transfer coding to ensure
   that the message is properly framed.  If any transfer coding other
   than chunked is applied to a response's content, the sender MUST
   either apply chunked as the final transfer coding or terminate the
   message by closing the connection.

   Transfer-Encoding MAY be sent in a response to a HEAD request or in a
   304 (Not Modified) response (Section 15.4.5 of [HTTP]) to a GET
   request, neither of which includes a message body, to indicate that
   the origin server would have applied a transfer coding to the message
   body if the request had been an unconditional GET.  This indication
   is not required, however, because any recipient on the response chain
   (including the origin server) can remove transfer codings when they
   are not needed.

   Early implementations of Transfer-Encoding would occasionally send
   both a chunked transfer coding for message framing and an estimated
   Content-Length header field for use by progress bars.  This is why
   Transfer-Encoding is defined as overriding Content-Length, as opposed
   to them being mutually incompatible.  Unfortunately, forwarding such
   a message can lead to vulnerabilities regarding request smuggling
   (Section 11.2) or response splitting (Section 11.1) attacks if any
   downstream recipient fails to parse the message according to this
   specification, particularly when a downstream recipient only
   implements HTTP/1.0.
-/

/- RFC 9112 §6.3, verbatim:

   1.  Any response to a HEAD request and any response with a 1xx
       (Informational), 204 (No Content), or 304 (Not Modified) status
       code is always terminated by the first empty line after the
       header fields, regardless of the header fields present in the
       message, and thus cannot contain a message body or trailer
       section.

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.
-/

/- RFC 9112 §7.4, verbatim:

   When multiple transfer codings are acceptable, the client MAY rank
   the codings by preference using a case-insensitive "q" parameter
   (similar to the qvalues used in content negotiation fields; see
   Section 12.4.2 of [HTTP]).  The rank value is a real number in the
   range 0 through 1, where 0.001 is the least preferred and 1 is the
   most preferred; a value of 0 means "not acceptable".
-/

/- RFC 9112 §9.3, verbatim:

   HTTP/1.1 defaults to the use of "persistent connections", allowing
   multiple requests and responses to be carried over a single
   connection.  HTTP implementations SHOULD support persistent
   connections.

   A recipient determines whether a connection is persistent or not
   based on the protocol version and Connection header field
   (Section 7.6.1 of [HTTP]) in the most recently received message, if
   any:

   *  If the "close" connection option is present (Section 9.6), the
      connection will not persist after the current response; else,

   *  If the received protocol is HTTP/1.1 (or later), the connection
      will persist after the current response; else,

   *  If the received protocol is HTTP/1.0, the "keep-alive" connection
      option is present, either the recipient is not a proxy or the
      message is a response, and the recipient wishes to honor the
      HTTP/1.0 "keep-alive" mechanism, the connection will persist after
      the current response; otherwise,

   *  The connection will close after the current response.

   A server that does not support persistent connections MUST send the
   "close" connection option in every response message that does not
   have a 1xx (Informational) status code.

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.

   In order to remain persistent, all messages on a connection need to
   have a self-defined message length (i.e., one not defined by closure
   of the connection), as described in Section 6.  A server MUST read
   the entire request message body or close the connection after sending
   its response; otherwise, the remaining data on a persistent
   connection would be misinterpreted as the next request.  Likewise, a
   client MUST read the entire response message body if it intends to
   reuse the same connection for a subsequent request.
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   A client that sends a "close" connection option MUST NOT send further
   requests on that connection (after the one containing the "close")
   and MUST close the connection after reading the final response
   message corresponding to this request.

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.
   The server SHOULD send a "close" connection option in its final
   response on that connection.  The server MUST NOT process any further
   requests received on that connection.

   A server that sends a "close" connection option MUST initiate closure
   of the connection (see below) after it sends the response containing
   the "close" connection option.  The server MUST NOT process any
   further requests received on that connection.

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.
-/

/- RFC 9110 §2.3, verbatim:

   At a minimum, a recipient MUST be able to parse and process protocol
   element lengths that are at least as long as the values that it
   generates for those same protocol elements in other messages.  For
   example, an origin server that publishes very long URI references to
   its own resources needs to be able to parse and process those same
   references when received as a target URI.
-/

/- RFC 9110 §6.6.1, verbatim:

   An origin server with a clock (as defined in Section 5.6.7) MUST
   generate a Date header field in all 2xx (Successful), 3xx
   (Redirection), and 4xx (Client Error) responses, and MAY generate a
   Date header field in 1xx (Informational) and 5xx (Server Error)
   responses.

   An origin server without a clock MUST NOT generate a Date header
   field.
-/

/- RFC 9110 §7.6.1, verbatim:

   Intermediaries MUST parse a received Connection header field before a
   message is forwarded and, for each connection-option in this field,
   remove any header or trailer field(s) from the message with the same
   name as the connection-option, and then remove the Connection header
   field itself (or replace it with the intermediary's own control
   options for the forwarded message).

   Furthermore, intermediaries SHOULD remove or replace fields that are
   known to require removal before forwarding, whether or not they
   appear as a connection-option, after applying those fields'
   semantics.  This includes but is not limited to:

   *  Proxy-Connection (Appendix C.2.2 of [HTTP/1.1])

   *  Keep-Alive (Section 19.7.1 of [RFC2068])

   *  TE (Section 10.1.4)

   *  Transfer-Encoding (Section 6.1 of [HTTP/1.1])

   *  Upgrade (Section 7.8)

   Connection options do not always correspond to a field present in the
   message, since a connection-specific field might not be needed if
   there are no parameters associated with a connection option.  In
   contrast, a connection-specific field received without a
   corresponding connection option usually indicates that the field has
   been improperly forwarded by an intermediary and ought to be ignored
   by the recipient.

   When defining a new connection option that does not correspond to a
   field, specification authors ought to reserve the corresponding field
   name anyway in order to avoid later collisions.  Such reserved field
   names are registered in the "Hypertext Transfer Protocol (HTTP) Field
   Name Registry" (Section 16.3.1).
-/

/- RFC 9110 §7.8, verbatim:

   A client MAY send a list of protocol names in the Upgrade header
   field of a request to invite the server to switch to one or more of
   the named protocols, in order of descending preference, before
   sending the final response.  A server MAY ignore a received Upgrade
   header field if it wishes to continue using the current protocol on
   that connection.  Upgrade cannot be used to insist on a protocol
   change.

   A server that sends a 101 (Switching Protocols) response MUST send an
   Upgrade header field to indicate the new protocol(s) to which the
   connection is being switched; if multiple protocol layers are being
   switched, the sender MUST list the protocols in layer-ascending
   order.  A server MUST NOT switch to a protocol that was not indicated
   by the client in the corresponding request's Upgrade header field.  A
   server MAY choose to ignore the order of preference indicated by the
   client and select the new protocol(s) based on other factors, such as
   the nature of the request or the current load on the server.

   A server that sends a 426 (Upgrade Required) response MUST send an
   Upgrade header field to indicate the acceptable protocols, in order
   of descending preference.
-/

/- RFC 9110 §8.6, verbatim:

   The "Content-Length" header field indicates the associated
   representation's data length as a decimal non-negative integer number
   of octets.  When transferring a representation as content, Content-
   Length refers specifically to the amount of data enclosed so that it
   can be used to delimit framing (e.g., Section 6.2 of [HTTP/1.1]).  In
   other cases, Content-Length indicates the selected representation's
   current length, which can be used by recipients to estimate transfer
   time or to compare with previously stored representations.

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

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
-/

/- RFC 9110 §9.3.4, verbatim:

   An origin server MUST NOT send a validator field (Section 8.8), such
   as an ETag or Last-Modified field, in a successful response to PUT
   unless the request's representation data was saved without any
   transformation applied to the content (i.e., the resource's new
   representation data is identical to the content received in the PUT
   request) and the validator field value reflects the new
   representation.  This requirement allows a user agent to know when
   the representation it sent (and retains in memory) is the result of
   the PUT, and thus it doesn't need to be retrieved again from the
   origin server.  The new validator(s) received in the response can be
   used for future conditional requests in order to prevent accidental
   overwrites (Section 13.1).
-/

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.
-/

/- RFC 9110 §15.3.6, verbatim:

   The 205 (Reset Content) status code indicates that the server has
   fulfilled the request and desires that the user agent reset the
   "document view", which caused the request to be sent, to its original
   state as received from the origin server.

   This response is intended to support a common data entry use case
   where the user receives content that supports data entry (a form,
   notepad, canvas, etc.), enters or manipulates data in that space,
   causes the entered data to be submitted in a request, and then the
   data entry mechanism is reset for the next entry so that the user can
   easily initiate another input action.

   Since the 205 status code implies that no additional content will be
   provided, a server MUST NOT generate content in a 205 response.
-/

/- RFC 9110 §15.3.7, verbatim:

   A server that generates a 206 response MUST generate the following
   header fields, in addition to those required in the subsections
   below, if the field would have been sent in a 200 (OK) response to
   the same request: Date, Cache-Control, ETag, Expires,
   Content-Location, and Vary.

   A sender that generates a 206 response to a request with an If-Range
   header field SHOULD NOT generate other representation header fields
   beyond those required because the client already has a prior response
   containing those header fields.  Otherwise, a sender MUST generate
   all of the representation header fields that would have been sent in
   a 200 (OK) response to the same request.
-/

/- RFC 9110 §15.3.7.1, verbatim:

   If a single part is being transferred, the server generating the 206
   response MUST generate a Content-Range header field, describing what
   range of the selected representation is enclosed, and a content
   consisting of the range.  For example:
-/

/- RFC 9110 §15.3.7.2, verbatim:

   If multiple parts are being transferred, the server generating the
   206 response MUST generate "multipart/byteranges" content, as defined
   in Section 14.6, and a Content-Type header field containing the
   "multipart/byteranges" media type and its required boundary
   parameter.  To avoid confusion with single-part responses, a server
   MUST NOT generate a Content-Range header field in the HTTP header
   section of a multiple part response (this field will be sent in each
   part instead).

   A server MUST NOT generate a multipart response to a request for a
   single range, since a client that does not request multiple parts
   might not support multipart responses.  However, a server MAY
   generate a "multipart/byteranges" response with only a single body
   part if multiple ranges were requested and only one range was found
   to be satisfiable or only one range remained after coalescing.  A
   client that cannot process a "multipart/byteranges" response MUST NOT
   generate a request that asks for multiple ranges.
-/

/- RFC 9110 §15.4.5, verbatim:

   The server generating a 304 response MUST generate any of the
   following header fields that would have been sent in a 200 (OK)
   response to the same request:

   *  Content-Location, Date, ETag, and Vary

   *  Cache-Control and Expires (see [CACHING])
-/

/- RFC 9110 §15.5.2, verbatim:

   The 401 (Unauthorized) status code indicates that the request has not
   been applied because it lacks valid authentication credentials for
   the target resource.  The server generating a 401 response MUST send
   a WWW-Authenticate header field (Section 11.6.1) containing at least
   one challenge applicable to the target resource.
-/

/- RFC 9110 §15.5.6, verbatim:

   The 405 (Method Not Allowed) status code indicates that the method
   received in the request-line is known by the origin server but not
   supported by the target resource.  The origin server MUST generate an
   Allow header field in a 405 response containing a list of the target
   resource's currently supported methods.
-/

/-- Response an origin server generates, as bytes on the wire, with field lines
that each match `line` (`SendFields`); `closes` says the server closes the
connection right after it. -/
def ResponseSendWith (line : Bytes → Field → Prop) (ctx : ServerSendCtx) (resp : Response)
    (bytes : Bytes) (closes : Bool) : Prop :=
  let sl : StatusLine := ⟨resp.version, resp.status, resp.reason⟩
  let fs := resp.headers
  let te := combinedValue fs (str "Transfer-Encoding")
  let hasCl := countOf fs (str "Content-Length") > 0
  let noBody := ctx.method = str "HEAD" ∨ isInformational resp.status = true ∨
    resp.status = 204 ∨ resp.status = 304
  let connect2xx := ctx.method = str "CONNECT" ∧ isSuccessful resp.status = true
  ∃ lines body,
    bytes = sl.render ++ CRLF ++ joinLines lines ++ CRLF ++ body ∧
    -- RFC 9112 4: the SP after the status code is always sent (in `render`);
    -- RFC 9110 15: a valid status code
    sl.Valid ∧ statusValid resp.status = true ∧
    -- RFC 9112 2.3: HTTP/1.1, or HTTP/1.0 as an allowed downgrade
    (resp.version = http11 ∨
      (resp.version = http10 ∧ (ctx.requestVersion = http10 ∨ ctx.clientNeedsDowngrade = true))) ∧
    SendFields line lines fs ∧ KnownFieldsGrammar (fs ++ resp.trailers) ∧
    NoForbiddenRepeats (listBasedKnown ctx.listBased) (fs ++ resp.trailers) ∧
    -- RFC 9110 15.2: no 1xx to an HTTP/1.0 client
    (isInformational resp.status = true → ctx.requestVersion.atLeast11 = true) ∧
    -- RFC 9112 6.1: no Transfer-Encoding in 1xx, 204, or 2xx to CONNECT; only to an
    -- HTTP/1.1 request; no Content-Length with it
    (te ≠ none →
      isInformational resp.status = false ∧ resp.status ≠ 204 ∧ ¬ connect2xx ∧
      ctx.requestVersion.atLeast11 = true ∧ resp.version.atLeast11 = true ∧ ¬ hasCl) ∧
    -- RFC 9112 7.4: only transfer codings the request's TE makes acceptable
    (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
      (tcs.filter isChunked).length ≤ 1 ∧
      ∀ tc ∈ tcs, acceptableCoding ctx.requestFields tc) ∧
    -- RFC 9110 8.6: no Content-Length in 1xx, 204, or 2xx to CONNECT; in HEAD and
    -- 304 responses only the GET length
    (hasCl → isInformational resp.status = false ∧ resp.status ≠ 204 ∧ ¬ connect2xx) ∧
    (∀ v, combinedValue fs (str "Content-Length") = some v →
      contentLengthValue v ∧
      (if ctx.method = str "HEAD" ∨ resp.status = 304 then ctx.getLength = some (decValue v)
       else decValue v = resp.content.length)) ∧
    -- RFC 9112 6.3 item 1, 2: no body
    (noBody ∨ connect2xx →
      body = [] ∧ resp.content = [] ∧ resp.codings = some [] ∧ resp.trailers = []) ∧
    -- RFC 9110 15.3.6: 205 has no content, but uses normal HTTP/1.1 framing
    (resp.status = 205 → resp.content = []) ∧
    -- RFC 9112 6.1, 6.3: framing of a body; chunked at most once; a response whose
    -- final coding is not chunked, or with no length, ends by closing the connection
    (¬ noBody ∧ ¬ connect2xx →
      (∃ cs, resp.codings = some cs ∧
        SendBody line ctx.ownLimits fs resp.content cs resp.trailers body) ∧
      (∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
        (tcs.filter isChunked).length ≤ 1 ∧ (chunkedFinal tcs = false → closes = true)) ∧
      (te = none ∧ ¬ hasCl → closes = true)) ∧
    (∀ f ∈ resp.trailers, headerOnlyField f.name = false ∧ ctx.trailerAllowed f.name = true) ∧
    -- RFC 9110 7.8: 101 carries Upgrade, naming only protocols the client offered,
    -- "if multiple protocol layers are being switched, the sender MUST list the
    -- protocols in layer-ascending order"; a server ignores Upgrade in an
    -- HTTP/1.0 request
    (resp.status = 101 →
      ctx.requestVersion.atLeast11 = true ∧
      ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
        ps.Pairwise (fun p q => ctx.layerBelow p q = true) ∧
        (ctx.method = str "OPTIONS" ∨ ctx.honorsRequest ps = true) ∧
        ∃ cps, upgradeList ctx.requestFields cps ∧ ∀ p ∈ ps, ∃ q ∈ cps, ProtocolMatches p q) ∧
    -- RFC 9110 7.8: "A server that sends a 426 (Upgrade Required) response MUST
    -- send an Upgrade header field to indicate the acceptable protocols, in order
    -- of descending preference."
    (resp.status = 426 →
      ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
        (∀ p ∈ ps, ∃ a ∈ ctx.upgradeAcceptable, ProtocolMatches p a) ∧
        (∀ a ∈ ctx.upgradeAcceptable, ∃ p ∈ ps, ProtocolMatches p a) ∧
        ps.Pairwise (fun p q => ctx.prefers q p = false)) ∧
    -- RFC 9110 7.8: Upgrade in any other response advertises protocols "in order
    -- of descending preference"
    (resp.status ≠ 101 → resp.status ≠ 426 → ∀ ps, upgradeList fs ps →
      ps.Pairwise (fun p q => ctx.prefers q p = false)) ∧
    (countOf fs (str "Upgrade") > 0 → hasConnectionOption fs (str "Upgrade")) ∧
    -- RFC 9110 7.6.1
    ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd fs resp.trailers ∧
    -- RFC 9112 9.3, 9.6
    (ctx.persistent = false ∧ isInformational resp.status = false →
      hasConnectionOption fs (str "close")) ∧
    (hasConnectionOption fs (str "close") → closes = true) ∧
    -- RFC 9110 6.6.1: "An origin server with a clock (as defined in Section
    -- 5.6.7) MUST generate a Date header field in all 2xx (Successful), 3xx
    -- (Redirection), and 4xx (Client Error) responses, and MAY generate a Date
    -- header field in 1xx (Informational) and 5xx (Server Error) responses."
    (ctx.hasClock = true → 200 ≤ resp.status → resp.status ≤ 499 →
      countOf fs (str "Date") ≥ 1) ∧
    -- RFC 9110 6.6.1: "An origin server without a clock MUST NOT generate a Date
    -- header field."
    (ctx.hasClock = false → countOf fs (str "Date") = 0 ∧ countOf resp.trailers (str "Date") = 0) ∧
    -- RFC 9110 2.3: the header section, with the empty line that ends it, and
    -- each of its field lines are no longer than this server's own recipient
    -- holds; the trailer section is bounded in `SendBody`
    SectionWithin ctx.ownLimits.maxHeader ctx.ownLimits.maxFieldLine
      (joinLines lines ++ CRLF) lines ∧
    -- RFC 9110 15.5.2: "The server generating a 401 response MUST send a
    -- WWW-Authenticate header field (Section 11.6.1) containing at least one
    -- challenge applicable to the target resource."
    (resp.status = 401 →
      ∃ v ∈ valuesOf fs (str "WWW-Authenticate"), ctx.challengeApplies v = true) ∧
    -- RFC 9110 15.5.6: "The origin server MUST generate an Allow header field in
    -- a 405 response containing a list of the target resource's currently
    -- supported methods."
    (resp.status = 405 →
      ∃ v ms, combinedValue fs (str "Allow") = some v ∧ SenderList token v ms ∧
        (∀ m ∈ ms, m ∈ ctx.allowedMethods) ∧ (∀ m ∈ ctx.allowedMethods, m ∈ ms)) ∧
    -- RFC 9110 15.3.7: "A server that generates a 206 response MUST generate the
    -- following header fields ... if the field would have been sent in a 200
    -- (OK) response to the same request". RFC 9110 15.4.5: "The server
    -- generating a 304 response MUST generate any of the following header fields
    -- that would have been sent in a 200 (OK) response to the same request"
    (resp.status = 206 ∨ resp.status = 304 →
      ∀ n ∈ ctx.fieldsIn200, sameAsIn200 n = true → countOf fs n ≥ 1) ∧
    -- RFC 9110 15.3.7: for a 206 to a request without If-Range, "a sender MUST
    -- generate all of the representation header fields that would have been
    -- sent in a 200 (OK) response to the same request."
    (resp.status = 206 → countOf ctx.requestFields (str "If-Range") = 0 →
      ∀ n ∈ ctx.fieldsIn200, representationHeaderKnown ctx.representationHeader n = true →
        countOf fs n ≥ 1) ∧
    -- RFC 9110 15.3.7.1: "If a single part is being transferred, the server
    -- generating the 206 response MUST generate a Content-Range header field,
    -- describing what range of the selected representation is enclosed": a
    -- range-resp, not an unsatisfied-range (14.4)
    (resp.status = 206 → ctx.multipleParts = false →
      ∃ v unit first last complete, valuesOf fs (str "Content-Range") = [v] ∧
        ContentRangeValue v (.range unit first last complete)) ∧
    -- RFC 9110 15.3.7.2: "If multiple parts are being transferred, the server
    -- generating the 206 response MUST generate "multipart/byteranges" content
    -- ... and a Content-Type header field containing the "multipart/byteranges"
    -- media type and its required boundary parameter. ... a server MUST NOT
    -- generate a Content-Range header field in the HTTP header section of a
    -- multiple part response"; "A server MUST NOT generate a multipart response
    -- to a request for a single range"
    (resp.status = 206 → ctx.multipleParts = true →
      ctx.singleRangeRequest = false ∧ countOf fs (str "Content-Range") = 0 ∧
      ∃ v, valuesOf fs (str "Content-Type") = [v] ∧ isMultipartByteranges v = true ∧
        ctx.boundaryParam v = true) ∧
    -- RFC 9110 9.3.4: "An origin server MUST NOT send a validator field (Section
    -- 8.8), such as an ETag or Last-Modified field, in a successful response to
    -- PUT unless the request's representation data was saved without any
    -- transformation applied to the content"
    (ctx.method = str "PUT" → isSuccessful resp.status = true →
      ctx.putSavedUnchanged = false →
      countOf (fs ++ resp.trailers) (str "ETag") = 0 ∧
      countOf (fs ++ resp.trailers) (str "Last-Modified") = 0)

theorem ResponseSendWith.mono {line line' : Bytes → Field → Prop}
    (h : ∀ s f, line s f → line' s f) {ctx : ServerSendCtx} {resp : Response} {bytes : Bytes}
    {closes : Bool} (hw : ResponseSendWith line ctx resp bytes closes) :
    ResponseSendWith line' ctx resp bytes closes := by
  obtain ⟨lines, body, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    rest⟩ := hw
  refine ⟨lines, body, h1, h2, h3, h4, h5.mono h, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun hn => ?_, rest⟩
  obtain ⟨⟨cs, hc, hb⟩, hr⟩ := h15 hn
  exact ⟨⟨cs, hc, hb.mono h⟩, hr⟩

/-- Response an origin server generates, as bytes on the wire: the MUST-level
rules. -/
def ResponseSendOk (ctx : ServerSendCtx) (resp : Response) (bytes : Bytes) (closes : Bool) : Prop :=
  ResponseSendWith FieldLine ctx resp bytes closes


end Http1Spec
