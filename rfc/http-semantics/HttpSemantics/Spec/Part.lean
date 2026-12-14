import HttpSemantics.Spec.Part.Part1

section

namespace HttpSemantics

/- RFC 9112 §6.3, verbatim:

   The length of a message body is determined by one of the following
   (in order of precedence):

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

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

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

   7.  If this is a request message and none of the above are true, then
       the message body length is zero (no message body is present).

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.

   Since there is no way to distinguish a successfully completed, close-
   delimited response message from a partially received message
   interrupted by network failure, a server SHOULD generate encoding or
   length-delimited messages whenever possible.  The close-delimiting
   feature exists primarily for backwards compatibility with HTTP/1.0.

      |  *Note:* Request messages are never close-delimited because they
      |  are always explicitly framed by length or transfer coding, with
      |  the absence of both implying the request ends immediately after
      |  the header section.

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.

   A user agent that sends a request that contains a message body MUST
   send either a valid Content-Length header field or use the chunked
   transfer coding.  A client MUST NOT use the chunked transfer coding
   unless it knows the server will handle HTTP/1.1 (or later) requests;
   such knowledge can be in the form of specific user configuration or
   by remembering the version of a prior received response.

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

/- RFC 9110 §6, verbatim:

   Each major version of HTTP defines its own syntax for communicating
   messages.  This section defines an abstract data type for HTTP
   messages based on a generalization of those message characteristics,
   common structure, and capacity for conveying semantics.  This
   abstraction is used to define requirements on senders and recipients
   that are independent of the HTTP version, such that a message in one
   version can be relayed through other versions without changing its
   meaning.

   A "message" consists of the following:

   *  control data to describe and route the message,

   *  a headers lookup table of name/value pairs for extending that
      control data and conveying additional information about the
      sender, message, content, or context,

   *  a potentially unbounded stream of content, and

   *  a trailers lookup table of name/value pairs for communicating
      information obtained while sending the content.

   Framing and control data is sent first, followed by a header section
   containing fields for the headers table.  When a message includes
   content, the content is sent after the header section, potentially
   followed by a trailer section that might contain fields for the
   trailers table.

   Messages are expected to be processed as a stream, wherein the
   purpose of that stream and its continued processing is revealed while
   being read.  Hence, control data describes what the recipient needs
   to know immediately, header fields describe what needs to be known
   before receiving content, the content (when present) presumably
   contains what the recipient wants or needs to fulfill the message
   semantics, and trailer fields provide optional metadata that was
   unknown prior to sending the content.

   Messages are intended to be "self-descriptive": everything a
   recipient needs to know about the message can be determined by
   looking at the message itself, after decoding or reconstituting parts
   that have been compressed or elided in transit, without requiring an
   understanding of the sender's current application state (established
   via prior messages).  However, a client MUST retain knowledge of the
   request when parsing, interpreting, or caching a corresponding
   response.  For example, responses to the HEAD method look just like
   the beginning of a response to GET but cannot be parsed in the same
   manner.

   Note that this message abstraction is a generalization across many
   versions of HTTP, including features that might not be found in some
   versions.  For example, trailers were introduced within the HTTP/1.1
   chunked transfer coding as a trailer section after the content.  An
   equivalent feature is present in HTTP/2 and HTTP/3 within the header
   block that terminates each stream.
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

     Content-Length = 1*DIGIT

   An example is

   Content-Length: 3495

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

   Because Content-Length is used for message delimitation in HTTP/1.1,
   its field value can impact how the message is parsed by downstream
   recipients even when the immediate connection is not using HTTP/1.1.
   If the message is forwarded by a downstream intermediary, a Content-
   Length field value that is inconsistent with the received message
   framing might cause a security failure due to request smuggling or
   response splitting.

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

/- RFC 9113 §8, verbatim:

   HTTP/2 is an instantiation of the HTTP message abstraction (Section 6
   of [HTTP]).
-/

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

/- RFC 9112 §6.3, verbatim:

   The length of a message body is determined by one of the following
   (in order of precedence):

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

   3.  If a message is received with both a Transfer-Encoding and a
       Content-Length header field, the Transfer-Encoding overrides the
       Content-Length.  Such a message might indicate an attempt to
       perform request smuggling (Section 11.2) or response splitting
       (Section 11.1) and ought to be handled as an error.  An
       intermediary that chooses to forward the message MUST first
       remove the received Content-Length field and process the
       Transfer-Encoding (as described below) prior to forwarding the
       message downstream.

   4.  If a Transfer-Encoding header field is present and the chunked
       transfer coding (Section 7.1) is the final encoding, the message
       body length is determined by reading and decoding the chunked
       data until the transfer coding indicates the data is complete.

       If a Transfer-Encoding header field is present in a response and
       the chunked transfer coding is not the final encoding, the
       message body length is determined by reading the connection until
       it is closed by the server.

       If a Transfer-Encoding header field is present in a request and
       the chunked transfer coding is not the final encoding, the
       message body length cannot be determined reliably; the server
       MUST respond with the 400 (Bad Request) status code and then
       close the connection.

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

   7.  If this is a request message and none of the above are true, then
       the message body length is zero (no message body is present).

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.

   Since there is no way to distinguish a successfully completed, close-
   delimited response message from a partially received message
   interrupted by network failure, a server SHOULD generate encoding or
   length-delimited messages whenever possible.  The close-delimiting
   feature exists primarily for backwards compatibility with HTTP/1.0.

      |  *Note:* Request messages are never close-delimited because they
      |  are always explicitly framed by length or transfer coding, with
      |  the absence of both implying the request ends immediately after
      |  the header section.

   A server MAY reject a request that contains a message body but not a
   Content-Length by responding with 411 (Length Required).

   Unless a transfer coding other than chunked has been applied, a
   client that sends a request containing a message body SHOULD use a
   valid Content-Length header field if the message body length is known
   in advance, rather than the chunked transfer coding, since some
   existing services respond to chunked with a 411 (Length Required)
   status code even though they understand the chunked transfer coding.
   This is typically because such services are implemented via a gateway
   that requires a content length in advance of being called, and the
   server is unable or unwilling to buffer the entire request before
   processing.

   A user agent that sends a request that contains a message body MUST
   send either a valid Content-Length header field or use the chunked
   transfer coding.  A client MUST NOT use the chunked transfer coding
   unless it knows the server will handle HTTP/1.1 (or later) requests;
   such knowledge can be in the form of specific user configuration or
   by remembering the version of a prior received response.

   If the final response to the last request on a connection has been
   completely received and there remains additional data to read, a user
   agent MAY discard the remaining data or attempt to determine if that
   data belongs as part of the prior message body, which might be the
   case if the prior message's Content-Length value is incorrect.  A
   client MUST NOT process, cache, or forward such extra data as a
   separate response, since such behavior would be vulnerable to cache
   poisoning.
-/

/- RFC 9113 §8, verbatim:

   HTTP/2 is an instantiation of the HTTP message abstraction (Section 6
   of [HTTP]).
-/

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

end
