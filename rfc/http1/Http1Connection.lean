import Http1ProtoSpec
import Http1ProtoSpec.Tail3
import Http1Readers

/-! # HTTP connection rules

| RFC section | Mandatory requirement | Definition |
| --- | --- | --- |
| 9112 6.1 | Close after responding to a request with both Content-Length and Transfer-Encoding. | `closeRequired`, `ServerEvent.reqMustClose`, `ServerTraceOk` |
| 9112 6.1 | Close after processing an HTTP/1.0 message with Transfer-Encoding. | `closeRequired`, `ServerEvent.reqMustClose`, `ServerTraceOk`; `responseEnds`, `ClientTraceOk` |
| 9112 6.3 | Extra bytes after the last response cannot become a separate response. | `ClientAllowed`, `ClientTraceOk` |
| 9112 9.2 | Retain outstanding request order and associate responses with the first request awaiting a final response. | `ClientTraceOk`, `ClientAllowed` |
| 9112 9.2 | Without outstanding requests, data cannot be a valid response. | `ClientAllowed`, `ClientTraceOk` |
| 9112 9.3 | Nonpersistent clients send close in every request; nonpersistent servers send it in every non-1xx response. | `RequestSendOk`, `ResponseSendOk`, `ClientTraceOk`, `ServerTraceOk` |
| 9112 9.3 | The connection persists after a message only without "close", and for HTTP/1.0 only with an honored "keep-alive"; otherwise it closes after the current response. | `persists`, `closeRequired`, `ServerEvent.reqMustClose`, `ServerTraceOk`; `responseEnds`, `ClientTraceOk` |
| 9112 9.3 | Read the entire request or close after responding; read the entire response before reusing the connection. | `ClientTraceOk`, `ServerTraceOk`, `RecvRequest`, `RecvResponse` |
| 9112 9.3.2 | Send pipelined responses in request order; do not immediately pipeline retries of a failed pipeline. | `ServerTraceOk`, `ClientTraceOk` |
| 9112 6.3 item 6 | A message with a valid Content-Length whose sender closes, or whose recipient times out, before that many octets is incomplete, and the recipient closes. | `LengthBodyTraceOk`; the duty to do so: `LengthBodyEvent.owes`, `LengthBodyStopOk` |
| 9112 6.1, 9.3, 9.6; 9110 10.1.1 | The actions a server must take (close after the response that ends the connection, an immediate answer to a 100-continue request, a final response after 100 (Continue)) are owed: its run stops only where none is owed. | `ServerEvent.owes`, `ServerStopOk` |
| 9112 6.1, 9.3, 9.6 | A client closes after the response that ends the connection: its run stops only where no close is owed. | `ClientEvent.owes`, `ClientStopOk` |
| 9112 9.3.2 | (SHOULD) A client that pipelined retries the unanswered requests when the connection closes before all responses arrive. | `PipelineRetryRecommended`, `pipelinedOn` |
| 9110 9.2.2 | (SHOULD NOT) No automatic retry of a non-idempotent method unless the request semantics are known idempotent or the original is known never applied. | `idempotentMethodKnown`, `AutoRetryAllowed`, `RetryChoiceOk` |
| 9110 10.1.1 | (SHOULD) After a 417 to a request with 100-continue, repeat it without the expectation. | `RepeatWithoutExpect` |
| 9112 9.6 | A client sending close sends no further requests and closes after the final response. | `ClientTraceOk` |
| 9112 9.6 | A server receiving close closes after the corresponding final response and processes no further requests. | `ServerTraceOk` |
| 9112 9.6 | A server sending close closes after that response and processes no further requests. | `ResponseSendOk`, `ServerTraceOk` |
| 9112 9.6 | A client receiving close stops sending and closes after that response. | `responseEnds`, `responseClosesAfter`, `ClientTraceOk`, `RecvResponse` |
| 9112 9.7 | HTTP over TLS is TLS application data. | `TlsTraceOk` (`Http1Tls`) |
| 9112 9.8 | Clients send a closure alert before closing; servers attempt a closure-alert exchange. | `TlsTraceOk` (`Http1Tls`) |
| 9110 2.4 | Interpret received elements, including extensions, by their defined semantics, unless experience or configuration establishes that the sender implements them incorrectly. | Every received element is interpreted by its definition, and the permitted sender-specific exception is never taken: `Framing`, `ReadBody`, `hasExpect100`, `persists`, `StatusTreatment`, `ServerAllowedUnder`, `ClientAllowedUnder`, `ClientTraceOk`, `ServerTraceOk`. The semantics of extensions come from their definitions, as parameters: `FieldDefs`, `understood`, the known status codes of `StatusTreatment`. |
| 9110 3.3 | Do not assume requests on one connection share a user agent unless the connection is secured and specific to that agent. | `ServerAllowedUnder` judges each request on its own octets, with no parameter for earlier requests; `ServerTraceOk` carries only order and closure across requests. What a server takes a request's user agent to be: `NoSharedAgentAssumed`. |
| 9110 6.1 | Retain request knowledge while interpreting its response. | `FramingCtx`, `ClientAllowed`, `ClientTraceOk` |
| 9110 7.8 | With both Upgrade and Expect, send 100 before 101. | `ServerTraceOk` |
| 9110 10.1.1, 9112 9.3.2 | An HTTP/1.1 request with 100-continue whose content will follow gets an immediate 100 or final response, without waiting for the content; a pipelined one as soon as the earlier requests have their final responses. | `ServerEvent.continueDue`, `ServerTraceOk` |
| 9110 10.1.1 | After a 100, ultimately send a final response once the content is received and processed, unless the connection closes prematurely. | `FinalAfterContinue` |
| 9110 15.2 | No 1xx to HTTP/1.0 clients; clients parse informational responses preceding a final response: an HTTP/1.0 interim response without "keep-alive" does not close the connection before the final response. | `ResponseSendOk`, `RecvResponse`, `responseClosesAfter`, `ClientTraceOk`, `ServerTraceOk` |
-/

namespace Http1Spec

/-! ## Connection rules (RFC 9112 Section 9) -/

/- RFC 9112 §6.3, verbatim:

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

   8.  Otherwise, this is a response message without a declared message
       body length, so the message body length is determined by the
       number of octets received prior to the server closing the
       connection.
-/

/-- What a client sees and does on one connection, in order. -/
inductive ClientEvent where
  /-- sent a request; `close`: it carried the "close" connection option -/
  | sendRequest (method : Bytes) (close : Bool)
  /-- received a response with this status, version and header fields, framed
  and interpreted as a response to a request with method `method` (the `method`
  given to `ClientAllowed`); `toClose`: its body runs to the close of the
  connection (RFC 9112 6.3 items 4 and 8) -/
  | recvResponse (method : Bytes) (status : Nat) (version : Version) (fields : List Field)
      (toClose : Bool)
  /-- received bytes that are not CRLF with no request outstanding -/
  | recvUnsolicited
  /-- delivered a received message as a valid response -/
  | deliverUnsolicited
  /-- the client closed the connection, or HTTP/1.1 ended on it by a switch
  (a 101, or a 2xx response to CONNECT: RFC 9110 7.8, RFC 9112 6.3 item 2; the
  connection stays open for the new protocol or the tunnel, and HTTP/1.1 on it
  is over) -/
  | close
deriving DecidableEq, Repr

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/-- The list of outstanding requests after a prefix of events, by method, in the
order sent: each sent request stays until a final (non-1xx) response is
associated with it, and each response is associated with the first outstanding
request (RFC 9112 9.2). -/
def outstandingMethods (es : List ClientEvent) : List Bytes :=
  es.foldl (fun acc e => match e with
    | .sendRequest m _ => acc ++ [m]
    | .recvResponse _ s _ _ _ => if isInformational s then acc else acc.drop 1
    | _ => acc) []

/-- Number of final responses among the events. -/
def finals (es : List ClientEvent) : Nat :=
  (es.filter (fun e => match e with
    | .recvResponse _ s _ _ _ => !isInformational s
    | _ => false)).length

def sends (es : List ClientEvent) : Nat :=
  (es.filter (fun e => match e with | .sendRequest _ _ => true | _ => false)).length

/- RFC 9112 §6.1, verbatim:

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §6.3, verbatim:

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
-/

/- RFC 9112 §9.3, verbatim:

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
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   Note that the field name "Close" is reserved, since using that name
   as a header field might conflict with the "close" connection option.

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

   If a server performs an immediate close of a TCP connection, there is
   a significant risk that the client will not be able to read the last
   HTTP response.  If the server receives additional data from the
   client on a fully closed connection, such as another request sent by
   the client before receiving the server's response, the server's TCP
   stack will send a reset packet to the client; unfortunately, the
   reset packet might erase the client's unacknowledged input buffers
   before they can be read and interpreted by the client's HTTP parser.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.
-/

/-- The connection does not persist after a received response with this version
and these fields, as `RecvResponse` gives `After.close` for it: its body runs to
the close of the connection (`toClose`; RFC 9112 6.3, 9.3); or the connection
does not persist after it (`persists`, RFC 9112 9.3, 9.6: the "close" option,
or HTTP/1.0 without an honored "keep-alive"); or it is an HTTP/1.0 message with
Transfer-Encoding (RFC 9112 6.1: "A server or client that receives an HTTP/1.0
message containing a Transfer-Encoding header field MUST treat the message as
if the framing is faulty, even if a Content-Length is present, and close the
connection after processing the message"). -/
def responseEnds (ch : Choices) (version : Version) (fields : List Field) (toClose : Bool) : Prop :=
  toClose = true ∨ ¬ persists ch version fields ∨ framingForbidsReuse false version fields

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.

   A client MUST be able to parse one or more 1xx responses received
   prior to a final response, even if the client does not expect one.  A
   user agent MAY ignore unexpected 1xx responses.
-/

/- RFC 9112 §9.3, verbatim:

   *  The connection will close after the current response.

   A server that does not support persistent connections MUST send the
   "close" connection option in every response message that does not
   have a 1xx (Informational) status code.
-/

/-- The client closes the connection after reading this response message
(status `status`, with this version and these fields):
* its body runs to the close of the connection (`toClose`; RFC 9112 6.3);
* it carries the "close" connection option, whatever its status (RFC 9112 9.6:
  "close the connection after reading the response message containing the
  "close" connection option");
* it is an HTTP/1.0 message with Transfer-Encoding, whatever its status (RFC
  9112 6.1: "close the connection after processing the message");
* it is a final response after which the connection does not persist
  (`persists`; RFC 9112 9.3: "The connection will close after the current
  response"). An interim (1xx) response comes (RFC 9110 15.2) "prior to
  completing the requested action and sending a final response", and a client
  "MUST be able to parse one or more 1xx responses received prior to a final
  response":
  the current response is not over at an interim response, so an HTTP/1.0
  interim response without "keep-alive" does not close the connection; the
  final response that follows decides. A server that does not persist does
  not say so in its 1xx responses either (RFC 9112 9.3: "close" "in every
  response message that does not have a 1xx (Informational) status code").
For a final response this is `responseEnds`
(`responseClosesAfter_final_iff`). -/
def responseClosesAfter (ch : Choices) (status : Nat) (version : Version) (fields : List Field)
    (toClose : Bool) : Prop :=
  toClose = true ∨ hasConnectionOption fields (str "close") ∨
    framingForbidsReuse false version fields ∨
    (isInformational status = false ∧ ¬ persists ch version fields)

/-- A response the client closes after is one after which the connection does
not persist. -/
theorem responseClosesAfter.ends {ch : Choices} {status : Nat} {version : Version}
    {fields : List Field} {toClose : Bool}
    (h : responseClosesAfter ch status version fields toClose) :
    responseEnds ch version fields toClose := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl fun hp => hp.1 h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.2)

/-- For a final response the two are the same: nothing is taken from the rule
for final responses. -/
theorem responseClosesAfter_final_iff (ch : Choices) (status : Nat) (version : Version)
    (fields : List Field) (toClose : Bool) (hfinal : isInformational status = false) :
    responseClosesAfter ch status version fields toClose ↔
      responseEnds ch version fields toClose :=
  ⟨responseClosesAfter.ends, fun h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨hfinal, h⟩))
    · exact Or.inr (Or.inr (Or.inl h))⟩

/- RFC 9112 §6.1, verbatim:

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

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §6.3, verbatim:

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.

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

      |  *Note:* Request messages are never close-delimited because they
      |  are always explicitly framed by length or transfer coding, with
      |  the absence of both implying the request ends immediately after
      |  the header section.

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

/- RFC 9112 §9.2, verbatim:

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.
-/

/- RFC 9112 §9.3, verbatim:

   A client MAY send additional requests on a persistent connection
   until it sends or receives a "close" connection option or receives an
   HTTP/1.0 response without a "keep-alive" connection option.
-/

/- RFC 9112 §9.6, verbatim:

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.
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

   The capabilities and nature of the application-level communication
   after the protocol change is entirely dependent upon the new
   protocol(s) chosen.  However, immediately after sending the 101
   (Switching Protocols) response, the server is expected to continue
   responding to the original request as if it had received its
   equivalent within the new protocol (i.e., the server still has an
   outstanding request to satisfy after the protocol has been changed,
   and is expected to do so without requiring the request to be
   repeated).

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.

   A sender of Upgrade MUST also send an "Upgrade" connection option in
   the Connection header field (Section 7.6.1) to inform intermediaries
   not to forward this field.  A server that receives an Upgrade header
   field in an HTTP/1.0 request MUST ignore that Upgrade field.

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.

   This specification only defines the protocol name "HTTP" for use by
   the family of Hypertext Transfer Protocols, as defined by the HTTP
   version rules of Section 2.5 and future updates to this
   specification.  Additional protocol names ought to be registered
   using the registration procedure defined in Section 16.7.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   A tunnel is closed when a tunnel intermediary detects that either
   side has closed its connection: the intermediary MUST attempt to send
   any outstanding data that came from the closed side to the other
   side, close both connections, and then discard any remaining data
   left undelivered.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.

   A CONNECT request message does not have content.  The interpretation
   of data sent after the header section of the CONNECT request message
   is specific to the version of HTTP in use.

   Responses to the CONNECT method are not cacheable.
-/

/-- Client connection rules, over every prefix `pre` followed by event `e`:
* RFC 9112 9.6: after sending "close", no further requests; RFC 9112 6.1, 9.3,
  9.6: after a response after which the connection does not persist
  (`responseEnds`, from the response's own version and fields), no further
  requests; after a response the client closes after (`responseClosesAfter`:
  every such final response, and an interim response that carries "close" or
  is an HTTP/1.0 message with Transfer-Encoding), the client closes: “A client that receives a "close"
  connection option MUST cease sending requests on that connection and close
  the connection after reading the response message containing the "close"
  connection option” (RFC 9112 9.6); “A client MAY send additional requests on
  a persistent connection until it sends or receives a "close" connection
  option or receives an HTTP/1.0 response without a "keep-alive" connection
  option” (RFC 9112 9.3).
* RFC 9112 9.2: a client "MUST associate each received response message on that
  connection to the first outstanding request that has not yet received a final
  (non-1xx) response": each response is framed with the method of that request
  (which decides HEAD and CONNECT framing, RFC 9112 6.3); data with no
  outstanding request is never delivered as a valid response.
* RFC 9112 9.3.2: on a connection opened to retry requests (`retry`), no second
  request is sent before the first has its final response.
* RFC 9112 9.3: a client that does not support persistent connections
  (`persistent = false`) sends "close" in every request.
* RFC 9112 9.6: a client that sent "close" closes the connection after reading
  the final response to that request. -/
def ClientTraceOk (ch : Choices) (retry persistent : Bool) (es : List ClientEvent) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    -- RFC 9112 9.2, 9.6; RFC 9110 7.8, 9.3.6: HTTP ends at closure or switch
    ClientEvent.close ∉ pre ∧
    ((∃ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ pre ∧
      (s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true))) → e = .close) ∧
    (∀ m c, e = .sendRequest m c →
      (∀ m' , ¬ (ClientEvent.sendRequest m' true ∈ pre)) ∧
      (∀ m' s v fs t, ClientEvent.recvResponse m' s v fs t ∈ pre → ¬ responseEnds ch v fs t) ∧
      (retry = true → sends pre ≥ 1 → finals pre ≥ 1) ∧
      (persistent = false → c = true)) ∧
    (e = .deliverUnsolicited → False) ∧
    (∀ m s v fs t, e = .recvResponse m s v fs t → (outstandingMethods pre).head? = some m ∧
      (responseClosesAfter ch s v fs t → post.head? = some .close ∨ post = [])) ∧
    (∀ m m' s v fs t, ClientEvent.sendRequest m true ∈ pre → e = .recvResponse m' s v fs t →
      isInformational s = false →
      sends pre = finals pre + 1 → post.head? = some .close ∨ post = [])

/- RFC 9112 §9.3.2, verbatim:

   A client that supports persistent connections MAY "pipeline" its
   requests (i.e., send multiple requests without waiting for each
   response).  A server MAY process a sequence of pipelined requests in
   parallel if they all have safe methods (Section 9.2.1 of [HTTP]), but
   it MUST send the corresponding responses in the same order that the
   requests were received.

   Idempotent methods (Section 9.2.2 of [HTTP]) are significant to
   pipelining because they can be automatically retried after a
   connection failure.  A user agent SHOULD NOT pipeline requests after
   a non-idempotent method, until the final response status code for
   that method has been received, unless the user agent has a means to
   detect and recover from partial failure conditions involving the
   pipelined sequence.

   An intermediary that receives pipelined requests MAY pipeline those
   requests when forwarding them inbound, since it can rely on the
   outbound user agent(s) to determine what requests can be safely
   pipelined.  If the inbound connection fails before receiving a
   response, the pipelining intermediary MAY attempt to retry a sequence
   of requests that have yet to receive a response if the requests all
   have idempotent methods; otherwise, the pipelining intermediary
   SHOULD forward any received responses and then close the
   corresponding outbound connection(s) so that the outbound user
   agent(s) can recover accordingly.
-/

/- RFC 9112 §9.6, verbatim:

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

   If a server performs an immediate close of a TCP connection, there is
   a significant risk that the client will not be able to read the last
   HTTP response.  If the server receives additional data from the
   client on a fully closed connection, such as another request sent by
   the client before receiving the server's response, the server's TCP
   stack will send a reset packet to the client; unfortunately, the
   reset packet might erase the client's unacknowledged input buffers
   before they can be read and interpreted by the client's HTTP parser.

   To avoid the TCP reset problem, servers typically close a connection
   in stages.  First, the server performs a half-close by closing only
   the write side of the read/write connection.  The server then
   continues to read from the connection until it receives a
   corresponding close by the client, or until the server is reasonably
   certain that its own TCP stack has received the client's
   acknowledgement of the packet(s) containing the server's last
   response.  Finally, the server fully closes the connection.
-/

/-- What a server sees and does on one connection, in order. -/
inductive ServerEvent where
  /-- received request number `i` (0-based) with this method, version and header
  fields -/
  | recvRequest (i : Nat) (method : Bytes) (version : Version) (fields : List Field)
  /-- began processing request `i` -/
  | process (i : Nat)
  /-- finished processing request i; sending its response may still be pending
  (RFC 9112 9.3.2 distinguishes parallel processing from response order) -/
  | finishProcessing (i : Nat)
  /-- sent a response to request `i` with this status; `close`: it carried "close" -/
  | sendResponse (i : Nat) (status : Nat) (close : Bool)
  /-- received some or all of the content of request `i`: octets of it, or
  the end of its content (RFC 9110 10.1.1: "A server MAY omit sending a 100
  (Continue) response if it has already received some or all of the content
  for the corresponding request"; for a request whose content is empty, the end
  of its message body is all of it) -/
  | recvContent (i : Nat)
  /-- closed (or half-closed, RFC 9112 9.6) the connection, or HTTP/1.1 ended on
  it by a switch: after a 101 "the new protocol's equivalent of a response"
  follows on the connection (RFC 9110 7.8), and a 2xx response to CONNECT
  "implies that the connection will become a tunnel immediately after the empty
  line that concludes the header fields" (RFC 9112 6.3 item 2); the connection
  stays open for the new protocol, and HTTP/1.1 on it is over -/
  | close
  /-- the connection ended from the client's side or below: the client closed
  it, or the transport failed -/
  | peerClosed
deriving DecidableEq, Repr

/- RFC 9112 §9.6, verbatim:

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.
   The server SHOULD send a "close" connection option in its final
   response on that connection.  The server MUST NOT process any further
   requests received on that connection.
-/

/-- Request `i` carried the "close" connection option. -/
def ServerEvent.reqCloses (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre ∧ hasConnectionOption fs (str "close")

/- RFC 9112 §6.1, verbatim:

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.
-/

/- RFC 9112 §9.3, verbatim:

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
-/

/- RFC 9112 §9.6, verbatim:

   The "close" connection option is defined as a signal that the sender
   will close this connection after completion of the response.  A
   sender SHOULD send a Connection header field (Section 7.6.1 of
   [HTTP]) containing the "close" connection option when it intends to
   close a connection.  For example,

   Note that the field name "Close" is reserved, since using that name
   as a header field might conflict with the "close" connection option.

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
-/

/-- The server must close the connection after its final response to request
`i` (`closeRequired`): the request has both Content-Length and Transfer-Encoding
(RFC 9112 6.1: "the server MUST close the connection after responding to such a
request"), or is an HTTP/1.0 request with Transfer-Encoding (RFC 9112 6.1), or
the connection does not persist after it (RFC 9112 9.3, 9.6: the "close" option,
or HTTP/1.0 without an honored "keep-alive": "The connection will close after
the current response"). -/
def ServerEvent.reqMustClose (ch : Choices) (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre ∧ closeRequired ch v fs

/- RFC 9112 §6.3, verbatim:

   2.  Any 2xx (Successful) response to a CONNECT request implies that
       the connection will become a tunnel immediately after the empty
       line that concludes the header fields.  A client MUST ignore any
       Content-Length or Transfer-Encoding header fields received in
       such a message.
-/

/- RFC 9110 §7.8, verbatim:

   For example, if the Upgrade header field is received in a GET request
   and the server decides to switch protocols, it first responds with a
   101 (Switching Protocols) message in HTTP/1.1 and then immediately
   follows that with the new protocol's equivalent of a response to a
   GET on the target resource.  This allows a connection to be upgraded
   to protocols with the same semantics as HTTP without the latency cost
   of an additional round trip.  A server MUST NOT switch protocols
   unless the received message semantics can be honored by the new
   protocol; an OPTIONS request can be honored by any protocol.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   A server MUST reject a CONNECT request that targets an empty or
   invalid port number, typically by responding with a 400 (Bad Request)
   status code.

   Because CONNECT changes the request/response nature of an HTTP
   connection, specific HTTP versions might have different ways of
   mapping its semantics into the protocol's wire format.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.
-/

/- RFC 9110 §15.2.2, verbatim:

   The 101 (Switching Protocols) status code indicates that the server
   understands and is willing to comply with the client's request, via
   the Upgrade header field (Section 7.8), for a change in the
   application protocol being used on this connection.  The server MUST
   generate an Upgrade header field in the response that indicates which
   protocol(s) will be in effect after this response.
-/

/-- A response with status `s` to request `i` ends HTTP/1.1 on the connection:
101 switches to the protocol named in the response (RFC 9110 7.8: "it first
responds with a 101 (Switching Protocols) message in HTTP/1.1 and then
immediately follows that with the new protocol's equivalent of a response";
RFC 9110 15.2.2: the Upgrade field "indicates which protocol(s) will be in effect after
this response"), and a 2xx to CONNECT makes the connection a tunnel (RFC 9110
9.3.6; RFC 9112 6.3 item 2). -/
def ServerEvent.switchesAt (pre : List ServerEvent) (i s : Nat) : Prop :=
  s = 101 ∨ (isSuccessful s = true ∧ ∃ v fs, ServerEvent.recvRequest i (str "CONNECT") v fs ∈ pre)

/-- Some request before `j` got a response that ended HTTP/1.1 on the connection. -/
def ServerEvent.switchedBefore (pre : List ServerEvent) (j : Nat) : Prop :=
  ∃ i s c, i < j ∧ ServerEvent.sendResponse i s c ∈ pre ∧ ServerEvent.switchesAt pre i s

/- RFC 9110 §9.1, verbatim:

   The method token is case-sensitive because it might be used as a
   gateway to object-based systems with case-sensitive method names.  By
   convention, standardized methods are defined in all-uppercase US-
   ASCII letters.

   Unlike distributed objects, the standardized request methods in HTTP
   are not resource-specific, since uniform interfaces provide for
   better visibility and reuse in network-based systems [REST].  Once
   defined, a standardized method ought to have the same semantics when
   applied to any resource, though each resource determines for itself
   whether those semantics are implemented or allowed.

   This specification defines a number of standardized methods that are
   commonly used in HTTP, as outlined by the following table.

   +=========+============================================+=========+
   | Method  | Description                                | Section |
   | Name    |                                            |         |
   +=========+============================================+=========+
   | GET     | Transfer a current representation of the   | 9.3.1   |
   |         | target resource.                           |         |
   +---------+--------------------------------------------+---------+
   | HEAD    | Same as GET, but do not transfer the       | 9.3.2   |
   |         | response content.                          |         |
   +---------+--------------------------------------------+---------+
   | POST    | Perform resource-specific processing on    | 9.3.3   |
   |         | the request content.                       |         |
   +---------+--------------------------------------------+---------+
   | PUT     | Replace all current representations of the | 9.3.4   |
   |         | target resource with the request content.  |         |
   +---------+--------------------------------------------+---------+
   | DELETE  | Remove all current representations of the  | 9.3.5   |
   |         | target resource.                           |         |
   +---------+--------------------------------------------+---------+
   | CONNECT | Establish a tunnel to the server           | 9.3.6   |
   |         | identified by the target resource.         |         |
   +---------+--------------------------------------------+---------+
   | OPTIONS | Describe the communication options for the | 9.3.7   |
   |         | target resource.                           |         |
   +---------+--------------------------------------------+---------+
   | TRACE   | Perform a message loop-back test along the | 9.3.8   |
   |         | path to the target resource.               |         |
   +---------+--------------------------------------------+---------+

   Additional methods, outside the scope of this specification, have
   been specified for use in HTTP.  All such methods ought to be
   registered within the "Hypertext Transfer Protocol (HTTP) Method
   Registry", as described in Section 16.1.
-/

/- RFC 9110 §9.2.1, verbatim:

   Of the request methods defined by this specification, the GET, HEAD,
   OPTIONS, and TRACE methods are defined to be safe.
-/

/-- Safe methods: "Of the request methods defined by this specification, the
GET, HEAD, OPTIONS, and TRACE methods are defined to be safe" (RFC 9110 9.2.1);
methods defined elsewhere: the caller says. Methods are case-sensitive
(RFC 9110 9.1). -/
def safeMethodKnown (other : Bytes → Bool) (m : Bytes) : Bool :=
  if m == str "GET" || m == str "HEAD" || m == str "OPTIONS" || m == str "TRACE" then true
  else if m == str "POST" || m == str "PUT" || m == str "DELETE" || m == str "CONNECT" then false
  else other m

/- RFC 9110 §15, verbatim:

   A single request can have multiple associated responses: zero or more
   "interim" (non-final) responses with status codes in the
   "informational" (1xx) range, followed by exactly one "final" response
   with a status code in one of the other ranges.
-/

/-- Request `i` has had its final (non-1xx) response. -/
def ServerEvent.answered (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ s c, ServerEvent.sendResponse i s c ∈ pre ∧ isInformational s = false

/-- Request `i` was received with method `m`. -/
def ServerEvent.methodOf (pre : List ServerEvent) (i : Nat) (m : Bytes) : Prop :=
  ∃ v fs, ServerEvent.recvRequest i m v fs ∈ pre

/- RFC 9112 §9.3.2, verbatim:

   A client that supports persistent connections MAY "pipeline" its
   requests (i.e., send multiple requests without waiting for each
   response).  A server MAY process a sequence of pipelined requests in
   parallel if they all have safe methods (Section 9.2.1 of [HTTP]), but
   it MUST send the corresponding responses in the same order that the
   requests were received.

   A client that pipelines requests SHOULD retry unanswered requests if
   the connection closes before it receives all of the corresponding
   responses.  When retrying pipelined requests after a failed
   connection (a connection not explicitly closed by the server in its
   last complete response), a client MUST NOT pipeline immediately after
   connection establishment, since the first remaining request in the
   prior pipeline might have caused an error response that can be lost
   again if multiple requests are sent on a prematurely closed
   connection (see the TCP reset problem described in Section 9.6).

   Idempotent methods (Section 9.2.2 of [HTTP]) are significant to
   pipelining because they can be automatically retried after a
   connection failure.  A user agent SHOULD NOT pipeline requests after
   a non-idempotent method, until the final response status code for
   that method has been received, unless the user agent has a means to
   detect and recover from partial failure conditions involving the
   pipelined sequence.

   An intermediary that receives pipelined requests MAY pipeline those
   requests when forwarding them inbound, since it can rely on the
   outbound user agent(s) to determine what requests can be safely
   pipelined.  If the inbound connection fails before receiving a
   response, the pipelining intermediary MAY attempt to retry a sequence
   of requests that have yet to receive a response if the requests all
   have idempotent methods; otherwise, the pipelining intermediary
   SHOULD forward any received responses and then close the
   corresponding outbound connection(s) so that the outbound user
   agent(s) can recover accordingly.
-/

/-- Processing still overlaps the next operation (RFC 9112 9.3.2). An earlier
response also establishes completion when no separate finish event was recorded. -/
def ServerEvent.processing (pre : List ServerEvent) (i : Nat) : Prop :=
  ServerEvent.process i ∈ pre ∧ ServerEvent.finishProcessing i ∉ pre ∧
    ¬ ServerEvent.answered pre i

/- RFC 9112 §6.1, verbatim:

   Transfer-Encoding was added in HTTP/1.1.  It is generally assumed
   that implementations advertising only HTTP/1.0 support will not
   understand how to process transfer-encoded content, and that an
   HTTP/1.0 message received with a Transfer-Encoding is likely to have
   been forwarded without proper handling of the chunked transfer coding
   in transit.

   A client MUST NOT send a request containing Transfer-Encoding unless
   it knows the server will handle HTTP/1.1 requests (or later minor
   revisions); such knowledge might be in the form of specific user
   configuration or by remembering the version of a prior received
   response.  A server MUST NOT send a response containing Transfer-
   Encoding unless the corresponding request indicates HTTP/1.1 (or
   later minor revisions).

   A server MAY reject a request that contains both Content-Length and
   Transfer-Encoding or process such a request in accordance with the
   Transfer-Encoding alone.  Regardless, the server MUST close the
   connection after responding to such a request to avoid the potential
   attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.  The message sender might
   have retained a portion of the message, in buffer, that could be
   misinterpreted by further use of the connection.
-/

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/- RFC 9112 §9.3.2, verbatim:

   A client that supports persistent connections MAY "pipeline" its
   requests (i.e., send multiple requests without waiting for each
   response).  A server MAY process a sequence of pipelined requests in
   parallel if they all have safe methods (Section 9.2.1 of [HTTP]), but
   it MUST send the corresponding responses in the same order that the
   requests were received.
-/

/- RFC 9112 §9.6, verbatim:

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
-/

/- RFC 9110 §7.8, verbatim:

   A client cannot begin using an upgraded protocol on the connection
   until it has completely sent the request message (i.e., the client
   can't change the protocol it is sending in the middle of a message).
   If a server receives both an Upgrade and an Expect header field with
   the "100-continue" expectation (Section 10.1.1), the server MUST send
   a 100 (Continue) response before sending a 101 (Switching Protocols)
   response.
-/

/- RFC 9110 §9.3.6, verbatim:

   The CONNECT method requests that the recipient establish a tunnel to
   the destination origin server identified by the request target and,
   if successful, thereafter restrict its behavior to blind forwarding
   of data, in both directions, until the tunnel is closed.  Tunnels are
   commonly used to create an end-to-end virtual connection, through one
   or more proxies, which can then be secured using TLS (Transport Layer
   Security, [TLS13]).

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,

   Because CONNECT changes the request/response nature of an HTTP
   connection, specific HTTP versions might have different ways of
   mapping its semantics into the protocol's wire format.

   CONNECT is intended for use in requests to a proxy.  The recipient
   can establish a tunnel either by directly connecting to the server
   identified by the request target or, if configured to use another
   proxy, by forwarding the CONNECT request to the next inbound proxy.
   An origin server MAY accept a CONNECT request, but most origin
   servers do not implement CONNECT.

   Any 2xx (Successful) response indicates that the sender (and all
   inbound proxies) will switch to tunnel mode immediately after the
   response header section; data received after that header section is
   from the server identified by the request target.  Any response other
   than a successful response indicates that the tunnel has not yet been
   formed.

   A tunnel is closed when a tunnel intermediary detects that either
   side has closed its connection: the intermediary MUST attempt to send
   any outstanding data that came from the closed side to the other
   side, close both connections, and then discard any remaining data
   left undelivered.

   There are significant risks in establishing a tunnel to arbitrary
   servers, particularly when the destination is a well-known or
   reserved TCP port that is not intended for Web traffic.  For example,
   a CONNECT to "example.com:25" would suggest that the proxy connect to
   the reserved port for SMTP traffic; if allowed, that could trick the
   proxy into relaying spam email.  Proxies that support CONNECT SHOULD
   restrict its use to a limited set of known ports or a configurable
   list of safe request targets.

   A server MUST NOT send any Transfer-Encoding or Content-Length header
   fields in a 2xx (Successful) response to CONNECT.  A client MUST
   ignore any Content-Length or Transfer-Encoding header fields received
   in a successful response to CONNECT.
-/

/- RFC 9110 §15.2, verbatim:

   The 1xx (Informational) class of status code indicates an interim
   response for communicating connection status or request progress
   prior to completing the requested action and sending a final
   response.  Since HTTP/1.0 did not define any 1xx status codes, a
   server MUST NOT send a 1xx response to an HTTP/1.0 client.
-/

/- RFC 9110 §10.1.1, verbatim:

   *  A server MAY omit sending a 100 (Continue) response if it has
      already received some or all of the content for the corresponding
      request, or if the framing indicates that there is no content.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.

   The origin server MUST NOT wait for the content before sending the
   100 (Continue) response.
-/

/- RFC 9112 §9.3.2, verbatim:

   A client that supports persistent connections MAY "pipeline" its
   requests (i.e., send multiple requests without waiting for each
   response).  A server MAY process a sequence of pipelined requests in
   parallel if they all have safe methods (Section 9.2.1 of [HTTP]), but
   it MUST send the corresponding responses in the same order that the
   requests were received.
-/

/-- Request `i` is owed an immediate response under RFC 9110 10.1.1: it is an
HTTP/1.1 (or later) request with a 100-continue expectation whose framing shows
content will follow, none of its content has arrived, and it has had neither a
100 nor a final response. For a pipelined request the RFC 9112 9.3.2 order
applies with it: the response can only go once every earlier request has its
final response, so the duty to answer immediately starts then. -/
def ServerEvent.continueDue (ch : Choices) (pre : List ServerEvent) (i : Nat) : Prop :=
  (∃ m v fs k, ServerEvent.recvRequest i m v fs ∈ pre ∧ v.atLeast11 = true ∧
    hasExpect100 fs ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) ∧
  ServerEvent.recvContent i ∉ pre ∧
  (∀ c, ServerEvent.sendResponse i 100 c ∉ pre) ∧ ¬ ServerEvent.answered pre i ∧
  ∀ j, j < i → ServerEvent.answered pre j

/-- The response `sendResponse i s c` ends the connection: it carried "close"
(RFC 9112 9.6: "A server that sends a "close" connection option MUST initiate
closure of the connection (see below) after it sends the response containing the
"close" connection option"), or it is the final response to a request that
carried "close" or after which the connection does not persist (RFC 9112 6.1,
9.3, 9.6: `ServerEvent.reqCloses`, `ServerEvent.reqMustClose`). -/
def ServerEvent.closesAfter (ch : Choices) (pre : List ServerEvent) (i s : Nat) (c : Bool) :
    Prop :=
  c = true ∨ (isInformational s = false ∧
    (ServerEvent.reqCloses pre i ∨ ServerEvent.reqMustClose ch pre i))

/-- Server connection rules:
* RFC 9112 9.3.2: "A server MAY process a sequence of pipelined requests in
  parallel if they all have safe methods (Section 9.2.1 of [HTTP])": the server
  overlaps processing only when the concurrently processed requests have safe
  methods. Completing processing is distinct from transmitting a response.
* RFC 9112 9.3.2: responses go out in the order the requests were received: a
  response to request `i` only after final responses to all earlier requests.
* RFC 9112 9.6: after receiving "close", or sending "close", the server processes
  no further requests, and closes after the applicable response. Its close is
  staged: after it, the only event is the client's close of the connection
  (`peerClosed`), once.
* RFC 9112 6.1, 9.3: the server closes after its final response to a request
  with both Content-Length and Transfer-Encoding, to an HTTP/1.0 request with
  Transfer-Encoding, and to a request after which the connection does not
  persist (`ServerEvent.reqMustClose`). After such a response (and after one
  that carried "close") the server's next action is its close; the client may
  close the connection first ("A client, server, or proxy MAY close the
  transport connection at any time", RFC 9112 9.5), and the server still
  closes (`ServerEvent.closesAfter`).
* RFC 9110 15.2: no 1xx response to an HTTP/1.0 request, and none to a request
  after its final response.
* RFC 9112 9.3: a server that does not support persistent connections sends
  "close" in every non-1xx response.
* RFC 9110 7.8, 9.3.6: after a 101 response, or a 2xx response to CONNECT, the
  bytes that follow on the connection are the new protocol or tunnel data, not
  HTTP/1.1 requests: after the switch, no further HTTP receive, processing or
  response events occur. Later pipelined requests may already have been read.
* RFC 9110 10.1.1 with RFC 9112 9.3.2: while a request is owed an immediate
  100 or final response (`ServerEvent.continueDue`), the server's next action is
  that response, or work on that request to decide its final status from "just
  the method, target URI, and header fields" (RFC 9110 10.1.1); it does not
  wait for the content.
  The peer's events (more requests, the request's content, the client closing
  the connection) and the server closing it (RFC 9112 9.5: "A client, server,
  or proxy MAY close the transport connection at any time") stay possible;
  content that arrives ends the duty
  ("A server MAY omit sending a 100 (Continue) response if it has already
  received some or all of the content" (RFC 9110 10.1.1)).
* RFC 9110 7.8: “If a server receives both an Upgrade and an Expect header field
  with the "100-continue" expectation (Section 10.1.1), the server MUST send a
  100 (Continue) response before sending a 101 (Switching Protocols) response.”
  -/
def ServerTraceOk (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (es : List ServerEvent) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    -- RFC 9112 9.2, 9.6: one ordered request sequence on a live HTTP connection;
    -- after the server's (half-)close only the client's close of the connection,
    -- once: "First, the server performs a half-close by closing only the write
    -- side of the read/write connection. The server then continues to read from
    -- the connection until it receives a corresponding close by the client"
    -- (RFC 9112 9.6)
    (ServerEvent.close ∈ pre → e = .peerClosed ∧ ServerEvent.peerClosed ∉ pre) ∧
    ((∃ i s c, ServerEvent.sendResponse i s c ∈ pre ∧
      ServerEvent.switchesAt pre i s) → e = .close) ∧
    (∀ i s c, e = .sendResponse i s c →
      (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre) ∧
      ¬ ServerEvent.answered pre i ∧
      (∀ j, j < i → ∃ s' c', ServerEvent.sendResponse j s' c' ∈ pre ∧ isInformational s' = false) ∧
      (isInformational s = true → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ pre → v ≠ http10) ∧
      -- RFC 9110 15.2: an interim response comes "prior to completing the
      -- requested action and sending a final response"
      (isInformational s = true → ¬ ServerEvent.answered pre i) ∧
      (persistent = false → isInformational s = false → c = true) ∧
      (s = 101 → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ pre →
        countOf fs (str "Upgrade") > 0 → hasExpect100 fs →
        ∃ c', ServerEvent.sendResponse i 100 c' ∈ pre) ∧
      ¬ ServerEvent.switchedBefore pre i) ∧
    (∀ j m v fs, e = .recvRequest j m v fs →
      j = (pre.filter (fun ev => match ev with | .recvRequest .. => true | _ => false)).length ∧
      ¬ ServerEvent.switchedBefore pre j) ∧
    (∀ i, e = .process i →
      (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre) ∧
      ServerEvent.process i ∉ pre ∧ ¬ ServerEvent.answered pre i ∧
      (∀ j, j < i → ¬ ServerEvent.reqCloses pre j) ∧
      (∀ j s, ¬ ServerEvent.sendResponse j s true ∈ pre) ∧
      ¬ ServerEvent.switchedBefore pre i ∧
      -- RFC 9112 9.3.2: parallel processing only of safe methods
      (∀ j, ServerEvent.processing pre j →
        ∀ k m, (k = j ∨ k = i) → ServerEvent.methodOf pre k m →
          safeMethodKnown safe m = true)) ∧
    (∀ i, e = .finishProcessing i → ServerEvent.process i ∈ pre ∧
      ServerEvent.finishProcessing i ∉ pre) ∧
    -- RFC 9112 9.6, 6.1, 9.3: after a response that ends the connection, the
    -- server closes; only the client's close may come first (RFC 9112 9.5)
    ((∃ i s c, ServerEvent.sendResponse i s c ∈ pre ∧ ServerEvent.closesAfter ch pre i s c) →
      e = .close ∨ e = .peerClosed) ∧
    (∀ i, ServerEvent.continueDue ch pre i →
      (∃ s c, e = .sendResponse i s c ∧ (s = 100 ∨ isInformational s = false)) ∨
      e = .process i ∨ e = .finishProcessing i ∨ e = .recvContent i ∨
      (∃ j m v fs, e = .recvRequest j m v fs) ∨ e = .close ∨
      -- RFC 9112 §9.5, verbatim: "A client, server, or proxy MAY close the
      -- transport connection at any time." The client's close is not the
      -- server waiting for the content.
      e = .peerClosed)

/- RFC 9110 §10.1.1, verbatim:

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.
-/

/-- RFC 9110 10.1.1, over a server's run on one connection that never stops,
as an endless sequence of events whose every finite prefix meets
`ServerTraceOk`: after a 100 (Continue) response to request `i`, once the server
has processed that request (`finishProcessing i`, which it does after receiving
its content), a final response to `i` follows, unless the connection closes
first ("closed prematurely"). No event follows the server's `close`, so a run
that closes stops; a run that stops is finite and carries the same duty through
`ServerStopOk` (`ServerEvent.owes`). -/
def FinalAfterContinue (run : Nat → ServerEvent) : Prop :=
  ∀ n i c, run n = .sendResponse i 100 c →
    ∀ p, n < p → run p = .finishProcessing i →
      ∃ m, n < m ∧
        ((∃ s c', run m = .sendResponse i s c' ∧ isInformational s = false) ∨
          run m = .close ∨ run m = .peerClosed)

/- RFC 9110 §3.3, verbatim:

   HTTP is defined as a stateless protocol, meaning that each request
   message's semantics can be understood in isolation, and that the
   relationship between connections and messages on them has no impact
   on the interpretation of those messages.  For example, a CONNECT
   request (Section 9.3.6) or a request with the Upgrade header field
   (Section 7.8) can occur at any time, not just in the first message on
   a connection.  Many implementations depend on HTTP's stateless design
   in order to reuse proxied connections or dynamically load balance
   requests across multiple servers.

   As a result, a server MUST NOT assume that two requests on the same
   connection are from the same user agent unless the connection is
   secured and specific to that agent.  Some non-standard HTTP
   extensions (e.g., [RFC4559]) have been known to violate this
   requirement, resulting in security and interoperability problems.
-/

/-! ## Where an endpoint may stop

`ClientTraceOk`, `ServerTraceOk` and `LengthBodyTraceOk` judge every prefix of
a run, and a prefix may end anywhere: they say what may come next, not that
anything comes. The RFC also requires actions: closing after certain
responses, an immediate answer to a 100-continue request, a final response
after a 100 (Continue), recording a short body as incomplete. `ServerStopOk`,
`ClientStopOk` and `LengthBodyStopOk` state those duties: an endpoint's run
may stop (the endpoint waits for its peer with nothing to do, or is done) only
after events at which it owes nothing.
-/

/- RFC 9112 §9.6, verbatim:

   A server that receives a "close" connection option MUST initiate
   closure of the connection (see below) after it sends the final
   response to the request that contained the "close" connection option.

   A server that sends a "close" connection option MUST initiate closure
   of the connection (see below) after it sends the response containing
   the "close" connection option.
-/

/- RFC 9112 §6.1, verbatim:

   Regardless, the server MUST close the connection after responding to
   such a request to avoid the potential attacks.

   A server or client that receives an HTTP/1.0 message containing a
   Transfer-Encoding header field MUST treat the message as if the
   framing is faulty, even if a Content-Length is present, and close the
   connection after processing the message.
-/

/- RFC 9110 §10.1.1, verbatim:

   *  A server that sends a 100 (Continue) response MUST ultimately send
      a final status code, once it receives and processes the request
      content, unless the connection is closed prematurely.

   Upon receiving an HTTP/1.1 (or later) request that has a method,
   target URI, and complete header section that contains a 100-continue
   expectation and an indication that request content will follow, an
   origin server MUST send either:

   *  an immediate response with a final status code, if that status can
      be determined by examining just the method, target URI, and header
      fields, or

   *  an immediate 100 (Continue) response to encourage the client to
      send the request content.

   The origin server MUST NOT wait for the content before sending the
   100 (Continue) response.
-/

/-- What a server that has not closed still owes after the events `es`:
* the close after a response that ends the connection
  (`ServerEvent.closesAfter`; RFC 9112 9.6, 6.1, 9.3), whether or not the
  client closed the connection meanwhile;
* an immediate 100 (Continue) or final response to a request owed one
  (`ServerEvent.continueDue`, RFC 9110 10.1.1);
* a final response to a request it sent 100 (Continue) and has processed,
  unless the client closed the connection ("unless the connection is closed
  prematurely", RFC 9110 10.1.1). -/
def ServerEvent.owes (ch : Choices) (es : List ServerEvent) : Prop :=
  ServerEvent.close ∉ es ∧
  ((∃ i s c, ServerEvent.sendResponse i s c ∈ es ∧ ServerEvent.closesAfter ch es i s c) ∨
   (∃ i, ServerEvent.continueDue ch es i) ∨
   (∃ i c, ServerEvent.sendResponse i 100 c ∈ es ∧ ServerEvent.finishProcessing i ∈ es ∧
      ¬ ServerEvent.answered es i ∧ ServerEvent.peerClosed ∉ es))

/-- A server's run on one connection may stop after `es`: its events follow the
rules, and it owes nothing (`ServerEvent.owes`). -/
def ServerStopOk (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (es : List ServerEvent) : Prop :=
  ServerTraceOk ch persistent safe es ∧ ¬ ServerEvent.owes ch es

/- RFC 9112 §9.6, verbatim:

   A client that sends a "close" connection option MUST NOT send further
   requests on that connection (after the one containing the "close")
   and MUST close the connection after reading the final response
   message corresponding to this request.

   A client that receives a "close" connection option MUST cease sending
   requests on that connection and close the connection after reading
   the response message containing the "close" connection option; if
   additional pipelined requests had been sent on the connection, the
   client SHOULD NOT assume that they will be processed by the server.
-/

/-- What a client that has not closed still owes after the events `es`: the
close after its last event, a response after which `ClientTraceOk` makes
closing the next event: one the client closes after
(`responseClosesAfter`; RFC 9112 6.1, 9.3, 9.6), or the final response to the request
in which the client sent "close" (RFC 9112 9.6). -/
def ClientEvent.owes (ch : Choices) (es : List ClientEvent) : Prop :=
  ClientEvent.close ∉ es ∧
  ∃ pre m s v fs t, es = pre ++ [.recvResponse m s v fs t] ∧
    (responseClosesAfter ch s v fs t ∨
      ((∃ m', ClientEvent.sendRequest m' true ∈ pre) ∧ isInformational s = false ∧
        sends pre = finals pre + 1))

/-- A client's run on one connection may stop after `es`: its events follow the
rules, and it owes nothing (`ClientEvent.owes`). -/
def ClientStopOk (ch : Choices) (retry persistent : Bool) (es : List ClientEvent) : Prop :=
  ClientTraceOk ch retry persistent es ∧ ¬ ClientEvent.owes ch es

/-- RFC 9110 3.3: `agentOf earlier r` is the user agent the server takes request
`r` to come from, after the requests `earlier` on the same connection. Unless
the connection is secured and specific to one agent, that is a function of `r`
alone: no earlier request on the connection makes the server take `r` as coming
from the same agent. -/
def NoSharedAgentAssumed {Agent : Type} (secured agentSpecific : Bool)
    (agentOf : List Request → Request → Agent) : Prop :=
  ¬ (secured = true ∧ agentSpecific = true) →
    ∀ earlier r, agentOf earlier r = agentOf [] r

/- RFC 9110 §9.2.2, verbatim:

   A request method is considered "idempotent" if the intended effect on
   the server of multiple identical requests with that method is the
   same as the effect for a single such request.  Of the request methods
   defined by this specification, PUT, DELETE, and safe request methods
   are idempotent.
-/

/-- Idempotent methods (RFC 9110 9.2.2):

    A request method is considered "idempotent" if the intended effect on
    the server of multiple identical requests with that method is the
    same as the effect for a single such request.  Of the request methods
    defined by this specification, PUT, DELETE, and safe request methods
    are idempotent.

Methods defined elsewhere: the caller says (`other`). POST and CONNECT are
defined by RFC 9110 and are not idempotent. -/
def idempotentMethodKnown (other : Bytes → Bool) (m : Bytes) : Bool :=
  if safeMethodKnown (fun _ => false) m || m == str "PUT" || m == str "DELETE" then true
  else if m == str "POST" || m == str "CONNECT" then false
  else other m

/- RFC 9110 §9.2.2, verbatim:

   A client SHOULD NOT automatically retry a request with a non-
   idempotent method unless it has some means to know that the request
   semantics are actually idempotent, regardless of the method, or some
   means to detect that the original request was never applied.
-/

/-- RFC 9110 9.2.2, the condition for an automatic retry of request number `i`
with method `m`:

    A client SHOULD NOT automatically retry a request with a non-
    idempotent method unless it has some means to know that the request
    semantics are actually idempotent, regardless of the method, or some
    means to detect that the original request was never applied.

`other`: the idempotent methods defined outside RFC 9110; `semanticsIdempotent
i`: the client knows request `i`'s semantics are idempotent; `neverApplied i`:
the client knows request `i` was never applied. -/
def AutoRetryAllowed (other : Bytes → Bool) (semanticsIdempotent neverApplied : Nat → Prop)
    (i : Nat) (m : Bytes) : Prop :=
  idempotentMethodKnown other m = true ∨ semanticsIdempotent i ∨ neverApplied i

/-- The methods of the requests sent on a connection, in the order sent. -/
def sentMethods (es : List ClientEvent) : List Bytes :=
  es.filterMap (fun e => match e with | .sendRequest m _ => some m | _ => none)

/- RFC 9112 §9.3.2, verbatim:

   A client that supports persistent connections MAY "pipeline" its
   requests (i.e., send multiple requests without waiting for each
   response).  A server MAY process a sequence of pipelined requests in
   parallel if they all have safe methods (Section 9.2.1 of [HTTP]), but
   it MUST send the corresponding responses in the same order that the
   requests were received.
-/

/-- The client sent a request while another was outstanding: it pipelined
(RFC 9112 9.3.2: "send multiple requests without waiting for each
response"). -/
def pipelinedOn (es : List ClientEvent) : Prop :=
  ∃ pre m c post, es = pre ++ ClientEvent.sendRequest m c :: post ∧ outstandingMethods pre ≠ []

/- RFC 9112 §9.2, verbatim:

   HTTP/1.1 does not include a request identifier for associating a
   given request message with its corresponding one or more response
   messages.  Hence, it relies on the order of response arrival to
   correspond exactly to the order in which requests are made on the
   same connection.  More than one response message per request only
   occurs when one or more informational responses (1xx; see
   Section 15.2 of [HTTP]) precede a final response to the same request.

   A client that has more than one outstanding request on a connection
   MUST maintain a list of outstanding requests in the order sent and
   MUST associate each received response message on that connection to
   the first outstanding request that has not yet received a final (non-
   1xx) response.

   If a client receives data on a connection that doesn't have
   outstanding requests, the client MUST NOT consider that data to be a
   valid response; the client SHOULD close the connection, since message
   delimitation is now ambiguous, unless the data consists only of one
   or more CRLF (which can be discarded per Section 2.2).
-/

/- RFC 9112 §9.3.1, verbatim:

   Connections can be closed at any time, with or without intention.
   Implementations ought to anticipate the need to recover from
   asynchronous close events.  The conditions under which a client can
   automatically retry a sequence of outstanding requests are defined in
   Section 9.2.2 of [HTTP].
-/

/- RFC 9112 §9.3.2, verbatim:

   A client that pipelines requests SHOULD retry unanswered requests if
   the connection closes before it receives all of the corresponding
   responses.  When retrying pipelined requests after a failed
   connection (a connection not explicitly closed by the server in its
   last complete response), a client MUST NOT pipeline immediately after
   connection establishment, since the first remaining request in the
   prior pipeline might have caused an error response that can be lost
   again if multiple requests are sent on a prematurely closed
   connection (see the TCP reset problem described in Section 9.6).
-/

/- RFC 9110 §9.2.2, verbatim:

   Idempotent methods are distinguished because the request can be
   repeated automatically if a communication failure occurs before the
   client is able to read the server's response.  For example, if a
   client sends a PUT request and the underlying connection is closed
   before any response is received, then the client can establish a new
   connection and retry the idempotent request.  It knows that repeating
   the request will have the same intended effect, even if the original
   request succeeded, though the response might differ.

   A client SHOULD NOT automatically retry a request with a non-
   idempotent method unless it has some means to know that the request
   semantics are actually idempotent, regardless of the method, or some
   means to detect that the original request was never applied.

   For example, a user agent can repeat a POST request automatically if
   it knows (through design or configuration) that the request is safe
   for that resource.  Likewise, a user agent designed specifically to
   operate on a version control repository might be able to recover from
   partial failure conditions by checking the target resource
   revision(s) after a failed connection, reverting or fixing any
   changes that were partially applied, and then automatically retrying
   the requests that failed.

   Some clients take a riskier approach and attempt to guess when an
   automatic retry is possible.  For example, a client might
   automatically retry a POST request if the underlying transport
   connection closed before any part of a response is received,
   particularly if an idle persistent connection was used.

   A proxy MUST NOT automatically retry non-idempotent requests.  A
   client SHOULD NOT automatically retry a failed automatic retry.
-/

/-- RFC 9112 9.3.2, the retry of a pipeline over the next connection `next`:

    A client that pipelines requests SHOULD retry unanswered requests if
    the connection closes before it receives all of the corresponding
    responses.

The unanswered requests of `first` are the ones after its final responses, in
the order sent (RFC 9112 9.2). `retry i`: request `i` (0-based, on `first`)
is one the client retries: those with `AutoRetryAllowed` (RFC 9110 9.2.2 above,
and RFC 9112 9.3.1: "The conditions under which a client can automatically
retry a sequence of outstanding requests are defined in Section 9.2.2 of
[HTTP]"). The retried requests open `next`, in their original order; RFC 9112
9.3.2's "MUST NOT pipeline immediately after connection establishment" on
`next` is `ClientTraceOk` with `retry = true`. -/
def PipelineRetryRecommended (retry : Nat → Prop) (first next : List ClientEvent) : Prop :=
  pipelinedOn first → ClientEvent.close ∈ first → finals first < sends first →
    ∃ chosen : List Nat,
      (∀ i, i ∈ chosen ↔ (finals first ≤ i ∧ i < sends first ∧ retry i)) ∧
      chosen.Pairwise (· < ·) ∧
      (chosen.filterMap (fun i => (sentMethods first)[i]?)) <+: sentMethods next

/- RFC 9110 §9.2.2, verbatim:

   Idempotent methods are distinguished because the request can be
   repeated automatically if a communication failure occurs before the
   client is able to read the server's response.  For example, if a
   client sends a PUT request and the underlying connection is closed
   before any response is received, then the client can establish a new
   connection and retry the idempotent request.  It knows that repeating
   the request will have the same intended effect, even if the original
   request succeeded, though the response might differ.

   A client SHOULD NOT automatically retry a request with a non-
   idempotent method unless it has some means to know that the request
   semantics are actually idempotent, regardless of the method, or some
   means to detect that the original request was never applied.

   Some clients take a riskier approach and attempt to guess when an
   automatic retry is possible.  For example, a client might
   automatically retry a POST request if the underlying transport
   connection closed before any part of a response is received,
   particularly if an idle persistent connection was used.

   A proxy MUST NOT automatically retry non-idempotent requests.  A
   client SHOULD NOT automatically retry a failed automatic retry.
-/

/-- Retries respect RFC 9110 9.2.2: every request chosen for retry may be
retried automatically. -/
def RetryChoiceOk (other : Bytes → Bool) (semanticsIdempotent neverApplied : Nat → Prop)
    (retry : Nat → Prop) (first : List ClientEvent) : Prop :=
  ∀ i m, retry i → (sentMethods first)[i]? = some m →
    AutoRetryAllowed other semanticsIdempotent neverApplied i m

/- RFC 9112 §6.3, verbatim:

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.
-/

/- RFC 9110 §10.1.1, verbatim:

   A server that receives an Expect field value containing a member
   other than 100-continue MAY respond with a 417 (Expectation Failed)
   status code to indicate that the unexpected expectation cannot be
   met.

   Requirements for clients:

   *  A client MUST NOT generate a 100-continue expectation in a request
      that does not include content.

   *  A client that will wait for a 100 (Continue) response before
      sending the request content MUST send an Expect header field
      containing a 100-continue expectation.

   *  A client that sends a 100-continue expectation is not required to
      wait for any specific length of time; such a client MAY proceed to
      send the content even if it has not yet received a response.
      Furthermore, since 100 (Continue) responses cannot be sent through
      an HTTP/1.0 intermediary, such a client SHOULD NOT wait for an
      indefinite period before sending the content.

   *  A client that receives a 417 (Expectation Failed) status code in
      response to a request containing a 100-continue expectation SHOULD
      repeat that request without a 100-continue expectation, since the
      417 response merely indicates that the response chain does not
      support expectations (e.g., it passes through an HTTP/1.0 server).
-/

/-- RFC 9110 10.1.1, the repeat after a 417:

    *  A client that receives a 417 (Expectation Failed) status code in
       response to a request containing a 100-continue expectation SHOULD
       repeat that request without a 100-continue expectation

`again` is `original` without the 100-continue expectation: the same method,
target, content, codings, trailers and host, and the same header fields apart
from Expect, with no 100-continue. -/
def RepeatWithoutExpect (original : Request) (response : Response) (again : Request) : Prop :=
  hasExpect100 original.headers ∧ response.status = 417 ∧ ¬ hasExpect100 again.headers ∧
  again.method = original.method ∧ again.target = original.target ∧
  again.content = original.content ∧ again.codings = original.codings ∧
  again.trailers = original.trailers ∧ again.hostInfo = original.hostInfo ∧
  (again.headers.filter (fun f => !ciEq f.name (str "Expect"))) =
    original.headers.filter (fun f => !ciEq f.name (str "Expect"))

/-! ## A length-delimited body that stops short (RFC 9112 6.3 item 6) -/

/-- What a recipient sees and does while it reads a message body whose
length a valid Content-Length gives. -/
inductive LengthBodyEvent where
  /-- the head declared a body of `n` octets (Content-Length, no
  Transfer-Encoding) -/
  | declared (n : Nat)
  /-- received `n` octets of the body -/
  | octets (n : Nat)
  /-- the sender closed the connection -/
  | senderClosed
  /-- the recipient timed out waiting for more of the body -/
  | timedOut
  /-- the recipient took the message as complete -/
  | complete
  /-- the recipient recorded the message as incomplete -/
  | incomplete
  /-- the recipient closed the connection -/
  | close
deriving DecidableEq, Repr

/-- Body octets received after the declaration. -/
def LengthBodyEvent.received (es : List LengthBodyEvent) : Nat :=
  (es.map (fun e => match e with | .octets n => n | _ => 0)).sum

/- RFC 9112 §6.3, verbatim:

   6.  If a valid Content-Length header field is present without
       Transfer-Encoding, its decimal value defines the expected message
       body length in octets.  If the sender closes the connection or
       the recipient times out before the indicated number of octets are
       received, the recipient MUST consider the message to be
       incomplete and close the connection.
-/

/-- RFC 9112 6.3 item 6:

    6.  If a valid Content-Length header field is present without
        Transfer-Encoding, its decimal value defines the expected message
        body length in octets.  If the sender closes the connection or
        the recipient times out before the indicated number of octets are
        received, the recipient MUST consider the message to be
        incomplete and close the connection.

Over the events of one message, starting with `declared n`: the message is
complete only when `n` octets have been received. Once the sender has closed
or the recipient has timed out before `n` octets were received, the recipient
does nothing but record the message as incomplete and then close the
connection: the next event is `incomplete`, and the one after it `close`.
Prefixes may end at any point. -/
def LengthBodyTraceOk (n : Nat) (es : List LengthBodyEvent) : Prop :=
  es.head? = some (.declared n) ∧
  ∀ pre e post, es = pre ++ e :: post →
    (e = .complete → LengthBodyEvent.received pre = n) ∧
    (∀ q x r, pre = q ++ x :: r → (x = .senderClosed ∨ x = .timedOut) →
      LengthBodyEvent.complete ∉ q → LengthBodyEvent.received q < n →
      (r = [] → e = .incomplete) ∧ (r ≠ [] → r = [.incomplete] ∧ e = .close))

/-- What a recipient reading a length-delimited body still owes after `es`:
the sender closed or the recipient timed out before the declared octets were
received, and the recipient has not yet recorded the message as incomplete
and closed (RFC 9112 6.3 item 6: it "MUST consider the message to be
incomplete and close the connection"). -/
def LengthBodyEvent.owes (n : Nat) (es : List LengthBodyEvent) : Prop :=
  ∃ q x r, es = q ++ x :: r ∧ (x = .senderClosed ∨ x = .timedOut) ∧
    LengthBodyEvent.complete ∉ q ∧ LengthBodyEvent.received q < n ∧
    (r = [] ∨ r = [.incomplete])

/-- A recipient's reading of a length-delimited body may stop after `es`: the
events follow the rule, and it owes nothing (`LengthBodyEvent.owes`). -/
def LengthBodyStopOk (n : Nat) (es : List LengthBodyEvent) : Prop :=
  LengthBodyTraceOk n es ∧ ¬ LengthBodyEvent.owes n es

/-- RFC 9110 9.2.1: external extension metadata cannot make POST safe. -/
theorem post_is_not_safe (other : Bytes → Bool) :
    safeMethodKnown other (str "POST") = false := by
  simp [safeMethodKnown, str, chr]

/-- RFC 9112 9.6: a closed connection cannot carry another request. -/
theorem client_close_is_terminal :
    ¬ ClientTraceOk strictChoices false true [.close, .sendRequest (str "GET") false] := by
  intro h
  exact (h [.close] (.sendRequest (str "GET") false) [] rfl).1 (by simp)

/-- RFC 9110 7.8: HTTP messages cannot follow a protocol switch. -/
theorem client_switch_is_terminal :
    ¬ ClientTraceOk strictChoices false true [.sendRequest (str "GET") false,
      .recvResponse (str "GET") 101 http11 [] false, .sendRequest (str "GET") false] := by
  intro h
  have step := h [.sendRequest (str "GET") false, .recvResponse (str "GET") 101 http11 [] false]
    (.sendRequest (str "GET") false) [] rfl
  have switched := step.2.1 ⟨str "GET", 101, http11, [], false, by simp, Or.inl rfl⟩
  cases switched

/-- RFC 9112 9.2: a server response requires a received request. -/
theorem server_response_requires_request :
    ¬ ServerTraceOk strictChoices true (fun _ => false) [.sendResponse 0 200 false] := by
  intro h
  have step := (h [] (.sendResponse 0 200 false) [] rfl).2.2.1 0 200 false rfl
  rcases step.1 with ⟨m, v, fs, hm⟩
  simp at hm

end Http1Spec
