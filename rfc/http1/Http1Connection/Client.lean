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


end Http1Spec
