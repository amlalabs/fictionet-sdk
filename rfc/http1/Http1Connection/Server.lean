import Http1Connection.Client

namespace Http1Spec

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


end Http1Spec
