import Http1ProtoSpec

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
| 9112 9.6 | A client sending close sends no further requests and closes after the final response. | `ClientTraceOk` |
| 9112 9.6 | A server receiving close closes after the corresponding final response and processes no further requests. | `ServerTraceOk` |
| 9112 9.6 | A server sending close closes after that response and processes no further requests. | `ResponseSendOk`, `ServerTraceOk` |
| 9112 9.6 | A client receiving close stops sending and closes after that response. | `responseEnds`, `ClientTraceOk`, `RecvResponse` |
| 9112 9.7 | HTTP over TLS is TLS application data. | `TlsTraceOk` |
| 9112 9.8 | Clients send a closure alert before closing; servers attempt a closure-alert exchange. | `TlsTraceOk` |
| 9110 2.4 | Interpret received elements, including extensions, by their defined semantics, unless experience or configuration establishes that the sender implements them incorrectly. | Every received element is interpreted by its definition, and the permitted sender-specific exception is never taken: `Framing`, `ReadBody`, `hasExpect100`, `persists`, `StatusTreatment`, `ServerAllowedUnder`, `ClientAllowedUnder`, `ClientTraceOk`, `ServerTraceOk`. The semantics of extensions come from their definitions, as parameters: `FieldDefs`, `understood`, the known status codes of `StatusTreatment`. |
| 9110 3.3 | Do not assume requests on one connection share a user agent unless the connection is secured and specific to that agent. | `ServerAllowedUnder` judges each request on its own octets, with no parameter for earlier requests; `ServerTraceOk` carries only order and closure across requests. The engine: `HttpSpec.exchange_of_request_alone`. |
| 9110 6.1 | Retain request knowledge while interpreting its response. | `FramingCtx`, `ClientAllowed`, `ClientTraceOk` |
| 9110 7.8 | With both Upgrade and Expect, send 100 before 101. | `ServerTraceOk` |
| 9110 15.2 | No 1xx to HTTP/1.0 clients; clients parse informational responses preceding a final response. | `ResponseSendOk`, `RecvResponse`, `ClientTraceOk`, `ServerTraceOk` |
-/

namespace Http1Spec

/-! ## HTTP over TLS actions (RFC 9112 9.7, 9.8)

TLS record cryptography belongs to TLS. These events state the HTTP layer's
obligations toward that layer, including closure independently of HTTP framing.
-/

/-- HTTP's actions on a TLS connection (RFC 9112 9.7, 9.8). An unexpected
transport failure is distinct from a local decision to close. -/
inductive TlsEvent where
  | handshakeComplete
  | sendHttpApplicationData (bytes : Bytes)
  | attemptClosureAlert
  | sendClosureAlert
  | receiveClosureAlert
  | close
  | transportFailure
deriving DecidableEq, Repr

/-- Every HTTP octet is sent as TLS application data after the handshake.
Clients send a closure alert before closing; servers at least attempt the
exchange. Neither waits for a peer alert as a prerequisite to local closure
(RFC 9112 9.7, 9.8). Prefixes may end while the connection remains open. -/
def TlsTraceOk (isClient : Bool) (es : List TlsEvent) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    TlsEvent.close ∉ pre ∧ TlsEvent.transportFailure ∉ pre ∧
    (∀ bs, e = .sendHttpApplicationData bs → .handshakeComplete ∈ pre ∧
      TlsEvent.sendClosureAlert ∉ pre) ∧
    (e = .close → if isClient then TlsEvent.sendClosureAlert ∈ pre
      else TlsEvent.attemptClosureAlert ∈ pre ∨ TlsEvent.sendClosureAlert ∈ pre)

/-! ## Connection rules (RFC 9112 Section 9) -/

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
  /-- the client closed the connection -/
  | close
deriving DecidableEq, Repr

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
  toClose = true ∨ ¬ persists ch version fields ∨
    (version = http10 ∧ countOf fields (str "Transfer-Encoding") > 0)

/-- Client connection rules, over every prefix `pre` followed by event `e`:
* RFC 9112 9.6: after sending "close", no further requests; RFC 9112 6.1, 9.3,
  9.6: after a response after which the connection does not persist
  (`responseEnds`, from the response's own version and fields), no further
  requests, and the client closes: "A client that receives a \"close\"
  connection option MUST cease sending requests on that connection and close
  the connection after reading the response message containing the \"close\""
  (9.6); "A client MAY send additional requests on a persistent connection until
  it sends or receives a \"close\" connection option or receives an HTTP/1.0
  response without a \"keep-alive\" connection option" (9.3).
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
      (responseEnds ch v fs t → post.head? = some .close ∨ post = [])) ∧
    (∀ m m' s v fs t, ClientEvent.sendRequest m true ∈ pre → e = .recvResponse m' s v fs t →
      isInformational s = false →
      sends pre = finals pre + 1 → post.head? = some .close ∨ post = [])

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
  /-- closed (or half-closed, RFC 9112 9.6) the connection -/
  | close
deriving DecidableEq, Repr

/-- Request `i` carried the "close" connection option. -/
def ServerEvent.reqCloses (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre ∧ hasConnectionOption fs (str "close")

/-- The server must close the connection after its final response to request
`i` (`closeRequired`): the request has both Content-Length and Transfer-Encoding
(RFC 9112 6.1: "the server MUST close the connection after responding to such a
request"), or is an HTTP/1.0 request with Transfer-Encoding (RFC 9112 6.1), or
the connection does not persist after it (RFC 9112 9.3, 9.6: the "close" option,
or HTTP/1.0 without an honored "keep-alive": "The connection will close after
the current response"). -/
def ServerEvent.reqMustClose (ch : Choices) (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre ∧ closeRequired ch v fs

/-- A response with status `s` to request `i` ends HTTP/1.1 on the connection:
101 switches to the protocol named in the response (RFC 9110 7.8, 15.2.2: the
server switches "immediately after the empty line that terminates the 101
response"), and a 2xx to CONNECT makes the connection a tunnel (RFC 9110 9.3.6;
RFC 9112 6.3 item 2). -/
def ServerEvent.switchesAt (pre : List ServerEvent) (i s : Nat) : Prop :=
  s = 101 ∨ (isSuccessful s = true ∧ ∃ v fs, ServerEvent.recvRequest i (str "CONNECT") v fs ∈ pre)

/-- Some request before `j` got a response that ended HTTP/1.1 on the connection. -/
def ServerEvent.switchedBefore (pre : List ServerEvent) (j : Nat) : Prop :=
  ∃ i s c, i < j ∧ ServerEvent.sendResponse i s c ∈ pre ∧ ServerEvent.switchesAt pre i s

/-- Safe methods: "Of the request methods defined by this specification, the
GET, HEAD, OPTIONS, and TRACE methods are defined to be safe" (RFC 9110 9.2.1);
methods defined elsewhere: the caller says. Methods are case-sensitive
(RFC 9110 9.1). -/
def safeMethodKnown (other : Bytes → Bool) (m : Bytes) : Bool :=
  if m == str "GET" || m == str "HEAD" || m == str "OPTIONS" || m == str "TRACE" then true
  else if m == str "POST" || m == str "PUT" || m == str "DELETE" || m == str "CONNECT" then false
  else other m

/-- Request `i` has had its final (non-1xx) response. -/
def ServerEvent.answered (pre : List ServerEvent) (i : Nat) : Prop :=
  ∃ s c, ServerEvent.sendResponse i s c ∈ pre ∧ isInformational s = false

/-- Request `i` was received with method `m`. -/
def ServerEvent.methodOf (pre : List ServerEvent) (i : Nat) (m : Bytes) : Prop :=
  ∃ v fs, ServerEvent.recvRequest i m v fs ∈ pre

/-- Processing still overlaps the next operation (RFC 9112 9.3.2). An earlier
response also establishes completion when no separate finish event was recorded. -/
def ServerEvent.processing (pre : List ServerEvent) (i : Nat) : Prop :=
  ServerEvent.process i ∈ pre ∧ ServerEvent.finishProcessing i ∉ pre ∧
    ¬ ServerEvent.answered pre i

/-- Server connection rules:
* RFC 9112 9.3.2: "A server MAY process a sequence of pipelined requests in
  parallel if they all have safe methods (Section 9.2.1 of [HTTP])": the server
  overlaps processing only when the concurrently processed requests have safe
  methods. Completing processing is distinct from transmitting a response.
* RFC 9112 9.3.2: responses go out in the order the requests were received: a
  response to request `i` only after final responses to all earlier requests.
* RFC 9112 9.6: after receiving "close", or sending "close", the server processes
  no further requests, and closes after the applicable response.
* RFC 9112 6.1, 9.3: the server closes after its final response to a request
  with both Content-Length and Transfer-Encoding, to an HTTP/1.0 request with
  Transfer-Encoding, and to a request after which the connection does not
  persist (`ServerEvent.reqMustClose`).
* RFC 9110 15.2: no 1xx response to an HTTP/1.0 request, and none to a request
  after its final response.
* RFC 9112 9.3: a server that does not support persistent connections sends
  "close" in every non-1xx response.
* RFC 9110 7.8, 9.3.6: after a 101 response, or a 2xx response to CONNECT, the
  bytes that follow on the connection are the new protocol or tunnel data, not
  HTTP/1.1 requests: after the switch, no further HTTP receive, processing or
  response events occur. Later pipelined requests may already have been read.
* RFC 9110 7.8: "If a server receives both an Upgrade and an Expect header field
  with the \"100-continue\" expectation, the server MUST send a 100 (Continue)
  response before sending a 101 (Switching Protocols) response." -/
def ServerTraceOk (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (es : List ServerEvent) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    -- RFC 9112 9.2, 9.6: one ordered request sequence on a live HTTP connection
    ServerEvent.close ∉ pre ∧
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
    (∀ i s c, e = .sendResponse i s c →
      (c = true ∨ (isInformational s = false ∧
        (ServerEvent.reqCloses pre i ∨ ServerEvent.reqMustClose ch pre i))) →
      post.head? = some .close ∨ post = [])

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
