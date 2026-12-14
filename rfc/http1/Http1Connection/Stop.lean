import Http1Connection.Server

namespace Http1Spec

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
