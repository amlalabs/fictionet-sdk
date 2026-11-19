import Http1Reference.Obligations

/-!
# HTTP/1.1 exchanges against the RFC 9112 reference decoder

An `Exchange` is one HTTP/1.1 connection as captured inside TLS: the
application data the client sent and the application data the server sent,
each in order, and how the server's side ended.

The client's octets are read by the strict server decoder (`serverConfig`),
request by request. The server's octets are read by the strict client decoder
(`clientConfig`), response by response, each with the method and fields of the
request it answers (RFC 9112 9.3). Interim 1xx responses other than 101
precede the final response to the same request (RFC 9110 15.2).

The decoders are the reference codec of `Http1Reference`, whose reports are
proved to be the ones the spec allows (`ResponseReportOk`, `RequestReportOk`;
`ref_codec`). `responseStep_sound`, `responseEnd_sound` and
`requestStep_sound` below state that link for the reports this check reads.
-/

namespace Http1Trace
open Http1Spec Http1Spec.Interface Http1Spec.Ref

set_option autoImplicit false

/-- One HTTP/1.1 connection: the octets each side sent, and how the server's
side ended. Over TLS, `closed` is a close after a close_notify alert, and
`closedWithError` a transport close without one (RFC 9112 8, 9.8). -/
structure Exchange where
  client : Bytes
  server : Bytes
  serverEnd : ConnEnd

/-- The strict server decoder's report on the client's octets, from the first
octet of a request. -/
def requestReport (p : Bytes) : Report := requestOpen serverConfig p

/-- The strict client decoder's report on the server's octets, from the first
octet of a response to a request with method `method`. -/
def responseReport (method p : Bytes) : Report := responseOpen clientConfig method p

def isContent : Event → Bool
  | .content _ => true
  | _ => false

def isEndBody : Event → Bool
  | .endBody _ => true
  | _ => false

/-- The events after a head are a whole body of this kind (RFC 9112 6.3, 7.1):
none for a head-only kind; content and its end for a framed body; content only
for a body delimited by the close, which a clean close ends (RFC 9112 6.3
item 8, 8, 9.8). -/
def BodyDone (kind : BodyKind) (evs : List Event) (cleanClose : Bool) : Bool :=
  if headOnly kind then evs.isEmpty
  else if toClose kind then cleanClose && evs.all isContent
  else (evs.getLast?.map isEndBody).getD false && evs.dropLast.all isContent

/-- A request as its responses are read with it (RFC 9112 6.3 item 1, 9.3). -/
structure Sent where
  method : Bytes
  fields : List Field
deriving DecidableEq, Repr

/-- An event, with content projected to its length. -/
inductive Summary where
  | requestHead (method : Bytes) (kind : BodyKind)
  | rejectedRequest (kind : BodyKind) (e : RequestError)
  | rejectedHead (e : RequestError)
  | unsafeRequest
  | responseHead (status : Nat) (kind : BodyKind)
  | rejectedResponse (framing : Option FramingError)
  | content (length : Nat)
  | endBody (trailers : Nat)
  | brokenBody (e : RequestError)
  | unsafeTrailers
deriving DecidableEq, Repr

def summary : Event → Summary
  | .requestHead r kind => .requestHead r.method kind
  | .rejectedRequest _ kind e => .rejectedRequest kind e
  | .rejectedHead e _ => .rejectedHead e
  | .unsafeRequest _ => .unsafeRequest
  | .responseHead r kind => .responseHead r.status kind
  | .rejectedResponse f => .rejectedResponse f
  | .content d => .content d.length
  | .endBody ts => .endBody ts.length
  | .brokenBody e => .brokenBody e
  | .unsafeTrailers => .unsafeTrailers

/-- Where a report stopped, with the octets after it projected to their count. -/
inductive Stop where
  | waiting
  | next (remaining : Nat)
  | tunnel (remaining : Nat)
  | switched (remaining : Nat)
  | close
deriving DecidableEq, Repr

def stopOf : Option After → Stop
  | none => .waiting
  | some (.next r) => .next r.length
  | some (.tunnel r) => .tunnel r.length
  | some (.switched r) => .switched r.length
  | some .close => .close

/-- The first place a capture leaves the spec, with the decoder's report there. -/
inductive Failure where
  /-- the client's request `index` is not a whole valid request -/
  | request (index : Nat) (events : List Summary) (stop : Stop)
  /-- response `index` to request `request` is not a whole valid response -/
  | response (request index : Nat) (events : List Summary) (stop : Stop)
  /-- the server ended the connection with a final response before answering
  request `request` -/
  | unanswered (request : Nat)
  /-- octets after the response to the last request -/
  | trailing (length : Nat)
deriving DecidableEq, Repr

def requestFailure (i : Nat) (rep : Report) : Failure :=
  .request i (rep.events.map summary) (stopOf rep.stop)

def responseFailure (i j : Nat) (rep : Report) : Failure :=
  .response i j (rep.events.map summary) (stopOf rep.stop)

/-- Read the client's octets as whole requests, each followed by the next.
Every step reads at least one octet, so `fuel` above the length suffices. -/
def splitRequests : Nat → Nat → Bytes → Except Failure (List Sent)
  | _, _, [] => .ok []
  | 0, i, p => .error (requestFailure i (requestReport p))
  | n + 1, i, p =>
    let rep := requestReport p
    match rep.events, rep.stop with
    | .requestHead r kind :: evs, some (.next rest) =>
      if BodyDone kind evs true && decide (rest.length < p.length) then
        (splitRequests n (i + 1) rest).map (⟨r.method, r.headers⟩ :: ·)
      else .error (requestFailure i rep)
    | _, _ => .error (requestFailure i rep)

/-- Read the server's octets as the responses to `sent`, in order. Request
`i` is being answered; `j` responses to it were interim. -/
def readResponses (conn : ConnEnd) : Nat → List Sent → Nat → Nat → Bytes → Option Failure
  | _, [], _, _, [] => none
  | _, [], _, _, p => some (.trailing p.length)
  | 0, _ :: _, i, j, p => some (responseFailure i j (responseReport [] p))
  | n + 1, s :: rest, i, j, p =>
    let rep := responseReport s.method p
    match rep.events, rep.stop with
    | .responseHead r kind :: evs, some (.next more) =>
      if BodyDone kind evs true && decide (more.length < p.length) then
        if isInformational r.status && r.status != 101 then
          readResponses conn n (s :: rest) i (j + 1) more
        else readResponses conn n rest (i + 1) 0 more
      else some (responseFailure i j rep)
    -- The response ends the connection (RFC 9112 9.3, 9.6).
    | .responseHead r kind :: evs, some .close =>
      if BodyDone kind evs (conn == .closed) && !isInformational r.status then
        if rest.isEmpty then none else some (.unanswered (i + 1))
      else some (responseFailure i j rep)
    -- The stream ended while the decoder still read: a body delimited by
    -- the close ends here (RFC 9112 6.3 item 8).
    | .responseHead r kind :: evs, none =>
      if conn != .open && toClose kind && BodyDone kind evs (conn == .closed) &&
          !isInformational r.status then
        if rest.isEmpty then none else some (.unanswered (i + 1))
      else some (responseFailure i j rep)
    | _, _ => some (responseFailure i j rep)

/-- The first place the exchange leaves the spec, if any. -/
def failure (e : Exchange) : Option Failure :=
  match splitRequests (e.client.length + 1) 0 e.client with
  | .error f => some f
  | .ok sent => readResponses e.serverEnd (e.server.length + sent.length + 1) sent 0 0 e.server

/-- Every request is whole and valid for the strict server decoder, and every
response is whole and valid for the strict client decoder, answering the
requests in order, with nothing after the last. -/
def Conforms (e : Exchange) : Prop := failure e = none

instance (e : Exchange) : Decidable (Conforms e) :=
  inferInstanceAs (Decidable (failure e = none))

/-! ## The reports read here are the spec's -/

theorem requestStep_sound (p rest : Bytes) (h : (requestReport p).stop = some (.next rest)) :
    ∀ conn, RequestReportOk serverConfig p conn (requestReport p) := by
  have ok := requestOpen_ok serverConfig serverConfig_ok.serverConfig p
  unfold requestReport at h ⊢
  rw [h] at ok
  exact ok

theorem responseStep_sound (method : Bytes) (requestFields : List Field) (p more : Bytes)
    (h : (responseReport method p).stop = some (.next more)) :
    ∀ conn, ResponseReportOk clientConfig method requestFields p conn (responseReport method p) := by
  have ok := responseOpen_ok_readTo clientConfig clientConfig_ok.strictClient method requestFields p
  unfold responseReport at h ⊢
  rw [h] at ok
  exact ok

theorem responseEnd_sound (method : Bytes) (requestFields : List Field) (p : Bytes)
    (conn : ConnEnd) (hc : conn ≠ .open) (h : (responseReport method p).stop = none) :
    ResponseReportOk clientConfig method requestFields p conn (responseEnd clientConfig method p) :=
  responseEnd_ok clientConfig clientConfig_ok.strictClient method requestFields p conn hc h

end Http1Trace
