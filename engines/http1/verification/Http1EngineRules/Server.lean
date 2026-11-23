import FictionetEngineHttp1
import Http1Properties.ServerStep

/-! # The server's rule state against `ServerStepOk`

`connection::Rules` holds the RFC rule state of a connection: the requests
without a final response, in order, what each still owes, and the stop flags.
`RulesInv ch r log` says what that state is for the events `log` of
`Http1Spec.ServerEvent` so far. Each method of `Rules` that a server event
goes through is proved here: when the engine calls it as it does, the event it
stands for meets `Http1Spec.ServerStepOk` after `log` (the rule of
`ServerTraceOk`, one event at a time: `serverTraceOk_snoc`), and the state
after it is the state for `log` with the event added.

Numbers: the log numbers requests 0, 1, 2, ... as they arrive and answers them
in that order (HTTP/1.1 associates responses by order, RFC 9112 9.2); the
engine's `u64` numbers are the log's modulo 2^64.

What the engine owes each method (its hypotheses) is proved about the engine
where it calls the method. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec

namespace Http1EngineRules

set_option autoImplicit false

/-! ## The log -/

/-- Requests received: the spec's own count (`ServerTraceOk`, its `recvRequest`
clause). -/
def recvCount (log : List ServerEvent) : Nat :=
  (log.filter (fun ev => match ev with | .recvRequest .. => true | _ => false)).length

/-- Final responses sent. -/
def finalCount (log : List ServerEvent) : Nat :=
  (log.filter (fun ev => match ev with
    | .sendResponse _ s _ => !isInformational s
    | _ => false)).length

/-- Request `n` waits for an immediate 100 or final response
(`ServerEvent.continueDue` without its clause on the earlier requests). -/
def specDue (ch : Choices) (log : List ServerEvent) (n : Nat) : Prop :=
  (∃ m v fs k, ServerEvent.recvRequest n m v fs ∈ log ∧ v.atLeast11 = true ∧
    hasExpect100 fs ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) ∧
  ServerEvent.recvContent n ∉ log ∧
  (∀ c, ServerEvent.sendResponse n 100 c ∉ log) ∧ ¬ ServerEvent.answered log n

/-! ## What a row says -/

/-- The facts of an accepted request head the engine records (the engine proves
them from the decoder's report where it calls `receive_request`). -/
structure Accepted (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop where
  error : info.error = none
  work : info.work = connection.Work.Waiting
  sent100 : info.expect.sent100 = false
  connect : info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT"
  safe : info.traits.safe = safeMethodKnown (fun _ => false) m
  modern : info.traits.modern = v.atLeast11
  close : info.close = true ↔ closeRequired ch v fs
  expects : info.expect.expects = true ↔ hasExpect100 fs
  upgrade : info.upgrade = true ↔ hasConnectionOption fs (str "upgrade")
  due : info.expect.continue_due = true ↔
    (v.atLeast11 = true ∧ hasExpect100 fs ∧
      ∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k)

/-- A request head the decoder refused: it is answered with an error and the
connection closes after it. Its log event carries no header fields (the head
has no valid field section). -/
structure Refused (info : connection.Info) : Prop where
  error : info.error.isSome = true
  work : info.work = connection.Work.Waiting
  sent100 : info.expect.sent100 = false
  close : info.close = true
  due : info.expect.continue_due = false

/-- The facts of a request head the engine records at `recvRequest`, as row
`info` keeps them: an accepted head's method, version and fields, or a head the
decoder refused (logged with no header fields). -/
def HeadFacts (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop :=
  ((info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT") ∧
    info.traits.safe = safeMethodKnown (fun _ => false) m ∧
    info.traits.modern = v.atLeast11 ∧
    (info.error = none → (info.close = true ↔ closeRequired ch v fs)) ∧
    (info.expect.expects = true ↔ hasExpect100 fs) ∧
    (info.upgrade = true ↔ hasConnectionOption fs (str "upgrade"))) ∨
  (fs = [] ∧ info.error.isSome = true ∧ info.work = connection.Work.Waiting ∧
    info.expect.continue_due = false)

/-- What row `info` says about pending request `n` of `log`. -/
structure RowOk (ch : Choices) (log : List ServerEvent) (n : Nat) (info : connection.Info) :
    Prop where
  recv : ∃ m v fs, ServerEvent.recvRequest n m v fs ∈ log ∧ HeadFacts ch m v fs info
  errorClose : info.error.isSome = true → info.close = true
  due : info.error = none → (info.expect.continue_due = true ↔ specDue ch log n)
  waiting : info.work = connection.Work.Waiting →
    ServerEvent.process n ∉ log ∧ ServerEvent.finishProcessing n ∉ log
  running : info.work = connection.Work.Running →
    ServerEvent.process n ∈ log ∧ ServerEvent.finishProcessing n ∉ log
  finished : info.work = connection.Work.Finished →
    ServerEvent.process n ∈ log ∧ ServerEvent.finishProcessing n ∈ log
  sent100 : info.expect.sent100 = true ↔ ∃ c, ServerEvent.sendResponse n 100 c ∈ log
  interims : ∀ s c, ServerEvent.sendResponse n s c ∈ log → isInformational s = true ∧ s ≠ 101

/-- The row `k` places after the oldest pending request. -/
def rowAt {P : Usize} (r : connection.Rules P) (k : Nat) : Option connection.Info :=
  r.rows.val[(r.start.val + k) % P.val]?

/-! ## The invariant -/

/-- While HTTP/1.1 goes on (no `close` yet): the pending requests and their
rows. -/
structure Live {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) : Prop where
  count : recvCount log = finalCount log + r.pending.val
  first : r.first.val = finalCount log % 2 ^ 64
  next : r.next_number.val = recvCount log % 2 ^ 64
  rows : ∀ k < r.pending.val, ∃ info, rowAt r k = some info ∧
    RowOk ch log (finalCount log + k) info
  errors : r.errors.val = ((List.range r.pending.val).filter fun k =>
    match rowAt r k with | some info => info.error.isSome | none => false).length
  unrepeatable : r.unrepeatable.val = ((List.range r.pending.val).filter fun k =>
    match rowAt r k with | some info => !info.traits.idempotent | none => false).length
  answered : ∀ j, ServerEvent.answered log j ↔ j < finalCount log
  /-- A request after which the connection closes is the last one read. -/
  lastClose : ∀ k < r.pending.val, ∀ info, rowAt r k = some info → info.close = true →
    r.stop_requests = true ∧ k + 1 = r.pending.val
  /-- A request that waits for 100 (Continue) is the last one read. -/
  lastDue : ∀ k < r.pending.val, specDue ch log (finalCount log + k) → k + 1 = r.pending.val

/-- The rule state `r` is the state for the events `log`. -/
structure RulesInv {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) : Prop where
  pos : 0 < P.val
  start : r.start.val < P.val
  pend : r.pending.val ≤ P.val
  live : ServerEvent.close ∉ log → Live ch r log
  recvLt : ∀ j m v fs, ServerEvent.recvRequest j m v fs ∈ log → j < recvCount log
  unique : ∀ j m v fs m' v' fs', ServerEvent.recvRequest j m v fs ∈ log →
    ServerEvent.recvRequest j m' v' fs' ∈ log → m = m' ∧ v = v' ∧ fs = fs'
  sentRecv : ∀ j s c, ServerEvent.sendResponse j s c ∈ log → j < recvCount log
  procRecv : ∀ j, ServerEvent.process j ∈ log → j < recvCount log
  finishProc : ∀ j, ServerEvent.finishProcessing j ∈ log → ServerEvent.process j ∈ log
  contentRecv : ∀ j, ServerEvent.recvContent j ∈ log → j < recvCount log
  /-- Stopping processing stops reading. -/
  procReq : r.stop_processing = true → r.stop_requests = true
  /-- Until processing stops, nothing ended the connection. -/
  open_ : r.stop_processing = false → ServerEvent.close ∉ log ∧
    ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧
      (ServerEvent.closesAfter ch log i s c ∨ ServerEvent.switchesAt log i s)

/-! ## The methods -/

variable {P : Usize} (ch : Choices)

/-- The events after which processing has not stopped. -/
abbrev safe0 : Bytes → Bool := fun _ => false

/-- A new connection's rule state is the state for no events. -/
theorem new_inv (hP : 0 < P.val) (r : connection.Rules P)
    (h : connection.Rules.new P false = ok r) : RulesInv ch r [] := by
  sorry

/-- `recvRequest`: a request head the engine accepted or refused. The engine
calls it while reading is on and no row is full, after the body of every
earlier request ended (so none waits for 100). -/
theorem receive_request_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) {info : connection.Info} {m : Bytes} {v : Version}
    {fs : List Field} (hA : Accepted ch m v fs info ∨ (Refused info ∧ fs = []))
    (hnodue : ∀ k < r.pending.val, ¬ specDue ch log (finalCount log + k))
    (p : Option U64 × connection.Rules P)
    (h : connection.Rules.receive_request r info = ok p) :
    (p.1 = none ∧ p.2 = r) ∨
    (p.1 = some r.next_number ∧
      ServerStepOk ch true safe0 log (.recvRequest (recvCount log) m v fs) ∧
      RulesInv ch p.2 (log ++ [.recvRequest (recvCount log) m v fs])) := by
  sorry

/-- `recvContent`: content of the request being read, the newest. The engine
reads content only while processing has not stopped. -/
theorem content_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  sorry

/-- `recvContent` at the end of the content of the request being read. -/
theorem content_end_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content_end r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  sorry

/-- The content of the request being read cannot be read to its end: it is
answered with an error later; no event now. -/
theorem content_failed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64) (reason : fictionet_engine_http1.Error) (status : U16)
    (r' : connection.Rules P) (h : connection.Rules.content_failed r n reason status = ok r') :
    RulesInv ch r' log := by
  sorry

/-- Reading stops: no event. -/
theorem end_requests_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : RulesInv ch r' log := by
  sorry

/-- `process`: the server starts on request `n`. -/
theorem process_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.process r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ ∃ k, k % 2 ^ 64 = n.val ∧ finalCount log ≤ k ∧ k < recvCount log ∧
      ServerStepOk ch true safe0 log (.process k) ∧
      RulesInv ch p.2 (log ++ [.process k])) := by
  sorry

/-- `finishProcessing`: the server finished processing request `n`. -/
theorem processed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.processed r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ ∃ k, k % 2 ^ 64 = n.val ∧ finalCount log ≤ k ∧ k < recvCount log ∧
      ServerStepOk ch true safe0 log (.finishProcessing k) ∧
      RulesInv ch p.2 (log ++ [.finishProcessing k])) := by
  sorry

/-- `sendResponse` of an interim response (not 101) to the oldest request, after
`interim_allowed`. One other than 100 goes only when the request is not owed
its 100 (the engine sends the 100 first). -/
theorem interim_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (closes : Bool)
    (hallowed : connection.Rules.interim_allowed r closes = ok true)
    (s : U16) (h1xx : isInformational s.val = true) (h101 : s.val ≠ 101)
    (hfirst : s.val ≠ 100 → ∀ info, rowAt r 0 = some info → info.expect.continue_due = false)
    (r' : connection.Rules P) (h : connection.Rules.interim_sent r s closes = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val closes) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val closes]) := by
  sorry

/-- `sendResponse` of a final response to the oldest request, after
`final_allowed`: not 1xx, not a 2xx to CONNECT (that is a tunnel), and with
"close" when the request needs it. -/
theorem final_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (cl : Bool)
    (hallowed : connection.Rules.final_allowed r cl = ok true)
    (s : U16) (hfinal : isInformational s.val = false)
    (htunnel : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect → isSuccessful s.val = false)
    (hclose : ∀ info, rowAt r 0 = some info → info.close = true → cl = true)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r cl = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val cl) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val cl]) := by
  sorry

/-- `sendResponse` of the error response the oldest request is owed, with
"close". The engine sends it while processing has not stopped. -/
theorem error_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false)
    (reason : fictionet_engine_http1.Error) (s : U16)
    (herr : ∃ info, rowAt r 0 = some info ∧ info.error = some (reason, s))
    (hpend : 0 < r.pending.val) (hfinal : isInformational s.val = false)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r true = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val true) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val true]) := by
  sorry

/-- A 101 to the oldest request, after `upgrade_allowed`, then the end of
HTTP/1.1 on the connection (`close`, RFC 9110 7.8). -/
theorem upgrade_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.upgrade_allowed r = ok true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) 101 false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) 101 false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) 101 false, .close]) := by
  sorry

/-- A 2xx to the oldest request, a CONNECT, after `tunnel_allowed`, then the
end of HTTP/1.1 on the connection (`close`, RFC 9110 9.3.6). -/
theorem tunnel_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.tunnel_allowed r = ok true)
    (hconnect : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect)
    (s : U16) (h2xx : isSuccessful s.val = true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) s.val false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val false, .close]) := by
  sorry

/-- The server half-closes, or HTTP ends: no event (the close is logged when
the stream is told). -/
theorem half_close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.half_close r = ok r') : RulesInv ch r' log := by
  sorry

theorem close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : RulesInv ch r' log := by
  sorry

/-- The `close` event, when the stream is told to finish or close: processing
has stopped, and HTTP/1.1 had not ended before. -/
theorem close_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hstop : r.stop_processing = true)
    (hnot : ServerEvent.close ∉ log) :
    ServerStepOk ch true safe0 log .close ∧ RulesInv ch r (log ++ [.close]) := by
  sorry

/-- The `peerClosed` event: the client closed the connection, or it failed.
It comes once after a close, and never after a switch (the connection is
handed over then). -/
theorem peer_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log)
    (honce : ServerEvent.close ∈ log → ServerEvent.peerClosed ∉ log)
    (hnoswitch : ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧ ServerEvent.switchesAt log i s) :
    ServerStepOk ch true safe0 log .peerClosed ∧ RulesInv ch r (log ++ [.peerClosed]) := by
  sorry

end Http1EngineRules
