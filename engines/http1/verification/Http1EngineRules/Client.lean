import FictionetEngineHttp1
import Http1Properties.ClientStep

/-! # The client's rule state against `ClientStepOk`

`ClientInv ch retry r log` says what the rule state `connection::Rules` is for
the events `log` of `Http1Spec.ClientEvent` so far: the outstanding requests in
the order sent (RFC 9112 9.2), what each was sent with, and the stop flags.
Each method of `Rules` a client event goes through is proved here: when the
engine calls it as it does, the event meets `Http1Spec.ClientStepOk` after
`log` (`ClientTraceOk` one event at a time: `clientTraceOk_snoc`), and the state
after it is the state for `log` with the event added.

A response is logged with the method of the first outstanding request
(`outstandingMethods`): that is the association RFC 9112 9.2 requires; the
engine frames the response by that request's method (`asked`), which a row
ties to the method sent.

The engine is a persistent client (`persistent = true`); `retry` is the
connection's `failed_pipeline` (RFC 9112 9.3.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec

namespace Http1EngineRules

set_option autoImplicit false

/-- How a request's method frames its response (`asked`). -/
def AskedOf (m : Bytes) (a : fictionet_proto_http1.http1.head.Asked) : Prop :=
  (a = fictionet_proto_http1.http1.head.Asked.Head ↔ m = str "HEAD") ∧
  (a = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT")

/-- What row `info` says about an outstanding request sent with method `m`. -/
structure ClientRow (m : Bytes) (info : connection.Info) : Prop where
  asked : AskedOf m info.asked
  idempotent : info.traits.idempotent = idempotentMethodKnown (fun _ => false) m

/-- The row `k` places after the oldest outstanding request. -/
def crowAt {P : Usize} (r : connection.Rules P) (k : Nat) : Option connection.Info :=
  r.rows.val[(r.start.val + k) % P.val]?

/-- A response that hands the connection over (RFC 9110 7.8, 9.3.6). -/
def ClientEvent.switches : ClientEvent → Prop
  | .recvResponse m s _ _ _ => s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true)
  | _ => False

/-- While HTTP/1.1 goes on (no close, no switch): the outstanding requests. -/
structure ClientLive {P : Usize} (r : connection.Rules P) (log : List ClientEvent) : Prop where
  pending : r.pending.val = (outstandingMethods log).length
  count : sends log = finals log + r.pending.val
  first : r.first.val = finals log % 2 ^ 64
  next : r.next_number.val = sends log % 2 ^ 64
  rows : ∀ k < r.pending.val, ∃ info m, crowAt r k = some info ∧
    (outstandingMethods log)[k]? = some m ∧ ClientRow m info
  unrepeatable : r.unrepeatable.val = ((List.range r.pending.val).filter fun k =>
    match crowAt r k with | some info => !info.traits.idempotent | none => false).length
  /-- A request with "close" is the last sent; its row says so. -/
  closeLast : ∀ m, ClientEvent.sendRequest m true ∈ log →
    0 < r.pending.val → ∃ info, crowAt r (r.pending.val - 1) = some info ∧ info.close = true

/-- The rule state `r` is the client's state for the events `log`. -/
structure ClientInv {P : Usize} (retry : Bool) (ch : Choices) (r : connection.Rules P)
    (log : List ClientEvent) : Prop where
  pos : 0 < P.val
  start : r.start.val < P.val
  pend : r.pending.val ≤ P.val
  live : ClientEvent.close ∉ log → (¬ ∃ e ∈ log, ClientEvent.switches e) → ClientLive r log
  /-- Until requests stop, nothing ends the connection. -/
  open_ : r.stop_requests = false →
    ClientEvent.close ∉ log ∧ (¬ ∃ e ∈ log, ClientEvent.switches e) ∧
    (∀ m, ClientEvent.sendRequest m true ∉ log) ∧
    (∀ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ log → ¬ responseEnds ch v fs t)
  /-- RFC 9112 9.3.2: a connection that retries a failed pipeline holds back a
  second request until the first final response. -/
  gate : r.recovery_gate = true → r.stop_requests = false → finals log = 0
  gateOpen : r.recovery_gate = false → retry = false ∨ 1 ≤ finals log

variable {P : Usize} (ch : Choices) (retry : Bool)

/-- A new connection's rule state is the state for no events. -/
theorem client_new_inv (hP : 0 < P.val) (r : connection.Rules P)
    (h : connection.Rules.new P retry = ok r) : ClientInv retry ch r [] := by
  sorry

/-- `sendRequest`: a request the engine sends after `request_allowed`; `c` is
whether it carries "close", and the row records it. -/
theorem send_request_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hallowed : connection.Rules.request_allowed r = ok true)
    (m : Bytes) (c : Bool) (info : connection.Info) (hrow : ClientRow m info)
    (hclose : info.close = c)
    (p : Option U64 × connection.Rules P) (h : connection.Rules.send_request r info = ok p) :
    p.1 = some r.next_number ∧
      ClientStepOk ch retry true log (.sendRequest m c) ∧
      ClientInv retry ch p.2 (log ++ [.sendRequest m c]) := by
  sorry

/-- The content of an outstanding request is all sent: no event. -/
theorem request_sent_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (n : U64) (r' : connection.Rules P)
    (h : connection.Rules.request_sent r n = ok r') : ClientInv retry ch r' log := by
  sorry

/-- `recvResponse` of an interim response (not 101) to the first outstanding
request. `stops`: the engine stops requests when the response ends the
connection (RFC 9112 9.3: "until it ... receives an HTTP/1.0 response without
a "keep-alive" connection option"). The engine reads it only while no close is
due, nothing closed and nothing switched. -/
theorem interim_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (h1xx : isInformational s = true) (h101 : s ≠ 101)
    (v : Version) (fs : List Field) (stops : Bool)
    (hstops : responseEnds ch v fs false → stops = true)
    (r' : connection.Rules P) (h : connection.Rules.interim_received r stops = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs false) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs false]) := by
  sorry

/-- `recvResponse` of the final response to the first outstanding request
(not a tunnel). `closes`: the engine closes after it when the response or the
request says so (RFC 9112 6.1, 9.3, 9.6). -/
theorem final_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (hfinal : isInformational s = false)
    (htunnel : ¬ (m = str "CONNECT" ∧ isSuccessful s = true))
    (v : Version) (fs : List Field) (t : Bool) (closes : Bool)
    (hcloses : responseEnds ch v fs t → closes = true)
    (hreq : (∃ m', ClientEvent.sendRequest m' true ∈ log) → sends log = finals log + 1 →
      closes = true)
    (r' : connection.Rules P) (h : connection.Rules.final_received r closes = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs t) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs t]) := by
  sorry

/-- A response that hands the connection over (a 101 the request asked for, or
a 2xx to CONNECT), after which HTTP/1.1 on it is over. -/
theorem switch_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (hs : s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true))
    (v : Version) (fs : List Field) (t : Bool)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs t) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs t]) := by
  sorry

/-- Data with no request outstanding (RFC 9112 9.2): it is not delivered. -/
theorem unsolicited_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log) :
    ClientStepOk ch retry true log .recvUnsolicited ∧
      ClientInv retry ch r (log ++ [.recvUnsolicited]) := by
  sorry

/-- Requests stop, or HTTP ends: no event. -/
theorem client_end_requests_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : ClientInv retry ch r' log := by
  sorry

theorem client_close_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : ClientInv retry ch r' log := by
  sorry

/-- The `close` event: the client closes the connection or hands it over, once,
with requests stopped. -/
theorem client_close_event {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hstop : r.stop_requests = true)
    (hnot : ClientEvent.close ∉ log) :
    ClientStepOk ch retry true log .close ∧ ClientInv retry ch r (log ++ [.close]) := by
  sorry

end Http1EngineRules
