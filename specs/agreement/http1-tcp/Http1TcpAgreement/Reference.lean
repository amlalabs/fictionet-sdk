import Http1TcpAgreement.Codes
import ByteStream.Service

/-!
# A legal history is a history of the reference service

`ByteStream.Service` is a reference endpoint: `Service.call` on arrivals
from a transport, commands from the user, and the user's pulls. Its file
says a transport "must prove that its actual projection supplies ordered
bytes and justified ends", and `TcpEngineSpec/ByteStream.lean` says its
facts do not certify that for TCP.

`served`: every `Legal` history whose ranges fit the service's receive
limits is what the user pulls in some run of the reference service from
its initial state, with `writeFinished` left out (TCP reports no such
moment and HTTP/1.1 ignores it; `Calls.lean`, difference 3). The run is
built from the history: each range arrives and is pulled; the end arrives
and is pulled; a failure arrives and is pulled; `closed` is the user's own
`close`, its end passed to the wire, and two pulls.

`service_history`: so, for orderly commands, the notices the TCP
connection machine has given are a history of the reference service
(`provider_given`, with the machine's own promise that each range is
within its delivery limit).

This is the event side: which histories a user can see. It does not relate
the octets a peer sent to the octets delivered; that is TCP's reassembly,
proved in the TCP lane.
-/

namespace Http1Tcp

open TcpSpec ByteStream

set_option pp.structureInstances false

/-- What the user pulled in one call of the reference service, leaving out
`writeFinished`. -/
def pulled : Service.Input × Service.Output → Option Ev
  | (.pull, .event (some .writeFinished)) => none
  | (.pull, .event (some e)) => some e
  | _ => none

theorem run_append {c : Service.Config} {s t u : Service.State}
    {xs ys : List (Service.Input × Service.Output)} (a : Service.Run c s xs t)
    (b : Service.Run c t ys u) : Service.Run c s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- The reference service after its receiving direction ended. -/
def afterEnd (why : Service.ReceiveEnd) : Service.State :=
  { recv := { ending := some why, ended := true } }

/-- A range within the limits arrives at an idle service and is taken. -/
theorem arrives (c : Service.Config) (valid : c.recv.Valid) (span : Service.Range)
    (fit : span.footprint.Fits c.recv) :
    Service.call c {} (.receive (.data span)) =
      (.received true, { recv := { queue := [span] } }) := by
  have room : Transfer.room c.recv ({} : Transfer.State UInt8 Service.ReceiveEnd) :=
    ⟨rfl, rfl, valid.1, by
      show Ownership.visible [] + c.recv.segment ≤ c.recv.bytes
      simpa [Ownership.visible] using valid.2.2⟩
  have taken := Transfer.room_accepts room fit
  simp [Service.call, Service.plan, Service.Plan.apply, Service.optionalCall, taken,
    Service.accepted]

/-- The octets of a legal history, each arriving and pulled in turn. -/
theorem serves_octets (c : Service.Config) (valid : c.recv.Valid) :
    ∀ octets : List Ev, (∀ e ∈ octets, ∃ span, e = .data span) →
      (∀ span, Service.Event.data span ∈ octets → span.footprint.Fits c.recv) →
      ∃ trace, Service.Run c {} trace {} ∧ trace.filterMap pulled = octets := by
  intro octets
  induction octets with
  | nil => exact fun _ _ => ⟨[], .nil, rfl⟩
  | cons e rest ih =>
    intro shape fits
    obtain ⟨span, rfl⟩ := shape _ (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨trace, run, same⟩ := ih (fun e m => shape e (List.mem_cons_of_mem _ m))
      (fun s m => fits s (List.mem_cons_of_mem _ m))
    have fit := fits span (List.mem_cons.mpr (Or.inl rfl))
    refine ⟨(.receive (.data span), .received true) ::
      (.pull, .event (some (.data span))) :: trace,
      .cons (arrives c valid span fit) (.cons rfl run), ?_⟩
    exact congrArg (fun l => Service.Event.data span :: l) same

/-- The end, if the history has one. -/
theorem serves_end (c : Service.Config) {ending : List Ev}
    (shape : ending = [] ∨ ∃ why, ending = [.ended why]) :
    ∃ trace s, Service.Run c {} trace s ∧ trace.filterMap pulled = ending ∧
      (s = {} ∨ ∃ why, s = afterEnd why) := by
  rcases shape with rfl | ⟨why, rfl⟩
  · exact ⟨[], {}, .nil, rfl, Or.inl rfl⟩
  · exact ⟨[(.receive (.ended why), .received true), (.pull, .event (some (.ended why)))],
      afterEnd why, .cons rfl (.cons rfl .nil), rfl, Or.inr ⟨why, rfl⟩⟩

/-- The last event, if the history has one: a failure arrives and is
pulled; `closed` is the user's `close`, its end passed to the wire, the
report that writing finished (left out), and `closed`. -/
theorem serves_last (c : Service.Config) {closing : List Ev} {s : Service.State}
    (from_ : s = {} ∨ ∃ why, s = afterEnd why)
    (shape : closing = [] ∨ ∃ e, closing = [e] ∧ last e = true) :
    ∃ trace t, Service.Run c s trace t ∧ trace.filterMap pulled = closing := by
  rcases shape with rfl | ⟨e, rfl, l⟩
  · exact ⟨[], s, .nil, rfl⟩
  · cases e with
    | failed why =>
      rcases from_ with rfl | ⟨reason, rfl⟩
      · exact ⟨[(.receive (.failed why), .received true),
          (.pull, .event (some (.failed why)))], _, .cons rfl (.cons rfl .nil), rfl⟩
      · exact ⟨[(.receive (.failed why), .received true),
          (.pull, .event (some (.failed why)))], _, .cons rfl (.cons rfl .nil), rfl⟩
    | closed =>
      rcases from_ with rfl | ⟨reason, rfl⟩
      · exact ⟨[(.submit .close, .submitted true), (.transmit, .wire (some .finishWrite)),
          (.pull, .event (some .writeFinished)), (.pull, .event (some .closed))], _,
          .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))), rfl⟩
      · exact ⟨[(.submit .close, .submitted true), (.transmit, .wire (some .finishWrite)),
          (.pull, .event (some .writeFinished)), (.pull, .event (some .closed))], _,
          .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))), rfl⟩
    | data span => cases l
    | ended why => cases l
    | readFailed why => cases l
    | writeFailed why => cases l
    | writeFinished => cases l

/-- **A legal history is a history of the reference service.** -/
theorem served (c : Service.Config) (valid : c.recv.Valid) {es : List Ev} (legal : Legal es)
    (fits : ∀ span, Service.Event.data span ∈ es → span.footprint.Fits c.recv) :
    ∃ trace t, Service.Run c {} trace t ∧ trace.filterMap pulled = es := by
  obtain ⟨octets, ending, closing, rfl, ho, hn, hc⟩ := legal.shape
  obtain ⟨t₁, r₁, e₁⟩ := serves_octets c valid octets ho
    (fun span m => fits span (List.mem_append_left _ (List.mem_append_left _ m)))
  obtain ⟨t₂, s, r₂, e₂, where_⟩ := serves_end c hn
  obtain ⟨t₃, t, r₃, e₃⟩ := serves_last c where_ hc
  exact ⟨t₁ ++ t₂ ++ t₃, t, run_append (run_append r₁ r₂) r₃, by
    rw [List.filterMap_append, List.filterMap_append, e₁, e₂, e₃]⟩

/-- A TCP range of delivered text within the delivery limit fits a service
whose receive limits are at least that limit. -/
theorem promised_fits {limit : UInt64} {span : Service.Range} {c : Ownership.Limits}
    (promised : (Effect.data span).Promised limit) (segment : limit.toNat ≤ c.segment)
    (backing : limit.toNat ≤ c.backing) : span.footprint.Fits c := by
  obtain ⟨some, bound, exact⟩ := promised
  exact ⟨some, bound.trans segment, by
    show span.backing ≤ c.backing
    rw [exact]
    exact bound.trans backing⟩

/-- **The TCP connection machine's notices are a history of the reference
byte-stream service**, for orderly commands and a service whose receive
limits hold one delivery. -/
theorem service_history {src : IssSource} {start a s : Shell}
    (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) (orderly : Orderly s.trace.above)
    (c : Service.Config) (valid : c.recv.Valid)
    (segment : start.engine.tcb.deliveryLimit.toNat ≤ c.recv.segment)
    (backing : start.engine.tcb.deliveryLimit.toNat ≤ c.recv.backing) :
    ∃ trace t, Service.Run c {} trace t ∧ trace.filterMap pulled = stream s.trace.up := by
  have L := shell_laws src start
  have promised := (L.guarantees (L.run_inv (L.inv_init init) run)).1
  refine served c valid (provider_given init run orderly) (fun span m => ?_)
  obtain ⟨x, mx, hx⟩ := List.mem_filterMap.mp m
  have is : x = .data span := by
    cases x <;> simp [eventOf] at hx
    rw [hx]
  subst is
  exact promised_fits (promised _ mx) segment backing

#print axioms served
#print axioms service_history

end Http1Tcp
