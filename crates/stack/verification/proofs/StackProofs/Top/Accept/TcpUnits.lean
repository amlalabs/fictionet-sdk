import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.TransportProtocolNumbers
import UdpLayer.Top.SentUnit

/-! # Which units of IP's are TCP's

IP has the units of TCP and of UDP interleaved, and their protocol numbers tell them apart (`tcp_units`). The same holds of
the requests that IP refused, so where IP was asked nothing, TCP handed nothing down (`tcp_none_down`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

theorem mem_writtenUnits {Bl Ab Rq Ur Rd Rf Q A N : Type} {h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {request : Rd}
    {octets : List U8} : (request, octets) ∈ writtenUnitsDown h ↔ .unit request octets ∈ downs h := by
  simp only [writtenUnitsDown, List.mem_filterMap]
  exact ⟨fun ⟨item, mem, is⟩ => by cases item <;> cases is; exact mem, fun mem => ⟨_, mem, rfl⟩⟩

/-- Two lists that a test tells apart come back out of their interleaving. -/
private theorem filter_first {α : Type} {merged first second : List α} {test : α → Bool}
    (run : Interleave merged first second) (yes : ∀ x ∈ first, test x = true) (no : ∀ x ∈ second, test x = false) :
    merged.filter test = first := by
  induction run <;> simp_all

variable {p : PublicProfile}

/-- The request of an item: a unit that went, or one that IP refused. -/
def requestOf {Rd Rf : Type} : Item Rd Rf → Option Rd
  | .unit request _ | .request request => some request
  | .refusal _ => none

/-- What UDP asks IP to send has UDP's protocol number. -/
private theorem udp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {items : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing [] m.udp.log items) {item : Item (IpSend U32 Unit) UdpLayerSim.Rf}
    (gave : .down item ∈ items) {request : IpSend U32 Unit} (is : requestOf item = some request) :
    request.protocol = 17#u8 := by
  have ordinary : .down item ∈ m.udp.log.model → request.protocol = 17#u8 := fun here => by
    have gave : item ∈ downs m.udp.log.model := List.mem_filterMap.mpr ⟨_, here, rfl⟩
    cases item <;> cases is
    exacts [UdpLayerTop.asked_protocol crossed.udp rfl gave (.inr rfl),
      UdpLayerTop.asked_protocol (wire := []) crossed.udp rfl gave (.inl rfl)]
  generalize m.udp.log = log at crossing ordinary
  have number : fictionet_layer_udp.PROTOCOL = 17#u8 := udp_protocol_number
  induction crossing with
  | nil => cases gave
  | model _ _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · exact ordinary (List.mem_append_right _ (List.mem_singleton.mpr (List.mem_singleton.mp new)))
  | wrote _ asks _ _ ih | refused _ _ asks _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Ev.down.injEq] at new
      subst new; cases is
      exact asks.protocol.trans number
  | _ => simp_all [PublicUdpLog.model]

/-- What TCP asks IP to send has TCP's protocol number. -/
private theorem tcp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {item : Item (IpSend U32 Unit) TcpLayerTop.Rf}
    (gave : item ∈ downs m.tcpEvents) {request : IpSend U32 Unit} (is : requestOf item = some request) :
    request.protocol = 6#u8 := by
  obtain ⟨o, _, reads⟩ := LinkMtu.forall₂_mem_left crossed.tcp.down gave
  cases item <;> cases is <;> rcases o with ⟨_, _, _ | _⟩ | _ <;> first | exact reads.elim | exact reads.2.2.1

/-- TCP's units are those of IP's that have TCP's protocol number. -/
theorem tcp_units {m : PublicModel p} (crossed : PublicCrossed p m) :
    writtenUnitsDown m.tcpEvents = m.transportUnits.filter (·.1.protocol = 6#u8) := by
  obtain ⟨items, _, crossing, _, linked, merged, -⟩ := crossed.upper
  refine (filter_first (linked.written_transport_units merged) (fun (request, octets) gave => ?_)
    (fun (request, octets) gave => ?_)).symm
  · exact decide_eq_true (tcp_protocol crossed (mem_writtenUnits.mp gave) rfl)
  · obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp (mem_writtenUnits.mp gave)
    cases e <;> cases is
    simp [udp_protocol crossed crossing inside rfl]

/-- What TCP asks IP to send is what IP was asked for that has TCP's protocol number. -/
private theorem tcp_asked {m : PublicModel p} (crossed : PublicCrossed p m) :
    (downs m.tcpEvents).filterMap requestOf =
      ((aboves (unlesson StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer m.ipEvents)).filterMap fun
        | .unit request _ | .request request => some request
        | _ => none).filter (·.protocol = 6#u8) := by
  obtain ⟨items, _, crossing, _, linked, merged, -⟩ := crossed.upper
  rw [linked.down, List.filterMap_map]
  refine (filter_first (merged.downs_interleave (pick := requestOf) (fun item => by cases item <;> rfl) fun _ => rfl)
    (fun request gave => ?_) (fun request gave => ?_)).symm
  · obtain ⟨item, inside, is⟩ := List.mem_filterMap.mp gave
    exact decide_eq_true (tcp_protocol crossed inside is)
  · obtain ⟨item, inside, is⟩ := List.mem_filterMap.mp gave
    obtain ⟨e, inside, down⟩ := List.mem_filterMap.mp inside
    cases e <;> cases down
    simp [udp_protocol crossed crossing inside is]

/-- **Where no transport asked IP to send**, TCP handed nothing down. -/
theorem tcp_none_down {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (reached : PublicReached p before m) (there : PublicReached p after next) (follows : m.Follows seen next)
    (unasked : PublicUnasked m next) : NoneDown (PublicObservation.tcps seen) := by
  obtain ⟨more, events, none_⟩ := unasked
  have asked := tcp_asked there.crossed
  rw [events, unlesson_append, aboves_append, List.filterMap_append, List.filter_append, ← tcp_asked reached.crossed,
    follows.tcpEvents, downs_append, List.filterMap_append, List.append_cancel_left_eq] at asked
  intro item inside
  cases is : requestOf item with
  | none => cases item <;> cases is; exact ⟨_, rfl⟩
  | some request =>
    have there : request ∈ _ := asked ▸ List.mem_filterMap.mpr ⟨item, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, is⟩
    obtain ⟨above, inside, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter there)
    have inside := List.mem_of_mem_filter (mem_aboves.mp inside)
    cases above <;> cases is
    · exact (none_.1 _ _ inside).elim
    · exact (none_.2 _ inside).elim

#print axioms tcp_none_down

end StackAccept
