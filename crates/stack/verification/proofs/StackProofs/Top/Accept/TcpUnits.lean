import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Lemmas.Requests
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

variable {p : PublicProfile}

/-- What UDP asks IP to send has UDP's protocol number. -/
private theorem udp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {items : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing [] m.udp.log items) {item : Item (IpSend U32 fictionet_interface_datagrams.Leading) UdpLayerSim.Rf}
    (gave : .down item ∈ items) {request : IpSend U32 fictionet_interface_datagrams.Leading} (is : item.request? = some request) :
    request.protocol = 17#u8 := by
  have ordinary (here : .down item ∈ m.udp.log.model) : request.protocol = 17#u8 := by
    have gave : item ∈ downs m.udp.log.model := List.mem_filterMap.mpr ⟨_, here, rfl⟩
    cases item <;> cases is
    exacts [UdpLayerTop.asked_protocol crossed.udp rfl gave (.inr rfl),
      UdpLayerTop.asked_protocol (wire := []) crossed.udp rfl gave (.inl rfl)]
  generalize m.udp.log = log at crossing ordinary
  induction crossing with
  | nil => cases gave
  | wrote _ stands _ _ ih | refused _ _ stands _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, Machines.Calls.Ev.down.injEq] at new
      subst new
      cases is
      exact stands.protocol.trans udp_protocol_number
  | model _ _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · exact ordinary (List.mem_append_right _ (List.mem_singleton.mpr (List.mem_singleton.mp new)))
  | _ => simp_all [PublicUdpLog.model]

/-- What TCP asks IP to send has TCP's protocol number. -/
private theorem tcp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {item : Item (IpSend U32 fictionet_interface_datagrams.Leading) TcpLayerTop.Rf}
    (gave : item ∈ downs m.tcpEvents) {request : IpSend U32 fictionet_interface_datagrams.Leading} (is : item.request? = some request) :
    request.protocol = 6#u8 := by
  obtain ⟨o, _, reads⟩ := LinkMtu.forall₂_mem_left crossed.tcp.down gave
  cases item <;> cases is <;> rcases o with ⟨_, _, _ | _⟩ | _ <;> first | exact reads.elim | exact reads.2.2.1

/-- TCP's units are those of IP's that have TCP's protocol number. -/
theorem tcp_units {m : PublicModel p} (crossed : PublicCrossed p m) :
    writtenUnitsDown m.tcpEvents = m.transportUnits.filter (·.1.protocol = 6#u8) := by
  obtain ⟨items, _, crossing, _, linked, merged, -⟩ := crossed.upper
  refine ((linked.written_transport_units merged).filter_left (fun (request, octets) gave => ?_)
    (fun (request, octets) gave => ?_)).symm
  · exact decide_eq_true (tcp_protocol crossed (mem_writtenUnits.mp gave) rfl)
  · obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp (mem_writtenUnits.mp gave)
    cases e <;> cases is
    simp [udp_protocol crossed crossing inside rfl]

/-- What TCP asks IP to send is what IP was asked for that has TCP's protocol number. -/
theorem tcp_requests {m : PublicModel p} (crossed : PublicCrossed p m) :
    (requestsAbove m.ipEvents).filter (·.protocol = 6#u8) = requestsDown m.tcpEvents := by
  obtain ⟨items, _, crossing, _, linked, merged, -⟩ := crossed.upper
  rw [← requestsAbove_unlesson, linked.requests]
  refine (merged.downs_interleave (fun item => by cases item <;> rfl) fun _ => rfl).filter_left
    (fun request gave => ?_) fun request gave => ?_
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
  have asked := tcp_requests there.crossed
  rw [events, requestsAbove_append, List.filter_append, tcp_requests reached.crossed, follows.tcpEvents, requestsDown_append,
    List.append_cancel_left_eq] at asked
  intro item inside
  cases is : item.request? with
  | none => cases item <;> cases is; exact ⟨_, rfl⟩
  | some request =>
    have there : request ∈ requestsDown (PublicObservation.tcps seen) :=
      List.mem_filterMap.mpr ⟨item, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, is⟩
    rw [← asked] at there
    obtain ⟨above, inside, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter there)
    cases above <;> cases is
    · exact (none_.1 _ _ (mem_aboves.mp inside)).elim
    · exact (none_.2 _ (mem_aboves.mp inside)).elim

#print axioms tcp_none_down

end StackAccept
