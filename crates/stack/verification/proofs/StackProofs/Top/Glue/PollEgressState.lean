import Library
import LinkLayer.Effect.ReceiveLimit.LimitedFields
import StackProofs.Acceptance.PublicProfile
import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.Stack_impl_last_now
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! State threaded through the translated egress phases. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Concrete Link/IP clock and deadline-cache readiness conditions required on
`stack` before running `InterfaceOf.lower_step`. -/
structure LowerStackReady (s : stackOn! lm im) : Prop where
  linkDue : s.link_due.val = min s.link.due.val s.link.arp_due.val
  linkClock : s.link.now.val ≤ s.last_now.val
  ipClock : s.ip.host.now.val ≤ s.last_now.val

theorem LowerStackReady.any_limit {s : stackOn! lm im} (ready : LowerStackReady s) {limit : Usize} :
    LowerStackReady { s with link := LinkLayerTop.limited limit s.link } where
  linkDue := by simpa using ready.linkDue
  linkClock := by simpa only [LinkReceiveLimit.limited_now] using ready.linkClock
  ipClock := ready.ipClock

theorem LowerStackReady.of_any_limit {s : stackOn! lm im} {limit : Usize}
    (ready : LowerStackReady { s with link := LinkLayerTop.limited limit s.link }) : LowerStackReady s where
  linkDue := by simpa using ready.linkDue
  linkClock := by simpa only [LinkReceiveLimit.limited_now] using ready.linkClock
  ipClock := ready.ipClock

variable (udp : sockets.UdpMemory UM UE U P Rows Addr)

/-- UDP's reports, taken at the stack's clock. This changes only the UDP portion. -/
def udpPulled (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) :
    Result (sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) := do
  let now ← Stack.impl.last_now lm.mem im.mem s.ifaceState.stack
  let (_, us) ← sockets.udp.UdpSockets.pull_all udp s.sockets.udp now
  ok { s.sockets with udp := us }

/-- After retry gives the next turn to TCP, service the UDP reports
before preparing more output or leaving the scheduler. -/
def pullAfterRetry (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) :
    Result (sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) := do
  let tcpFirst ← tx.Stack.tcp_first lm.mem im.mem s.ifaceState.stack
  if tcpFirst then udpPulled udp s else ok s.sockets

variable {udp}

/-- `pull_all` ran at the stack's clock. -/
theorem udpPulled_ran {s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (run : udpPulled udp s = ok ready) :
    ∃ tick handed us, Stack.impl.last_now lm.mem im.mem s.ifaceState.stack = ok tick ∧
      sockets.udp.UdpSockets.pull_all udp s.sockets.udp tick = ok (handed, us) ∧
      ready = { s.sockets with udp := us } := by
  obtain ⟨tick, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨handed, us⟩, pulled, run⟩ := Library.bind_ok_inv run
  exact ⟨tick, handed, us, clock, pulled, (Library.ok_inj run).symm⟩

/-- After a retry the sockets stay, or UDP's reports are taken. -/
theorem pullAfterRetry_pulled {s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (run : pullAfterRetry udp s = ok ready) :
    (tx.Stack.tcp_first lm.mem im.mem s.ifaceState.stack = ok false ∧ s.sockets = ready) ∨
    (tx.Stack.tcp_first lm.mem im.mem s.ifaceState.stack = ok true ∧ udpPulled udp s = ok ready) := by
  unfold pullAfterRetry at run
  obtain ⟨tcpFirst, goes, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | false => exact .inl ⟨goes, Library.ok_inj run⟩
  | true => exact .inr ⟨goes, run⟩

/-- UDP goes next and the sockets stay, or TCP goes next and `pull_all` ran at the stack's clock. -/
theorem pullAfterRetry_cases {s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (run : pullAfterRetry udp s = ok ready) :
    (tx.Stack.tcp_first lm.mem im.mem s.ifaceState.stack = ok false ∧ s.sockets = ready) ∨
    ∃ tick handed us, tx.Stack.tcp_first lm.mem im.mem s.ifaceState.stack = ok true ∧
      Stack.impl.last_now lm.mem im.mem s.ifaceState.stack = ok tick ∧
      sockets.udp.UdpSockets.pull_all udp s.sockets.udp tick = ok (handed, us) ∧
      ready = { s.sockets with udp := us } := by
  obtain ⟨goes, kept⟩ | ⟨goes, run⟩ := pullAfterRetry_pulled run
  · exact .inl ⟨goes, kept⟩
  · obtain ⟨tick, handed, us, clock, pulled, rfl⟩ := udpPulled_ran run
    exact .inr ⟨tick, handed, us, goes, clock, pulled, rfl⟩

/-- A run that starts with this pull, from the rest of it. The device is not read. -/
theorem pullAfterRetry_then {Out E : Type} {s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {dev : E}
    {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {target : Result Out}
    {rest : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Result Out}
    (pulled : pullAfterRetry udp s = ok ready) (then_ : rest ready = target) :
    (do let set ← pullAfterRetry udp ⟨s.ifaceState, dev, s.sockets⟩; rest set) = target := by
  have pulled : pullAfterRetry udp ⟨s.ifaceState, dev, s.sockets⟩ = ok ready := pulled
  rw [pulled, Std.bind_ok, then_]

end StackGlue.Poll
