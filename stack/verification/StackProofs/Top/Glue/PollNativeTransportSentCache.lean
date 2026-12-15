import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipLayer)
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem transport_sent_last6_fresh {before after : Stack R MB}
    (hClock : liveRoutes6 before.ip ≠ [] → callTime before.last_now = before.ip.host.now.val)
    (hFresh : IpSendLast6Fresh (liveRoutes6 before.ip) before.ip)
    (hNow : after.last_now = before.last_now)
    (hIp : after.ip = before.ip ∨ ∃ rq out out',
      (ipLayer R MB).wrap before.ip before.last_now rq out = ok (after.ip, out')) :
    liveRoutes6 after.ip = liveRoutes6 before.ip ∧
      (liveRoutes6 after.ip ≠ [] → callTime after.last_now = after.ip.host.now.val) ∧
      IpSendLast6Fresh (liveRoutes6 after.ip) after.ip := by
  rcases hIp with hSame | ⟨_, _, _, hWrap⟩
  · rw [hSame, hNow]
    exact ⟨rfl, hClock, hFresh⟩
  · have fields := ip_wrap_fields_preserved hWrap
    have hRoutes : liveRoutes6 after.ip = liveRoutes6 before.ip := by
      rw [liveRoutes6, liveRoutes6, fields.routes6, fields.routes6_len]
    by_cases hEmpty : liveRoutes6 before.ip = []
    · have hAfterEmpty := hRoutes.trans hEmpty
      exact ⟨hRoutes, fun h => (h hAfterEmpty).elim, fun h => (h hAfterEmpty).elim⟩
    · obtain ⟨hIpClock, _, hAfterFresh⟩ :=
        ipNative_wrap_preserves_last6Fresh_at_poll_clock (hClock hEmpty) hFresh hWrap
      exact ⟨hRoutes, fun _ => (congrArg callTime hNow).trans hIpClock.symm, hAfterFresh⟩

/-- A native TCP send preserves the IPv6 cache condition for the next
transport turn on both media, including sends that leave IP untouched. -/
theorem tcp_step_sent_preserves_native_last6Fresh
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hClock : liveRoutes6 s.stack.ip ≠ [] → callTime s.stack.last_now = s.stack.ip.host.now.val)
    (hFresh : IpSendLast6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (hStep : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ liveRoutes6 s'.stack.ip = liveRoutes6 s.stack.ip ∧
      (liveRoutes6 s'.stack.ip ≠ [] → callTime s'.stack.last_now = s'.stack.ip.host.now.val) ∧
      IpSendLast6Fresh (liveRoutes6 s'.stack.ip) s'.stack.ip := by
  obtain ⟨hNow, hIp⟩ := tcp_step_sent_ip_step hStep
  exact ⟨hNow, transport_sent_last6_fresh hClock hFresh hNow hIp⟩

/-- A native UDP send preserves the same clock and freshness condition
through the bare-IP, Ethernet IPv4, and Ethernet IPv6 native paths. -/
theorem udp_step_sent_preserves_native_last6Fresh
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hClock : liveRoutes6 s.stack.ip ≠ [] → callTime s.stack.last_now = s.stack.ip.host.now.val)
    (hFresh : IpSendLast6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (hStep : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (.Sent, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ liveRoutes6 s'.stack.ip = liveRoutes6 s.stack.ip ∧
      (liveRoutes6 s'.stack.ip ≠ [] → callTime s'.stack.last_now = s'.stack.ip.host.now.val) ∧
      IpSendLast6Fresh (liveRoutes6 s'.stack.ip) s'.stack.ip := by
  obtain ⟨⟨req, operations⟩, _, hNow, _⟩ := udp_step_sent_lower_ops isIp driver tcp udp hStep
  refine ⟨hNow, transport_sent_last6_fresh hClock hFresh hNow ?_⟩
  cases operations with
  | bareIpShort _ _ _ _ _ hIp => exact Or.inl hIp
  | bareIpWrap _ plan _ _ input output hWrap => exact Or.inr ⟨plan.request, input, output, hWrap⟩
  | ethShort _ _ _ _ _ _ hIp => exact Or.inl hIp
  | ethV4 _ plan _ _ _ _ _ _ input output hWrap =>
      exact Or.inr ⟨plan.ip_request, input, output, hWrap⟩
  | ethV6 _ plan _ _ _ _ _ _ _ _ _ input output hWrap =>
      exact Or.inr ⟨plan.ip_request, input, output, hWrap⟩

#print axioms tcp_step_sent_preserves_native_last6Fresh
#print axioms udp_step_sent_preserves_native_last6Fresh

end StackGlue.Poll
