import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollUdpRetryOperations

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- A retry's network writes preserve the IPv6 route-cache invariant even
when they arm an IP wakeup. -/
theorem TransportRetryNetworkWrite.keeps_last6Fresh {before after : Stack R MB}
    (write : TransportRetryNetworkWrite before after)
    (hFresh : IpSendLast6Fresh (liveRoutes6 before.ip) before.ip) :
    after.ip.host.now = before.ip.host.now ∧ liveRoutes6 after.ip = liveRoutes6 before.ip ∧
      IpSendLast6Fresh (liveRoutes6 after.ip) after.ip := by
  cases write with
  | unchanged _ hIp | linkWant _ hIp _ =>
      rw [hIp]
      exact ⟨rfl, rfl, hFresh⟩
  | ipWant _ _ hWant =>
      obtain ⟨_, _, hIp⟩ := ip_want_wake_fields hWant
      rw [hIp]
      exact ⟨rfl, rfl, hFresh⟩

/-- At a native TCP retry handoff, the poll and host clocks and the IPv6
route-cache invariant carry through to the next lower step. -/
theorem tcp_step_retry_preserves_native_last6Fresh
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hFresh : IpSendLast6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (hStep : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (.Retry, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ s'.stack.ip.host.now = s.stack.ip.host.now ∧
      liveRoutes6 s'.stack.ip = liveRoutes6 s.stack.ip ∧
      IpSendLast6Fresh (liveRoutes6 s'.stack.ip) s'.stack.ip := by
  obtain ⟨hWrite, _, _, _, _, hClock, _⟩ := tcp_step_retry_frame_and_handoff_state hStep
  exact ⟨hClock, hWrite.keeps_last6Fresh hFresh⟩

/-- The UDP retry branches have the same IPv6 route-cache behavior as the
TCP retry branches on both media. -/
theorem udp_step_retry_preserves_native_last6Fresh
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hFresh : IpSendLast6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (hStep : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set =
      ok (.Retry, s', dev', set')) :
    s'.stack.last_now = s.stack.last_now ∧ s'.stack.ip.host.now = s.stack.ip.host.now ∧
      liveRoutes6 s'.stack.ip = liveRoutes6 s.stack.ip ∧
      IpSendLast6Fresh (liveRoutes6 s'.stack.ip) s'.stack.ip := by
  obtain ⟨hWrite, _, _, _, _, hClock, _⟩ :=
    udp_step_retry_frame_and_handoff_state isIp driver tcp udp hStep
  exact ⟨hClock, hWrite.keeps_last6Fresh hFresh⟩

#print axioms TransportRetryNetworkWrite.keeps_last6Fresh
#print axioms tcp_step_retry_preserves_native_last6Fresh
#print axioms udp_step_retry_preserves_native_last6Fresh

end StackGlue.Poll
