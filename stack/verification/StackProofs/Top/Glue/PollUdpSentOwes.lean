import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! # A datagram sent on a bare IP device adds no message IP owes -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

theorem udp_step_sent_owes_nothing {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s now dev set = ok (.Sent, next, dev', set'))
    (empty : s.stack.ip.host.icmp.len = 0#usize) : StackEffect.owesNow next.stack = false := by
  refine StackEffect.owesNow_empty ?_
  obtain ⟨⟨_, ops⟩, _⟩ := udp_step_sent_lower_ops true driver tcp udp step
  cases ops with
  | bareIpShort _ _ _ _ _ ip => rw [ip]; exact empty
  | bareIpWrap _ _ _ _ _ _ wrap => rw [(ip_wrap_fields_preserved wrap).icmp]; exact empty
  | ethShort no | ethV4 no | ethV6 no => cases no

#print axioms udp_step_sent_owes_nothing

end StackGlue.Poll
