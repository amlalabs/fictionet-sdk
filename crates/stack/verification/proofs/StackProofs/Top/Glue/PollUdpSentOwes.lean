import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! # A datagram sent on a bare IP device leaves IP and Link owing nothing -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

theorem udp_step_sent_owes_nothing {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : ifaceOn! lm R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true lm.mem driver tcp udp s now dev set = ok (.Sent, next, dev', set'))
    (empty : s.stack.ip.host.icmp.len = 0#usize) (up : s.stack.link.owed_up_len = 0#usize) :
    StackEffect.owesNow next.stack = false := by
  obtain ⟨⟨_, ops⟩, _⟩ := udp_step_sent_lower_ops true driver tcp udp step
  cases ops with
  | bareIpShort _ _ _ _ link ip => exact StackEffect.owesNow_empty (ip ▸ empty) (link ▸ up)
  | bareIpWrap _ _ _ _ _ _ wrap link =>
    exact StackEffect.owesNow_empty ((ip_wrap_fields_preserved wrap).icmp ▸ empty) (link ▸ up)
  | ethShort no | ethV4 no | ethV6 no => cases no

end StackGlue.Poll
