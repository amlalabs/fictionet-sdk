import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollTcpSentIpWrapFields
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! # A datagram that UDP sends on a bare IP device

It stays inside the host and the device is not asked, or it went to the device and IP and Link owe nothing. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

theorem udp_step_sent_stays_or_owes_nothing {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {s next : ifaceOn! lm im} {now : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s now dev set = ok (.Sent, next, dev', set'))
    (empty : IpEffect.OwesNone s.stack.ip.host) (up : s.stack.link.owed_up_len = 0#usize) :
    StackEffect.Iface.UdpStayed tcp udp s set .Sent next set' ∧ dev' = dev ∨ StackEffect.owesNow next.stack = ok false := by
  obtain stayed | ⟨⟨_, ops⟩, _⟩ := udp_step_sent_lower_ops true driver tcp udp step
  · exact .inl stayed
  refine .inr ?_
  cases ops with
  | bareIpShort _ _ _ _ link ip => exact StackEffect.owesNow_empty (ip ▸ empty) (link ▸ up)
  | bareIpWrap _ _ _ _ _ _ wrap link =>
    have kept := ip_wrap_fields_preserved wrap
    exact StackEffect.owesNow_empty ⟨kept.reports ▸ empty.1, kept.icmp ▸ empty.2⟩ (link ▸ up)
  | ethShort no | ethV4 no | ethV6 no => cases no

end StackGlue.Poll
