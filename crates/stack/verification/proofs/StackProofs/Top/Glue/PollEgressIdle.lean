import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop
import StackProofs.Effect.Tx.InsideIdle

/-! # A phase of egress with nothing to settle

IP owes the host nothing and no reassembly is over, and the lower drain goes on: then the phase is its rounds. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

theorem egress_until_blocked_idle {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {s next : ifaceOn! lm im} {now : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {before changed : Bool}
    (idle : tx.Stack.inside_due lm.mem im.mem s.stack = ok false)
    (drain : iface.egress.InterfaceOf.lower_drain isIp lm.mem im.mem driver tcp udp s now dev set before =
      ok (.Nothing, next, dev', set', changed)) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp s now dev set before =
      iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp next now dev' set'
          changed := by
  unfold iface.egress.InterfaceOf.egress_until_blocked
  simp only [idle, drain, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

#print axioms egress_until_blocked_idle

end StackGlue.Poll
