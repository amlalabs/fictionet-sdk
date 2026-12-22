import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.Stack_impl_last_now
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! State threaded through the translated egress phases. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Each step keeps the actual device state, including the writeback when
the device lends no usable transmit buffer. -/
structure EgressState (R MB : Usize) (D TM UM TE UE B G C O U P Rows Addr : Type) where
  ifaceState : iface.InterfaceOf R MB
  dev : D
  sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The generated functions return their state as a product. -/
def EgressState.toTuple (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) :
    iface.InterfaceOf R MB × D × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
  (s.ifaceState, s.dev, s.sockets)

/-- Concrete Link/IP clock and deadline-cache readiness conditions required on
`stack` before running `InterfaceOf.lower_step`. -/
structure LowerStackReady (s : Stack R MB) : Prop where
  linkDue : s.link_due.val = min s.link.due.val s.link.arp_due.val
  linkClock : s.link.now.val ≤ s.last_now.val
  ipClock : s.ip.host.now.val ≤ s.last_now.val

variable (udp : sockets.UdpMemory UM UE U P Rows Addr)

/-- After retry gives the next turn to TCP, service the UDP reports
before preparing more output. This changes only the UDP portion. -/
def pullAfterRetry (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) :
    Result (sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) := do
  let tcpFirst ← tx.Stack.tcp_first s.ifaceState.stack
  if tcpFirst then
    let now ← Stack.impl.last_now s.ifaceState.stack
    let us ← sockets.udp.UdpSockets.pull_all udp s.sockets.udp now
    ok { s.sockets with udp := us }
  else
    ok s.sockets

end StackGlue.Poll
