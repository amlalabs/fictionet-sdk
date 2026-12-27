import FictionetStack.Groups.sockets_SocketSet_tcp_mut
import FictionetStack.Groups.sockets_SocketSet_udp_mut

/-! # The tables a socket set lends to be changed -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}

/-- `SocketSet::tcp_mut` lends the TCP table; what is left there is the set's. -/
theorem socket_set_tcp_mut_eq (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    sockets.SocketSet.tcp_mut tcp udp set = ok (set.tcp, fun left => { set with tcp := left }) := by
  unfold sockets.SocketSet.tcp_mut
  rfl

/-- `SocketSet::udp_mut` lends the UDP table; what is left there is the set's. -/
theorem socket_set_udp_mut_eq (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    sockets.SocketSet.udp_mut tcp udp set = ok (set.udp, fun left => { set with udp := left }) := by
  unfold sockets.SocketSet.udp_mut
  rfl

end StackEffect
