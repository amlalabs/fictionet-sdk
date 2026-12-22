import FictionetStack.Groups.sockets_SocketSet_impl_tcp

/-! # The TCP table of a socket set -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `SocketSet::tcp` lends the set's TCP table. -/
theorem socket_set_tcp_eq {TM UM TE B G C O UE U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    sockets.SocketSet.impl.tcp tcp udp set = ok set.tcp := by
  unfold sockets.SocketSet.impl.tcp
  rfl

end StackEffect
