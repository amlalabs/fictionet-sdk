import FictionetStack.Groups.sockets_SocketSet_impl_udp

/-! # The UDP table of a socket set -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `SocketSet::udp` lends the set's UDP table. -/
theorem socket_set_udp_eq {TM UM TE B G C O UE U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    sockets.SocketSet.impl.udp tcp udp set = ok set.udp := by
  unfold sockets.SocketSet.impl.udp
  rfl

end StackEffect
