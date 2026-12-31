import FictionetStack.Groups.sockets_udp_UdpSockets

/-! A socket set in which no UDP socket is open and no closed one still has its row. -/

open Aeneas Aeneas.Std
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

structure NoUdpSocket {UM UE U P Rows Addr : Type} (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop where
  count : table.count = 0#usize
  leaving : table.leaving = 0#usize

end StackGlue.Poll
