import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollTcpFreeUnnamed
import TcpLayer.Top.Join.FreshRows

/-! # A socket set on a fresh TCP layer leaves generation 0 on every row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- `SocketSet::new` keeps the TCP layer it is given, here one that `Tcp::new` made. -/
theorem tcpFreeUnnamed_of_new
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {id : U32} {config : fictionet_layer_tcp.memory.Config} {arenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {fresh host : fictionet_layer_tcp.Tcp TM B G C O}
    {entries : TE} {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (start : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst fresh host cookieKey)
    (new : sockets.SocketSet.new tcp udp id (host, entries) (udpLayer, udpEntries) caps = ok (.Ok ss)) :
    TcpFreeUnnamed tcp ss.tcp := by
  intro _ _ i _ row _ _ slot
  rw [(socket_set_new_fields new).tcpHostEq] at slot
  exact TcpLayerTopJoin.fresh_rows_unnumbered rows start installed slot

end StackGlue.Poll
