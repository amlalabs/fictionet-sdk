import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollTcpNamedNumbered
import TcpLayer.Top.Join.FreshRows

/-! # A socket set on a fresh TCP layer leaves generation 0 on every row, and no entry in use -/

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

/-- Its rows are CLOSED. -/
theorem tcpListens_of_new
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {id : U32} {config : fictionet_layer_tcp.memory.Config} {arenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {fresh host : fictionet_layer_tcp.Tcp TM B G C O}
    {entries : TE} {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (start : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst fresh host cookieKey)
    (new : sockets.SocketSet.new tcp udp id (host, entries) (udpLayer, udpEntries) caps = ok (.Ok ss)) :
    TcpLayerTopJoin.ListensEmpty tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host := by
  rw [(socket_set_new_fields new).tcpHostEq]
  exact TcpLayerTopJoin.fresh_rows_listen rows start installed

/-- A new socket set has no TCP entry in use. -/
theorem tcpNamedNumbered_of_new (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {entries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (new : sockets.SocketSet.new tcp udp id (host, entries) (udpLayer, udpEntries) caps = ok (.Ok ss)) :
    TcpNamedNumbered tcp ss.tcp := by
  obtain ⟨_, _, _, _, _, _, _, _, made, madeU, reset, _, _, _, _, _, _, _, _, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp new
  obtain rfl := Library.ok_inj made
  obtain rfl := Library.ok_inj madeU
  obtain ⟨fresh, _, readFresh, _, _, empty⟩ := StackEffect.tcpSockets_entries_match_true tcpEntries reset
  intro finish read i entry _ found state
  obtain rfl := Library.ok_inj (read.symm.trans readFresh)
  rw [empty i.val entry found, sockets.TcpEntry.EMPTY] at state
  cases state

end StackGlue.Poll
