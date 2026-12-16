import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore

/-! # A fresh table has no reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE UM UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What `SocketSet.new` returns, over any storage: no entry holds a reservation. -/
theorem udpRoomsMade_of_new
    (rows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas UM U P Rows Addr}
    {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpHost : Udp UM U P Rows Addr} {udpEntries : UE}
    {id : U32} {caps : sockets.Capacities} {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (newUdp : Udp.new (udpMemOf udp) cfg host arenas = ok (some udpHost))
    (newSockets : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpHost, udpEntries) caps =
      ok (.Ok ss)) : UdpRoomsMade udp ss.udp := by
  intro es slot entry read here stands
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have empty := (udpSocketTableInv_of_new rows entries newUdp newSockets).2 es read slot inside
  obtain rfl := Option.some.inj (here.symm.trans empty)
  exact absurd (by simp only [sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]) stands

#print axioms udpRoomsMade_of_new

end StackGlue.Poll
