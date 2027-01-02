import NetProofs.Lemmas.Calls.GrowMessages
import NetProofs.Lemmas.Calls.GrowTcp
import NetProofs.Lemmas.Calls.GrowUdp
import StackProofs.Top.Glue.PollNetTraceConcreteProfile

/-! # The network on the heap

`heapOf` names, for the statements of the stack, the memory `Builder::build` puts a network on: the vectors of the link
and of IP, and the octets of IP's messages and the tables of the sockets, which grow from the heap `later`. Its laws of storage are proved from the
promise of that heap (`Grows`). -/

open Aeneas Aeneas.Std fictionet_stack
open StackEffect.StorageSliceVec StackGlue.Poll
open alloc.vec (Vec)

set_option autoImplicit false

namespace NetAccept

/-- A network on the heap; `acquire` is whether its UDP sockets may acquire an address. -/
noncomputable abbrev heapOf {A G D : Type} (acquire : Bool) (driver : device.Device D)
    {later : fictionet_net.iface.heap.Heap G A} (grows : Grows later) : PublicProfile where
  link := .owned
  ip := (NetCalls.messagesOn grows).owned
  D := D
  TM := Unit
  UM := Unit
  TE := fictionet_block.table.Table sockets.TcpEntry A
  UE := fictionet_block.table.Table sockets.UdpEntry A
  B := Vec U8
  G := Vec fictionet_layer_tcp.assemble.Run
  C := fictionet_net.iface.heap.OnHeap HeapTcpRow A G
  O := Vec fictionet_layer_tcp.Owed
  U := Vec fictionet_layer_udp.Meta
  P := Vec U8
  Rows := fictionet_net.iface.heap.OnHeap HeapUdpRow A G
  Addr := UdpAddresses
  driver := driver
  tcp := NetCalls.ownedTcp later
  udp := NetCalls.ownedUdp acquire later
  storage := {
    tcpLayer := NetCalls.owned_tcp_lawful grows
    tcpEntries := NetCalls.table_lawful _ _
    tcpBuffers := vecBufferAsRefInjective
    tcpMemory := NetCalls.owned_tcp_memory grows
    udpLayer := NetCalls.owned_udp_lawful acquire later
    udpEntries := NetCalls.table_lawful _ _
    udpMemory := NetCalls.owned_udp_memory grows acquire
    setAddresses _ next _ ran := NetCalls.owned_udp_addresses acquire later ran ▸ address_list_reads next
  }

#print axioms heapOf

end NetAccept
