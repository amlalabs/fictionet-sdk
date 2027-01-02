import NetProofs.Acceptance.Heap
import StackProofs.Top.Glue.PollNetTraceConcreteProfile

/-! # The calls that make a network

`Makers` has every public call from `Net::builder` to `Builder::build`, and from `Limits::new` and `Net::builder_in` to
`Builder::build_in`, with the calls on the sizes of a socket, so that a wrong one is another instance. `native` has the ones
that run: each field is the translated public function itself, and nothing is written by hand over them.

`Builder::build` and `Builder::build_in` are not translated themselves. The one only calls `build_from`, the other only
`build_on`. `build` gives it the heap of the builder's allocator (`HeapOf`) twice: for the new network, and for the tables of
the network, which keep it and grow from it later. `build_in` gives it the heap on the program's memory (`Region`), how many octets that
has, and for later `NoHeap`, which refuses every request. `Makers.build` is `build_from` and `Makers.buildIn` is
`build_on` so called, for any heaps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace NetAccept

abbrev NetSecrets := fictionet_net.net.secrets.Secrets
abbrev NetLimits := fictionet_net.net.limits.Limits
abbrev NetError := fictionet_net.error.BuildError
/-- What `Builder::build` is asked to make places for; `A` is the type of the allocator. -/
abbrev NetCapacity := fictionet_net.net.builder.Capacity
/-- `M` tells the places: `NetCapacity A` for a network on a heap, `NetLimits` for one in lent memory. -/
abbrev Builder := fictionet_net.net.builder.Builder
/-- The sizes of one socket. -/
abbrev TcpSizes := sockets.layout.TcpBuffers
abbrev UdpSizes := sockets.layout.UdpBuffers

/-- The memory of a socket set. -/
abbrev MemoryOf (p : PublicProfile) : Type :=
  fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr

/-- A network. -/
abbrev Network (p : PublicProfile) : Type :=
  fictionet_net.net.Net p.TM p.UM p.link.M p.ip.M p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr
    (Std.Array U32 4#usize) p.link.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize) p.link.Neighbours6
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) p.link.Notices
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) p.ip.Reassembly p.ip.Messages p.ip.MessageBytes
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- A network on the heap of an allocator `A`, whose tables of sockets and whose octets for ICMP messages grow, each from a heap `G`. -/
abbrev HeapNet (A G : Type) : Type :=
  fictionet_net.net.Net Unit Unit LinkMemory.owned.M IpMemory.owned.M (fictionet_block.table.Table sockets.TcpEntry A) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (fictionet_net.iface.heap.OnHeap HeapTcpRow A G)
    (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (fictionet_block.table.Table sockets.UdpEntry A) (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (fictionet_net.iface.heap.OnHeap HeapUdpRow A G) StackEffect.StorageSliceVec.UdpAddresses
    (Std.Array U32 4#usize) LinkMemory.owned.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize)
    LinkMemory.owned.Neighbours6 (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.nd.Dest6 8#usize) (Std.Array fictionet_layer_link.Owed 8#usize)
    LinkMemory.owned.Notices
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) IpMemory.owned.Reassembly IpMemory.owned.Messages
    (fictionet_net.iface.heap.OnHeap U8 A G) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
    (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- What a builder answers. -/
abbrev Answer (A G : Type) : Type := core.result.Result (HeapNet A G) NetError

/-- The sizes of the socket set that `limits` asks for. -/
abbrev sizesOf (limits : NetLimits) : sockets.layout.SocketConfig := ⟨0#u32, limits.resets, limits.tcp, limits.udp⟩

universe u

/-- All the calls. `u` is where the states of a heap live. -/
structure Makers where
  /-- `TcpBuffers::new`. -/
  tcpBuffers : Result TcpSizes
  tcpReceiveBytes : TcpSizes → Usize → Result TcpSizes
  tcpSendBytes : TcpSizes → Usize → Result TcpSizes
  tcpEarlyRuns : TcpSizes → Usize → Result TcpSizes
  /-- `UdpBuffers::new`. -/
  udpBuffers : Result UdpSizes
  udpDatagrams : UdpSizes → Usize → Result UdpSizes
  udpBytes : UdpSizes → Usize → Result UdpSizes
  /-- `Limits::new`. -/
  noSockets : Result NetLimits
  tcpSockets : NetLimits → Slice (Usize × TcpSizes) → Result NetLimits
  udpSockets : NetLimits → Slice (Usize × UdpSizes) → Result NetLimits
  tcpResets : NetLimits → Usize → Result NetLimits
  neighbors : NetLimits → Usize → Result NetLimits
  packetBytes : NetLimits → Usize → Result NetLimits
  icmpMessages : NetLimits → Usize → Result NetLimits
  tryMemoryBytes : NetLimits → Result (core.result.Result Usize sockets.layout.LayoutError)
  memoryBytes : NetLimits → Result Usize
  /-- `Net::builder`. -/
  builder : fictionet_net.address.HardwareAddress → NetSecrets →
    Result (Builder (NetCapacity alloc.alloc.Global) false)
  /-- `Net::builder_in`. -/
  builderIn : fictionet_net.address.HardwareAddress → NetSecrets → NetLimits → Result (Builder NetLimits false)
  synCookies : ∀ {M : Type} {acquire}, Builder M acquire → Std.Array U8 32#usize → Result (Builder M acquire)
  receiveLimit : ∀ {M : Type} {acquire}, Builder M acquire → Usize → Result (Builder M acquire)
  acquiring : ∀ {M : Type} {acquire}, Builder M acquire → Result (Builder M true)
  tcpCapacity : ∀ {A : Type} {acquire}, Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  udpCapacity : ∀ {A : Type} {acquire}, Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  heapResets : ∀ {A : Type} {acquire}, Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  heapNeighbors : ∀ {A : Type} {acquire},
    Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  heapPacketBytes : ∀ {A : Type} {acquire},
    Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  heapIcmpMessages : ∀ {A : Type} {acquire},
    Builder (NetCapacity A) acquire → Usize → Result (Builder (NetCapacity A) acquire)
  allocator : ∀ {A B : Type} {acquire}, core.clone.Clone B → Builder (NetCapacity A) acquire → B →
    Result (Builder (NetCapacity B) acquire)
  /-- `Builder::build`: the builder, the heap, the three heaps for later, the device and the time, and nothing else. -/
  build : ∀ {A G D : Type} {H : Type u} {acquire : Bool}, device.Device D →
    fictionet_net.iface.heap.Heap H A → fictionet_net.iface.heap.Heap G A → Builder (NetCapacity A) acquire → H → G × G × G → D →
      fictionet_core.Time → Result (Answer A G × H × D)
  /-- `Builder::build_in`: the same, on lent octets, and how many they are. -/
  buildIn : ∀ {D : Type} {H : Type u} {acquire : Bool}, device.Device D →
    fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed → Builder NetLimits acquire → Usize → H → D → fictionet_core.Time →
      Result (Answer fictionet_block.region.Borrowed fictionet_net.iface.heap.NoHeap × H × D)

/-- The calls that run, as translated. -/
def native : Makers.{u} where
  tcpBuffers := sockets.layout.TcpBuffers.new
  tcpReceiveBytes := sockets.layout.TcpBuffers.impl.receive_bytes
  tcpSendBytes := sockets.layout.TcpBuffers.impl.send_bytes
  tcpEarlyRuns := sockets.layout.TcpBuffers.impl.early_runs
  udpBuffers := sockets.layout.UdpBuffers.new
  udpDatagrams := sockets.layout.UdpBuffers.impl.datagrams
  udpBytes := sockets.layout.UdpBuffers.impl.bytes
  noSockets := fictionet_net.net.limits.Limits.new
  tcpSockets := fictionet_net.net.limits.Limits.impl.tcp
  udpSockets := fictionet_net.net.limits.Limits.impl.udp
  tcpResets := fictionet_net.net.limits.Limits.tcp_resets
  neighbors := fictionet_net.net.limits.Limits.impl.neighbors
  packetBytes := fictionet_net.net.limits.Limits.impl.packet_bytes
  icmpMessages := fictionet_net.net.limits.Limits.impl.icmp_messages
  tryMemoryBytes := fictionet_net.net.limits.Limits.try_memory_bytes
  memoryBytes := fictionet_net.net.limits.Limits.memory_bytes
  builder := fictionet_net.net.NetOwnedTcpBorrowedNoHeapOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedOnHeapU8BorrowedNoHeapTableTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedOnHeapConnBlockU8BorrowedBlockRunBorrowedBorrowedNoHeapBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedBoxedArrayOwn4BorrowedBlockNeighbour6BorrowedArrayRouter62BoxedArrayDest68BorrowedBoxedArrayOwed8BorrowedBlockOwedUpBorrowedArrayCidr44ArrayCidr64BoxedArrayRoute48BorrowedBoxedArrayRoute68BorrowedBoxedArraySlot4BorrowedBlockU8BorrowedBlockMessageBorrowedOnHeapU8BorrowedNoHeapBoxedArrayPathMtu461BorrowedBoxedArrayPmtu661Borrowed.builder
  builderIn := fictionet_net.net.NetOwnedTcpBorrowedNoHeapOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedOnHeapU8BorrowedNoHeapTableTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedOnHeapConnBlockU8BorrowedBlockRunBorrowedBorrowedNoHeapBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedBoxedArrayOwn4BorrowedBlockNeighbour6BorrowedArrayRouter62BoxedArrayDest68BorrowedBoxedArrayOwed8BorrowedBlockOwedUpBorrowedArrayCidr44ArrayCidr64BoxedArrayRoute48BorrowedBoxedArrayRoute68BorrowedBoxedArraySlot4BorrowedBlockU8BorrowedBlockMessageBorrowedOnHeapU8BorrowedNoHeapBoxedArrayPathMtu461BorrowedBoxedArrayPmtu661Borrowed.builder_in
  synCookies := fictionet_net.net.builder.Builder.syn_cookies
  receiveLimit := fictionet_net.net.builder.Builder.impl.receive_limit
  acquiring := fictionet_net.net.builder.Builder.acquiring
  tcpCapacity := fictionet_net.net.builder.BuilderCapacityACQUIRE.tcp_capacity
  udpCapacity := fictionet_net.net.builder.BuilderCapacityACQUIRE.udp_capacity
  heapResets := fictionet_net.net.builder.BuilderCapacityACQUIRE.tcp_resets
  heapNeighbors := fictionet_net.net.builder.BuilderCapacityACQUIRE.neighbors
  heapPacketBytes := fictionet_net.net.builder.BuilderCapacityACQUIRE.packet_bytes
  heapIcmpMessages := fictionet_net.net.builder.BuilderCapacityACQUIRE.icmp_messages
  allocator := fictionet_net.net.builder.BuilderCapacityACQUIRE.allocator
  build := fun driver heap later b h g device now =>
    fictionet_net.net.builder.BuilderCapacityACQUIRE.build_from driver heap later b h g device now
  buildIn := fun driver heap b octets h device now =>
    fictionet_net.net.builder.Builder.build_on driver heap (noHeap _) b b.memory (some octets) h ((), (), ()) device now

end NetAccept
