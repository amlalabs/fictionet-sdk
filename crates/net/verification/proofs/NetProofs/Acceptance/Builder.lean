import NetProofs.Acceptance.Heap
import StackProofs.Top.Glue.PollNetTraceConcreteProfile

/-! # The calls that make a network

`Makers` has every public call from `Limits::new` and `Net::builder` to `Builder::build`, so that a
wrong one is another instance. `native` has the ones that run: each field is the translated public
function itself, and nothing is written by hand over them.

`Builder::build` and `Builder::build_in` are not translated themselves. Both only call `build_on`. `build` gives it
the heap of the builder's allocator (`HeapOf`) twice: for the new network, and for the tables of the network, which
keep it and grow from it later. `build_in` gives it the heap on the program's memory (`Region`), how many octets that
has, and for later `NoHeap`, which refuses every request. `Makers.build` and `Makers.buildIn` are `build_on` so
called, for any heaps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace NetAccept

abbrev NetSecrets := fictionet_net.net.secrets.Secrets
abbrev NetLimits := fictionet_net.net.limits.Limits
abbrev NetError := fictionet_net.error.BuildError
/-- `A` is the type of the allocator. -/
abbrev Builder := fictionet_net.net.builder.Builder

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

/-- A network on the heap of an allocator `A`, whose tables of UDP sockets grow from a heap `G`. -/
abbrev HeapNet (A G : Type) : Type :=
  fictionet_net.net.Net Unit Unit LinkMemory.owned.M IpMemory.owned.M (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec HeapTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (fictionet_block.table.Table sockets.UdpEntry A) (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (fictionet_net.iface.heap.OnHeap HeapUdpRow A G) StackEffect.StorageSliceVec.UdpAddresses
    (Std.Array U32 4#usize) LinkMemory.owned.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize)
    LinkMemory.owned.Neighbours6 (Std.Array fictionet_layer_link.nd.Router6 2#usize)
    (Std.Array fictionet_layer_link.nd.Dest6 8#usize) (Std.Array fictionet_layer_link.Owed 8#usize)
    LinkMemory.owned.Notices
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) IpMemory.owned.Reassembly IpMemory.owned.Messages
    IpMemory.owned.MessageBytes (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
    (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- What a builder answers. -/
abbrev Answer (A G : Type) : Type := core.result.Result (HeapNet A G) NetError

/-- The sizes of the socket set that `limits` asks for. -/
abbrev sizesOf (limits : NetLimits) : sockets.layout.SocketConfig := ⟨0#u32, limits.tcp, limits.udp⟩

universe u

/-- All the calls. `u` is where the states of a heap live. -/
structure Makers where
  /-- `Limits::new`. -/
  noSockets : Result NetLimits
  tcpSockets : NetLimits → Usize → Result NetLimits
  tcpReceiveBytes : NetLimits → Usize → Result NetLimits
  tcpSendBytes : NetLimits → Usize → Result NetLimits
  tcpEarlyRuns : NetLimits → Usize → Result NetLimits
  tcpResets : NetLimits → Usize → Result NetLimits
  udpSockets : NetLimits → Usize → Result NetLimits
  udpDatagrams : NetLimits → Usize → Result NetLimits
  udpQueueBytes : NetLimits → Usize → Result NetLimits
  neighbors : NetLimits → Usize → Result NetLimits
  packetBytes : NetLimits → Usize → Result NetLimits
  icmpMessages : NetLimits → Usize → Result NetLimits
  builder : fictionet_net.address.HardwareAddress → NetSecrets → NetLimits →
    Result (Builder alloc.alloc.Global false)
  synCookies : ∀ {A : Type} {acquire}, Builder A acquire → Std.Array U8 32#usize → Result (Builder A acquire)
  receiveLimit : ∀ {A : Type} {acquire}, Builder A acquire → Usize → Result (Builder A acquire)
  allocator : ∀ {A B : Type} {acquire}, core.clone.Clone B → Builder A acquire → B → Result (Builder B acquire)
  acquiring : ∀ {A : Type} {acquire}, Builder A acquire → Result (Builder A true)
  tryMemoryBytes : NetLimits → Result (core.result.Result Usize sockets.layout.LayoutError)
  memoryBytes : NetLimits → Result Usize
  /-- `Builder::build`: the builder, the heap, the heap for later, the device and the time, and nothing else. -/
  build : ∀ {A G D : Type} {H : Type u} {acquire : Bool}, device.Device D →
    fictionet_net.iface.heap.Heap H A → fictionet_net.iface.heap.Heap G A → Builder A acquire → H → G → D →
      time.Instant → Result (Answer A G × H × D)
  /-- `Builder::build_in`: the same, on lent octets, and how many they are. -/
  buildIn : ∀ {A D : Type} {H : Type u} {acquire : Bool}, device.Device D →
    fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed → Builder A acquire → Usize → H → D → time.Instant →
      Result (Answer fictionet_block.region.Borrowed fictionet_net.iface.heap.NoHeap × H × D)

/-- The calls that run, as translated. -/
def native : Makers.{u} where
  noSockets := fictionet_net.net.limits.Limits.new
  tcpSockets := fictionet_net.net.limits.Limits.tcp_sockets
  tcpReceiveBytes := fictionet_net.net.limits.Limits.tcp_receive_bytes
  tcpSendBytes := fictionet_net.net.limits.Limits.tcp_send_bytes
  tcpEarlyRuns := fictionet_net.net.limits.Limits.tcp_early_runs
  tcpResets := fictionet_net.net.limits.Limits.tcp_resets
  udpSockets := fictionet_net.net.limits.Limits.udp_sockets
  udpDatagrams := fictionet_net.net.limits.Limits.udp_datagrams
  udpQueueBytes := fictionet_net.net.limits.Limits.udp_queue_bytes
  neighbors := fictionet_net.net.limits.Limits.impl.neighbors
  packetBytes := fictionet_net.net.limits.Limits.impl.packet_bytes
  icmpMessages := fictionet_net.net.limits.Limits.impl.icmp_messages
  builder := fictionet_net.net.NetOwnedTcpBorrowedOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedBlockTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedBlockConnBlockU8BorrowedBlockRunBorrowedBorrowedBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedArrayOwn4BlockNeighbour6BorrowedArrayRouter62ArrayDest68ArrayOwed8BlockOwedUpBorrowedArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4BlockU8BorrowedBlockMessageBorrowedBlockU8BorrowedArrayPathMtu461ArrayPmtu661.builder
  synCookies := fictionet_net.net.builder.Builder.syn_cookies
  receiveLimit := fictionet_net.net.builder.Builder.impl.receive_limit
  allocator := fictionet_net.net.builder.Builder.impl.allocator
  acquiring := fictionet_net.net.builder.Builder.acquiring
  tryMemoryBytes := fictionet_net.net.limits.Limits.try_memory_bytes
  memoryBytes := fictionet_net.net.limits.Limits.memory_bytes
  build := fun driver heap later b h g device now =>
    fictionet_net.net.builder.Builder.build_on driver heap later b none h g device now
  buildIn := fun driver heap b octets h device now =>
    fictionet_net.net.builder.Builder.build_on driver heap (noHeap _) b (some octets) h () device now

end NetAccept
