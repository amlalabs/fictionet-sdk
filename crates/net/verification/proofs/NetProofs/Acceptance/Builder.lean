import NetProofs.Acceptance.Heap
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Lemmas.StandardMessages

/-! # The calls that make a network

`Makers` has every public call from `Limits::new` and `Net::builder` to `Builder::build`, so that a
wrong one is another instance. `native` has the ones that run: each field is the translated public
function itself, and nothing is written by hand over them.

`Builder::build` and `Builder::build_in` are not translated themselves. Both only call `build_on`: `build` with the
heap of the builder's allocator (`HeapOf`), `build_in` with the heap on the program's memory (`Region`) and how many
octets that has. `Makers.build` and `Makers.buildIn` are `build_on` so called, for any heap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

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
  fictionet_net.net.Net p.TM p.UM p.link.M p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr
    (Std.Array U32 4#usize) p.link.Neighbours (Std.Array fictionet_layer_link.nd.Own 4#usize) p.link.Neighbours6
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) p.link.Notices p.R p.MB

/-- What a builder answers. -/
abbrev Answer (p : PublicProfile) : Type := core.result.Result (Network p) NetError

/-- A network on the heap; `acquire` is whether its UDP sockets may acquire an address. -/
abbrev heapOf {D : Type} (acquire : Bool) (R MB : Usize) (driver : device.Device D) : PublicProfile :=
  .owned R MB driver (if acquire then .Acquiring else .Off)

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
  builder : fictionet_net.address.HardwareAddress → NetSecrets → NetLimits →
    Result (Builder alloc.alloc.Global false 7172#usize standardMessages)
  synCookies : ∀ {A : Type} {acquire R MB}, Builder A acquire R MB → Std.Array U8 32#usize → Result (Builder A acquire R MB)
  receiveLimit : ∀ {A : Type} {acquire R MB}, Builder A acquire R MB → Usize → Result (Builder A acquire R MB)
  allocator : ∀ {A B : Type} {acquire R MB}, core.clone.Clone B → Builder A acquire R MB → B → Result (Builder B acquire R MB)
  acquiring : ∀ {A : Type} {acquire R MB}, Builder A acquire R MB → Result (Builder A true R MB)
  ipArenas : ∀ {A : Type} {acquire R MB} (R2 MB2 : Usize), Builder A acquire R MB → Result (Builder A acquire R2 MB2)
  tryMemoryBytes : NetLimits → Result (core.result.Result Usize sockets.layout.LayoutError)
  memoryBytes : NetLimits → Result Usize
  /-- `Builder::build`: the builder, the heap, the device and the time, and nothing else. -/
  build : ∀ {A D : Type} {H : Type u} {acquire : Bool} {R MB : Usize} (driver : device.Device D),
    fictionet_net.iface.heap.Heap H A → Builder A acquire R MB → H → D → time.Instant →
      Result (Answer (heapOf acquire R MB driver) × H × D)
  /-- `Builder::build_in`: the same, on lent octets, and how many they are. -/
  buildIn : ∀ {A D : Type} {H : Type u} {acquire : Bool} {R MB : Usize} (driver : device.Device D),
    fictionet_net.iface.heap.Heap H fictionet_block.region.Borrowed → Builder A acquire R MB → Usize → H → D → time.Instant →
      Result (Answer (heapOf acquire R MB driver) × H × D)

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
  builder := fictionet_net.net.NetOwnedTcpBorrowedOwnedUdpBorrowedFalseOwnedLinkBorrowedBlockTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedBlockConnBlockU8BorrowedBlockRunBorrowedBorrowedBlockOwedBorrowedBlockUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedBlockSocketBlockMetaBorrowedBlockU8BorrowedBorrowedAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedArrayOwn4BlockNeighbour6BorrowedArrayRouter62ArrayDest68ArrayOwed8BlockOwedUpBorrowed717224320.builder
  synCookies := fictionet_net.net.builder.Builder.syn_cookies
  receiveLimit := fictionet_net.net.builder.Builder.impl.receive_limit
  allocator := fictionet_net.net.builder.Builder.impl.allocator
  acquiring := fictionet_net.net.builder.Builder.acquiring
  ipArenas := fictionet_net.net.builder.Builder.ip_arenas
  tryMemoryBytes := fictionet_net.net.limits.Limits.try_memory_bytes
  memoryBytes := fictionet_net.net.limits.Limits.memory_bytes
  build := fun driver heap b h device now => fictionet_net.net.builder.Builder.build_on driver heap b none h device now
  buildIn := fun driver heap b octets h device now =>
    fictionet_net.net.builder.Builder.build_on driver heap b (some octets) h device now

end NetAccept
