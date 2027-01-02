import NetProofs.Acceptance.HeapProfile

/-! # The `clone` of a network on the heap

`ownedNetClone` is the `Clone` that Rust picks for `OwnedNet`. The clone of the network, of its layers and of a row
is the translated code. That of a block, of a table and of a table on its heap asks the program's allocator, so it is
not translated: `CloneallocvecVec`, `tableClone` and `onHeapClone` stand for them.

**Trusted, not proved:** that those three say what the Rust does when the allocator grants what the clone asks for.
When it refuses, `clone` does not return: it ends the program. `docs/proofs.md` says what checks both.

**The clone of the heap.** The clone of a network is on the clone of its heap. Rust 1.101.0 says of an allocator, under
"Equivalent allocators" in the documentation of `core::alloc::Allocator`: "Copying or cloning an allocator creates an
equivalent one, should the `AllocatorClone` trait be implemented." Of
equivalent allocators each may take back the other's blocks. `AnswerAlike` asks that of two heaps, and also that they
answer alike, which Rust does not promise: two networks on one allocator share what it has left, so one of them may be
refused what the other was granted. `CloneHeaps.lean` has clones that answer alike, one of them not equal to its heap,
and one that does not. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_block.table fictionet_net.iface.heap StackEffect.StorageSliceVec

set_option autoImplicit false

namespace NetClone

/-- `clone` of a table: its values, and as many places. -/
def tableClone {T A : Type} (value : core.clone.Clone T) : core.clone.Clone (Table T A) where
  clone table := do
    let written ← (core.clone.CloneallocvecVec value).clone table.written
    ok { table with written }

/-- `clone` of a table that grows: the table, and the heap it grows from. -/
def onHeapClone {T A G : Type} (value : core.clone.Clone T) (heap : core.clone.Clone G) :
    core.clone.Clone (OnHeap T A G) where
  clone rows := do
    let table ← (tableClone value).clone rows.table
    let heap ← heap.clone rows.heap
    ok ⟨table, heap⟩

section
open fictionet_layer_link

/-- `clone` of a link that owns its memory. -/
abbrev ownedLink (A : Type) : core.clone.Clone _root_.Link.Calls.LinkMemory.owned.State :=
  Link.Insts.CoreCloneClone _root_.Link.Calls.LinkMemory.owned.mem
    (nd.Nd.Insts.CoreCloneClone (memory.OwnedLink.Insts.CoreCloneClone A) _root_.Link.Calls.LinkMemory.owned.mem
      (core.clone.CloneArray 4#usize nd.Own.Insts.CoreCloneClone)
      (core.clone.CloneallocvecVec nd.Neighbour6.Insts.CoreCloneClone)
      (core.clone.CloneArray 2#usize nd.Router6.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize nd.Dest6.Insts.CoreCloneClone))
    (core.clone.CloneArray 4#usize core.clone.CloneU32)
    (core.clone.CloneallocvecVec Neighbour.Insts.CoreCloneClone)
    (core.clone.CloneArray 8#usize Owed.Insts.CoreCloneClone)
    (core.clone.CloneallocvecVec OwedUp.Insts.CoreCloneClone)

end

section
open fictionet_layer_ip
open _root_.Ip.Calls (MessageMemory)

/-- `clone` of an IP layer that owns its memory. -/
abbrev ownedIp (A : Type) (octets : MessageMemory) (bytes : core.clone.Clone octets.MessageBytes) :
    core.clone.Clone octets.owned.State :=
  Ip.Insts.CoreCloneClone octets.owned.mem
    (Host.Insts.CoreCloneClone octets.owned.mem
      (icmp.Icmp.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A octets.MessageBytes) octets.owned.mem
        (core.clone.CloneallocvecVec icmp.Message.Insts.CoreCloneClone) bytes)
      (core.clone.CloneArray 4#usize Cidr4.Insts.CoreCloneClone)
      (core.clone.CloneArray 4#usize Cidr6.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize routes.Route4.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize routes.Route6.Insts.CoreCloneClone)
      (core.clone.CloneArray 61#usize PathMtu4.Insts.CoreCloneClone)
      (core.clone.CloneArray 61#usize Pmtu6.Insts.CoreCloneClone))
    (reasm.Reassembly.Insts.CoreCloneClone (memory.OwnedIp.Insts.CoreCloneClone A octets.MessageBytes) octets.owned.mem
      (core.clone.CloneallocvecVec core.clone.CloneU8)
      (core.clone.CloneArray 4#usize reasm.Slot.Insts.CoreCloneClone))

end

/-- `clone` of an `OwnedNet`: its link is on vectors, and its IP layer but for the octets of its ICMP messages; these and its sockets
of both kinds are in tables that grow. -/
noncomputable abbrev ownedNetClone {A G : Type} (acquire : Bool) {later : Heap G A} (grows : NetAccept.Grows later) (heap : core.clone.Clone G) :=
  let tcpMemory := NetCalls.ownedTcp later
  let udpMemory := NetCalls.ownedUdp acquire later
  let ip := (NetCalls.messagesOn grows).owned
  fictionet_net.net.Net.Insts.CoreCloneClone tcpMemory udpMemory _root_.Link.Calls.LinkMemory.owned.mem ip.mem
    (sockets.SocketSet.Insts.CoreCloneClone tcpMemory udpMemory
      (sockets.tcp.TcpSockets.Insts.CoreCloneClone tcpMemory
        (fictionet_layer_tcp.Tcp.Insts.CoreCloneClone tcpMemory.fictionet_layer_tcpmemoryMemoryInst
          (onHeapClone (A := A) (fictionet_layer_tcp.conn.Conn.Insts.CoreCloneClone
            (core.clone.CloneallocvecVec core.clone.CloneU8)
            (core.clone.CloneallocvecVec fictionet_layer_tcp.assemble.Run.Insts.CoreCloneClone)) heap)
          (core.clone.CloneallocvecVec fictionet_layer_tcp.Owed.Insts.CoreCloneClone))
        (tableClone (A := A) sockets.TcpEntry.Insts.CoreCloneClone))
      (sockets.udp.UdpSockets.Insts.CoreCloneClone udpMemory
        (fictionet_layer_udp.Udp.Insts.CoreCloneClone udpMemory.fictionet_layer_udpmemoryMemoryInst
          (onHeapClone (A := A) (fictionet_layer_udp.Socket.Insts.CoreCloneClone
            (core.clone.CloneallocvecVec fictionet_layer_udp.Meta.Insts.CoreCloneClone)
            (core.clone.CloneallocvecVec core.clone.CloneU8)) heap)
          (fictionet_layer_udp.memory.Addresses.Insts.CoreCloneClone
            (core.clone.CloneArray 4#usize core.clone.CloneU32)
            (core.clone.CloneArray 4#usize core.clone.CloneU128)))
        (tableClone (A := A) sockets.UdpEntry.Insts.CoreCloneClone)))
    (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone _root_.Link.Calls.LinkMemory.owned.mem ip.mem
      (iface.InterfaceOf.Insts.CoreCloneClone _root_.Link.Calls.LinkMemory.owned.mem ip.mem
        (Stack.Insts.CoreCloneClone _root_.Link.Calls.LinkMemory.owned.mem ip.mem
          (ownedLink A) (ownedIp A (NetCalls.messagesOn grows) (onHeapClone core.clone.CloneU8 heap)))))

/-- `same` tells heaps that answer alike: what the one answers, the other answers too, and they stay the same. The
other takes back what the one gave. -/
structure AnswerAlike {A G : Type} (heap : Heap G A) (same : G → G → Prop) : Prop where
  places : ∀ {T : Type} {clone : core.clone.Clone T} {g g' h : G} {n : Usize} {value : T} {answer}, same g g' →
    heap.places clone g n value = ok (answer, h) → ∃ h', heap.places clone g' n value = ok (answer, h') ∧ same h h'
  grow : ∀ {T : Type} {g g' h : G} {table table' : Table T A} {places : Usize} {grown}, same g g' →
    heap.grow g table places = ok (grown, h, table') → ∃ h', heap.grow g' table places = ok (grown, h', table') ∧ same h h'
  give_back : ∀ {T : Type} {g g' h : G} {held : T}, same g g' →
    heap.give_back g held = ok h → ∃ h', heap.give_back g' held = ok h' ∧ same h h'

end NetClone
