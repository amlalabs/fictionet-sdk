import IpLayer.Top.OwnedClone
import LinkLayer.Top.Clone
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Clone
import NetProofs.Acceptance.CloneOwned

/-! # `clone` of a network and of its handles

`net.clone()` on a network that owns its memory (`OwnedNet`) returns, and
gives the network on the clones of its heap, one with the octets of its ICMP
messages, one with the TCP sockets and one with the UDP sockets: the same connections and
datagrams, the same places, the same timers, the same random streams. When
the clone of the heap is that heap, the two are equal: from there on the
same calls give the same results on each, taken alone. When it is another
heap that answers alike, the tables of each grow alike
(`Lemmas/Calls/GrowAlike.lean`). `clone` of a handle returns, and gives an
equal handle.

Here each network has a copy of the state of the heap. A program that clones
a network on a reference to an allocator has one allocator behind both: what
the one network takes, the other may then be refused.

Not proved: that every call answers alike on two networks whose heaps answer
alike and are not equal, and anything about the clone of a device. `Loopback` is not
translated, and `FixedLoopback` has no theorem.
-/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open fictionet_stack fictionet_block.table fictionet_net.iface.heap StackEffect.StorageSliceVec

namespace NetClone

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- A clone of the interface is the interface on the clone of the one in it. -/
theorem interface_clone {inner : core.clone.Clone (ifaceOn! lm im)} {core copy : ifaceOn! lm im}
    (h : inner.clone core = ok copy) :
    (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone lm.mem im.mem inner).clone ⟨core⟩ = ok ⟨copy⟩ := by
  simp [fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone, h]

/-- A clone of a network is the network on the clones of its interface and of its sockets. -/
theorem net_clone {TM UM Entries Buffer RunRows Rows Owes UdpEntries Metas Payload UdpRows
      Addresses : Type}
    (tcpMemory : fictionet_stack.sockets.TcpMemory TM Entries Buffer RunRows Rows Owes)
    (udpMemory : fictionet_stack.sockets.UdpMemory UM UdpEntries Metas Payload UdpRows Addresses)
    {set : core.clone.Clone (fictionet_stack.sockets.SocketSet TM UM Entries Buffer RunRows Rows
      Owes UdpEntries Metas Payload UdpRows Addresses)}
    {inner : core.clone.Clone (ifaceOn! lm im)} {x} {copy core} (inside : inner.clone x.iface.core = ok core)
    (hs : set.clone x.sockets = ok copy) :
    (fictionet_net.net.Net.Insts.CoreCloneClone tcpMemory udpMemory lm.mem im.mem set
      (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone lm.mem im.mem inner)).clone x =
      ok { x with iface.core := core, sockets := copy } := by
  have hi : fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone lm.mem im.mem inner x.iface = ok ⟨core⟩ :=
    interface_clone inside
  simp [fictionet_net.net.Net.Insts.CoreCloneClone.clone, hi, hs]

theorem table_copies {T A : Type} {value : core.clone.Clone T} (copies : Copies value) :
    Copies (tableClone (A := A) value) := by
  intro table
  have written : alloc.vec.CloneVec.clone value table.written = ok table.written := copies_vec copies table.written
  simp [tableClone, written]

theorem on_heap_clone {T A G : Type} {value : core.clone.Clone T} (copies : Copies value) {heap : core.clone.Clone G}
    {rows : OnHeap T A G} {g : G} (run : heap.clone rows.heap = ok g) :
    (onHeapClone value heap).clone rows = ok { rows with heap := g } := by
  simp [onHeapClone, table_copies copies rows.table, run]

/-- **A clone of an `OwnedNet` is the network it was made from, each of its tables on the clone of its heap.** -/
theorem owned_net_clone {A G : Type} (acquire : Bool) {later : Heap G A} (grows : NetAccept.Grows later) {heap : core.clone.Clone G}
    {net} {g₀ g g' : G} (messages : heap.clone net.iface.core.stack.ip.host.icmp.bytes.heap = ok g₀) (tcp : heap.clone net.sockets.tcp.host.rows.heap = ok g)
    (udp : heap.clone net.sockets.udp.udp.rows.heap = ok g') :
    (ownedNetClone acquire grows heap).clone net =
      ok { net with iface.core.stack.ip.host.icmp.bytes.heap := g₀, sockets.tcp.host.rows.heap := g, sockets.udp.udp.rows.heap := g' } :=
  net_clone _ _ (StackClone.interface_clone (StackClone.stack_clone (LinkClone.owned_copies A)
    (IpClone.owned_clone A (NetCalls.messagesOn grows) (on_heap_clone (fun _ => rfl) messages))))
    (StackClone.set_clone _ _
    (StackClone.tcp_sockets_clone _ (table_copies StackClone.tcp_entry_copies)
      (TcpClone.tcp_clone _ (copies_vec TcpClone.owed_copies)
        (on_heap_clone (TcpClone.conn_copies (copies_vec fun _ => rfl) (copies_vec TcpClone.run_copies)) tcp)))
    (StackClone.udp_sockets_clone _ (table_copies StackClone.udp_entry_copies)
      (UdpClone.udp_clone _ (UdpClone.addresses_copies (copies_array (fun _ => rfl) _) (copies_array (fun _ => rfl) _))
        (on_heap_clone (UdpClone.socket_copies (copies_vec UdpClone.meta_copies) (copies_vec fun _ => rfl)) udp))))

/-- It is that network when the clone of the heap is that heap. -/
theorem owned_net_copies {A G : Type} (acquire : Bool) {later : Heap G A} (grows : NetAccept.Grows later) {heap : core.clone.Clone G}
    (same_heap : Copies heap) : Copies (ownedNetClone acquire grows heap) :=
  fun _ => owned_net_clone acquire grows (same_heap _) (same_heap _) (same_heap _)

theorem tcp_listener_copies :
    Copies fictionet_net.net.handles.TcpListener.Insts.CoreCloneClone := by
  intro x
  have h : fictionet_stack.sockets.listener.Listening.Insts.CoreCloneClone.clone x.listening =
      ok x.listening :=
    StackClone.listening_copies x.listening
  simp [fictionet_net.net.handles.TcpListener.Insts.CoreCloneClone.clone, h]

theorem tcp_stream_copies : Copies fictionet_net.net.handles.TcpStream.Insts.CoreCloneClone := by
  intro x
  have h : fictionet_stack.sockets.TcpHandle.Insts.CoreCloneClone.clone x.h = ok x.h :=
    StackClone.tcp_handle_copies x.h
  simp [fictionet_net.net.handles.TcpStream.Insts.CoreCloneClone.clone, h]

theorem udp_socket_copies : Copies fictionet_net.net.handles.UdpSocket.Insts.CoreCloneClone := by
  intro x
  have h : fictionet_stack.sockets.UdpHandle.Insts.CoreCloneClone.clone x.h = ok x.h :=
    StackClone.udp_handle_copies x.h
  simp [fictionet_net.net.handles.UdpSocket.Insts.CoreCloneClone.clone, h]

theorem bootstrap_socket_copies :
    Copies fictionet_net.net.handles.BootstrapSocket.Insts.CoreCloneClone := by
  intro x
  have h : fictionet_stack.sockets.UdpHandle.Insts.CoreCloneClone.clone x.h = ok x.h :=
    StackClone.udp_handle_copies x.h
  simp [fictionet_net.net.handles.BootstrapSocket.Insts.CoreCloneClone.clone, h]

#print axioms owned_net_clone
#print axioms owned_net_copies

end NetClone
