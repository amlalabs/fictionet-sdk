import StackProofs.Acceptance.OnMemory
import TcpLayer.Top.Clone
import UdpLayer.Top.Clone
import IpLayer.Top.Clone
import LinkLayer.Top.Clone
import CoreProofs.Effect.Turn
import Entropy.Ops
import FictionetStack

/-! # `clone` of the stack

`interface_copies` and `owned_copies` are about the two halves of a `Net`:
the interface, on arrays, with no hypothesis, and the socket set, on vectors
as `OwnedNet` keeps it. A clone of either returns and is equal to the
original. So the same calls give the same results on both, the random values
drawn included.
-/

open Aeneas Aeneas.Std Result
open fictionet_stack Machines.Storage

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackClone

/-- A clone of the stack under an interface is the stack. -/
theorem stack_copies (R MB : Usize) : Copies (Stack.Insts.CoreCloneClone R MB) := by
  intro x
  have ha := UdpClone.addresses_copies
    (copies_array (c := core.clone.CloneU32) (fun _ => rfl) 4#usize)
    (copies_array (c := core.clone.CloneU128) (fun _ => rfl) 4#usize) x.addresses
  have hl := LinkClone.arrays_copies x.link
  have hi := IpClone.arrays_copies (m := IpArena.Insts.CoreCloneClone R MB)
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
      R MB) x.ip
  have ht := TurnClone.turn_copies x.turn
  dsimp only [fictionet_layer_udp.memory.Addresses.Insts.CoreCloneClone] at ha
  dsimp only [fictionet_layer_link.Link.Insts.CoreCloneClone] at hl
  dsimp only [fictionet_layer_ip.Ip.Insts.CoreCloneClone] at hi
  dsimp only [fictionet_core.layer.Turn.Insts.CoreCloneClone] at ht
  simp [Stack.Insts.CoreCloneClone.clone, Lookups.Insts.CoreCloneClone.clone, ha, hl, hi, ht, BuiltinClone, lift]

theorem addressing_copies : Copies iface.Addressing.Insts.CoreCloneClone := fun _ => rfl

theorem instant_copies : Copies time.Instant.Insts.CoreCloneClone := fun _ => rfl

theorem tcp_handle_copies : Copies sockets.TcpHandle.Insts.CoreCloneClone := fun _ => rfl

theorem udp_handle_copies : Copies sockets.UdpHandle.Insts.CoreCloneClone := fun _ => rfl

theorem tcp_entry_copies : Copies sockets.TcpEntry.Insts.CoreCloneClone := fun _ => rfl

theorem udp_entry_copies : Copies sockets.UdpEntry.Insts.CoreCloneClone := fun _ => rfl

theorem listening_copies : Copies sockets.listener.Listening.Insts.CoreCloneClone := fun _ => rfl

theorem context_copies : Copies iface.context.Context.Insts.CoreCloneClone := by
  intro x
  have ha := IpClone.given_addrs_copies x.given_addrs
  have hr := IpClone.given_routes_copies x.given_routes
  dsimp only [fictionet_layer_ip.given.GivenAddrs.Insts.CoreCloneClone] at ha
  dsimp only [fictionet_layer_ip.given.GivenRoutes.Insts.CoreCloneClone] at hr
  have hg : iface.Addressing.Insts.CoreCloneClone.clone x.addressing = ok x.addressing :=
    addressing_copies x.addressing
  simp [iface.context.Context.Insts.CoreCloneClone.clone, EntropyProofs.clone_spec, ha, hr, hg,
    lift]

/-- A clone of the interface is the interface. -/
theorem interface_copies (R MB : Usize) : Copies (iface.InterfaceOf.Insts.CoreCloneClone R MB) := by
  intro x
  have hc : iface.context.Context.Insts.CoreCloneClone.clone x.cx = ok x.cx := context_copies x.cx
  have hs : Stack.Insts.CoreCloneClone.clone lm.mem x.stack = ok x.stack := stack_copies R MB x.stack
  have hi : time.Instant.Insts.CoreCloneClone.clone x.now = ok x.now := instant_copies x.now
  simp [iface.InterfaceOf.Insts.CoreCloneClone.clone, hc, hs, hi, lift]

variable {TM UM Entries Buffer RunRows Rows Owes UdpEntries Metas Payload UdpRows Addresses : Type}
  (tcpMemory : sockets.TcpMemory TM Entries Buffer RunRows Rows Owes)
  (udpMemory : sockets.UdpMemory UM UdpEntries Metas Payload UdpRows Addresses)

theorem tcp_sockets_copies
    {tcp : core.clone.Clone (fictionet_layer_tcp.Tcp TM Buffer RunRows Rows Owes)}
    {entries : core.clone.Clone Entries} (ht : Copies tcp) (he : Copies entries) :
    Copies (sockets.tcp.TcpSockets.Insts.CoreCloneClone tcpMemory tcp entries) := by
  intro x
  have ht := ht x.host
  have he := he x.entries
  simp [sockets.tcp.TcpSockets.Insts.CoreCloneClone.clone, ht, he]

theorem udp_sockets_copies
    {udp : core.clone.Clone (fictionet_layer_udp.Udp UM Metas Payload UdpRows Addresses)}
    {entries : core.clone.Clone UdpEntries} (hu : Copies udp) (he : Copies entries) :
    Copies (sockets.udp.UdpSockets.Insts.CoreCloneClone udpMemory udp entries) := by
  intro x
  have hu := hu x.udp
  have he := he x.entries
  simp [sockets.udp.UdpSockets.Insts.CoreCloneClone.clone, hu, he]

/-- A clone of the socket set is the set, when the clones of its TCP and its
UDP sockets are what they were made from. -/
theorem set_copies
    {tcp : core.clone.Clone (sockets.tcp.TcpSockets TM Entries Buffer RunRows Rows Owes)}
    {udp : core.clone.Clone (sockets.udp.UdpSockets UM UdpEntries Metas Payload UdpRows Addresses)}
    (ht : Copies tcp) (hu : Copies udp) :
    Copies (sockets.SocketSet.Insts.CoreCloneClone tcpMemory udpMemory tcp udp) := by
  intro x
  have ht := ht x.tcp
  have hu := hu x.udp
  simp [sockets.SocketSet.Insts.CoreCloneClone.clone, ht, hu]

/-- The `Clone` that Rust picks for the socket set of `OwnedNet` in
`crates/net/src/net.rs`: the standard library's on every vector, and the clone of
each row in it. -/
abbrev ownedSet
    (tcpMemory : sockets.TcpMemory TM (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (udpMemory : sockets.UdpMemory UM (alloc.vec.Vec sockets.UdpEntry)
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
        (alloc.vec.Vec U8)))
      (fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize))) :=
  sockets.SocketSet.Insts.CoreCloneClone tcpMemory udpMemory
    (sockets.tcp.TcpSockets.Insts.CoreCloneClone tcpMemory
      (fictionet_layer_tcp.Tcp.Insts.CoreCloneClone tcpMemory.fictionet_layer_tcpmemoryMemoryInst
        (core.clone.CloneallocvecVec (fictionet_layer_tcp.conn.Conn.Insts.CoreCloneClone
          (core.clone.CloneallocvecVec core.clone.CloneU8)
          (core.clone.CloneallocvecVec fictionet_layer_tcp.assemble.Run.Insts.CoreCloneClone)))
        (core.clone.CloneallocvecVec fictionet_layer_tcp.Owed.Insts.CoreCloneClone))
      (core.clone.CloneallocvecVec sockets.TcpEntry.Insts.CoreCloneClone))
    (sockets.udp.UdpSockets.Insts.CoreCloneClone udpMemory
      (fictionet_layer_udp.Udp.Insts.CoreCloneClone udpMemory.fictionet_layer_udpmemoryMemoryInst
        (core.clone.CloneallocvecVec (fictionet_layer_udp.Socket.Insts.CoreCloneClone
          (core.clone.CloneallocvecVec fictionet_layer_udp.Meta.Insts.CoreCloneClone)
          (core.clone.CloneallocvecVec core.clone.CloneU8)))
        (fictionet_layer_udp.memory.Addresses.Insts.CoreCloneClone
          (core.clone.CloneArray 4#usize core.clone.CloneU32)
          (core.clone.CloneArray 4#usize core.clone.CloneU128)))
      (core.clone.CloneallocvecVec sockets.UdpEntry.Insts.CoreCloneClone))

/-- A clone of the socket set of `OwnedNet` is the set. -/
theorem owned_copies (tcpMemory) (udpMemory) :
    Copies (ownedSet (TM := TM) (UM := UM) tcpMemory udpMemory) :=
  set_copies tcpMemory udpMemory
    (tcp_sockets_copies _ (TcpClone.owned_copies _) (copies_vec tcp_entry_copies))
    (udp_sockets_copies _
      (UdpClone.owned_copies _ (UdpClone.addresses_copies (copies_array (fun _ => rfl) _)
        (copies_array (fun _ => rfl) _)))
      (copies_vec udp_entry_copies))

end StackClone
