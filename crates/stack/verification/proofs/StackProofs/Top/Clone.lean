import StackProofs.Acceptance.OnMemory
import TcpLayer.Top.Clone
import UdpLayer.Top.Clone
import IpLayer.Top.Clone
import LinkLayer.Top.Clone
import CoreProofs.Effect.Turn
import Entropy.Ops
import FictionetStack

/-! # `clone` of the stack

`interface_copies` and `set_clone` are about the two halves of a `Net`: the
interface, given a clone of its link, and the socket set, on any memory. A
clone of the interface returns and is equal to the original. A clone of the set
is the set on the clone of its UDP sockets, so it is equal to the original when
that is. Then the same calls give the same results on each, taken alone, the random
values drawn included.
-/

open Aeneas Aeneas.Std Result
open fictionet_stack Machines.Storage

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackClone

/-- A clone of the stack under an interface is the stack, when a clone of its link is the link. -/
theorem stack_copies (R MB : Usize) {link : core.clone.Clone lm.State} (copies : Copies link) :
    Copies (Stack.Insts.CoreCloneClone R MB lm.mem link) := by
  intro x
  have hl := copies x.link
  have hi := IpClone.arrays_copies (m := IpArena.Insts.CoreCloneClone R MB)
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661
      R MB) x.ip
  dsimp only [fictionet_layer_ip.Ip.Insts.CoreCloneClone] at hi
  simp [Stack.Insts.CoreCloneClone.clone, hl, hi]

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

/-- A clone of the interface is the interface, when a clone of its link is the link. -/
theorem interface_copies (R MB : Usize) {link : core.clone.Clone lm.State} (copies : Copies link) :
    Copies (iface.InterfaceOf.Insts.CoreCloneClone R MB lm.mem link) := by
  intro x
  have hc : iface.context.Context.Insts.CoreCloneClone.clone x.cx = ok x.cx := context_copies x.cx
  have hs : Stack.Insts.CoreCloneClone.clone lm.mem link x.stack = ok x.stack := stack_copies R MB copies x.stack
  simp [iface.InterfaceOf.Insts.CoreCloneClone.clone, hc, hs]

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

/-- A clone of the UDP sockets is these sockets on the clone of the layer. -/
theorem udp_sockets_clone
    {udp : core.clone.Clone (fictionet_layer_udp.Udp UM Metas Payload UdpRows Addresses)}
    {entries : core.clone.Clone UdpEntries} (he : Copies entries)
    {x : sockets.udp.UdpSockets UM UdpEntries Metas Payload UdpRows Addresses} {copy}
    (hu : udp.clone x.udp = ok copy) :
    (sockets.udp.UdpSockets.Insts.CoreCloneClone udpMemory udp entries).clone x = ok { x with udp := copy } := by
  have he := he x.entries
  simp [sockets.udp.UdpSockets.Insts.CoreCloneClone.clone, hu, he]

/-- A clone of the socket set is the set on the clone of its UDP sockets. -/
theorem set_clone
    {tcp : core.clone.Clone (sockets.tcp.TcpSockets TM Entries Buffer RunRows Rows Owes)}
    {udp : core.clone.Clone (sockets.udp.UdpSockets UM UdpEntries Metas Payload UdpRows Addresses)}
    (ht : Copies tcp)
    {x : sockets.SocketSet TM UM Entries Buffer RunRows Rows Owes UdpEntries Metas Payload UdpRows Addresses} {copy}
    (hu : udp.clone x.udp = ok copy) :
    (sockets.SocketSet.Insts.CoreCloneClone tcpMemory udpMemory tcp udp).clone x = ok { x with udp := copy } := by
  have ht := ht x.tcp
  simp [sockets.SocketSet.Insts.CoreCloneClone.clone, ht, hu]

end StackClone
