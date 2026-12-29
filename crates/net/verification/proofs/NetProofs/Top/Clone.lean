import FictionetNet
import LinkLayer.Top.Clone
import StackProofs.Top.Clone

/-! # `clone` of a network and of its handles

`net.clone()` on a network that owns its memory (`OwnedNet`) returns, and
gives a network equal to the original: the same connections and datagrams,
the same timers, the same random streams. So the same calls give the same
results on both. `clone` of a handle returns, and gives an equal handle.

Not proved: anything about the clone of a device. `Loopback` is not
translated, and `FixedLoopback` has no theorem.
-/

open Aeneas Aeneas.Std Result
open Machines.Storage

namespace NetClone

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A clone of the interface is the interface, when a clone of its link is the link. -/
theorem interface_copies (R MB : Usize) {link : core.clone.Clone lm.State} (copies : Copies link) :
    Copies (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone R MB lm.mem link) := by
  intro x
  have h : fictionet_stack.iface.InterfaceOf.Insts.CoreCloneClone.clone lm.mem link x.core = ok x.core :=
    StackClone.interface_copies R MB copies x.core
  simp [fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone, h]

theorem net_copies {TM UM Entries Buffer RunRows Rows Owes UdpEntries Metas Payload UdpRows
      Addresses : Type} (R MB : Usize)
    (tcpMemory : fictionet_stack.sockets.TcpMemory TM Entries Buffer RunRows Rows Owes)
    (udpMemory : fictionet_stack.sockets.UdpMemory UM UdpEntries Metas Payload UdpRows Addresses)
    {set : core.clone.Clone (fictionet_stack.sockets.SocketSet TM UM Entries Buffer RunRows Rows
      Owes UdpEntries Metas Payload UdpRows Addresses)} (hset : Copies set)
    {link : core.clone.Clone lm.State} (copies : Copies link) :
    Copies (fictionet_net.net.Net.Insts.CoreCloneClone tcpMemory udpMemory lm.mem set
      (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone R MB lm.mem link)) := by
  intro x
  have hi : fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone lm.mem link x.iface = ok x.iface :=
    interface_copies R MB copies x.iface
  have hs := hset x.sockets
  simp [fictionet_net.net.Net.Insts.CoreCloneClone.clone, hi, hs]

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

/-- A clone of an `OwnedNet` is the network it was made from. -/
theorem owned_net_copies {TM UM : Type} (A : Type) (R MB : Usize) (tcpMemory) (udpMemory) :
    Copies (fictionet_net.net.Net.Insts.CoreCloneClone tcpMemory udpMemory _root_.Link.Calls.LinkMemory.owned.mem
      (StackClone.ownedSet (TM := TM) (UM := UM) tcpMemory udpMemory)
      (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone R MB _root_.Link.Calls.LinkMemory.owned.mem (ownedLink A))) :=
  net_copies R MB tcpMemory udpMemory (StackClone.owned_copies tcpMemory udpMemory) (LinkClone.owned_copies A)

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

end NetClone
