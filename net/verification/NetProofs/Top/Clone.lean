import StackProofs.Top.Clone
import FictionetNet

/-! # `clone` of a network

`net.clone()` on a network that owns its memory (`OwnedNet`) returns, and
gives a network equal to the original: the same connections and datagrams,
the same timers, the same random streams. So the same calls give the same
results on both.

Not proved: anything about the clone of a device. `Loopback` is not
translated, and `FixedLoopback` has no theorem.
-/

open Aeneas Aeneas.Std Result
open Machines.Storage

namespace NetClone

theorem interface_copies (R MB : Usize) :
    Copies (fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone R MB) := by
  intro x
  have h : fictionet_stack.iface.InterfaceOf.Insts.CoreCloneClone.clone x.core = ok x.core :=
    StackClone.interface_copies R MB x.core
  simp [fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone, h]

theorem net_copies {TM UM Entries Buffer RunRows Rows Owes UdpEntries Metas Payload UdpRows
      Addresses : Type} (R MB : Usize)
    (tcpMemory : fictionet_stack.sockets.TcpMemory TM Entries Buffer RunRows Rows Owes)
    (udpMemory : fictionet_stack.sockets.UdpMemory UM UdpEntries Metas Payload UdpRows Addresses)
    {set : core.clone.Clone (fictionet_stack.sockets.SocketSet TM UM Entries Buffer RunRows Rows
      Owes UdpEntries Metas Payload UdpRows Addresses)} (hset : Copies set) :
    Copies (fictionet_net.net.Net.Insts.CoreCloneClone R MB tcpMemory udpMemory set) := by
  intro x
  have hi : fictionet_net.iface.InterfaceOf.Insts.CoreCloneClone.clone x.iface = ok x.iface :=
    interface_copies R MB x.iface
  have hs := hset x.sockets
  simp [fictionet_net.net.Net.Insts.CoreCloneClone.clone, hi, hs]

/-- A clone of an `OwnedNet` is the network it was made from. -/
theorem owned_net_copies {TM UM : Type} (R MB : Usize) (tcpMemory) (udpMemory) :
    Copies (fictionet_net.net.Net.Insts.CoreCloneClone R MB tcpMemory udpMemory
      (StackClone.ownedSet (TM := TM) (UM := UM) tcpMemory udpMemory)) :=
  net_copies R MB tcpMemory udpMemory (StackClone.owned_copies tcpMemory udpMemory)

end NetClone
