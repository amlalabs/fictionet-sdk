import StackProofs.Top.Glue.PollPublicMulticastApplicationState
import IpLayer.Top.Multicast.WriteIgmpPacket
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.Queue.SlotPush

/-! IP's control ring takes one more message when it is not full. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The ring hands out a place when it is not full, and a message written at its front and counted
in is the last one owed. -/
theorem control_append {ip : StackDriven.IpState im} {frames : List StackBoundary.Frame}
    (owes : Owes (ipMem im) ip.host.icmp frames)
    (half : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max)
    (room : ip.host.icmp.len.val < ip.host.icmp.count.val) :
    ∃ place back, icmp.Icmp.slot (ipMem im) ip.host.icmp = ok (some place, back) ∧
      place.length = ip.host.icmp.size.val ∧
      ∀ (octets : List UInt8) (written : Slice U8) (n : Usize)
        (hop : fictionet_core.addresses.Address),
        n.val = octets.length → octets.length ≤ ip.host.icmp.size.val →
        IpLayerMulticast.PacketWritten octets place written →
        Host.Whole.endsMessage ⟨addrOf hop, octets, 0⟩ = true → IpLayerTop.HostMessage octets →
        ∃ ring, icmp.Icmp.push (ipMem im) (back (some written)) n hop = ok ring ∧
          Owes (ipMem im) ring (frames ++ [⟨addrOf hop, octets, 0⟩]) ∧
          ring.count = ip.host.icmp.count ∧ ring.size = ip.host.icmp.size := by
  obtain ⟨place, back, post⟩ := slot_push (ipMem im) StackDriven.ipMem_laws ip.host.icmp frames owes half room
  refine ⟨place, back, post.run, post.slot_length, fun octets written n hop length fits put ends own => ?_⟩
  have front : wire (written.val.take n.val) = octets := by rw [length]; exact put.front
  obtain ⟨ring, pushed⟩ := (post.write_back written (put.length_eq.trans post.slot_length)).push n hop (by omega)
    (by rwa [front]) (by rwa [front])
  exact ⟨ring, pushed.run, front ▸ pushed.owes, pushed.count_eq, pushed.size_eq⟩

end StackGlue.Poll
