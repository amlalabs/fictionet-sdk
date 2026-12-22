import StackProofs.Top.Glue.PollPublicMulticastApplicationState
import IpLayer.Lemmas.Reroute

/-! The native multicast queue receipt extends the same reached owed FIFO. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerQueue IpLayerWire
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem ControlAppended.owes
    {ip ip' : StackDriven.IpState R MB} {hop : addresses.Address}
    {octets : List UInt8} {frames : List StackBoundary.Frame}
    (append : ControlAppended ip ip' hop octets)
    (before : Owes (ipMem R MB) ip.host.icmp frames) :
    Owes (ipMem R MB) ip'.host.icmp (frames ++ [⟨addrOf hop, octets, 0⟩]) := by
  obtain ⟨ms, bs, slices⟩ := before.slices
  obtain rfl : ms = ip.host.icmp.queue.to_slice := (ok.injEq.mp slices.queue_ref).symm
  obtain rfl : bs = ip.host.icmp.bytes.to_slice := (ok.injEq.mp slices.bytes_ref).symm
  have length : frames.length = ip.host.icmp.len.val := before.frames_len
  have room := append.room
  have sizes : ip'.host.icmp.bytes.val.length = ip.host.icmp.bytes.val.length := by simp
  refine {
    count_pos := by rw [append.count_eq]; exact before.count_pos
    start_lt := by rw [append.start_eq, append.count_eq]; exact before.start_lt
    len_le := by rw [append.len_eq, append.count_eq]; omega
    arena_bound := by rw [append.count_eq, append.size_eq]; exact before.arena_bound
    size_le := by rw [append.size_eq]; exact before.size_le
    frames_len := by simp [append.len_eq, length]
    slices := ⟨ip'.host.icmp.queue.to_slice, ip'.host.icmp.bytes.to_slice, ?_⟩ }
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [append.count_eq]
    simpa [Slice.length, Array.to_slice] using slices.message_room
  · rw [append.count_eq, append.size_eq]
    simpa [Slice.length, Array.to_slice] using slices.byte_room
  · intro i index
    simp only [List.length_append, List.length_singleton] at index
    simp only [append.start_eq, append.count_eq, append.size_eq]
    by_cases old : i < frames.length
    · let slot := (ip.host.icmp.start.val + i) % ip.host.icmp.count.val
      have distinct : slot ≠ nextControlSlot ip := by
        intro eq
        exact (Nat.ne_of_lt (by omega : i < ip.host.icmp.len.val))
          (IpLayerReroute.ring_index_inj _ _ _ _ (by omega) room eq)
      obtain ⟨m, atSlot, fits, frame⟩ := slices.slots i old
      have queue := append.other_messages slot distinct
      refine ⟨m, ?_, fits, ?_⟩
      · simpa only [Array.to_slice, Slice.from_val, slot] using queue.trans (by simpa only [Array.to_slice, Slice.from_val, slot] using atSlot)
      rw [List.getElem_append_left old, frame]
      unfold frameAt
      congr 2
      simp only [Array.to_slice, Slice.from_val]
      change (ip.host.icmp.bytes.val.drop (slot * ip.host.icmp.size.val)).take m.len.val =
        (ip'.host.icmp.bytes.val.drop (slot * ip.host.icmp.size.val)).take m.len.val
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, sizes]
      · intro j oldBounds newBounds
        have jlt : j < m.len.val := by
          simp only [List.length_take, List.length_drop] at oldBounds
          omega
        simp only [List.getElem_take, List.getElem_drop]
        have outside : slot * ip.host.icmp.size.val + j < nextControlSlot ip * ip.host.icmp.size.val ∨
            nextControlSlot ip * ip.host.icmp.size.val + octets.length ≤ slot * ip.host.icmp.size.val + j := by
          rcases Nat.lt_or_gt_of_ne distinct with earlier | later
          · left
            have bound := Nat.mul_le_mul_right ip.host.icmp.size.val (show slot + 1 ≤ nextControlSlot ip by omega)
            rw [Nat.add_mul, Nat.one_mul] at bound
            omega
          · right
            have bound := Nat.mul_le_mul_right ip.host.icmp.size.val (show nextControlSlot ip + 1 ≤ slot by omega)
            rw [Nat.add_mul, Nat.one_mul] at bound
            have fitsOctets := append.fits
            omega
        have same := (append.other_octets _ outside).symm
        simp only [List.length_take, List.length_drop] at oldBounds newBounds
        have oldIndex : slot * ip.host.icmp.size.val + j < ip.host.icmp.bytes.val.length := by omega
        have newIndex : slot * ip.host.icmp.size.val + j < ip'.host.icmp.bytes.val.length := by omega
        simp only [List.getElem?_eq_getElem oldIndex, List.getElem?_eq_getElem newIndex] at same
        exact Option.some.inj same
    · have last : i = frames.length := by omega
      subst i
      obtain ⟨n, lenEq, newMessage⟩ := append.message
      refine ⟨⟨n, hop⟩, ?_, lenEq.le.trans append.fits, ?_⟩
      · simpa [length, nextControlSlot, Array.to_slice] using newMessage
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
        have slotEq : (ip.host.icmp.start.val + frames.length) % ip.host.icmp.count.val =
            nextControlSlot ip := by simp [length, nextControlSlot]
        rw [slotEq]
        simp only [frameAt, Array.to_slice, Slice.from_val, wire, lenEq, append.octets_eq]

theorem MulticastReceipt.owes
    {call : MulticastCall} {s out : Stack R MB} {before after : List StackBoundary.Frame}
    {answer : Bool} (receipt : MulticastReceipt call s before answer out after)
    (prior : Owes (ipMem R MB) s.ip.host.icmp before) :
    Owes (ipMem R MB) out.ip.host.icmp after := by
  cases receipt with
  | refused => exact prior
  | ringFull _ _ _ _ same => rwa [same]
  | queued _ _ _ append =>
    exact append.owes prior

#print axioms ControlAppended.owes
#print axioms MulticastReceipt.owes
end StackGlue.Poll
