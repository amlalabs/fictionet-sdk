import IpLayer.Lemmas.Queue.Index
import IpLayer.Inv.Owes

/-! # How the message in one place leaves is written over: the other places keep theirs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {held : List OwedMessage} {ms : Slice icmp.Message} {bs : Slice U8}

/-- The message of place `i` now goes as `r'` says; its octets stay. -/
theorem Holds.set (laws : MemLaws mem) (holds : Holds mem q held) (slices : HoldsSlices mem q held ms bs)
    {i : Nat} (inside : i < held.length) {place : Usize} (at_ : place.val = (q.start.val + i) % q.count.val)
    {r' : icmp.Message} (size : r'.len.val ≤ q.size.val) (sound : (messageAt r' bs q.size.val place.val).Sound)
    (begun : i ≠ 0 → r'.gone.val = 0) :
    ∃ queue, (do
        let (s, back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
        let s ← Slice.update s place r'
        ok (back s)) = ok queue ∧
      Holds mem { q with queue := queue } (held.set i (messageAt r' bs q.size.val place.val)) := by
  have length := holds.held_len
  have most := holds.len_le
  have there : place.val < ms.length :=
    lt_of_lt_of_le (at_ ▸ Nat.mod_lt _ holds.count_pos) slices.message_room
  obtain ⟨back, lend, readBack⟩ := laws.mutM q.queue ms slices.queue_ref
  obtain ⟨written, write, value⟩ := ok_of_spec (Slice.update_spec ms place r' there)
  have octets : written.val = ms.val.set place.val r' := by rw [value, Slice.set_val_eq]
  have same : written.length = ms.length := by simp only [Slice.length, octets, List.length_set]
  refine ⟨back written, by simp only [lend, bind_ok, uncurry_apply_pair, write], { holds with
    held_len := by rw [List.length_set]; exact length
    sound := fun m mem_ => (List.mem_or_eq_of_mem_set mem_).elim (holds.sound m) (· ▸ sound)
    begun := by
      cases held with
      | nil => exact holds.begun
      | cons first rest =>
        cases i with
        | zero => exact holds.begun
        | succ i =>
          exact fun m there => (List.mem_or_eq_of_mem_set there).elim (holds.begun m) (· ▸ begun (Nat.succ_ne_zero i))
    slices := ⟨written, bs, { slices with
      queue_ref := readBack written same
      message_room := same ▸ slices.message_room
      slots := fun j hj => ?_ }⟩ }⟩
  rw [List.length_set] at hj
  by_cases here : j = i
  · subst here
    refine ⟨r', ?_, size, ?_⟩
    · show written.val[_]? = _
      rw [octets, ← at_, List.getElem?_set_self there]
    · rw [List.getElem_set_self, ← at_]
  · obtain ⟨r, stored, fits, message⟩ := slices.slots j hj
    refine ⟨r, ?_, fits, ?_⟩
    · show written.val[_]? = _
      rw [octets, List.getElem?_set_ne, stored]
      rw [at_]
      exact fun clash => here (IpLayerReroute.ring_index_inj _ _ _ _ (by omega) (by omega) clash).symm
    · rw [List.getElem_set_ne (Ne.symm here)]
      exact message

end IpLayerQueue
