import FictionetRouter.Groups.queue_Queue_append
import RouterProofs.Inv.Room

/-! # Effect of `Queue::append`

This is the only file that unfolds `queue.Queue.append`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::append` links `q.at_hand` onto the tail of the waiting list and
installs `at_` as the new `at_hand`. -/
theorem append_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (at_ : Usize)
    (hat : q.at_hand.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.append room q at_ = ok q' ∧
      let s0 := (slotsIn q.slots)[q.at_hand.val]
      let base := (slotsIn q.slots).set q.at_hand.val { s0 with next := queue.END }
      q'.last = q.at_hand ∧ q'.free = q.free ∧ q'.at_hand = at_ ∧
      (∀ hlast : q.last.val < (slotsIn q.slots).length,
        q'.first = q.first ∧
        slotsIn q'.slots =
          base.set q.last.val { base[q.last.val]'(by simp only [base, List.length_set]; exact hlast) with
            next := q.at_hand }) ∧
      (q.last.val ≥ (slotsIn q.slots).length →
        q'.first = q.at_hand ∧ slotsIn q'.slots = base) := by
  obtain ⟨all, all_back, hmut, hall, hlen, _, hback⟩ := Room.change_spec hRoom q.slots
  have hat_s : q.at_hand.val < all.length := by omega
  obtain ⟨⟨s, idx_back0⟩, hidx0, hs0, hset0⟩ :=
    Library.ok_of_spec (Slice.index_mut_usize_spec all q.at_hand hat_s)
  let all1 := idx_back0 { s with next := queue.END }
  have hall1_val : all1.val =
      (slotsIn q.slots).set q.at_hand.val { (slotsIn q.slots)[q.at_hand.val] with next := queue.END } := by
    have hs0_eq : s = (slotsIn q.slots)[q.at_hand.val] := by simpa only [hall] using hs0
    simp only [all1, hset0, Slice.set_val_eq, hall, hs0_eq]
  have hall1_len : all1.length = all.length := by
    simp only [Slice.length, hall1_val, List.length_set, hall]
  have hall1_lenVal : (Slice.len all1).val = (slotsIn q.slots).length := by
    rw [Slice.len_val, hall1_len, hlen]
  by_cases hlast : q.last.val < (slotsIn q.slots).length
  · have hlt_i : q.last < Slice.len all1 := by
      show q.last.val < (Slice.len all1).val; omega
    have hlast_s1 : q.last.val < all1.length := by omega
    obtain ⟨⟨s1, idx_back1⟩, hidx1, hs1, hset1⟩ :=
      Library.ok_of_spec (Slice.index_mut_usize_spec all1 q.last hlast_s1)
    let all2 := idx_back1 { s1 with next := q.at_hand }
    have hall2_val : all2.val = all1.val.set q.last.val { s1 with next := q.at_hand } := by
      simp only [all2, hset1, Slice.set_val_eq]
    have hall2_len : all2.length = all.length := by
      simp only [Slice.length, hall2_val, List.length_set, hall1_val, hall]
    refine ⟨{ q with slots := all_back all2, last := q.at_hand, at_hand := at_ }, ?_, ?_⟩
    · have hlt_i' : q.last < Slice.len (idx_back0 { s with next := queue.END }) := hlt_i
      have hidx1' : (idx_back0 { s with next := queue.END }).index_mut_usize q.last = ok (s1, idx_back1) := hidx1
      unfold queue.Queue.append
      simp only [hmut, bind_ok, uncurry_apply_pair, hidx0, hlt_i', ↓reduceIte, hidx1', all2]
    · refine ⟨rfl, rfl, rfl, ?_, fun hcontra => by omega⟩
      intro _
      refine ⟨rfl, ?_⟩
      rw [hback all2 hall2_len, hall2_val]
      simp only [hs1, hall1_val]
  · have hlt_i : ¬ (q.last < Slice.len all1) := by
      show ¬ (q.last.val < (Slice.len all1).val); omega
    refine ⟨{ q with slots := all_back all1, first := q.at_hand, last := q.at_hand, at_hand := at_ }, ?_, ?_⟩
    · have hlt_i' : ¬ (q.last < Slice.len (idx_back0 { s with next := queue.END })) := hlt_i
      unfold queue.Queue.append
      simp only [hmut, bind_ok, uncurry_apply_pair, hidx0, hlt_i', ↓reduceIte, all1]
    · refine ⟨rfl, rfl, rfl, fun hcontra => by omega, ?_⟩
      intro _
      exact ⟨rfl, by rw [hback all1 hall1_len, hall1_val]⟩

end RouterProofs.Queue
