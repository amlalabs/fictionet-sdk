import FictionetRouter.Groups.queue_Queue_remove
import RouterProofs.Effect.Queue.Place

/-! # Effect of `Queue::remove`

This is the only file that unfolds `queue.Queue.remove`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::remove` unlinks `place.at` from the waiting list, updates `first`
or `slots[place.before].next`, updates `last` if needed, and returns the next
place when in bounds. -/
theorem remove_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (place : queue.Place)
    (hat : place.at.val < (slotsIn q.slots).length) :
    ∃ (out : Option queue.Place) (q' : queue.Queue P),
      queue.Queue.remove room q place = ok (out, q') ∧
      let nxt := ((slotsIn q.slots)[place.at.val]).next
      out = (if nxt.val < (slotsIn q.slots).length then some ⟨place.before, nxt⟩ else none) ∧
      q'.free = q.free ∧ q'.at_hand = q.at_hand ∧
      q'.last = (if q.last = place.at then place.before else q.last) ∧
      (∀ hbef : place.before.val < (slotsIn q.slots).length,
        q'.first = q.first ∧
        slotsIn q'.slots =
          (slotsIn q.slots).set place.before.val
            { (slotsIn q.slots)[place.before.val] with next := nxt }) ∧
      (place.before.val ≥ (slotsIn q.slots).length →
        q'.first = nxt ∧ slotsIn q'.slots = slotsIn q.slots) := by
  obtain ⟨all, all_back, hmut, hall, hlen, hlenVal, hback⟩ := Room.change_spec hRoom q.slots
  have hat_s : place.at.val < all.length := by omega
  obtain ⟨s, hidx, hs⟩ := Library.ok_of_spec (Slice.index_usize_spec all place.at hat_s)
  have hs_eq : s = (slotsIn q.slots)[place.at.val] := by simpa only [hall] using hs
  let last' := if q.last = place.at then place.before else q.last
  have hlast_eq : (if q.last = place.at then ok place.before else ok q.last) = ok last' := by
    by_cases h : q.last = place.at <;> simp [h, last']
  by_cases hbef : place.before.val < (slotsIn q.slots).length
  · have hlt_i : place.before < Slice.len all := by
      show place.before.val < (Slice.len all).val; omega
    have hbef_s : place.before.val < all.length := by omega
    obtain ⟨⟨s1, idx_back⟩, hidx1, hs1, hset1⟩ :=
      Library.ok_of_spec (Slice.index_mut_usize_spec all place.before hbef_s)
    let all1 := idx_back { s1 with next := s.next }
    have hall1_val : all1.val = (slotsIn q.slots).set place.before.val { s1 with next := s.next } := by
      simp only [all1, hset1, Slice.set_val_eq, hall]
    have hall1_len : all1.length = all.length := by
      simp only [Slice.length, hall1_val, List.length_set, hall]
    let q' : queue.Queue P := { q with slots := all_back all1, last := last' }
    have hq'_slots : slotsIn q'.slots =
        (slotsIn q.slots).set place.before.val
          { (slotsIn q.slots)[place.before.val] with next := ((slotsIn q.slots)[place.at.val]).next } := by
      have hs1_eq : s1 = (slotsIn q.slots)[place.before.val] := by simpa only [hall] using hs1
      rw [show q'.slots = all_back all1 from rfl, hback all1 hall1_len, hall1_val, hs1_eq, hs_eq]
    have hq'_len : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
      rw [hq'_slots, List.length_set]
    have hplace := place_spec hRoom q' place.before s.next
    refine ⟨if s.next.val < (slotsIn q'.slots).length then some ⟨place.before, s.next⟩ else none,
      q', ?_, ?_, rfl, rfl, rfl, ?_, fun hcontra => by omega⟩
    · unfold queue.Queue.remove
      simp only [hmut, bind_ok, uncurry_apply_pair, hidx, hlt_i, ↓reduceIte, hidx1, hlast_eq]
      rw [show { q with slots := all_back (idx_back { s1 with next := s.next }), last := last' } = q' from rfl,
        hplace, bind_ok]
    · rw [hq'_len, hs_eq]
    · intro _
      exact ⟨rfl, hq'_slots⟩
  · have hlt_i : ¬ (place.before < Slice.len all) := by
      show ¬ (place.before.val < (Slice.len all).val); omega
    let q' : queue.Queue P := { q with slots := all_back all, first := s.next, last := last' }
    have hq'_slots : slotsIn q'.slots = slotsIn q.slots := by
      rw [show q'.slots = all_back all from rfl, hback all rfl, hall]
    have hq'_len : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
      rw [hq'_slots]
    have hplace := place_spec hRoom q' place.before s.next
    refine ⟨if s.next.val < (slotsIn q'.slots).length then some ⟨place.before, s.next⟩ else none,
      q', ?_, ?_, rfl, rfl, rfl, fun hcontra => by omega, ?_⟩
    · unfold queue.Queue.remove
      simp only [hmut, bind_ok, uncurry_apply_pair, hidx, hlt_i, ↓reduceIte, hlast_eq]
      rw [show { q with slots := all_back all, first := s.next, last := last' } = q' from rfl,
        hplace, bind_ok]
    · rw [hq'_len, hs_eq]
    · intro _
      exact ⟨by simp only [q', hs_eq], hq'_slots⟩

end RouterProofs.Queue
