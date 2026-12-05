import FictionetEngineDns
import DnsEngine.Effect.Slots.ShiftDown

/-! # `Slots::push_front`, the one place proofs read it

Puts `entry` first, in the first free slot: its row takes the entry, the
other entries move down one position (`frontOrder`), and the count grows by
one. Nothing changes when every slot is live. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The first free slot, read from the order at position `count`. -/
def firstFree (s : slots.Slots T N) : U16 := s.order.val.getD s.count.val 0#u16

/-- The order after `push_front`: the entries down one, the first free slot first. -/
def frontOrder (s : slots.Slots T N) : Array U16 N := (shiftedDown s.order s.count).set 0#usize (firstFree s)

/-- What `push_front` does. -/
inductive PushFront (s : slots.Slots T N) (entry : T) : slots.Slots T N → Prop
  | full (full : N.val ≤ s.count.val) : PushFront s entry s
  | room {c : Usize} (room : s.count.val < N.val) (slotIn : (firstFree s).val < N.val)
      (inc : s.count + 1#usize = ok c) :
      PushFront s entry
        { s with
          rows := s.rows.set (UScalar.cast .Usize (firstFree s)) entry
          order := frontOrder s
          count := c }

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The effect of `Slots::push_front`. -/
theorem push_front_effect (copy : core.marker.Copy T) (s s' : slots.Slots T N) (entry : T) :
    slots.Slots.push_front copy s entry = ok s' ↔ PushFront s entry s' := by
  unfold slots.Slots.push_front
  have hol : s.order.val.length = N.val := s.order.property
  have hrl : s.rows.val.length = N.val := s.rows.property
  by_cases h1 : s.count >= N
  · have hv : N.val ≤ s.count.val := by scalar_tac
    simp only [h1, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .full hv
    · intro h; cases h with
      | full _ => rfl
      | room room _ _ => omega
  · have hv : s.count.val < N.val := by scalar_tac
    have hl : s.count.val < s.order.val.length := by omega
    have hget : firstFree s = s.order.val[s.count.val]'hl := by
      simp [firstFree, List.getD, List.getElem?_eq_getElem hl]
    have hidx : Array.index_usize s.order s.count = ok (firstFree s) := by
      rw [hget]; simp [Array.index_usize, List.getElem?_eq_getElem hl]
    have hcast : (UScalar.cast .Usize (firstFree s)).val = (firstFree s).val := by scalar_tac
    simp only [h1, ↓reduceIte, hidx, lift, bind_ok]
    by_cases hs : (firstFree s).val < N.val
    · obtain ⟨rows1, hu, hrows1⟩ := ok_of_spec (Array.update_spec s.rows
        (UScalar.cast .Usize (firstFree s)) entry (by scalar_tac))
      obtain ⟨o2, ho2, ho2v⟩ := ok_of_spec (Array.update_spec (shiftedDown s.order s.count) 0#usize
        (firstFree s) (by scalar_tac))
      have hc : ∃ c : Usize, s.count + 1#usize = ok c := by
        have := UScalar.add_spec (x := s.count) (y := 1#usize) (by scalar_tac)
        cases hm : s.count + 1#usize <;> simp_all
      obtain ⟨c, hc⟩ := hc
      simp only [hu, bind_ok, slots.shift_down, show slots.shift_down_loop s.order s.count =
        ok (shiftedDown s.order s.count) from shift_down_eq s.order s.count, ho2, hc, hrows1, ho2v,
        ok.injEq]
      constructor
      · rintro rfl; exact .room hv hs hc
      · intro h; cases h with
        | full full => omega
        | room _ _ inc => rw [hc, ok.injEq] at inc; rw [inc]; rfl
    · have hnone : Array.update s.rows (UScalar.cast .Usize (firstFree s)) entry =
          fail .arrayOutOfBounds := by
        unfold Array.update
        rw [Array.getElem?_Usize_eq, List.getElem?_eq_none_iff.mpr (by rw [hrl, hcast]; omega)]
      simp only [hnone, bind_fail]
      constructor
      · intro h
        have h1 : (ok s' : Result (slots.Slots T N)) ⦃ fun _ => True ⦄ := by simp
        rw [← h] at h1; simp at h1
      · intro h; cases h with
        | full full => omega
        | room _ slotIn _ => omega

end DnsEffect.Slots
