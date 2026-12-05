import FictionetEngineDns

/-! # `slots::shift_up`, the one place proofs read it

`shift_up(order, from, count)` moves the entries at positions `from` to
`count - 1` up one position: afterwards position `i` holds the entry that
was at `i + 1` when `from ≤ i + 1 < count` (and `i + 1` is inside the
array), and keeps its entry otherwise (`shiftUp`). `shift_up_eq` is the
only proof that reads the loop `slots.shift_up_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

private theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

/-- The list with the entries at positions `from` to `count - 1` moved up one. -/
def shiftUp {α : Type} (o : List α) (from_ count : Nat) : List α :=
  o.mapIdx fun i x => if from_ ≤ i + 1 ∧ i + 1 < count then o.getD (i + 1) x else x

theorem shiftUp_length {α : Type} (o : List α) (from_ count : Nat) :
    (shiftUp o from_ count).length = o.length := by
  simp [shiftUp]

theorem shiftUp_getElem? {α : Type} (o : List α) (from_ count i : Nat) :
    (shiftUp o from_ count)[i]? =
      if from_ ≤ i + 1 ∧ i + 1 < count ∧ i + 1 < o.length then o[i + 1]? else o[i]? := by
  unfold shiftUp
  rw [List.getElem?_mapIdx]
  by_cases hi : i < o.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    by_cases hc : from_ ≤ i + 1 ∧ i + 1 < count
    · by_cases hl : i + 1 < o.length
      · simp [hc, hl, List.getD, List.getElem?_eq_getElem hl]
      · simp [hc, hl, List.getD, List.getElem?_eq_none_iff.mpr (by omega : o.length ≤ i + 1)]
    · have hc' : ¬ (from_ ≤ i + 1 ∧ i + 1 < count ∧ i + 1 < o.length) :=
        fun h => hc ⟨h.1, h.2.1⟩
      simp only [hc, hc', ↓reduceIte, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none_iff.mpr (by omega : o.length ≤ i)]
    simp [show ¬ i + 1 < o.length by omega]

theorem shiftUp_of_le {α : Type} (o : List α) (from_ count : Nat) (h : count ≤ from_) :
    shiftUp o from_ count = o := by
  apply List.ext_getElem?; intro i; rw [shiftUp_getElem?]
  simp only [show ¬ (from_ ≤ i + 1 ∧ i + 1 < count ∧ i + 1 < o.length) by omega, ↓reduceIte]

/-- The order after `shift_up`. -/
def shifted (order : Array U16 N) (from_ count : Usize) : Array U16 N :=
  Array.from (shiftUp order.val from_.val count.val) (by rw [shiftUp_length, order.property])

theorem shifted_val (order : Array U16 N) (from_ count : Usize) :
    (shifted order from_ count).val = shiftUp order.val from_.val count.val := by
  simp only [shifted, Array.from_val]

private theorem loop_eq (order cur : Array U16 N) (from_ count k : Usize)
    (hk : from_.val ≤ k.val) (hk2 : k.val ≤ count.val ∨ k.val = from_.val)
    (hcur : cur.val = shiftUp order.val from_.val k.val) :
    slots.shift_up_loop cur count k = ok (shifted order from_ count) := by
  unfold slots.shift_up_loop
  by_cases hc : k < count
  · have hcv : k.val < count.val := hc
    obtain ⟨k1, hk1, hv⟩ := usize_succ k count hcv
    have hlen : cur.val.length = N.val := cur.property
    have hol : order.val.length = N.val := order.property
    simp only [hc, ↓reduceIte]
    by_cases hn : k < N
    · have hnv : k.val < N.val := hn
      by_cases hz : k > 0#usize
      · have hzv : 0 < k.val := by scalar_tac
        obtain ⟨km, hkm, hkmv⟩ := usize_pred k hzv
        have hl : k.val < cur.val.length := by omega
        have hidx : Array.index_usize cur k = ok (cur.val[k.val]'hl) := by
          simp [Array.index_usize, List.getElem?_eq_getElem hl]
        have hko : k.val < order.val.length := by omega
        have hread : cur.val[k.val]'hl = order.val[k.val]'hko := by
          have h1 := shiftUp_getElem? order.val from_.val k.val k.val
          rw [← hcur] at h1
          simp only [show ¬ (from_.val ≤ k.val + 1 ∧ k.val + 1 < k.val ∧
              k.val + 1 < order.val.length) by omega, ↓reduceIte,
            List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hko, Option.some.injEq] at h1
          exact h1
        obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur km (cur.val[k.val]'hl)
          (by scalar_tac))
        simp only [hn, hz, ↓reduceIte, hidx, bind_ok, hkm, hu, hk1]
        rw [hread] at hcur1
        apply loop_eq order cur1 from_ count k1 (by omega) (by omega)
        rw [hcur1, Array.set_val_eq, hv]
        apply List.ext_getElem?; intro i
        rw [List.getElem?_set, hcur, shiftUp_getElem?, shiftUp_getElem?]
        by_cases hi : km.val = i
        · have hil : i < (shiftUp order.val from_.val k.val).length := by
            rw [shiftUp_length]; omega
          simp only [hi, ↓reduceIte, hil]
          simp only [show from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length by omega,
            and_self, ↓reduceIte]
          simp [List.getElem?_eq_getElem hko, show i + 1 = k.val by omega]
        · simp only [hi, ↓reduceIte]
          by_cases hcnd : from_.val ≤ i + 1 ∧ i + 1 < k.val ∧ i + 1 < order.val.length
          · simp only [hcnd, and_self, ↓reduceIte,
              show from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length by omega]
          · simp only [hcnd, ↓reduceIte,
              show ¬ (from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length) by omega]
      · have hzv : k.val = 0 := by scalar_tac
        simp only [hn, hz, ↓reduceIte, hk1, bind_ok]
        apply loop_eq order cur from_ count k1 (by omega) (by omega)
        rw [hcur, hv]
        apply List.ext_getElem?; intro i
        rw [shiftUp_getElem?, shiftUp_getElem?]
        simp only [show ¬ (from_.val ≤ i + 1 ∧ i + 1 < k.val ∧ i + 1 < order.val.length) by omega,
          show ¬ (from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length) by omega,
          ↓reduceIte]
    · have hnv : N.val ≤ k.val := by scalar_tac
      simp only [hn, ↓reduceIte, hk1, bind_ok]
      apply loop_eq order cur from_ count k1 (by omega) (by omega)
      rw [hcur, hv]
      apply List.ext_getElem?; intro i
      rw [shiftUp_getElem?, shiftUp_getElem?]
      by_cases hcnd : from_.val ≤ i + 1 ∧ i + 1 < k.val ∧ i + 1 < order.val.length
      · simp only [hcnd, and_self, ↓reduceIte,
          show from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length by omega]
      · simp only [hcnd, ↓reduceIte,
          show ¬ (from_.val ≤ i + 1 ∧ i + 1 < k.val + 1 ∧ i + 1 < order.val.length) by omega]
  · have hcv : count.val ≤ k.val := by scalar_tac
    simp only [hc, ↓reduceIte]
    congr 1
    rw [Array.eq_iff, hcur, shifted_val]
    rcases hk2 with h | h
    · rw [show k.val = count.val by omega]
    · rw [h, shiftUp_of_le _ _ _ (by omega), shiftUp_of_le _ _ _ (by omega)]
termination_by count.val - k.val
decreasing_by all_goals omega

/-- The effect of `slots::shift_up`. -/
theorem shift_up_eq (order : Array U16 N) (from_ count : Usize) :
    slots.shift_up order from_ count = ok (shifted order from_ count) := by
  unfold slots.shift_up
  exact loop_eq order order from_ count from_ (le_refl _) (Or.inr rfl)
    (shiftUp_of_le _ _ _ (le_refl _)).symm

end DnsEffect.Slots
