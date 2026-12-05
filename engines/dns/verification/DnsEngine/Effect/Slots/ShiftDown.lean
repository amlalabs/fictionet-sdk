import FictionetEngineDns

/-! # `slots::shift_down`, the one place proofs read it

`shift_down(order, count)` moves the entries at positions `0` to
`count - 1` down one position, from the last one: afterwards position `i`
holds the entry that was at `i - 1` when `1 ≤ i ≤ count`, and keeps its
entry otherwise (`shiftDown`). `shift_down_eq` is the only proof that reads
the loop `slots.shift_down_loop`. -/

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

/-- The list with the entries at positions `0` to `count - 1` moved down one. -/
def shiftDown {α : Type} (o : List α) (count : Nat) : List α :=
  o.mapIdx fun i x => if 1 ≤ i ∧ i ≤ count then o.getD (i - 1) x else x

theorem shiftDown_length {α : Type} (o : List α) (count : Nat) :
    (shiftDown o count).length = o.length := by
  simp [shiftDown]

theorem shiftDown_getElem? {α : Type} (o : List α) (count i : Nat) :
    (shiftDown o count)[i]? =
      if 1 ≤ i ∧ i ≤ count ∧ i < o.length then o[i - 1]? else o[i]? := by
  unfold shiftDown
  rw [List.getElem?_mapIdx]
  by_cases hi : i < o.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    by_cases hc : 1 ≤ i ∧ i ≤ count
    · simp [hc, hi, List.getD, List.getElem?_eq_getElem (show i - 1 < o.length by omega)]
    · simp [hc]; omega
  · rw [List.getElem?_eq_none_iff.mpr (by omega : o.length ≤ i)]
    simp [hi]

/-- The partial shift: positions `k + 1` to `count` moved. -/
private def shiftDownFrom {α : Type} (o : List α) (k count : Nat) : List α :=
  o.mapIdx fun i x => if k < i ∧ i ≤ count then o.getD (i - 1) x else x

private theorem shiftDownFrom_getElem? {α : Type} (o : List α) (k count i : Nat) :
    (shiftDownFrom o k count)[i]? =
      if k < i ∧ i ≤ count ∧ i < o.length then o[i - 1]? else o[i]? := by
  unfold shiftDownFrom
  rw [List.getElem?_mapIdx]
  by_cases hi : i < o.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    by_cases hc : k < i ∧ i ≤ count
    · simp [hc, hi, List.getD, List.getElem?_eq_getElem (show i - 1 < o.length by omega)]
    · simp [hc]; omega
  · rw [List.getElem?_eq_none_iff.mpr (by omega : o.length ≤ i)]
    simp [hi]

private theorem shiftDownFrom_length {α : Type} (o : List α) (k count : Nat) :
    (shiftDownFrom o k count).length = o.length := by
  simp [shiftDownFrom]

/-- The order after `shift_down`. -/
def shiftedDown (order : Array U16 N) (count : Usize) : Array U16 N :=
  Array.from (shiftDown order.val count.val) (by rw [shiftDown_length, order.property])

theorem shiftedDown_val (order : Array U16 N) (count : Usize) :
    (shiftedDown order count).val = shiftDown order.val count.val := by
  simp only [shiftedDown, Array.from_val]

private theorem loop_eq (order cur : Array U16 N) (count k : Usize) (hk : k.val ≤ count.val)
    (hcur : cur.val = shiftDownFrom order.val k.val count.val) :
    slots.shift_down_loop cur k = ok (shiftedDown order count) := by
  unfold slots.shift_down_loop
  have hol : order.val.length = N.val := order.property
  have hlen : cur.val.length = N.val := cur.property
  by_cases hz : k > 0#usize
  · have hzv : 0 < k.val := by scalar_tac
    obtain ⟨km, hkm, hkmv⟩ := usize_pred k hzv
    simp only [hz, ↓reduceIte]
    by_cases hn : k < N
    · have hnv : k.val < N.val := hn
      have hl : km.val < cur.val.length := by omega
      have hidx : Array.index_usize cur km = ok (cur.val[km.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      have hko : km.val < order.val.length := by omega
      have hread : cur.val[km.val]'hl = order.val[km.val]'hko := by
        have h1 := shiftDownFrom_getElem? order.val k.val count.val km.val
        rw [← hcur] at h1
        simp only [show ¬ (k.val < km.val ∧ km.val ≤ count.val ∧ km.val < order.val.length) by omega,
          ↓reduceIte, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hko,
          Option.some.injEq] at h1
        exact h1
      obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur k (cur.val[km.val]'hl)
        (by scalar_tac))
      simp only [hn, ↓reduceIte, hkm, hidx, bind_ok, hu]
      rw [hread] at hcur1
      apply loop_eq order cur1 count km (by omega)
      rw [hcur1, Array.set_val_eq]
      apply List.ext_getElem?; intro i
      rw [List.getElem?_set, hcur, shiftDownFrom_getElem?, shiftDownFrom_getElem?]
      by_cases hi : k.val = i
      · simp only [hi, ↓reduceIte, shiftDownFrom_length, show i < order.val.length by omega]
        simp only [show km.val < i ∧ i ≤ count.val ∧ i < order.val.length by omega, and_self,
          ↓reduceIte]
        simp [List.getElem?_eq_getElem hko, show i - 1 = km.val by omega]
      · simp only [hi, ↓reduceIte]
        by_cases hcnd : k.val < i ∧ i ≤ count.val ∧ i < order.val.length
        · simp only [hcnd, and_self, ↓reduceIte,
            show km.val < i ∧ i ≤ count.val ∧ i < order.val.length by omega]
        · simp only [hcnd, ↓reduceIte,
            show ¬ (km.val < i ∧ i ≤ count.val ∧ i < order.val.length) by omega]
    · have hnv : N.val ≤ k.val := by scalar_tac
      simp only [hn, ↓reduceIte, hkm, bind_ok]
      apply loop_eq order cur count km (by omega)
      rw [hcur]
      apply List.ext_getElem?; intro i
      rw [shiftDownFrom_getElem?, shiftDownFrom_getElem?]
      by_cases hcnd : k.val < i ∧ i ≤ count.val ∧ i < order.val.length
      · simp only [hcnd, and_self, ↓reduceIte,
          show km.val < i ∧ i ≤ count.val ∧ i < order.val.length by omega]
      · simp only [hcnd, ↓reduceIte,
          show ¬ (km.val < i ∧ i ≤ count.val ∧ i < order.val.length) by omega]
  · have hzv : k.val = 0 := by scalar_tac
    simp only [hz, ↓reduceIte]
    congr 1
    rw [Array.eq_iff, hcur, shiftedDown_val]
    apply List.ext_getElem?; intro i
    rw [shiftDownFrom_getElem?, shiftDown_getElem?, hzv]
    by_cases hcnd : 0 < i ∧ i ≤ count.val ∧ i < order.val.length
    · simp only [hcnd, and_self, ↓reduceIte,
        show 1 ≤ i ∧ i ≤ count.val ∧ i < order.val.length by omega]
    · simp only [hcnd, ↓reduceIte, show ¬ (1 ≤ i ∧ i ≤ count.val ∧ i < order.val.length) by omega]
termination_by k.val
decreasing_by all_goals omega

/-- The effect of `slots::shift_down`. -/
theorem shift_down_eq (order : Array U16 N) (count : Usize) :
    slots.shift_down order count = ok (shiftedDown order count) := by
  unfold slots.shift_down
  apply loop_eq order order count count (le_refl _)
  apply List.ext_getElem?; intro i
  rw [shiftDownFrom_getElem?]
  simp only [show ¬ (count.val < i ∧ i ≤ count.val ∧ i < order.val.length) by omega, ↓reduceIte]

end DnsEffect.Slots
