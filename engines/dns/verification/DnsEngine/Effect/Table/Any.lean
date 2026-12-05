import FictionetEngineDns

/-! # `table::any`, the one place proofs read it

`table::any` asks whether one of the first `count` rows passes the row test.
For a test that answers `p` on every row it reads, the call answers
`(live rows count).any p`: the rows from position `0` to `count` (all `N`
rows when `count` passes `N`). `any_eq` is the only proof that reads the
loop `table.any_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Table

variable {T K : Type} {N : Usize}

/-- The rows a table's `count` names: the first `count`, at most all `N`. -/
def live (rows : Array T N) (count : Usize) : List T := rows.val.take count.val

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

theorem index_live (rows : Array T N) (at_ : Usize) (h : at_.val < N.val) :
    Array.index_usize rows at_ = ok (rows.val[at_.val]'(by rw [rows.property]; exact h)) := by
  simp [Array.index_usize, Slice.index_usize,
    List.getElem?_eq_getElem (show at_.val < rows.val.length by rw [rows.property]; exact h)]

/-- The loop from position `at_`: the live rows from `at_` on. -/
theorem any_loop_eq (inst : table.Test K T) (rows : Array T N) (count : Usize) (test : K)
    (p : T → Bool) (htest : ∀ x ∈ live rows count, inst.test test x = ok (p x)) (at_ : Usize) :
    table.any_loop inst rows count test at_ = ok (((live rows count).drop at_.val).any p) := by
  have hlen : rows.val.length = N.val := rows.property
  unfold table.any_loop
  by_cases hc : at_ < count
  · simp only [hc, ↓reduceIte]
    have hcv : at_.val < count.val := hc
    obtain ⟨at1, hat1, hv⟩ := usize_succ at_ count hcv
    by_cases hn : at_ < N
    · have hnv : at_.val < N.val := hn
      have hi : at_.val < (live rows count).length := by
        unfold live; rw [List.length_take]; omega
      have hget : (live rows count)[at_.val] = rows.val[at_.val]'(by omega) := by
        simp only [live, List.getElem_take]
      have hdrop : (live rows count).drop at_.val =
          rows.val[at_.val]'(by omega) :: (live rows count).drop (at_.val + 1) := by
        rw [← hget]; exact List.drop_eq_getElem_cons hi
      have hmem : rows.val[at_.val]'(by omega) ∈ live rows count := by
        rw [← hget]; exact List.getElem_mem hi
      simp only [hn, ↓reduceIte, index_live rows at_ hnv, bind_ok, htest _ hmem, hdrop,
        List.any_cons]
      cases p (rows.val[at_.val]'(by omega)) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok, Bool.false_or]
        rw [any_loop_eq inst rows count test p htest at1, hv]
    · have hnv : N.val ≤ at_.val := by scalar_tac
      have hnil : ∀ k, at_.val ≤ k → (live rows count).drop k = [] := by
        intro k hk; apply List.drop_eq_nil_of_le; unfold live; rw [List.length_take]; omega
      simp only [hn, ↓reduceIte, hat1, bind_ok]
      rw [any_loop_eq inst rows count test p htest at1, hv, hnil _ (by omega),
        hnil _ (le_refl _)]
  · have hcv : count.val ≤ at_.val := by scalar_tac
    have hnil : (live rows count).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le; unfold live; rw [List.length_take]; omega
    simp only [hc, ↓reduceIte, hnil, List.any_nil]
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `table::any`: whether a live row passes the test. -/
theorem any_eq (inst : table.Test K T) (rows : Array T N) (count : Usize) (test : K)
    (p : T → Bool) (htest : ∀ x ∈ live rows count, inst.test test x = ok (p x)) :
    table.any inst rows count test = ok ((live rows count).any p) := by
  unfold table.any
  rw [any_loop_eq inst rows count test p htest 0#usize]
  rfl

end DnsEffect.Table
