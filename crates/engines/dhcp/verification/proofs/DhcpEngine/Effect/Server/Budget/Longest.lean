import DhcpEngine.Lemmas.Server.Lib

/-! # The longest configured value of a code

`budget`'s `*_longest` scans keep, over a table, the longest value of a
code as one more than its length (`longestOf`; 0 when the table has none).
Nothing here names a translated function.

Form: the shared loop of the four `*_longest` scans. `longest_loop` is the
loop's equation lemma (`longestOf`); each scan's own file gives its `_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerBudget

/-- The longest value of `code` in a table, as one more than its length
(0 when the table has none), from `best`. -/
def longestOf {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat) : Nat :=
  l.foldl (fun b r => if cd r = code then max b (ln r + 1) else b) best

theorem longestOf_le {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat)
    (hl : ∀ r ∈ l, ln r ≤ 255) (hb : best ≤ 256) : longestOf l code cd ln best ≤ 256 := by
  induction l generalizing best with
  | nil => simpa [longestOf] using hb
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    apply ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    split
    · have := hl a List.mem_cons_self; omega
    · exact hb

theorem longestOf_ge_best {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) : best ≤ longestOf l code cd ln best := by
  induction l generalizing best with
  | nil => simp [longestOf]
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    refine le_trans ?_ (ih _)
    split <;> omega

theorem longestOf_ge {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) (r : α) (hr : r ∈ l) (hc : cd r = code) : ln r + 1 ≤ longestOf l code cd ln best :=
        by
  induction l generalizing best with
  | nil => cases hr
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [hc, ↓reduceIte]
      exact le_trans (by omega) (longestOf_ge_best l code cd ln _)
    · exact ih _ hr

/-- A scan that keeps in `best` the larger of `best` and one more than the
length of each row of `code`, and answers `best` at the end: it answers
`longestOf` the rows from `j` (`explicit_longest`, `clients_longest`,
`classes_longest`, `subnets_longest`). -/
theorem longest_loop {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (code : U8)
    (cd : α → U8) (ln : α → Usize) (hl : ∀ r ∈ rows, (ln r).val ≤ 255)
    (L : Usize → Usize → Result Usize)
    (step : ∀ (best j z : Usize) (hj : j.val < rows.length), j + 1#usize = ok z →
      L best j = if cd rows[j.val] = code then
        Aeneas.Std.bind (ln rows[j.val] + 1#usize)
          (fun i2 => L (if best.val > i2.val then best else i2) z)
        else L best z)
    (stop : ∀ best j : Usize, rows.length ≤ j.val → L best j = ok best) :
    ∀ best j : Usize, j.val ≤ rows.length → best.val ≤ 256 →
      ∃ x, L best j = ok x ∧ x.val = longestOf (rows.drop j.val) code cd (fun r => (ln r).val)
          best.val := by
  suffices key : ∀ m (best j : Usize), rows.length - j.val = m → j.val ≤ rows.length →
      best.val ≤ 256 →
      ∃ x, L best j = ok x ∧ x.val = longestOf (rows.drop j.val) code cd (fun r => (ln r).val)
          best.val from
    fun best j => key _ best j rfl
  intro m
  induction m with
  | zero =>
    intro best j hm hj hb
    rw [stop best j (by omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ m ih =>
    intro best j hm hj hb
    have hjl : j.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := DhcpServerEffect.next j (by omega)
    rw [step best j z hjl hz, List.drop_eq_getElem_cons hjl]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hjl)
    by_cases hc : cd rows[j.val] = code
    · obtain ⟨i2, hi2, hi2v⟩ := DhcpServerEffect.ok_of_spec
        (Usize.add_spec (x := ln rows[j.val]) (y := 1#usize)
        (by scalar_tac))
      have hi2v' : i2.val = (ln rows[j.val]).val + 1 := by rw [hi2v]; simp
      simp only [hc, ↓reduceIte, hi2, bind_ok]
      have hb' : (if best.val > i2.val then best else i2).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih _ z (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hzv]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := ih best z (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hzv]; rfl⟩

end DhcpServerBudget
