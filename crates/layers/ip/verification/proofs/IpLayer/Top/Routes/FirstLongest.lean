import IpLayer.Top.Routes.Tried

/-! # Which route a table gives

`FirstLongest` says it of a list of routes: a route that fits, of the longest prefix among those, and the first of these in the
list. After a default router did not answer (`moved`), any default route may stand for the first. The lookup in the order in
which the routes are tried gives such a route (`tried_firstLongest`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α β G : Type}

/-- `found` is what the list `rows` gives, of the routes that `fit`: the first of the longest prefix, or none if none fits. -/
def FirstLongest (fits : α → Prop) (width : α → U8) (moved : Prop) (rows : List α) : Option α → Prop
  | none => ∀ row ∈ rows, ¬ fits row
  | some row => ∃ before after, rows = before ++ row :: after ∧ fits row ∧
      (∀ other ∈ rows, fits other → (width other).val ≤ (width row).val) ∧
      ((moved ∧ (width row).val = 0) ∨ ∀ other ∈ before, fits other → (width other).val < (width row).val)

variable {fits : α → Bool} {width : α → U8} {router : α → G}

/-- The lookup in the order of the list gives the first of the longest routes that fit. -/
private theorem foldl_firstLongest (rows : List α) :
    ∃ found, FirstLongest (fits · = true) width False rows found ∧
      rows.foldl (longerStep fits width router) none = found.map fun row => (width row, router row) := by
  induction rows using List.reverseRecOn with
  | nil => exact ⟨none, by simp [FirstLongest], rfl⟩
  | append_singleton rows row ih =>
    obtain ⟨found, best, is⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, is]
    cases fit : fits row with
    | false =>
      refine ⟨found, ?_, by simp [longerStep, fit]⟩
      cases found with
      | none => simpa [FirstLongest, or_imp, forall_and, fit] using best
      | some old =>
        obtain ⟨before, after, rfl, fits_, longest, first⟩ := best
        exact ⟨before, after ++ [row], by simp, fits_, by grind, first⟩
    | true =>
      cases found with
      | none =>
        exact ⟨some row, ⟨rows, [], rfl, fit, by grind [FirstLongest], .inr fun other mem fits_ => absurd fits_ (best other mem)⟩,
          by simp [longerStep, fit]⟩
      | some old =>
        obtain ⟨before, after, rfl, fits_, longest, first⟩ := best
        by_cases longer : (width old).val < (width row).val
        · exact ⟨some row, ⟨_, [], rfl, fit, by grind, .inr (by grind)⟩, by simp [longerStep, fit, longer]⟩
        · exact ⟨some old, ⟨before, after ++ [row], by simp, fits_, by grind, first⟩, by simp [longerStep, fit, longer]⟩

/-- The lookup in the order in which the routes are tried. -/
theorem tried_firstLongest (first : Nat) (rows : List α) :
    ∃ found, FirstLongest (fits · = true) width (first ≠ 0) rows found ∧
      ((triedOrder width first rows).foldl (longerStep fits width router) none).map Prod.snd = found.map router := by
  obtain ⟨found, best, is⟩ := foldl_firstLongest (fits := fits) (width := width) (router := router) rows
  rw [foldl_triedOrder, is]
  cases found with
  | none => exact ⟨none, best, rfl⟩
  | some row =>
    obtain ⟨before, after, split, fit, longest, earliest⟩ := best
    replace earliest := earliest.resolve_left (·.1)
    by_cases default : width row = 0#u8
    · by_cases start : first = 0
      · refine ⟨some row, ⟨before, after, split, fit, longest, .inr earliest⟩, ?_⟩
        have found : rows.find? (fun row => width row = 0#u8 && fits row) = some row :=
          List.find?_eq_some_iff_append.mpr ⟨by simp [default, fit], before, after, split, fun other mem => by
            have := earliest other mem
            simp only [default] at this
            simpa using .inr (by simpa using this)⟩
        simp [default, start, roundFrom, found]
      · cases found : (roundFrom first rows).find? (fun row => width row = 0#u8 && fits row) with
        | none =>
          have mem : row ∈ roundFrom first rows := by
            rw [roundFrom, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop, split]; simp
          simpa [default, fit] using List.find?_eq_none.mp found row mem
        | some used =>
          have mem : used ∈ rows := (List.mem_append.mp (List.mem_of_find?_eq_some found)).elim List.mem_of_mem_drop
            List.mem_of_mem_take
          have its := List.find?_some found
          simp only [Bool.and_eq_true, decide_eq_true_eq] at its
          obtain ⟨before, after, split⟩ := List.append_of_mem mem
          exact ⟨some used, ⟨before, after, split, its.2, by simpa [its.1, default] using longest, .inl ⟨start, by simp [its.1]⟩⟩,
            by simp [default]⟩
    · exact ⟨some row, ⟨before, after, split, fit, longest, .inr earliest⟩, by simp [default]⟩

end IpLayerTop
