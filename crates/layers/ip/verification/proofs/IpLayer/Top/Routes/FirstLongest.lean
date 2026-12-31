import IpLayer.Top.Routes.Tried

/-! # Which route a table gives

`FirstLongest` says it of a list of routes: a route that fits, of the longest prefix among those, and the first of these in the
list, but for default routes that were passed over (`passed`). The lookup in the order in which the routes are tried gives such a
route, with those before the place where the round begins passed over (`tried_firstLongest`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α β G : Type}

/-- `found` is what the list `rows` gives, of the routes that `fit`: the first of the longest prefix, or none if none fits. A
default route may have others before it that were `passed`. -/
def FirstLongest (fits : α → Prop) (width : α → U8) (passed : α → Prop) (rows : List α) : Option α → Prop
  | none => ∀ row ∈ rows, ¬ fits row
  | some row => ∃ before after, rows = before ++ row :: after ∧ fits row ∧
      (∀ other ∈ rows, fits other → (width other).val ≤ (width row).val) ∧
      ∀ other ∈ before, fits other → (width other).val < (width row).val ∨ (width row).val = 0 ∧ passed other

variable {fits : α → Bool} {width : α → U8} {router : α → G}

/-- The lookup in the order of the list gives the first of the longest routes that fit. -/
private theorem foldl_firstLongest (rows : List α) :
    ∃ found, FirstLongest (fits · = true) width (fun _ => False) rows found ∧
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
        exact ⟨some row, ⟨rows, [], rfl, fit, by grind [FirstLongest], fun other mem fits_ => absurd fits_ (best other mem)⟩,
          by simp [longerStep, fit]⟩
      | some old =>
        obtain ⟨before, after, rfl, fits_, longest, first⟩ := best
        by_cases longer : (width old).val < (width row).val
        · exact ⟨some row, ⟨_, [], rfl, fit, by grind, by grind⟩, by simp [longerStep, fit, longer]⟩
        · exact ⟨some old, ⟨before, after ++ [row], by simp, fits_, by grind, first⟩, by simp [longerStep, fit, longer]⟩

/-- The first of the round that begins at `first` has before it in the list only those that `test` refuses, and those before
`first`. -/
private theorem find_roundFrom {test : α → Bool} {first : Nat} {rows : List α} {used : α}
    (found : (roundFrom first rows).find? test = some used) :
    ∃ before after, rows = before ++ used :: after ∧ ∀ other ∈ before, test other = true → other ∈ rows.take first := by
  have split := (List.take_append_drop first rows).symm
  rw [roundFrom, List.find?_append, Option.or_eq_some_iff] at found
  rcases found with later | ⟨-, sooner⟩
  · obtain ⟨-, before, after, is, refused⟩ := List.find?_eq_some_iff_append.mp later
    refine ⟨rows.take first ++ before, after, by rw [List.append_assoc, ← is]; exact split, fun other mem fit => ?_⟩
    exact (List.mem_append.mp mem).resolve_right fun mem => by simpa [fit] using refused other mem
  · obtain ⟨-, before, after, is, refused⟩ := List.find?_eq_some_iff_append.mp sooner
    refine ⟨before, after ++ rows.drop first, by rw [is] at split; simpa using split, fun other mem fit => ?_⟩
    simpa [fit] using refused other mem

/-- The lookup in the order in which the routes are tried. -/
theorem tried_firstLongest (first : Nat) (rows : List α) :
    ∃ found, FirstLongest (fits · = true) width (· ∈ rows.take first) rows found ∧
      ((triedOrder width first rows).foldl (longerStep fits width router) none).map Prod.snd = found.map router := by
  obtain ⟨found, best, is⟩ := foldl_firstLongest (fits := fits) (width := width) (router := router) rows
  rw [foldl_triedOrder, is]
  cases found with
  | none => exact ⟨none, best, rfl⟩
  | some row =>
    obtain ⟨before, after, split, fit, longest, earliest⟩ := best
    by_cases default : width row = 0#u8
    · obtain ⟨used, found⟩ : ∃ used, (roundFrom first rows).find? (fun row => width row = 0#u8 && fits row) = some used := by
        refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨row, ?_, by simp [default, fit]⟩)
        rw [roundFrom, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop, split]; simp
      have its := List.find?_some found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at its
      obtain ⟨before, after, split, passed⟩ := find_roundFrom found
      refine ⟨some used, ⟨before, after, split, its.2, by simpa [its.1, default] using longest, fun other mem fit => ?_⟩,
        by simp [default, found]⟩
      have none_ : width other = 0#u8 := UScalar.eq_of_val_eq (by
        simpa [default] using longest other (split ▸ List.mem_append_left _ mem) fit)
      exact .inr ⟨by simp [its.1], passed other mem (by simp [none_, fit])⟩
    · refine ⟨some row, ⟨before, after, split, fit, longest, fun other mem fit => .inl ?_⟩, by simp [default]⟩
      exact (earliest other mem fit).resolve_right (·.2)

end IpLayerTop
