import IpLayer.Top.Form.Defaults

/-! # Every route before the place of the default route in use is gone -/

set_option autoImplicit false

namespace IpLayerTop

variable {α : Type} {live through : α → Bool} {first : Nat} {rows : List α} {Gone : α → Prop}

/-- If the routes before the place `first` are gone, and one that is not live or goes through the silent router is gone too, so are
those before the place behind the default route in use. -/
theorem passedDefault_gone (before : ∀ i < first, ∀ row, rows[i]? = some row → Gone row)
    (dead : ∀ row, live row = false → Gone row) (silent : ∀ row, through row = true → Gone row) :
    ∀ i < passedDefault live through first rows, ∀ row, rows[i]? = some row → Gone row := by
  intro i below row at_
  unfold passedDefault at below
  split at below
  next place used =>
    split at below
    next is =>
      by_cases earlier : i < first
      · exact before i earlier row at_
      by_cases here : i = place
      · subst here; exact silent row (by simpa [at_] using is)
      · refine dead row ?_
        have length : i < rows.length := (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨-, j, inside, at_j, sooner⟩ := List.find?_eq_some_iff_getElem.mp used
        have between : i - first < j := by
          simp only [roundFrom, List.getElem_append, List.getElem_drop, List.getElem_take, List.getElem_range] at at_j
          split at at_j <;> simp_all <;> omega
        have := sooner (i - first) between
        simp only [roundFrom, List.getElem_append, List.getElem_drop, List.getElem_range, List.length_drop, List.length_range,
          show i - first < rows.length - first by omega, ↓reduceDIte, show first + (i - first) = i by omega, at_] at this
        simpa using this
    · exact before i below row at_
  · exact before i below row at_

end IpLayerTop
