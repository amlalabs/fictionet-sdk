import IpLayer.Top.Given.Rows
import IpLayer.Top.Routes.FirstLongest

/-! # The router a table gives is the one of the list

IP keeps the only default route beside its rows, as the default gateway. The lookup in the rows, and else that gateway, give what
the program's list gives (`Kept.firstLongest`). -/

open Aeneas Aeneas.Std fictionet_layer_ip

set_option autoImplicit false

namespace IpGiven

open IpLayerTop

variable {α G : Type} {row : given.GivenRoute → Option α} {width : α → U8} {router : α → G} {fits : α → Bool}
  {leads : given.GivenRoute → Prop} {list : List given.GivenRoute}

/-- What the rows of a list give is the row of what the list gives. -/
private theorem firstLongest_of_rows {passed : α → Prop} (leads_iff : ∀ r, leads r ↔ ∃ its, row r = some its ∧ fits its = true)
    (widths : ∀ r its, row r = some its → width its = r.cidr.length) {found : Option α}
    (best : FirstLongest (fits · = true) width passed (list.filterMap row) found) :
    ∃ r, FirstLongest leads (·.cidr.length) (fun r => ∃ its, row r = some its ∧ passed its) list r ∧ found = r.bind row := by
  cases found with
  | none =>
    refine ⟨none, fun r mem leads_ => ?_, rfl⟩
    obtain ⟨its, is, fit⟩ := (leads_iff r).mp leads_
    exact best its (List.mem_filterMap.mpr ⟨r, mem, is⟩) fit
  | some its =>
    obtain ⟨_, _, split, fit, longest, first⟩ := best
    obtain ⟨before, _, rfl, rfl, rest⟩ := List.filterMap_eq_append_iff.mp split
    obtain ⟨skipped, r, after, rfl, none_, is, rfl⟩ := List.filterMap_eq_cons_iff.mp rest
    rw [widths r its is] at longest first
    refine ⟨some r, ⟨before ++ skipped, after, by simp, (leads_iff r).mpr ⟨its, is, fit⟩, fun other mem leads_ => ?_,
      fun other mem leads_ => ?_⟩, is.symm⟩ <;>
      obtain ⟨o, row_o, fit_o⟩ := (leads_iff other).mp leads_ <;> simp only [← widths other o row_o]
    · exact longest o (List.mem_filterMap.mpr ⟨other, mem, row_o⟩) fit_o
    · rcases List.mem_append.mp mem with old | gap
      · exact (first o (List.mem_filterMap.mpr ⟨other, old, row_o⟩) fit_o).imp_right (.imp_right fun passed => ⟨o, row_o, passed⟩)
      · simp [none_ other gap] at row_o

/-- **IP's table gives the router of the list.** -/
theorem Kept.firstLongest [DecidableEq G] {none_ gateway : G} {rows : List α}
    (kept : Kept row width router none_ list rows gateway)
    (leads_iff : ∀ r, leads r ↔ ∃ its, row r = some its ∧ fits its = true)
    (widths : ∀ r its, row r = some its → width its = r.cidr.length)
    (default_iff : ∀ r its, row r = some its → width its = 0#u8 → r.expires_at = none → (fits its = true ↔ router its ≠ none_))
    (first : Nat) :
    ∃ r, FirstLongest leads (·.cidr.length) (fun r => ∃ its, row r = some its ∧ its ∈ rows.take first) list r ∧
      (((triedOrder width first rows).foldl (longerStep fits width router) none).map Prod.snd <|>
        if gateway = none_ then none else some gateway) = (r.bind row).map router := by
  obtain ⟨found, best, is⟩ := tried_firstLongest (fits := fits) (width := width) (router := router) first rows
  rw [is]
  rcases kept with ⟨rfl, rfl⟩ | ⟨before, r, after, its, rfl, row_, zero, never, rfl, rfl, sole⟩
  · obtain ⟨r, ours, rfl⟩ := firstLongest_of_rows leads_iff widths best
    exact ⟨r, ours, by simp⟩
  obtain ⟨other, ours, rfl⟩ := firstLongest_of_rows leads_iff widths best
  clear best is
  have length : r.cidr.length = 0#u8 := (widths r its row_).symm.trans zero
  have leads_ : leads r ↔ router its ≠ none_ := by
    rw [leads_iff, ← default_iff r its row_ zero never]; simp [row_]
  cases other with
  | none =>
    by_cases unset : router its = none_
    · refine ⟨none, fun other mem => ?_, by simp [unset]⟩
      rcases List.mem_append.mp mem with old | new
      · exact ours other (List.mem_append_left _ old)
      · rcases List.mem_cons.mp new with rfl | new
        · exact fun its => leads_.mp its unset
        · exact ours other (List.mem_append_right _ new)
    · refine ⟨some r, ⟨before, after, rfl, leads_.mpr unset, fun other mem leads_ => ?_, fun other mem leads_ => ?_⟩,
        by simp [unset, row_]⟩
      · rcases List.mem_append.mp mem with old | new
        · exact absurd leads_ (ours other (List.mem_append_left _ old))
        · rcases List.mem_cons.mp new with rfl | new
          · exact Nat.le_refl _
          · exact absurd leads_ (ours other (List.mem_append_right _ new))
      · exact absurd leads_ (ours other (List.mem_append_left _ mem))
  | some other =>
    obtain ⟨sooner, later, split, fit, longest, first_⟩ := ours
    obtain ⟨o, row_o, -⟩ := (leads_iff other).mp fit
    have wide : 0 < other.cidr.length.val := Nat.pos_of_ne_zero fun zero => sole other (by simp [split]) o row_o
      ((widths other o row_o).trans (UScalar.eq_of_val_eq zero))
    have longest_ : ∀ x ∈ before ++ r :: after, leads x → x.cidr.length.val ≤ other.cidr.length.val := fun x mem leads_ => by
      rcases List.mem_append.mp mem with old | new
      · exact longest x (List.mem_append_left _ old) leads_
      · rcases List.mem_cons.mp new with rfl | new
        · simp [length]
        · exact longest x (List.mem_append_right _ new) leads_
    replace first_ := fun x mem leads_ => (first_ x mem leads_).resolve_right fun none_ => wide.ne' none_.1
    refine ⟨some other, ?_, by simp [row_o]⟩
    rcases List.append_eq_append_iff.mp split with ⟨more, rfl, rfl⟩ | ⟨more, rfl, cut⟩
    · refine ⟨before ++ r :: more, later, by simp, fit, longest_, fun x mem leads_ => .inl ?_⟩
      rcases List.mem_append.mp mem with old | new
      · exact first_ x (List.mem_append_left _ old) leads_
      · rcases List.mem_cons.mp new with rfl | new
        · simpa [length] using wide
        · exact first_ x (List.mem_append_right _ new) leads_
    · cases more with
      | nil =>
        rw [List.nil_append] at cut
        refine ⟨sooner ++ [r], later, by simp [← cut], fit, longest_, fun x mem leads_ => .inl ?_⟩
        rcases List.mem_append.mp mem with old | new
        · exact first_ x old leads_
        · cases List.mem_singleton.mp new; simpa [length] using wide
      | cons _ more =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj cut
        exact ⟨sooner, more ++ r :: after, by simp, fit, longest_, fun x mem leads_ => .inl (first_ x mem leads_)⟩

end IpGiven
