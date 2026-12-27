import IpLayer.Top.Form.Defaults

/-! # A silent default router is replaced by another

"If it is the current default that failed, the IP layer MUST select a different default gateway (assuming more than one
default is known)" (RFC 1122 3.3.1.5). -/

set_option autoImplicit false

namespace IpLayerTop

/-- When the router of the default route in use was silent and another default route is live, another is in use next. -/
theorem next_default {α : Type} {live through : α → Bool} {first place other : Nat} {rows : List α}
    (used : defaultInUse live first rows = some place) (silent : rows[place]?.any through = true)
    (another : other ≠ place) (answers : rows[other]?.any live = true) :
    ∃ next ≠ place, defaultInUse live (passedDefault live through first rows) rows = some next := by
  have inside {i : Nat} {p : α → Bool} (here : rows[i]?.any p = true) : i < rows.length := by grind
  have last : (List.range rows.length).take (place + 1) = List.range place ++ [place] := by
    rw [List.take_range, Nat.min_eq_left (inside silent), List.range_succ]
  have order (i : Nat) : i ∈ (List.range rows.length).drop (place + 1) ++ List.range place ↔
      i < rows.length ∧ i ≠ place := by
    have := inside silent
    simp only [List.range_eq_range', List.drop_range', List.mem_append, List.mem_range'_1]
    omega
  obtain ⟨next, is⟩ := Option.isSome_iff_exists.mp <|
    List.find?_isSome (p := fun i => rows[i]?.any live).mpr ⟨other, (order other).mpr ⟨inside answers, another⟩, answers⟩
  refine ⟨next, ((order next).mp (List.mem_of_find?_eq_some is)).2, ?_⟩
  have passed : passedDefault live through first rows = place + 1 := by simp [passedDefault, used, silent]
  rw [passed, defaultInUse, roundFrom, last, ← List.append_assoc, List.find?_append, is]; rfl

#print axioms next_default

end IpLayerTop
