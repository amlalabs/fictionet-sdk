import IpLayer.Top.Routes.Tried

/-! # The order in which routes are tried, once a default route is passed over

It follows from the order before: two places from which the same table is tried in the same order are passed to places
from which it is tried in the same order. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α : Type} {width : α → U8} {live through : α → Bool} {rows : List α} {first place : Nat}

/-- The round from `t` at `i` is the place `i` behind `t`, counted around the table. -/
private theorem getElem_roundFrom {β : Type} {t i : Nat} {l : List β} (inside : t ≤ l.length) (below : i < l.length) :
    (roundFrom t l)[i]'(by simp [roundFrom]; omega) = l[(t + i) % l.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [roundFrom, List.getElem_append, List.getElem_drop, List.getElem_take, List.length_drop]
  split
  · simp [Nat.mod_eq_of_lt (show t + i < l.length by omega)]
  · simp [Nat.mod_eq_sub_mod (show l.length ≤ t + i by omega),
      Nat.mod_eq_of_lt (show t + i - l.length < l.length by omega)]
    congr 1; omega

/-- The round at the default route in use: nothing before it is live, and the round from behind it ends with it. -/
private theorem round_at (used : defaultInUse live first rows = some place) :
    ∃ before row after, roundFrom first rows = before ++ row :: after ∧
      roundFrom (place + 1) rows = after ++ (before ++ [row]) ∧ rows[place]? = some row ∧ live row = true ∧
      ∀ other ∈ before, live other = false := by
  obtain ⟨turn, inside, round⟩ : ∃ turn ≤ rows.length,
      ∀ {β : Type} (l : List β), l.length = rows.length → roundFrom first l = roundFrom turn l := by
    by_cases inside : first ≤ rows.length
    · exact ⟨first, inside, fun _ _ => rfl⟩
    · refine ⟨0, Nat.zero_le _, fun l same => ?_⟩
      have past : l.length ≤ first := by omega
      simp [roundFrom, List.drop_eq_nil_of_le past, List.take_of_length_le past]
  obtain ⟨fit, at_, within, is, sooner⟩ := List.find?_eq_some_iff_getElem.mp used
  have length : (roundFrom turn rows).length = rows.length := by simp [roundFrom]; omega
  have within : at_ < rows.length := by simp [roundFrom] at within; omega
  simp only [round (List.range rows.length) List.length_range] at is sooner
  simp only [getElem_roundFrom (l := List.range rows.length) (by simpa using inside) (by simpa using within),
    List.getElem_range, List.length_range] at is
  have here : (roundFrom turn rows)[at_]'(by omega) = rows[place]'(is ▸ Nat.mod_lt _ (by omega)) := by
    simp only [getElem_roundFrom inside within, is]
  refine ⟨(roundFrom turn rows).take at_, rows[place]'(is ▸ Nat.mod_lt _ (by omega)),
    (roundFrom turn rows).drop (at_ + 1), ?_, ?_, List.getElem?_eq_getElem _,
    by simpa [is ▸ Nat.mod_lt _ (by omega : 0 < rows.length)] using fit, fun other member => ?_⟩
  · rw [round rows rfl, ← here, ← List.drop_eq_getElem_cons, List.take_append_drop]
  · rw [← here, List.take_append_getElem]
    have place_le : place + 1 ≤ rows.length := by rw [← is]; exact Nat.mod_lt _ (by omega)
    apply List.ext_getElem (by simp [roundFrom]; omega)
    intro i below _
    have below : i < rows.length := by simpa [roundFrom, place_le] using below
    rw [getElem_roundFrom place_le below]
    show _ = (roundFrom (at_ + 1) (roundFrom turn rows))[i]'(by simp [roundFrom]; omega)
    rw [getElem_roundFrom (by omega) (by omega)]
    simp only [getElem_roundFrom inside (Nat.mod_lt _ (by omega)), length]
    congr 1
    rw [← is, Nat.add_assoc, Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1; omega
  · obtain ⟨index, below, rfl⟩ := List.mem_iff_getElem.mp member
    have early : index < at_ := by simp at below; omega
    have key : (roundFrom turn (List.range rows.length))[index]'(by simp [roundFrom]; omega) =
        (turn + index) % rows.length := by
      rw [getElem_roundFrom (by simpa using inside) (by simp; omega)]; simp
    have := sooner index early
    simp only [key] at this
    rw [List.getElem_take, getElem_roundFrom inside (by omega)]
    simpa [Nat.mod_lt _ (by omega : 0 < rows.length)] using this

private theorem split_unique {before before' after after' : List α} {row row' : α}
    (same : before ++ row :: after = before' ++ row' :: after') (fit : live row = true) (fit' : live row' = true)
    (dead : ∀ other ∈ before, live other = false) (dead' : ∀ other ∈ before', live other = false) :
    before = before' ∧ row = row' ∧ after = after' := by
  induction before generalizing before' with
  | nil => cases before' <;> simp_all
  | cons head rest ih =>
    cases before' with
    | nil => exact absurd ((List.cons.inj same).1 ▸ fit') (by simp [dead head (.head _)])
    | cons head' rest' =>
      obtain ⟨rfl, tails⟩ := List.cons.inj same
      obtain ⟨rfl, last⟩ := ih tails (fun _ inside => dead _ (.tail _ inside)) fun _ inside => dead' _ (.tail _ inside)
      exact ⟨rfl, last⟩

/-- **From two places with the same order, passing the default route in use leads to two with the same order.** -/
theorem triedOrder_passed (default : ∀ row, live row = true → width row = 0#u8) {first' : Nat}
    (same : triedOrder width first rows = triedOrder width first' rows) :
    triedOrder width (passedDefault live through first rows) rows =
      triedOrder width (passedDefault live through first' rows) rows := by
  have none_ {a b : Nat} (nothing : defaultInUse live a rows = none) : defaultInUse live b rows = none :=
    defaultInUse_none fun row inside => by
      obtain ⟨place, below, rfl⟩ := List.mem_iff_getElem.mp inside
      have := List.find?_eq_none.mp nothing place (by
        rw [roundFrom, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]; simpa using below)
      simpa [below] using this
  cases one : defaultInUse live first rows with
  | none => simpa only [passedDefault, one, none_ one] using same
  | some place =>
    cases two : defaultInUse live first' rows with
    | none => cases one.symm.trans (none_ two)
    | some place' =>
      obtain ⟨before, row, after, round, behind, at_, fit, dead⟩ := round_at one
      obtain ⟨before', row', after', round', behind', at_', fit', dead'⟩ := round_at two
      have tried := List.append_cancel_left same
      rw [round, round', List.filter_append, List.filter_append, List.filter_cons_of_pos (by simp [default row fit]),
        List.filter_cons_of_pos (by simp [default row' fit'])] at tried
      obtain ⟨left, rfl, right⟩ := split_unique (live := live) tried fit fit' (fun other inside => dead other (List.mem_of_mem_filter inside))
        fun other inside => dead' other (List.mem_of_mem_filter inside)
      simp only [passedDefault, one, two, at_, at_', Option.any_some]
      split
      · simp only [triedOrder, behind, behind', List.filter_append, left, right]
      · exact same

end IpLayerTop
