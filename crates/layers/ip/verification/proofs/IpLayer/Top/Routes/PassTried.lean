import IpLayer.Top.Routes.Tried
import Mathlib.Data.List.Rotate

/-! # The order in which routes are tried, once a default route is passed over

It follows from the order before: two places from which the same table is tried in the same order are passed to places
from which it is tried in the same order. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α : Type} {width : α → U8} {live through : α → Bool} {rows : List α} {first place : Nat}

/-- The round at the default route in use: nothing before it is live, and the round from behind it ends with it. -/
private theorem round_at (used : defaultInUse live first rows = some place) :
    ∃ before row after, roundFrom first rows = before ++ row :: after ∧
      roundFrom (place + 1) rows = after ++ (before ++ [row]) ∧ rows[place]? = some row ∧ live row = true ∧
      ∀ other ∈ before, live other = false := by
  obtain ⟨turn, round⟩ : ∃ turn, ∀ {β : Type} (l : List β), l.length = rows.length → roundFrom first l = l.rotate turn := by
    by_cases inside : first ≤ rows.length
    · exact ⟨first, fun l same => (List.rotate_eq_drop_append_take (same ▸ inside)).symm⟩
    · refine ⟨0, fun l same => ?_⟩
      have past : l.length ≤ first := by omega
      simp [roundFrom, List.drop_eq_nil_of_le past, List.take_of_length_le past]
  obtain ⟨fit, at_, within, is, sooner⟩ := List.find?_eq_some_iff_getElem.mp used
  simp only [round (List.range rows.length) List.length_range, List.getElem_rotate, List.length_range,
    List.getElem_range, List.length_rotate] at is within sooner
  have inside : place < rows.length := is ▸ Nat.mod_lt _ (by omega)
  have here : (rows.rotate turn)[at_]'(by simpa using within) = rows[place] := by simp [List.getElem_rotate, is]
  have behind : rows.rotate (place + 1) = (rows.rotate turn).rotate (at_ + 1) := by
    rw [List.rotate_rotate, ← List.rotate_mod, ← List.rotate_mod rows (turn + (at_ + 1)), ← is, Nat.mod_add_mod,
      Nat.add_left_comm, ← Nat.add_assoc]
  refine ⟨(rows.rotate turn).take at_, rows[place], (rows.rotate turn).drop (at_ + 1), ?_, ?_,
    List.getElem?_eq_getElem inside, by simpa [inside] using fit, fun other member => ?_⟩
  · rw [round rows rfl, ← here, ← List.drop_eq_getElem_cons, List.take_append_drop]
  · rw [roundFrom, ← List.rotate_eq_drop_append_take inside, behind,
      List.rotate_eq_drop_append_take (by simpa using within), ← here, List.take_append_getElem]
  · obtain ⟨index, below, rfl⟩ := List.mem_iff_getElem.mp member
    have early : index < at_ := by simp at below; omega
    simpa [List.getElem_rotate, Nat.mod_lt _ (Nat.zero_lt_of_lt inside)] using sooner index early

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
