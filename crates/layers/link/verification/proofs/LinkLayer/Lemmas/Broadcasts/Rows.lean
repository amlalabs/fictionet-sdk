import LinkLayer.Lemmas.Broadcasts.Visit

/-! # The ARP rows the loop of `Link::set_ipv4_broadcasts` leaves -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerBroadcasts

variable {lm : _root_.Link.Calls.LinkMemory}

open scoped Classical in
/-- What the loop leaves of `row` at place `j`, from place `at_` on. -/
noncomputable def left (cur : lm.State) (at_ : Nat) (j : Nat) (row : Neighbour) : Neighbour :=
  if at_ ≤ j ∧ j < cur.neighbours_used.val then visited cur row else row

private theorem step_val {at_ next used : Usize} (inside : at_ < used) (add : at_ + 1#usize = ok next) :
    next.val = at_.val + 1 := by
  obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  cases Library.ok_inj (run.symm.trans add)
  scalar_tac

/-- The loop leaves the list as it is, and each row as `left` says. -/
theorem loop_rows {cur final : lm.State} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun lm.mem cur at_ final) :
    final.ipv4_broadcasts = cur.ipv4_broadcasts ∧ final.broadcasts_len = cur.broadcasts_len ∧
    ∀ (j : Nat) (row : Neighbour), cur.neighbours.val[j]? = some row →
      final.neighbours.val[j]? = some (left cur at_.val j row) := by
  classical
  have visits := visits_of_run run
  clear run
  induction visits with
  | @done cur at_ last =>
    refine ⟨rfl, rfl, fun j row here => ?_⟩
    have : cur.neighbours_used.val ≤ at_.val := Nat.le_of_not_lt last
    rw [left, ite_eq_right (fun h => absurd h.2 (by omega)), here]
  | @step cur final at_ next old new used there add wrote _ ih =>
    obtain ⟨list, count, rows⟩ := ih
    dsimp only at list count rows
    have nextVal := step_val used add
    have used' : at_.val < cur.neighbours_used.val := used
    refine ⟨list, count, fun j row here => ?_⟩
    by_cases same : at_.val = j
    · subst same
      obtain rfl := Option.some.inj (there.symm.trans here)
      rw [rows at_.val (visited cur old) (by rw [wrote, List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1]),
        left, ite_eq_right (fun h => absurd h.1 (by omega)), left, ite_eq_left ⟨Nat.le_refl _, used'⟩]
    · rw [rows j row (by rw [wrote, List.getElem?_set_ne same]; exact here)]
      have from_ : next.val ≤ j ↔ at_.val ≤ j := by omega
      exact congrArg some (if_congr (and_congr from_ Iff.rfl) rfl rfl)

/-- The visits leave the number of rows. -/
theorem loop_places {cur final : lm.State} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun lm.mem cur at_ final) :
    final.neighbours.val.length = cur.neighbours.val.length := by
  have visits := visits_of_run run
  clear run
  induction visits with
  | done => rfl
  | step _ _ _ wrote _ ih => exact ih.trans ((congrArg List.length wrote).trans List.length_set)

end LinkLayerBroadcasts
