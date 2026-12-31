import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.reports_GroupReports_drop_first_loop
import FictionetLayerIpCounted.reports_GroupReports_left4_loop
import FictionetLayerIpCounted.reports_GroupReports_left6_loop

/-! # Work of the walks through the group reports that are due

A successful read stays inside the 32 places, so the bounds do not ask how many reports are due. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

private theorem array_index_lt {T : Type _} {n : Usize} (a : Array T n) (i : Usize) (x : T)
    (read : a.index_usize i = ok x) : i.val < n.val := by
  have held : a.val[i.val]? = some x := by
    simp only [Array.index_usize] at read
    split at read <;> simp_all
  exact (List.getElem?_eq_some_iff.mp held).1.trans_eq a.property

theorem reports.GroupReports.left4_loop_rounds_le (due : reports.GroupReports) (group : U32) (count j : Usize) :
    Bounded (reports.GroupReports.left4_loop due group count j) (2 * (32 - j.val) + 1) := by
  generalize left : 32 - j.val = k
  induction k using Nat.strong_induction_on generalizing j count with
  | _ k ih =>
    subst left
    rw [reports.GroupReports.left4_loop]
    bound_ite
    · obtain ⟨next, step, after⟩ := Loop.loopIndex_next j due.len (by scalar_tac)
      have inside := array_index_lt due.reports j
      have rest : ∀ c, j.val < 32 → Bounded (reports.GroupReports.left4_loop due group c next) (2 * (32 - next.val) + 1) :=
        fun c _ => ih _ (by scalar_tac) c next rfl
      clear ih
      bound_done_split
    · bound_done

theorem reports.GroupReports.left6_loop_rounds_le (due : reports.GroupReports) (group : U128) (count j : Usize) :
    Bounded (reports.GroupReports.left6_loop due group count j) (2 * (32 - j.val) + 1) := by
  generalize left : 32 - j.val = k
  induction k using Nat.strong_induction_on generalizing j count with
  | _ k ih =>
    subst left
    rw [reports.GroupReports.left6_loop]
    bound_ite
    · obtain ⟨next, step, after⟩ := Loop.loopIndex_next j due.len (by scalar_tac)
      have inside := array_index_lt due.reports j
      have rest : ∀ c, j.val < 32 → Bounded (reports.GroupReports.left6_loop due group c next) (2 * (32 - next.val) + 1) :=
        fun c _ => ih _ (by scalar_tac) c next rfl
      clear ih
      bound_done_split
    · bound_done

theorem reports.GroupReports.drop_first_loop_rounds_le (due : reports.GroupReports) (j : Usize) :
    Bounded (reports.GroupReports.drop_first_loop due j) (32 - j.val + 1) := by
  generalize left : 32 - j.val = k
  induction k using Nat.strong_induction_on generalizing j due with
  | _ k ih =>
    subst left
    rw [reports.GroupReports.drop_first_loop]
    bound_ite
    · obtain ⟨next, step, after⟩ := Loop.loopIndex_next j due.len (by scalar_tac)
      have inside := array_index_lt due.reports j
      have rest : ∀ d, j.val < 32 → Bounded (reports.GroupReports.drop_first_loop d next) (32 - next.val + 1) :=
        fun d _ => ih _ (by scalar_tac) d next rfl
      clear ih
      bound_done_split
    · bound_done

theorem reports.GroupReports.left4.work (due : reports.GroupReports) (group : U32) :
    Bounded (reports.GroupReports.left4 due group) 66 :=
  .bind_tick_sub (reports.GroupReports.left4_loop_rounds_le due group 0#usize 0#usize) (by decide)

theorem reports.GroupReports.left6.work (due : reports.GroupReports) (group : U128) :
    Bounded (reports.GroupReports.left6 due group) 66 :=
  .bind_tick_sub (reports.GroupReports.left6_loop_rounds_le due group 0#usize 0#usize) (by decide)

theorem reports.GroupReports.drop_first.work (due : reports.GroupReports) :
    Bounded (reports.GroupReports.drop_first due) 40 := by
  have rounds := reports.GroupReports.drop_first_loop_rounds_le due 1#usize
  unfold reports.GroupReports.drop_first
  bound_done

end fictionet_layer_ip.Counted
