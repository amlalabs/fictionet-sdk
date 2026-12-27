import FictionetLayerIpCounted.routes_pass_default4
import FictionetLayerIpCounted.routes_pass_default6
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the choice among the default routes -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem routes.default4_loop_rounds_le (table : Slice routes.Route4) (first : Usize) (now : U64) (limit used j : Usize) :
    Bounded (routes.default4_loop table first now limit used j) (limit.val - j.val) := by
  generalize hk : limit.val - j.val = k
  induction k using Nat.strong_induction_on generalizing used j with
  | _ k ih =>
    subst hk
    rw [routes.default4_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j limit (by scalar_tac)
      have IH : ∀ used, Bounded (routes.default4_loop table first now limit used nxt) (limit.val - nxt.val) :=
        fun used => ih _ (by scalar_tac) used nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.default4.work (table : Slice routes.Route4) (len first : Usize) (now : U64) :
    Bounded (routes.default4 table len first now) (1 + len.val) := by
  have rounds := routes.default4_loop_rounds_le
  unfold routes.default4
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem routes.pass_default4.work (table : Slice routes.Route4) (len first : Usize) (router : U32) (now : U64) :
    Bounded (routes.pass_default4 table len first router now) (2 + len.val) := by
  have choice := routes.default4.work table len first now
  unfold routes.pass_default4
  bound_done

theorem routes.default6_loop_rounds_le (table : Slice routes.Route6) (first : Usize) (now : U64) (limit used j : Usize) :
    Bounded (routes.default6_loop table first now limit used j) (limit.val - j.val) := by
  generalize hk : limit.val - j.val = k
  induction k using Nat.strong_induction_on generalizing used j with
  | _ k ih =>
    subst hk
    rw [routes.default6_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j limit (by scalar_tac)
      have IH : ∀ used, Bounded (routes.default6_loop table first now limit used nxt) (limit.val - nxt.val) :=
        fun used => ih _ (by scalar_tac) used nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.default6.work (table : Slice routes.Route6) (len first : Usize) (now : U64) :
    Bounded (routes.default6 table len first now) (1 + len.val) := by
  have rounds := routes.default6_loop_rounds_le
  unfold routes.default6
  bound_walk_split
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at *
    scalar_tac

theorem routes.pass_default6.work (table : Slice routes.Route6) (len first : Usize) (router : U128) (now : U64) :
    Bounded (routes.pass_default6 table len first router now) (2 + len.val) := by
  have choice := routes.default6.work table len first now
  unfold routes.pass_default6
  bound_done

end fictionet_layer_ip.Counted
