import FictionetLayerIpCounted.routes_lookup4_loop
import FictionetLayerIpCounted.routes_lookup6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work bounds of table lookup rounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem routes.lookup4_loop_rounds_le (table : Slice routes.Route4)
    (destination : U32) (now : U64) (limit : Usize) (found : Bool)
    (bestLen : U8) (bestGw : U32) (j : Usize) :
    Bounded (routes.lookup4_loop table destination now limit found bestLen bestGw j)
      ((limit.val - j.val) * 2) := by
  generalize hk : limit.val - j.val = k
  induction k using Nat.strong_induction_on generalizing found bestLen bestGw j with
  | _ k ih =>
    subst hk
    rw [routes.lookup4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j limit (by scalar_tac)
      have IH : ∀ f l g, Bounded (routes.lookup4_loop table destination now limit f l g nxt)
          ((limit.val - nxt.val) * 2) :=
        fun f l g => ih _ (by scalar_tac) f l g nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.lookup6_loop_rounds_le (table : Slice routes.Route6)
    (destination : U128) (now : U64) (limit : Usize) (found : Bool)
    (bestLen : U8) (bestGw : U128) (j : Usize) :
    Bounded (routes.lookup6_loop table destination now limit found bestLen bestGw j)
      ((limit.val - j.val) * 2) := by
  generalize hk : limit.val - j.val = k
  induction k using Nat.strong_induction_on generalizing found bestLen bestGw j with
  | _ k ih =>
    subst hk
    rw [routes.lookup6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j limit (by scalar_tac)
      have IH : ∀ f l g, Bounded (routes.lookup6_loop table destination now limit f l g nxt)
          ((limit.val - nxt.val) * 2) :=
        fun f l g => ih _ (by scalar_tac) f l g nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
