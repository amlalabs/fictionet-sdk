import FictionetLayerUdpCounted.held6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `held6_loop`

One address a round: at most `1` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem held6_loop_rounds_le (addresses : Slice Std.U128) (a : Std.U128) («at» : Std.Usize) :
    Bounded (held6_loop addresses a «at») ((((Slice.len addresses)).val - «at».val) * 1 + 0) := by
  generalize hk : ((Slice.len addresses)).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing a «at» with
  | _ k ih =>
  subst hk
  rw [held6_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» ((Slice.len addresses)) (by scalar_tac)
    have IH : ∀ a, Bounded (held6_loop addresses a nxt) ((((Slice.len addresses)).val - nxt.val) *
        1 + 0) :=
      fun a => ih _ (by scalar_tac) a nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
