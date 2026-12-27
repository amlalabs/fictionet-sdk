import FictionetLayerUdpCounted.any_group6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `any_group6_loop`

One address a round and `group6`: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem any_group6_loop_rounds_le (addresses : Slice Std.U128) («at» : Std.Usize) :
    Bounded (any_group6_loop addresses «at») ((((Slice.len addresses)).val - «at».val) * 2 + 0) :=
        by
  generalize hk : ((Slice.len addresses)).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
  subst hk
  rw [any_group6_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» ((Slice.len addresses)) (by scalar_tac)
    have IH : Bounded (any_group6_loop addresses nxt) ((((Slice.len addresses)).val - nxt.val) * 2
        + 0) :=
      ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
