import FictionetLayerUdpCounted.source4_of_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `source4_of_loop`

One address a round and `group4`: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem source4_of_loop_rounds_le (v4 : Slice Std.U32) («at» : Std.Usize) :
    Bounded (source4_of_loop v4 «at») ((((Slice.len v4)).val - «at».val) * 2 + 0) := by
  generalize hk : ((Slice.len v4)).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
  subst hk
  rw [source4_of_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» ((Slice.len v4)) (by scalar_tac)
    have IH : Bounded (source4_of_loop v4 nxt) ((((Slice.len v4)).val - nxt.val) * 2 + 0) :=
      ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
