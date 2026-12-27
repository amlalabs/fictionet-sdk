import FictionetLayerTcpCounted.assemble_reached_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `assemble.reached_loop`

One index a round below `len`: at most `1` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.reached_loop_rounds_le (rows : Slice assemble.Run) (len : Std.Usize) (cur :
    Std.U64) (gone : Std.Usize) :
    Bounded (assemble.reached_loop rows len cur gone) (((len).val - gone.val) * 1) := by
  generalize hk : (len).val - gone.val = k
  induction k using Nat.strong_induction_on generalizing rows cur gone with
  | _ k ih =>
  subst hk
  rw [assemble.reached_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next gone (len) (by scalar_tac)
    have IH : ∀ rows cur, Bounded (assemble.reached_loop rows len cur nxt) (((len).val - nxt.val) *
        1) :=
      fun rows cur => ih _ (by scalar_tac) rows cur nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
