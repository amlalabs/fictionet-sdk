import FictionetLayerTcpCounted.assemble_first_hole_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `assemble.first_hole_loop`

One index a round below `len`: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.first_hole_loop_rounds_le (rows : Slice assemble.Run) (len : Std.Usize) (max :
    Std.U64) (cur : Std.U64) (i : Std.Usize) :
    Bounded (assemble.first_hole_loop rows len max cur i) (((len).val - i.val) * 2) := by
  generalize hk : (len).val - i.val = k
  induction k using Nat.strong_induction_on generalizing rows max cur i with
  | _ k ih =>
  subst hk
  rw [assemble.first_hole_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (len) (by scalar_tac)
    have IH : ∀ rows max cur, Bounded (assemble.first_hole_loop rows len max cur nxt) (((len).val -
        nxt.val) * 2) :=
      fun rows max cur => ih _ (by scalar_tac) rows max cur nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
