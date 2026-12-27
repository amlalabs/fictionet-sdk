import FictionetLayerTcpCounted.assemble_merge_from_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `assemble.merge_from_loop`

One index a round below `len`: at most `1` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.merge_from_loop_rounds_le (rows : Slice assemble.Run) (len : Std.Usize) (hi :
    Std.U64) (gone : Std.Usize) (j : Std.Usize) :
    Bounded (assemble.merge_from_loop rows len hi gone j) (((len).val - j.val) * 1) := by
  generalize hk : (len).val - j.val = k
  induction k using Nat.strong_induction_on generalizing rows hi gone j with
  | _ k ih =>
  subst hk
  rw [assemble.merge_from_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (len) (by scalar_tac)
    have IH : ∀ rows hi gone, Bounded (assemble.merge_from_loop rows len hi gone nxt) (((len).val -
        nxt.val) * 1) :=
      fun rows hi gone => ih _ (by scalar_tac) rows hi gone nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
