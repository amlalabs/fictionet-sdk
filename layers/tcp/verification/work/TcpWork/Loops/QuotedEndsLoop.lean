import FictionetLayerTcpCounted.quoted_ends_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `quoted_ends_loop`

One index a round below `16#usize`: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem quoted_ends_loop_rounds_le (original : Slice Std.U8) (s : Array Std.U8 16#usize) (d : Array
    Std.U8 16#usize) («at» : Std.Usize) :
    Bounded (quoted_ends_loop original s d «at») (((16#usize).val - «at».val) * 2) := by
  generalize hk : (16#usize).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing original s d «at» with
  | _ k ih =>
  subst hk
  rw [quoted_ends_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (16#usize) (by scalar_tac)
    have IH : ∀ original s d, Bounded (quoted_ends_loop original s d nxt) (((16#usize).val -
        nxt.val) * 2) :=
      fun original s d => ih _ (by scalar_tac) original s d nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
