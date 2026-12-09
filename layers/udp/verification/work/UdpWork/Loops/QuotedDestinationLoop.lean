import FictionetLayerUdpCounted.quoted_destination_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `quoted_destination_loop`

One octet a round, 16 rounds: at most `1` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem quoted_destination_loop_rounds_le (h : Slice Std.U8) (a : Array Std.U8 16#usize) (i :
    Std.Usize) :
    Bounded (quoted_destination_loop h a i) (((16#usize).val - i.val) * 1 + 0) := by
  generalize hk : (16#usize).val - i.val = k
  induction k using Nat.strong_induction_on generalizing h a i with
  | _ k ih =>
  subst hk
  rw [quoted_destination_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (16#usize) (by scalar_tac)
    have IH : ∀ h a, Bounded (quoted_destination_loop h a nxt) (((16#usize).val - nxt.val) * 1 + 0)
        :=
      fun h a => ih _ (by scalar_tac) h a nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
