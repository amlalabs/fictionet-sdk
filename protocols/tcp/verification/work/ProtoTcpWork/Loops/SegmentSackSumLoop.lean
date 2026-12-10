import FictionetProtoTcpCounted.segment_sack_sum_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `segment.sack_sum_loop`

One SACK block a round below `count`: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.sack_sum_loop_rounds_le (options : segment.Summary) (count : Std.Usize) (sum :
    Std.U64) (block : Std.Usize) :
    Bounded (segment.sack_sum_loop options count sum block) (((count).val - block.val) * 1) := by
  generalize hk : (count).val - block.val = k
  induction k using Nat.strong_induction_on generalizing options sum block with
  | _ k ih =>
  subst hk
  rw [segment.sack_sum_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next block (count) (by scalar_tac)
    have IH : ∀ options sum, Bounded (segment.sack_sum_loop options count sum nxt) (((count).val -
        nxt.val) * 1) :=
      fun options sum => ih _ (by scalar_tac) options sum nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_proto_tcp.Counted
