import FictionetLayerTcpCounted.assemble_prune_below_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `assemble.prune_below_loop`

One index a round below `len`: at most `1` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.prune_below_loop_rounds_le (rows : Slice assemble.Run) (len : Std.Usize) (ack :
    Std.U64) (drop : Std.Usize) (cut : Std.U64) :
    Bounded (assemble.prune_below_loop rows len ack drop cut) (((len).val - drop.val) * 1) := by
  generalize hk : (len).val - drop.val = k
  induction k using Nat.strong_induction_on generalizing rows ack drop cut with
  | _ k ih =>
  subst hk
  rw [assemble.prune_below_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next drop (len) (by scalar_tac)
    have IH : ∀ rows ack cut, Bounded (assemble.prune_below_loop rows len ack nxt cut) (((len).val
        - nxt.val) * 1) :=
      fun rows ack cut => ih _ (by scalar_tac) rows ack nxt cut rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
