import FictionetLayerTcpCounted.assemble_hole_pipe
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.assemble_Runs_pipe
import FictionetLayerTcpCounted.assemble_pipe_loop

/-! # Rounds of `assemble.pipe_loop`

One index a round below `len`: at most `(1 + assemble.hole_pipe.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.pipe_loop_rounds_le (rows : Slice assemble.Run) (len : Std.Usize) (edge : Std.U64)
    (rxt : Std.U64) (pipe : Std.U64) («from» : Std.U64) (i : Std.Usize) :
    Bounded (assemble.pipe_loop rows len edge rxt pipe «from» i) (((len).val - i.val) * (1 +
        assemble.hole_pipe.cost)) := by
  generalize hk : (len).val - i.val = k
  induction k using Nat.strong_induction_on generalizing rows edge rxt pipe «from» i with
  | _ k ih =>
  subst hk
  rw [assemble.pipe_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (len) (by scalar_tac)
    have IH : ∀ rows edge rxt pipe «from», Bounded (assemble.pipe_loop rows len edge rxt pipe
        «from» nxt) (((len).val - nxt.val) * (1 + assemble.hole_pipe.cost)) :=
      fun rows edge rxt pipe «from» => ih _ (by scalar_tac) rows edge rxt pipe «from» nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
