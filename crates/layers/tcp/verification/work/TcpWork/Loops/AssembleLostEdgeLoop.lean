import FictionetLayerTcpCounted.assemble_lost_edge_loop
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.assemble_Runs_lost_edge

/-! # Rounds of `assemble.lost_edge_loop`

One index a round, `i` down to `0`: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.lost_edge_loop_rounds_le (rows : Slice assemble.Run) (mss dropped above_bytes
    above_runs : Std.U64) (i : Std.Usize) :
    Bounded (assemble.lost_edge_loop rows mss dropped above_bytes above_runs i) (i.val * 1) := by
  generalize hk : i.val = k
  induction k generalizing above_bytes above_runs i with
  | zero => rw [assemble.lost_edge_loop]; bound_done
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, assemble.lost_edge_loop]
    bound_done

end fictionet_layer_tcp.Counted
