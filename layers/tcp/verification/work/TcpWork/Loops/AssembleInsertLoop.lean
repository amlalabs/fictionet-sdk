import FictionetLayerTcpCounted.assemble_insert_loop
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.assemble_Runs_add_at
import FictionetLayerTcpCounted.assemble_add_at

/-! # Rounds of `assemble.insert_loop`

One index a round, `j` down to `i`: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.insert_loop_rounds_le (rows : Slice assemble.Run) (i j : Std.Usize) :
    Bounded (assemble.insert_loop rows i j) ((j.val - i.val) * 1) := by
  generalize hk : j.val - i.val = k
  induction k generalizing rows j with
  | zero => rw [assemble.insert_loop]; bound_done
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, assemble.insert_loop]
    bound_done

end fictionet_layer_tcp.Counted
