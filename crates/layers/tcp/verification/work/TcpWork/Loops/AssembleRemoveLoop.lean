import FictionetLayerTcpCounted.assemble_remove_loop
import CoreProofs.Lemmas.CountedBound

/-! # Rounds of `assemble.remove_loop`

One index a round, `k + count` up to `len`: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.remove_loop_rounds_le (rows : Slice assemble.Run) (len count k : Std.Usize) :
    Bounded (assemble.remove_loop rows len count k) ((len.val - (k.val + count.val)) * 1) := by
  generalize hk : len.val - (k.val + count.val) = n
  induction n generalizing rows k with
  | zero => rw [assemble.remove_loop]; bound_done
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, assemble.remove_loop]
    bound_done

end fictionet_layer_tcp.Counted
