import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.Tcp_idle_wake_loop

/-! # Rounds of `Tcp.idle_wake_loop`

One row a round for each row left: one step and the row read. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

theorem Tcp.idle_wake_loop_rounds_le (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw) (count : Usize) (wake : U64)
    («at» left : Usize) : Bounded (Tcp.idle_wake_loop mem rows count wake «at» left) (left.val * 2) := by
  induction rounds : left.val generalizing wake «at» left with
  | zero =>
    rw [Tcp.idle_wake_loop, ite_eq_right (by scalar_tac)]
    bound_done
  | succ k ih =>
    rw [Tcp.idle_wake_loop, ite_eq_left (by scalar_tac)]
    bound_done_split

end fictionet_layer_tcp.Counted
