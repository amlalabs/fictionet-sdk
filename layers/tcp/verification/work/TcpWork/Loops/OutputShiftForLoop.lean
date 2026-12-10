import FictionetLayerTcpCounted.output_shift_for_loop
import CoreProofs.Lemmas.CountedBound

/-! # Rounds of `output.shift_for_loop`

One shift a round below `14`: at most `1` step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.shift_for_loop_rounds_le (capacity : Std.Usize) (shift : Std.U8) :
    Bounded (output.shift_for_loop capacity shift) ((14 - shift.val) * 1) := by
  generalize hk : 14 - shift.val = k
  induction k generalizing shift with
  | zero =>
    rw [output.shift_for_loop]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, output.shift_for_loop]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
