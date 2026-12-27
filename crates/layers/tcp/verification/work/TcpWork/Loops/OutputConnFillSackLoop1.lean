import FictionetLayerTcpCounted.output_used_contains
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.output_Conn_fill_sack_loop0

/-! # Rounds of `output.Conn.fill_sack_loop1`

One run a round below `len`: at most `1 + used_contains + 2 wire` steps a
round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.fill_sack_loop1_rounds_le (options : fictionet_proto_tcp.segment.Summary)
    (max_blocks : Std.Usize) (rows : Slice assemble.Run) (len : Std.Usize)
    (used : Array Std.Usize 4#usize) (out : Std.Usize) (i : Std.Usize) :
    Bounded (output.Conn.fill_sack_loop1 options max_blocks rows len used out i)
      ((len.val - i.val) * (1 + output.used_contains.cost + 2 * seq.wire.cost)) := by
  generalize hk : len.val - i.val = k
  induction k generalizing options used out i with
  | zero =>
    rw [output.Conn.fill_sack_loop1]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, output.Conn.fill_sack_loop1]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
