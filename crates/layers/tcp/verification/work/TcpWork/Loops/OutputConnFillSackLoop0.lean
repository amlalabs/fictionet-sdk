import TcpWork.Runs.FindRunCovering
import FictionetLayerTcpCounted.output_used_contains
import FictionetLayerTcpCounted.output_Conn_fill_sack_loop0

/-! # Rounds of `output.Conn.fill_sack_loop0`

One SACK block a round below `4`: at most `1 + find_run_covering +
used_contains + 2 wire` steps a round, `find_run_covering` a binary search
over the `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.fill_sack_loop0_rounds_le (a : Array Std.U64 4#usize)
    (options : fictionet_proto_tcp.segment.Summary) (max_blocks : Std.Usize)
    (rows : Slice assemble.Run) (len : Std.Usize) (used : Array Std.Usize 4#usize)
    (out : Std.Usize) (r : Std.Usize) (rlen : Std.Usize) :
    Bounded (output.Conn.fill_sack_loop0 a options max_blocks rows len used out r rlen)
      ((4 - r.val) * (3 + Nat.log2 len.val + output.used_contains.cost +
        2 * seq.wire.cost)) := by
  generalize hk : 4 - r.val = k
  induction k generalizing options used out r with
  | zero =>
    rw [output.Conn.fill_sack_loop0]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, output.Conn.fill_sack_loop0]
    bound_walk
    bound_prep
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at *)
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
