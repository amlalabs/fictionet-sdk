import TcpWork.Runs.Add
import TcpWork.Runs.AddLen
import TcpWork.Runs.FirstHole

/-! # Rounds of `arrive.Conn.ingest_sack_blocks_loop`

One SACK block a round below `limit` (at most `4`). A round looks for a new
hole (`Runs.first_hole`) and records the block (`Runs.add`), each walking
the table's runs; a round adds at most one run, so the table holds at most
`len + (limit - i)` runs in every round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The rounds while the table holds at most `N` runs. -/
theorem arrive.Conn.ingest_sack_blocks_loop_rounds_le_of {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (s : conn.Sending) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect_new : Bool)
    (new_una : Std.U64)
    (limit : Std.Usize) (last : Std.U64) (covered : Bool) (i : Std.Usize) (learned : Bool)
    (N : Nat) (fits : r.len.val + (limit.val - i.val) ≤ N) :
    Bounded (arrive.Conn.ingest_sack_blocks_loop i1 i2 s r sack inspect_new new_una limit last covered i
        learned)
      ((limit.val - i.val) * (11 + 2 * seq.lift_seq.cost + 3 * seq.max64.cost + 6 * N)) := by
  generalize hk : limit.val - i.val = k at fits
  have grows := assemble.Runs.add_len i1 i2
  induction k generalizing s r covered i learned with
  | zero =>
    rw [arrive.Conn.ingest_sack_blocks_loop]
    bound_done_split
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, arrive.Conn.ingest_sack_blocks_loop]
    bound_done_split

theorem arrive.Conn.ingest_sack_blocks_loop_rounds_le {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (s : conn.Sending) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect_new : Bool)
    (new_una : Std.U64)
    (limit : Std.Usize) (last : Std.U64) (covered : Bool) (i : Std.Usize) (learned : Bool) :
    Bounded (arrive.Conn.ingest_sack_blocks_loop i1 i2 s r sack inspect_new new_una limit last covered i
        learned)
      ((limit.val - i.val) * (11 + 2 * seq.lift_seq.cost + 3 * seq.max64.cost +
        6 * (r.len.val + (limit.val - i.val)))) :=
  arrive.Conn.ingest_sack_blocks_loop_rounds_le_of i1 i2 s r sack inspect_new new_una limit last covered i
    learned _ (Nat.le_refl _)

end fictionet_layer_tcp.Counted
