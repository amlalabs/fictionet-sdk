import TcpWork.Explore.Tactic
import TcpWork.Loops.ArriveConnWriteUncoveredLoop

/-! # Work of `arrive.Conn.write_uncovered`

The held runs walked (`write_uncovered_loop`: one round a run of the table
of early runs, each writing at most one piece of `data`), and the piece past
the last held run written. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The loop at the walk's sizes: at most `NE` rounds, each at most `9` steps
and one a byte of `data`, at most `L` bytes. -/
theorem arrive.Conn.write_uncovered_loop.work {B : Type _} {E : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (r : ring.Ring B)
    (t : E) (start_pos : Std.U64) (data : Slice Std.U8) (base : Std.U64) (end_pos : Std.U64)
    (cur : Std.U64) (i : Std.Usize) (len : Std.Usize) (NE _NS _NF L : Nat)
    (hlen : len.val - i.val ≤ NE) (hdata : data.length ≤ L) :
    Bounded (arrive.Conn.write_uncovered_loop coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst r t start_pos data base end_pos
      cur i len) (NE * (9 + L)) :=
  (arrive.Conn.write_uncovered_loop_rounds_le coreconvertAsRefBSliceU8Inst
    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst r t start_pos data base end_pos cur
    i len).mono (Nat.mul_le_mul hlen (by omega))

explore_def arrive.Conn.write_uncovered

theorem arrive.Conn.write_uncovered.work {B E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (start_pos : Std.U64) (data : Slice Std.U8) (NE NS NF L : Nat)
    (hE : self.early.len.val ≤ NE) (hdata : data.length ≤ L) :
    Bounded (arrive.Conn.write_uncovered i1 i2 i3 i4 self start_pos data)
      (arrive.Conn.write_uncovered.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.write_uncovered.K
  unfold arrive.Conn.write_uncovered at h
  explore_work h

end fictionet_layer_tcp.Counted
