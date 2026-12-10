import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_write_uncovered_loop
import TcpWork.Runs.Add
import TcpWork.Keeps.AssembleRunsAddAt
import TcpWork.Calls.ArriveConnRecordSackRecent
import TcpWork.Keeps.ArriveConnRecordSackRecent
import TcpWork.Flight.RingWriteAt
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Calls.AssembleRunsFits
import TcpWork.Calls.ArriveConnWriteUncovered
import TcpWork.Keeps.ArriveConnWriteUncovered

/-! # Work of `arrive.Conn.hold_early`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.hold_early

theorem arrive.Conn.hold_early.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) («at» : Std.Usize) (text : Std.Usize)
  (bytes : Slice Std.U8) (position : Std.U64)
    (NE NS NF L : Nat) (hE : self.early.len.val + 1 ≤ NE)
    (hS : self.sacked.len.val + 0 ≤ NS) (hF : self.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive.Conn.hold_early coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» text bytes position) (arrive.Conn.hold_early.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.hold_early.K
  unfold arrive.Conn.hold_early at h
  explore_work h

end fictionet_layer_tcp.Counted
