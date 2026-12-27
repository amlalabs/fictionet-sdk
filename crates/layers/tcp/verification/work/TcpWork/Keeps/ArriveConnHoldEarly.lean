import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_write_uncovered_loop
import TcpWork.Keeps.AssembleRunsAddAt
import TcpWork.Keeps.ArriveConnRecordSackRecent
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.ArriveConnWriteUncovered
import FictionetLayerTcpCounted.arrive_Conn_hold_early

/-! # What `arrive.Conn.hold_early` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.hold_early.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) («at» : Std.Usize) (text : Std.Usize)
  (bytes : Slice Std.U8) (position : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.hold_early coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» text bytes position).run = ok (out, c)) :
    Grows self out 1 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.hold_early at h
  explore_keep h

end fictionet_layer_tcp.Counted
