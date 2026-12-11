import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.conn_Timers_NONE
import TcpWork.Keeps.AliveConnDiscardAndClose

/-! # What `alive.Conn.delete_timed_out` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem alive.Conn.delete_timed_out.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (report : conn.CloseReport)
    (out : conn.Conn B E) (c : Nat)
    (h : (alive.Conn.delete_timed_out coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self report).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold alive.Conn.delete_timed_out at h
  explore_keep h

end fictionet_layer_tcp.Counted
