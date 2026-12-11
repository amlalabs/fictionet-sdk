import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.AliveConnOweKeepAlive

/-! # What `output.Conn.backoff_waiting_first` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.backoff_waiting_first.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64) (syn : Bool)
    (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.backoff_waiting_first coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now syn).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold output.Conn.backoff_waiting_first at h
  explore_keep h

end fictionet_layer_tcp.Counted
