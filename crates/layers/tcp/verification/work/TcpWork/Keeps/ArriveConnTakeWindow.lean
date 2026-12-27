import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.flight_Flight_has_retry
import TcpWork.Keeps.ArriveConnRecordWindow
import TcpWork.Keeps.AliveConnZwpAcked
import TcpWork.Keeps.OutputConnStartWait
import FictionetLayerTcpCounted.arrive_Conn_take_window

/-! # What `arrive.Conn.take_window` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.take_window.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (position : Std.U64) (una : Std.U64)
  (ack : Std.U64) (window : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (arrive.Conn.take_window coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self position una ack window).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.take_window at h
  explore_keep h

end fictionet_layer_tcp.Counted
