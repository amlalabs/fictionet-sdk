import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_write_uncovered_loop
import TcpWork.Keeps.ArriveConnHoldEarly
import TcpWork.Keeps.ArriveConnWriteUncovered
import TcpWork.Keeps.ArriveConnJoinEarlyHeld
import TcpWork.Keeps.ArriveConnTextTaken
import FictionetLayerTcpCounted.arrive_Conn_take_text

/-! # What `arrive.Conn.take_text` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.take_text.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (bytes : Slice Std.U8) (position : Std.U64)
    (out : Bool × (conn.Conn B E)) (c : Nat)
    (h : (arrive.Conn.take_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes position).run = ok (out, c)) :
    Grows self out.2 1 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.take_text at h
  explore_keep h

end fictionet_layer_tcp.Counted
