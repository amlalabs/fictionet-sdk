import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Step
import TcpWork.Keeps.AliveConnArmFinWait2
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.ConnConnEnterTimeWait
import TcpWork.Keeps.ArriveConnCloseRow

/-! # What `arrive.Conn.after_ack` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem arrive.Conn.after_ack.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : arrive.Step × (conn.Conn B E)) (c : Nat)
    (h : (arrive.Conn.after_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Grows self out.2 0 0 0 := by
  have hbase : Base self := trivial
  unfold arrive.Conn.after_ack at h
  explore_keep h

end fictionet_layer_tcp.Counted
