import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_shift_for_loop
import TcpWork.Keeps.UserConnSeatIss
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.FlightFlightClear
import TcpWork.Keeps.AliveConnSettleIdle
import TcpWork.Keeps.AliveConnStartIdle
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.user_Conn_start_sending

/-! # What `user.Conn.start_sending` keeps of the row's tables -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem user.Conn.start_sending.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
    (out : conn.Conn B E) (c : Nat)
    (h : (user.Conn.start_sending coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self).run = ok (out, c)) :
    Grows self out 0 0 0 := by
  have hbase : Base self := trivial
  unfold user.Conn.start_sending at h
  explore_keep h

end fictionet_layer_tcp.Counted
