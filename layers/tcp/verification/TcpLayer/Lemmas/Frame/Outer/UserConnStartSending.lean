import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.UserConnSeatIss
import TcpLayer.Lemmas.Frame.Outer.AliveConnSettleIdle
import TcpLayer.Lemmas.Frame.Outer.AliveConnStartIdle
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `user.Conn.start_sending` keeps the row's bound address and listener port

A successful run of `user.Conn.start_sending` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem user_Conn_start_sending_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (user.Conn.start_sending coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self) id := by
  unfold user.Conn.start_sending
  outer_run [user_Conn_seat_iss_out, alive_Conn_settle_idle_out, alive_Conn_start_idle_out, conn_Conn_refresh_cold_mask_out]
  all_goals simp_all [Has, conn.SendCold.EMPTY_eq]

end TcpLayerOuter
