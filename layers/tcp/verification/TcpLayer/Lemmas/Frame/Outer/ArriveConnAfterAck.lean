import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.AliveConnArmFinWait2
import TcpLayer.Lemmas.Frame.Outer.AliveConnArmIdle
import TcpLayer.Lemmas.Frame.Outer.ConnConnEnterTimeWait
import TcpLayer.Lemmas.Frame.Outer.ArriveConnCloseRow

/-! # `arrive.Conn.after_ack` keeps the row's bound address and listener port

A successful run of `arrive.Conn.after_ack` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_after_ack_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (arrive.Conn.after_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self) Prod.snd := by
  unfold arrive.Conn.after_ack
  outer_run [alive_Conn_arm_fin_wait_2_out, alive_Conn_arm_idle_out, conn_Conn_enter_time_wait_out, arrive_Conn_close_row_out]

end TcpLayerOuter
