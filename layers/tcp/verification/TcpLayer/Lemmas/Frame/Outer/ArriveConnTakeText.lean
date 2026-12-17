import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnHoldEarly
import TcpLayer.Lemmas.Frame.Outer.ArriveConnWriteUncovered
import TcpLayer.Lemmas.Frame.Outer.ArriveConnJoinEarlyHeld
import TcpLayer.Lemmas.Frame.Outer.ArriveConnTextTaken

/-! # `arrive.Conn.take_text` keeps the row's bound address and listener port

A successful run of `arrive.Conn.take_text` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_take_text_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (bytes : Slice Std.U8)
    (position : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} (h : Has b l m self) :
    Out b l m (arrive.Conn.take_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes position) Prod.snd := by
  unfold arrive.Conn.take_text
  outer_run [arrive_Conn_hold_early_out, arrive_Conn_write_uncovered_out, arrive_Conn_join_early_held_out, arrive_Conn_text_taken_out]

end TcpLayerOuter
