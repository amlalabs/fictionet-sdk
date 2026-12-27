import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.ArriveConnNoteUrgent
import TcpLayer.Lemmas.Frame.Outer.ArriveConnTakeText
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveFin
import TcpLayer.Lemmas.Frame.Outer.ArriveConnHoldFin
import TcpLayer.Lemmas.Frame.Outer.ArriveConnReset

/-! # `arrive.Conn.arrive_text` keeps the row's bound address and listener port

A successful run of `arrive.Conn.arrive_text` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem arrive_Conn_arrive_text_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (seg : arrive.Seg)
    (bytes : Slice Std.U8)
    {b : conn.Bound} {l : Option Std.U16} {n : Std.U64} (h : Has b l none n self) :
    Out b l none n (arrive.Conn.arrive_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes) id := by
  unfold arrive.Conn.arrive_text
  outer_run [arrive_Conn_note_urgent_out, arrive_Conn_take_text_out, arrive_Conn_arrive_fin_out, arrive_Conn_hold_fin_out, arrive_Conn_reset_out]

end TcpLayerOuter
