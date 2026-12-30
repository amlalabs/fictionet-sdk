import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.RowKept.Arrive.UpdateWindowScaled

/-! # `arrive::Conn::update_window` keeps its row (`RowKept`)

A run of `arrive.Conn.update_window` on the row `self` answers a row `r` with
`RowKept r self`, read through `update_window_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.update_window»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {position : Std.U64}
    {ack : Std.U64}
    {field : Std.U16}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.update_window coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self position ack field = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.update_window_effect

end TcpRowKept
