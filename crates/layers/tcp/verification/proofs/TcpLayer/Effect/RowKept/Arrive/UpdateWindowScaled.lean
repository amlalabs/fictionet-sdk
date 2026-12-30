import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.UpdateWindowScaled

/-! # `arrive::Conn::update_window_scaled` keeps its row (`RowKept`)

A run of `arrive.Conn.update_window_scaled` on the row `self` answers a row `r` with
`RowKept r self`, read through `update_window_scaled_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.update_window_scaled»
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
    {window : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.update_window_scaled coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self position ack window = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.update_window_scaled_eq

end TcpRowKept
