import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.RowKept.Arrive.ArriveFin
import TcpLayer.Effect.RowKept.Arrive.HoldFin
import TcpLayer.Effect.RowKept.Arrive.NoteUrgent
import TcpLayer.Effect.RowKept.Arrive.Reset
import TcpLayer.Effect.RowKept.Arrive.TakeText

/-! # `arrive::Conn::arrive_text` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_text` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_text_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.arrive_text»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.arrive_text_effect

end TcpRowKept
