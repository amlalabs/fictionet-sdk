import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.RowKept.Arrive.AdvanceUna
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.RowKept.Arrive.Reset
import TcpLayer.Effect.RowKept.Arrive.TakeWindow
import TcpLayer.Effect.RowKept.Arrive.TextTaken
import TcpLayer.Effect.RowKept.Arrive.UpdateWindow
import TcpLayer.Effect.RowKept.Output.StartWait

/-! # `arrive::Conn::arrive_open` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_open` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_open_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open»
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
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.arrive_open_eq

end TcpRowKept
