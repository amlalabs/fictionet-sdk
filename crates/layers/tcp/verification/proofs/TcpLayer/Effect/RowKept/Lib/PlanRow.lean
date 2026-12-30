import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.RowKept.Output.Hold
import TcpLayer.Effect.RowKept.Output.RestartAfterIdle
import TcpLayer.Effect.RowKept.Output.ResumeWait
import TcpLayer.Effect.RowKept.Lib.SeatSynIss

/-! # `plan_row` keeps its row (`RowKept`)

A run of `plan_row` on the row `self` answers a row `r` with
`RowKept r self`, read through `plan_row_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.plan_row»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize} {micros : Std.U64}
    {built : output.Built}
    {now : Std.U64}
    {x0 : Std.U8}
    {r : conn.Conn B E}
    {x2 : output.Built}
    (h : _root_.fictionet_layer_tcp.plan_row coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key micros built now = ok (x0, r, x2)) :
    RowKept coreconvertAsMutESliceRunInst (.clock key micros now) r self := by
  kept_read _root_.TcpEffect.plan_row_eq

end TcpRowKept
