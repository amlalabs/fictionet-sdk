import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.RestartAfterIdle

/-! # `output::Conn::restart_after_idle` keeps its row (`RowKept`)

A run of `output.Conn.restart_after_idle` on the row `self` answers a row `r` with
`RowKept r self`, read through `restart_after_idle_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.restart_after_idle»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {now : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.restart_after_idle coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.restart_after_idle_effect

end TcpRowKept
