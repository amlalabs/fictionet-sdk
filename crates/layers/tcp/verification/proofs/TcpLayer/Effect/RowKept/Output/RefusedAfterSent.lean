import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.RefusedAfterSent

/-! # `output::Conn::refused_after_sent` keeps its row (`RowKept`)

A run of `output.Conn.refused_after_sent` on the row `self` answers a row `r` with
`RowKept r self`, read through `refused_after_sent_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.refused_after_sent»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {plan : output.Plan}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.refused_after_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self plan = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.refused_after_sent_effect

end TcpRowKept
