import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Output.SentZwp

/-! # `output::Conn::sent_cold` keeps its row (`RowKept`)

A run of `output.Conn.sent_cold` on the row `self` answers a row `r` with
`RowKept r self`, read through `sent_cold_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.sent_cold»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {plan : output.Plan}
    {prev_max : Std.U64}
    {«end» : Std.U64}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.sent_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self plan prev_max «end» now = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.sent_cold_effect

end TcpRowKept
