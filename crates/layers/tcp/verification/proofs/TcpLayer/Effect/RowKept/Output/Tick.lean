import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.RowKept.Alive.FlushAndClose
import TcpLayer.Effect.RowKept.Alive.IdleDue
import TcpLayer.Effect.RowKept.Conn.EndTimeWait
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Output.ProbeTimeout
import TcpLayer.Effect.RowKept.Output.RetransmitTimeout

/-! # `output::Conn::tick` keeps its row (`RowKept`)

A run of `output.Conn.tick` on the row `self` answers a row `r` with
`RowKept r self`, read through `tick_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.tick»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.tick coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.tick_effect

end TcpRowKept
