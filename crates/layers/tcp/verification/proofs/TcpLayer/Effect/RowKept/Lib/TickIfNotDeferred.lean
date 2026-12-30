import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.RowKept.Output.Tick

/-! # `tick_if_not_deferred` keeps its row (`RowKept`)

A run of `tick_if_not_deferred` on the row `self` answers a row `r` with
`RowKept r self`, read through `tick_if_not_deferred_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.tick_if_not_deferred»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {now : Std.U64}
    {x0 : Bool × Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.tick_if_not_deferred coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.tick_if_not_deferred_eq

end TcpRowKept
