import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Alive.IdleSent

/-! # `alive::Conn::idle_sent` keeps its row (`RowKept`)

A run of `alive.Conn.idle_sent` on the row `self` answers a row `r` with
`RowKept r self`, read through `idle_sent_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.idle_sent»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {plan : output.Plan}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.idle_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self plan now = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.idle_sent_eq

end TcpRowKept
