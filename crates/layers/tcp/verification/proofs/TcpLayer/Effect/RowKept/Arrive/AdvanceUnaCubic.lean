import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.AdvanceUnaCubic

/-! # `arrive::Conn::advance_una_cubic` keeps its row (`RowKept`)

A run of `arrive.Conn.advance_una_cubic` on the row `self` answers a row `r` with
`RowKept r self`, read through `advance_una_cubic_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.advance_una_cubic»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {ack : Std.U64}
    {acked : Std.U64}
    {next : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una_cubic coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack acked next = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.advance_una_cubic_effect

end TcpRowKept
