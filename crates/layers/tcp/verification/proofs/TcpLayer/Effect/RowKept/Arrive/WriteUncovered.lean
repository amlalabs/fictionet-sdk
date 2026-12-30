import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.WriteUncovered

/-! # `arrive::Conn::write_uncovered` keeps its row (`RowKept`)

A run of `arrive.Conn.write_uncovered` on the row `self` answers a row `r` with
`RowKept r self`, read through `write_uncovered_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.write_uncovered»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {start_pos : Std.U64}
    {data : Slice Std.U8}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.write_uncovered coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self start_pos data = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.write_uncovered_effect

end TcpRowKept
