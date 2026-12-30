import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.HoldEarly
import TcpLayer.Effect.RowKept.Arrive.RecordSackRecent
import TcpLayer.Effect.RowKept.Arrive.WriteUncovered
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::hold_early` keeps its row (`RowKept`)

A run of `arrive.Conn.hold_early` on the row `self` answers a row `r` with
`RowKept r self`, read through `hold_early_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.hold_early»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {«at» : Std.Usize}
    {text : Std.Usize}
    {bytes : Slice Std.U8}
    {position : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.hold_early coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» text bytes position = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.hold_early_effect

end TcpRowKept
