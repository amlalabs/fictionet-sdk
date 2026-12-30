import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.RowKept.Alive.FlushAndClose

/-! # `alive::Conn::delete_timed_out` keeps its row (`RowKept`)

A run of `alive.Conn.delete_timed_out` on the row `self` answers a row `r` with
`RowKept r self`, read through `delete_timed_out_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.alive.Conn.delete_timed_out»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {report : conn.CloseReport}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.delete_timed_out coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self report = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.delete_timed_out_effect

end TcpRowKept
