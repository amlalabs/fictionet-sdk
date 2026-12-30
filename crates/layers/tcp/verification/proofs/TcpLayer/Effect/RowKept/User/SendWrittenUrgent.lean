import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Ring.Commit

/-! # `user::Conn::send_written_urgent` keeps its row (`RowKept`)

A run of `user.Conn.send_written_urgent` on the row `self` answers a row `r` with
`RowKept r self`, read through `send_written_urgent_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.send_written_urgent»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {count : Std.Usize}
    {urgent : Bool}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.send_written_urgent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self count urgent = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.send_written_urgent_effect

end TcpRowKept
