import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.RowKept.Arrive.CloseRow
import TcpLayer.Effect.RowKept.Ring.Clear
import TcpLayer.Effect.RowKept.User.QueueActiveReset

/-! # `user::Conn::abort` keeps its row (`RowKept`)

A run of `user.Conn.abort` on the row `self` answers a row `r` with
`RowKept r self`, read through `abort_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.abort»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.abort coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok (x0, r)) :
    RowKept r self := by
  kept_read _root_.TcpEffect.abort_effect

end TcpRowKept
