import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.RowKept.Ring.Clear
import TcpLayer.Effect.RowKept.Ring.Consume
import TcpLayer.Effect.RowKept.User.ConsumeCold

/-! # `user::Conn::consume` keeps its row (`RowKept`)

A run of `user.Conn.consume` on the row `self` answers a row `r` with
`RowKept r self`, read through `conn_consume_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.consume»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {count : Std.Usize}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.consume coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self count = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.conn_consume_effect

end TcpRowKept
