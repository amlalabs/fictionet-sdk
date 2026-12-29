import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.SeatIss

/-! # `user::Conn::seat_iss` keeps its row (`RowKept`)

A run of `user.Conn.seat_iss` on the row `self` answers a row `r` with
`RowKept r self`, read through `seat_iss_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.seat_iss»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {iss : Std.U32}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.seat_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self iss = ok r) :
    RowKept coreconvertAsMutESliceRunInst r self := by
  kept_read _root_.TcpEffect.seat_iss_effect

end TcpRowKept
