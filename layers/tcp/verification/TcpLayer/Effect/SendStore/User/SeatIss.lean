import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.user_Conn_seat_iss

/-! # `user::Conn::seat_iss` keeps the send buffer's storage

A run of `user.Conn.seat_iss` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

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
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.user.Conn.seat_iss at h
  store_walk

end TcpSendStore
