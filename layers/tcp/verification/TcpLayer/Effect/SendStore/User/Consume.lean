import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.user_Conn_consume_cold
import TcpLayer.Effect.SendStore.Ring.Clear
import TcpLayer.Effect.SendStore.Ring.Consume
import TcpLayer.Effect.SendStore.User.ConsumeCold

/-! # `user::Conn::consume` keeps the send buffer's storage

A run of `user.Conn.consume` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.user.Conn.consume»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {count : Std.Usize}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.consume coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self count = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.user.Conn.consume at h
  store_walk

end TcpSendStore
