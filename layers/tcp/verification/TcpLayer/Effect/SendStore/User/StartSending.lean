import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.output_shift_for_loop
import TcpLayer.Effect.SendStore.Alive.SettleIdle
import TcpLayer.Effect.SendStore.Alive.StartIdle
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask
import TcpLayer.Effect.SendStore.Ring.Clear
import TcpLayer.Effect.SendStore.User.SeatIss

/-! # `user::Conn::start_sending` keeps the send buffer's storage

A run of `user.Conn.start_sending` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.user.Conn.start_sending»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.start_sending coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.user.Conn.start_sending at h
  store_walk

end TcpSendStore
