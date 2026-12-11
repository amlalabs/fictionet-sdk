import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.SendStore.User.SeatIss

/-! # `seat_syn_iss` keeps the send buffer's storage

A run of `seat_syn_iss` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `seat_syn_iss_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.seat_syn_iss»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key now = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.seat_syn_iss_eq

end TcpSendStore
