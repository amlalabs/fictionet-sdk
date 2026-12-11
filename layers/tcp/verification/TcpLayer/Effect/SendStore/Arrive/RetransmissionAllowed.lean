import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.RetransmissionAllowed
import TcpLayer.Effect.SendStore.Arrive.CheckRetransR1R2

/-! # `arrive::Conn::retransmission_allowed` keeps the send buffer's storage

A run of `arrive.Conn.retransmission_allowed` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `retransmission_allowed_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.retransmission_allowed»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {flags : Std.U8}
    {now : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self flags now = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.retransmission_allowed_effect

end TcpSendStore
