import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.RecoveryAck
import TcpLayer.Effect.SendStore.Arrive.EpRoundAck
import TcpLayer.Effect.SendStore.Arrive.FinishFastRecovery
import TcpLayer.Effect.SendStore.Arrive.RecoveryAcked
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::recovery_ack` keeps the send buffer's storage

A run of `arrive.Conn.recovery_ack` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `recovery_ack_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.recovery_ack»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {acked : Std.U64}
    {ack : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.recovery_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self acked ack = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.recovery_ack_effect

end TcpSendStore
