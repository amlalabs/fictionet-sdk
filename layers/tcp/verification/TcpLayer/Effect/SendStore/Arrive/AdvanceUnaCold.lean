import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.AdvanceUnaCold
import TcpLayer.Effect.SendStore.Arrive.AdvanceUnaCubic
import TcpLayer.Effect.SendStore.Arrive.EpRoundAck
import TcpLayer.Effect.SendStore.Arrive.FinishFastRecovery
import TcpLayer.Effect.SendStore.Arrive.RecoveryAcked
import TcpLayer.Effect.SendStore.Arrive.SampleFromAck
import TcpLayer.Effect.SendStore.Conn.ClearLimitedTransmit
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::advance_una_cold` keeps the send buffer's storage

A run of `arrive.Conn.advance_una_cold` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `advance_una_cold_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.advance_una_cold»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {una : Std.U64}
    {ack : Std.U64}
    {acked : Std.U64}
    {stamps : Option (Std.U32 × Std.U32)}
    {ece_block : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack acked stamps ece_block = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.advance_una_cold_effect

end TcpSendStore
