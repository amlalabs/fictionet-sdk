import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.SendStore.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.SendStore.Arrive.InitRecoveryBudget
import TcpLayer.Effect.SendStore.Conn.ClearLimitedTransmit
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::enter_sack_recovery` keeps the send buffer's storage

A run of `arrive.Conn.enter_sack_recovery` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `enter_sack_recovery_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «TcpEffect.EnterSackDupStep»
    {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)}
    {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self self1 : conn.Conn B E}
    {newSack : Bool}
    (h : _root_.TcpEffect.EnterSackDupStep iR iM eR eM self newSack self1) :
    self1.send_buffer.storage = self.send_buffer.storage := by
  obtain ⟨_, _, rfl⟩ := h.exists_shape
  rfl

theorem «fictionet_layer_tcp.arrive.Conn.enter_sack_recovery»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {ece_block : Bool}
    {advancing_ack : Bool}
    {new_sack : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.enter_sack_recovery coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block advancing_ack new_sack = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.enter_sack_recovery_effect

end TcpSendStore
