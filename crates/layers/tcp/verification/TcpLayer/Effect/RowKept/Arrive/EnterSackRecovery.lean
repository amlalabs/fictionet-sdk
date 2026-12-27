import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.DeferralMark
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.RowKept.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.RowKept.Arrive.InitRecoveryBudget
import TcpLayer.Effect.RowKept.Conn.ClearLimitedTransmit
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::enter_sack_recovery` keeps its row (`RowKept`)

A run of `arrive.Conn.enter_sack_recovery` on the row `self` answers a row `r` with
`RowKept r self`, read through `enter_sack_recovery_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- The marks of ECN alone are written. -/
theorem «TcpEffect.enterSackPreRefresh» {B E : Type} {self row : conn.Conn B E} :
    PlainKept (TcpEffect.enterSackPreRefresh self row) row := fun plain =>
  ⟨plain.offers, by
    unfold TcpEffect.enterSackPreRefresh TcpEffect.enterSackEcnState
    dsimp only
    split <;> exact plain.enabled, plain.agreed, plain.lives, plain.reset⟩

theorem «TcpEffect.EnterSackDupStep»
    {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)}
    {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self self1 : conn.Conn B E}
    {eceBlock newSack : Bool}
    (h : _root_.TcpEffect.EnterSackDupStep iR iM eR eM self eceBlock newSack self1) :
    RowKept self1 self := by
  have mark := h.mark
  obtain ⟨_, _, _, rfl, _⟩ := h.exists_shape
  exact ⟨rfl, fun marked => ⟨fun clear => marked (mark.trans clear), rfl, rfl, id⟩, .same rfl⟩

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
    RowKept r self := by
  kept_read _root_.TcpEffect.enter_sack_recovery_effect

end TcpRowKept
