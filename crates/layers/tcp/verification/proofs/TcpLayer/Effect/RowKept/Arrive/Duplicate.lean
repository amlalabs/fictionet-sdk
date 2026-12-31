import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.Duplicate
import TcpLayer.Effect.RowKept.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.RowKept.Arrive.EpRoundCheck
import TcpLayer.Effect.RowKept.Arrive.InitRecoveryBudget
import TcpLayer.Effect.RowKept.Arrive.SackRecovery
import TcpLayer.Effect.RowKept.Conn.ClearLimitedTransmit
import TcpLayer.Effect.RowKept.Conn.EndLimitedCredit
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::duplicate` keeps its row (`RowKept`)

A run of `arrive.Conn.duplicate` on the row `self` answers a row `r` with
`RowKept r self`, read through `duplicate_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- The marks of ECN alone are written. -/
theorem «TcpEffect.duplicatePreRefresh» {B E : Type} {self row : conn.Conn B E} :
    PlainKept (TcpEffect.duplicatePreRefresh self row) row := fun plain =>
  ⟨plain.offers, by
    unfold TcpEffect.duplicatePreRefresh TcpEffect.duplicateEcnState
    dsimp only
    split <;> exact plain.enabled, plain.agreed, plain.lives, plain.listener, plain.reset⟩

theorem «fictionet_layer_tcp.arrive.Conn.duplicate»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {ece_block : Bool}
    {new_sack : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.duplicate coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg ece_block new_sack = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.duplicate_effect

end TcpRowKept
