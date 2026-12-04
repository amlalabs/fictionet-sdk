import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRfc

/-- Tail of `output.Conn.tick`: updating `ack_owed`, `timers.ack`, `timers.persist`,
and `timers.wake` preserves `RowMatchesInc` when the new ACK deadline is the old one or `FAR`. -/
theorem rmi_ack_persist_settle {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hack_mono : row.ack_owed = true → ack_owed' = true)
    (hack_imp : ack_owed' = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR)
    (hack_t : ack_t' = seq.FAR ∨ ack_t' = row.timers.ack) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine rowMatchesInc_row_step hrm [.ackOwed, .timersAck] (fun p untouched => ?_) ?_
  · cases p <;> first
    | exact absurd (by decide) untouched
    | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
  frame_rest
  case owed_sync =>
    intro hft r hr
    rcases hrm.owed_sync hft r hr with ⟨n, rfl, hao, hle⟩ | ⟨rfl, hao, hsend⟩ | ⟨rfl, hne⟩
    · exact Or.inl ⟨n, rfl, hack_mono hao, hle⟩
    · exact Or.inr (Or.inl ⟨rfl, hack_mono hao, hsend⟩)
    · exact Or.inr (Or.inr ⟨rfl, hne⟩)
  case ack_allowance_sync =>
    intro hft hns
    obtain ⟨hun, hzero, how⟩ := hrm.ack_allowance_sync hft hns
    refine ⟨hun, hzero, fun hao => ?_⟩
    rcases hack_imp hao with hold | hne
    · exact how hold
    · left
      have hpos := hrm.ack_timer_unacked hft hns hne
      omega
  case ack_owed_read =>
    intro hft hns hao h0 hno
    rcases hack_imp hao with hold | hne
    · exact hrm.ack_owed_read hft hns hold h0 hno
    · have hpos := hrm.ack_timer_unacked hft hns hne
      have hun := (hrm.ack_allowance_sync hft hns).1
      omega
  case ack_timer_unacked =>
    intro hft hns hne
    rcases hack_t with h | h
    · exact absurd h hne
    · exact hrm.ack_timer_unacked hft hns (h ▸ hne)

#print axioms rmi_ack_persist_settle
end TcpLayerTopTimersTickRfc
