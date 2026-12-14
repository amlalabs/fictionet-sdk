import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Cold.Mask
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery.FinishFastRecoveryTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.EndLimitedCredit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopCloseArriveUnaSpec: duplicate_total_spec -/

/-- `duplicate`'s Limited Transmit credit step: one more credit when granted; otherwise kept,
or ended under SACK by a duplicate ACK without new SACK information (RFC 6675 section 2). -/
theorem limited_credit_total3 (mask credit : U8) (grant newSack : Bool)
    (room : grant = true → credit < 2#u8) (sack : conn.Sack) :
    ∃ mask' credit' : U8,
      (if grant then do
        let credit' ← credit + 1#u8
        let mask' ← lift (mask ||| conn.COLD_LIMITED)
        ok (mask', sack, credit')
      else do
        let keep ← match sack with
          | conn.Sack.Off => ok true
          | conn.Sack.On => ok false
        let credit' ← if keep || newSack then ok credit else ok 0#u8
        ok (mask, sack, credit')) = ok (mask', sack, credit') ∧
      (mask'.val &&& conn.COLD_TX.val) = (mask.val &&& conn.COLD_TX.val) ∧
      (mask'.val &&& conn.COLD_RX.val) = (mask.val &&& conn.COLD_RX.val) ∧
      (mask'.val &&& conn.COLD_DEFERRED.val) = (mask.val &&& conn.COLD_DEFERRED.val) := by
  cases grant
  · cases sack <;> cases newSack
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, 0#u8, by simp, rfl, rfl, rfl⟩
    · exact ⟨mask, credit, by simp, rfl, rfl, rfl⟩
  · obtain ⟨mask', credit', run, tx, rx, deferred⟩ := limited_credit_total mask credit true room
    refine ⟨mask', credit', ?_, tx, rx, deferred⟩
    simp only [↓reduceIte] at run ⊢
    obtain ⟨next, added, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [added, bind_ok, lift] at run ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj run)
    rfl


end ConnUna

end TcpLayerTopCloseArriveUnaSpec
