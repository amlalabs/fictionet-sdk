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
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveAckSyncSpec: an ACK with nothing outstanding keeps the owed resend

With SND.UNA = SND.MAX the ACK check of `arrive_ack_with` writes no resend: an in-range ACK is at
most SND.MAX = SND.UNA, so it advances nothing (`advance_una_inner` is not run); `duplicate` needs
SND.MAX > SND.UNA (RFC 5681 section 2: a duplicate ACK needs outstanding data); and
`enter_sack_recovery` returns at once when SND.UNA >= SND.MAX. ECN-Echo handling and SACK
ingestion keep it too (`AckSackStage`), and so does `after_ack` (`after_ack_resend_frame`). An
out-of-range ACK only owes an ACK. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **An ACK with nothing outstanding keeps the owed resend.** -/
theorem arrive_ack_with_resend_idle
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hflightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (idle : c.send.una = c.send.max) {step : arrive.Step} {c2 : conn.Conn B E}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2)) :
    c2.incarnation.resend = c.incarnation.resend := by
  obtain ⟨ack, step', c2', run', lifted, outside, -⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE c seg sack sack_len hstate hcms
      hsend_buf hflightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
      hvalid hbound hflight_usize
  rw [run] at run'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run')
  by_cases hir : TcpEffect.AckInside c ack
  · obtain ⟨step3, c3, r, run3, after, stage, -, -, una, max, -⟩ :=
      arrive_ack_with_sack_stage_spec iR iM eR eM lwB lwE c seg sack sack_len ack lifted hir
        hstate hcms hsend_buf hflightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim
        hrx_lim hsh hwf hvalid hbound hflight_usize
    rw [run] at run3
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run3)
    rw [(after_ack_resend_frame iR iM eR eM r after).1]
    unfold AckSackStage at stage
    dsimp only at stage
    obtain ⟨prepared, acked, selected, facts⟩ := stage
    have preparedUna := facts.prepared_una
    have preparedMax := facts.prepared_max
    have outcome := facts.sack_outcome
    have ackedUna := facts.acked_una
    have ackedMax := facts.acked_max
    have nonAdvancing := facts.duplicate_run
    have rowResend := facts.row_resend
    have preparedResend := facts.prepared_resend
    have notAdvancing : ¬ c.send.una.val < ack.val := by
      rw [idle]; exact Nat.not_lt.mpr hir.2
    have ackedPrepared : acked = prepared := by
      refine (nonAdvancing notAdvancing).2 fun duplicate => ?_
      unfold duplicateAckTest at duplicate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at duplicate
      have outstanding : prepared.send.una.val < prepared.send.max.val := duplicate.1.2
      rw [preparedUna, preparedMax, idle] at outstanding
      exact Nat.lt_irrefl _ outstanding
    have selectedAcked : selected.incarnation.resend = acked.incarnation.resend := by
      rcases outcome with same | entryFacts
      · exact same.resend
      · obtain ⟨_, preKept, rec⟩ := entryFacts.recovery
        have outstanding := rec.flight
        rw [preKept.send] at outstanding
        simp only [notAdvancing, ↓reduceIte] at ackedUna
        rw [ackedUna, ackedMax, idle] at outstanding
        exact absurd outstanding (Nat.lt_irrefl _)
    rcases rowResend with kept | resent
    · rw [kept, selectedAcked, ackedPrepared, preparedResend]
    · -- nothing is in flight, so a closed window owes nothing
      have atMax : c2.send.una = c2.send.max := by rw [una, max, ite_eq_right notAdvancing, idle]
      exact absurd (atMax ▸ (resent.after_ack iR iM eR eM after).flight) (Nat.lt_irrefl _)
  · rw [(outside hir).2, TcpEffect.dropBadAckRow_frame]

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
