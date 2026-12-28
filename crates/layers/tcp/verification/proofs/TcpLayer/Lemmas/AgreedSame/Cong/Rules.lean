import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Cong.Fns
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # The congestion, ECN and loss rules under `Same`

On a log `a` and `a'` read the same (`Same a a' (proj tr)`), each congestion,
ECN and loss rule of rfc/tcp that holds under `a` holds under `a'`:

* `CongestionRecordsOk` (RFC 5681 sections 2, 3.1, 3.2, 4.3; RFC 3168 section 6.1.2),
* `CaPerRttOk` (RFC 5681 section 3.1),
* `CwndBoundOk` (RFC 5681 sections 2, 3.1, 3.2; RFC 3042),
* `EceTimerOk` (RFC 3168 section 6.1.2),
* `EcnResponseOk` (RFC 3168 sections 5, 6.1.2),
* `CwndReducedOk` (RFC 3168 sections 6.1.1, 6.1.2),
* `LossRecoveryOk` (RFC 5681 section 4.3),
* `LossDetectedOk` (RFC 5681 sections 3.1, 3.2, 4.3; RFC 6298 section 5; RFC 6675 sections 4, 5.1).

These rules read rfc/tcp's own definitions only; the RFC 6675 scoreboard
(`TcpProtoSpec.SackRecovery`), RFC 6582 NewReno (`TcpProtoSpec.NewReno`) and RFC
9438 CUBIC (`TcpProtoSpec.Cubic`) modules take no `Agreed`, and the rules read
CUBIC only through `cubicOn`, which reads the user calls.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase TcpLayerTopAgreedSameEventCommon
  TcpLayerTopAgreedSameCongFns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameCongRules

variable {Message : Type}

variable {a a' : Agreed}

theorem firstDataAcked_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    firstDataAcked a p = firstDataAcked a' p := by
  unfold firstDataAcked
  refine TcpLayerTopAgreedSameRttFns.any_congr_mem rfl (fun pe hpe => ?_)
  have hq := same_fst_of_mem_withPrefix h hpe
  simp only [established_eqA a a' hq, acksNew_eqA a a' hq]

theorem dataOutstanding_eqA (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    dataOutstanding a tr = dataOutstanding a' tr := by
  unfold dataOutstanding
  simp only [sndState_agreed_same a a' _ h]
  refine TcpLayerTopAgreedSameRttFns.any_congr_mem rfl (fun pe hpe => ?_)
  have hq := np_prefixes h hpe
  simp only [streamSend_eqA a a' hq]

theorem recoveryEntered_eqA (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : recoveryEntered a tr = recoveryEntered a' tr := by
  unfold recoveryEntered
  refine TcpLayerTopAgreedSameRttFns.any_congr_mem rfl (fun pe hpe => ?_)
  obtain ⟨q, e⟩ := pe
  have hq : Same a a' (proj q) := np_prefixes h hpe
  have hqe : Same a a' (proj (q ++ [e])) := np_prefixes_snoc h hpe
  have hew : effectiveWindow a (proj q) = effectiveWindow a' (proj q) := by
    unfold effectiveWindow; rw [sndState_agreed_same a a' _ hq]
  dsimp only
  rw [established_eqA a a' hq, established_eqA a a' hqe, lossEpisode_eqA a a' hqe,
    dataOutstanding_eqA a a' hq, hew]

theorem limitedTransmitRoom_eqA (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : limitedTransmitRoom a tr = limitedTransmitRoom a' tr := by
  simp only [limitedTransmitRoom, limitedTransmitPipe, sndState_agreed_same a a' _ h,
    TcpLayerTopAgreedSameRttFns.sackedBlocksSinceRto_same a a' h, sackIsLost_eqA a a' h]
  rfl

theorem limitedTransmitSend_eqA (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (s : Segment) :
    limitedTransmitSend a tr s = limitedTransmitSend a' tr s := by
  have hew : effectiveWindow a (proj tr) = effectiveWindow a' (proj tr) := by
    unfold effectiveWindow; rw [sndState_agreed_same a a' _ h]
  simp only [limitedTransmitSend, limitedTransmitAllowed, limitedTransmitRoom_eqA a a' h, dupAcks_eqA a a' h,
    inRecovery_eqA a a' h, newSackInfo_eqA a a' h, flightSize_eqA a a' h, hew,
    sndState_agreed_same a a' _ h]

/-- RFC 5681 sections 2, 3.1, 3.2 and RFC 3042: the congestion window bound. -/
theorem cwndBoundOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : CwndBoundOk a tr) : CwndBoundOk a' tr := by
  unfold CwndBoundOk CwndOctetOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  rcases pe with ⟨q, e⟩
  have hq : Same a a' (proj q) := np_prefixes h hpe
  cases e with
  | sent x m =>
    simp only [sndState_agreed_same a a' _ hq, streamSend_eqA a a' hq, established_eqA a a' hq,
      firstDataAcked_eqA a a' hq, recoveryEntered_eqA a a' hq,
      newOctets_eqA a a' hq, limitedTransmitSend_eqA a a' hq, limitedTransmitAllowed,
      limitedTransmitRoom_eqA a a' hq,
      dupAcks_eqA a a' hq, inRecovery_eqA a a' hq, newSackInfo_eqA a a' hq, lossEpisode_eqA a a' hq,
      peerAckWindow_agreed a a' hq, sentBefore_agreed a a' hq, origInWindow_agreed a a' hq]
      at H' ⊢
    intro hs hd he
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := H' hs hd he
    refine ⟨c, hc1, hc2, fun h1 h2 h3 h4 => lt_of_eq_of_lt ?_ (hc3 h1 h2 h3 h4), hc4⟩
    congr 1
    apply List.filter_congr
    intro pe hpe'
    have hp1 := np_prefixes hq hpe'
    obtain ⟨q', e'⟩ := pe
    cases e' with
    | sent t m' =>
      dsimp only
      rw [established_eqA a a' hp1, streamSend_eqA a a' hp1, newOctets_eqA a a' hp1,
        limitedTransmitSend_eqA a a' hp1]
    | _ => rfl
  | _ => trivial

/-- RFC 3168 section 6.1.2: the retransmit timer after an ECN-Echo at the minimum window. -/
theorem eceTimerOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : EceTimerOk p a tr) : EceTimerOk p a' tr := by
  have hr : ∀ i, rtoAtReaction p a tr i = rtoAtReaction p a' tr i := fun i => by
    unfold rtoAtReaction
    rw [TcpLayerTopAgreedSameRttFns.rtoAfter_same a a' p
      (TcpLayerTopAgreedSameUserCommon.same_take h _)]
  unfold EceTimerOk at H ⊢
  simpa only [reducedThisWindow_take a a' h, newOctets_take a a' h, hr] using H

theorem smssCap_agreed_same (lcfg : LocalConfig) (net : Network) (a a' : Agreed)
    {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    smssCap lcfg net a tr = smssCap lcfg net a' tr := by
  simp only [smssCap, sendMssNow_same net.version a a' h, tsOkNow_same a a' h]

private theorem onlyZeroWindowProbeOutstanding_take (a a' : Agreed)
    {tr : List (Entry Message)} (h : Same a a' (proj tr)) (i : Nat) :
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) =
      onlyZeroWindowProbeOutstanding a' (proj (tr.take i)) := by
  have ht := TcpLayerTopAgreedSameUserCommon.same_take h i
  unfold onlyZeroWindowProbeOutstanding
  dsimp only
  rw [TcpLayerTopAgreedSameRttFns.adoptedZero_same a a' ht, flightSize_eqA a a' ht]
  congr 1
  apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
  intro acc pe hpe
  have hp := same_fst_of_mem_withPrefix ht hpe
  simp only [sndState_agreed_same a a' _ hp, TcpLayerTopAgreedSameRttFns.adoptedZero_same a a' hp,
    sndStep_eqA a a' pe hp]

theorem congestionRecordsOk_agreed (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a a' : Agreed)
    {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : CongestionRecordsOk lcfg p net a tr) :
    CongestionRecordsOk lcfg p net a' tr := by
  unfold CongestionRecordsOk at H ⊢
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨fun pe hpe => ?_, ?_, ?_, ?_⟩
  · have hq := np_prefixes h hpe
    simpa only [congestionStepOk_eqA a a' hq, smssCap_agreed_same lcfg net a a' hq, IdleRestartStepOk,
      TcpLayerTopAgreedSameRttFns.rtoAfter_same a a' p hq] using H1 pe hpe
  · simpa only [established_take a a' h, earliestOutstanding_take a a' h, streamSend_take a a' h,
      resentByTimer_take a a' h, flightSize_take a a' h, onlyZeroWindowProbeOutstanding_take a a' h] using H2
  · simpa only [acksNew_take a a' h, inRecovery_take a a' h, lossEpisode_take a a' h,
      streamSend_take a a' h] using H3
  · have caps (i : Nat) := smssCap_agreed_same lcfg net a a'
      (TcpLayerTopAgreedSameUserCommon.same_take h i)
    simpa only [caps, streamSend_take a a' h] using H4

theorem caPerRttOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : CaPerRttOk a tr) : CaPerRttOk a' tr := by
  unfold CaPerRttOk at H ⊢
  simpa only [streamSend_take a a' h, sndState_take a a' h, caGrowth_take a a' h] using H

theorem ecnResponseOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : EcnResponseOk a tr) : EcnResponseOk a' tr := by
  unfold EcnResponseOk at H ⊢
  simpa only [established_take a a' h, reducedThisWindow_take a a' h, streamSend_take a a' h,
    flightSize_take a a' h] using H

theorem cwndReducedOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : CwndReducedOk a tr) : CwndReducedOk a' tr := by
  unfold CwndReducedOk at H ⊢
  simpa only [isRecoveryDeflation_take a a' h, established_take a a' h, newData_take a a' h,
    isProbe_take a a' h, reducedThisWindow_take a a' h, earliestOutstanding_take a a' h,
    onlyZeroWindowProbeOutstanding_take a a' h] using H

theorem lossEpisodeStart_eqA (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : lossEpisodeStart a tr = lossEpisodeStart a' tr := by
  unfold lossEpisodeStart
  rw [lossEpisode_eqA a a' h]
  congr 3
  apply List.filter_congr
  intro pe hp
  have hq := np_prefixes h hp
  cases pe.2 <;> simp only [lossEpisode_eqA a a' hq]

theorem recoveryRoundOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) : RecoveryRoundOk a tr p = RecoveryRoundOk a' tr p := by
  have sameTake (i : Nat) := TcpLayerTopAgreedSameUserCommon.same_take h i
  have rounds (i : Nat) := lossEpisodeStart_eqA a a' (sameTake i)
  have clocks (i : Nat) := TcpLayerTopAgreedSameRttFns.rtoAfter_same a a' p (sameTake i)
  have afterReceive (i : Nat) (x : Rx) := sndState_snoc_eqA a a' (sameTake i) (.received x)
  have ack (i j : Nat) (x : Rx) : recoveryRoundAck a tr i j x = recoveryRoundAck a' tr i j x := by
    simp only [recoveryRoundAck, recoveryAckCovers, streamSend_take a a' h,
      sndState_take a a' h, afterReceive]
  simp only [RecoveryRoundOk, recoveryRoundBound, lossEpisode_take a a' h,
    streamSend_take a a' h, rounds, clocks, ack]

theorem lossRecoveryOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : LossRecoveryOk a tr p) : LossRecoveryOk a' tr p := by
  unfold LossRecoveryOk at H ⊢
  have hs : ∀ i, lossEpisodeStart a (tr.take i) = lossEpisodeStart a' (tr.take i) :=
    fun i => lossEpisodeStart_eqA a a' (TcpLayerTopAgreedSameUserCommon.same_take h i)
  have ack (i j : Nat) (x : Rx) : recoveryRoundAck a tr i j x = recoveryRoundAck a' tr i j x := by
    have afterReceive (i : Nat) (x : Rx) := sndState_snoc_eqA a a' (TcpLayerTopAgreedSameUserCommon.same_take h i) (.received x)
    simp only [recoveryRoundAck, recoveryAckCovers, streamSend_take a a' h,
      sndState_take a a' h, afterReceive]
  have win (i t r : Nat) : minRttWindowCount a tr i t r = minRttWindowCount a' tr i t r := by
    have hat : recoveryAckEndAt a tr i = recoveryAckEndAt a' tr i := by
      funext j
      unfold recoveryAckEndAt
      cases tr[j]? with
      | none => rfl
      | some e => cases e <;> simp only [ack]
    unfold minRttWindowCount recoveryAckEnd
    rw [hat]
    congr 1
    apply List.filter_congr
    intro k _
    cases tr[k]? with
    | none => rfl
    | some e => cases e <;> simp only [streamSend_take a a' h, hs]
  simpa only [hs, lossEpisode_take a a' h, flightSize_take a a' h, streamSend_take a a' h,
    sndState_take a a' h, repairs_take a a' h, sendCount_take a a' h,
    recoveryRoundOk_agreed p a a' h, win] using H

theorem lossDetectedOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : LossDetectedOk a tr) : LossDetectedOk a' tr := by
  unfold LossDetectedOk at H ⊢
  intro pe hpe
  have hq := np_prefixes h hpe
  have noFast (t : Nat) (y : UInt32) : fastRetransmitLoss a pe.1 t y = fastRetransmitLoss a' pe.1 t y := by
    exact TcpLayerTopAgreedSameRttFns.fastRetransmitLoss_same a a' hq t y
  simpa only [noFast, sndState_agreed_same a a' _ hq, dupAcks_eqA a a' hq, sackDupAcks_eqA a a' hq, sackIsLost_eqA a a' hq,
    lossEpisode_eqA a a' hq, acksNew_take a a' hq, rtoRecoveryPoint_eqA a a' hq] using H pe hpe

/-- All eight congestion, ECN and loss rules at once, under `a'` on a log `a` and
`a'` read the same. -/
theorem congRules_agreed (lcfg : LocalConfig) (net : Network) (p : RtoProfile) (a a' : Agreed)
    {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : CongestionRecordsOk lcfg p net a tr ∧ CaPerRttOk a tr ∧ CwndBoundOk a tr ∧ EceTimerOk p a tr ∧
      EcnResponseOk a tr ∧ CwndReducedOk a tr ∧ LossRecoveryOk a tr p ∧ LossDetectedOk a tr) :
    CongestionRecordsOk lcfg p net a' tr ∧ CaPerRttOk a' tr ∧ CwndBoundOk a' tr ∧ EceTimerOk p a' tr ∧
      EcnResponseOk a' tr ∧ CwndReducedOk a' tr ∧ LossRecoveryOk a' tr p ∧ LossDetectedOk a' tr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  exact ⟨congestionRecordsOk_agreed lcfg p net a a' h h1, caPerRttOk_agreed a a' h h2,
    cwndBoundOk_agreed a a' h h3, eceTimerOk_agreed p a a' h h4, ecnResponseOk_agreed a a' h h5,
    cwndReducedOk_agreed a a' h h6, lossRecoveryOk_agreed p a a' h h7, lossDetectedOk_agreed a a' h h8⟩

end TcpLayerTopAgreedSameCongRules
