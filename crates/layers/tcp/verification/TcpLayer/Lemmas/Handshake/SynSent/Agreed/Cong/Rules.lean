import RfcFormTcpReading
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # Phase 1 (`Handshake`), SYN-SENT: the congestion, ECN and loss rules do not read the agreed values

An active OPEN starts its endpoint log with a placeholder `Agreed`; the SYN
exchange fixes the real one (RFC 9293 §3.10.7.3, RFC 7323 §2.2-§3.2). While no
received segment of the log was processed (`NoProc (proj tr)`, every log before
the peer's SYN is processed), each congestion, ECN and loss rule of rfc/tcp
that holds with one `Agreed` holds with any other:

* `CongestionRecordsOk` (RFC 5681 §§2, 3.1, 3.2, 4.3; RFC 3168 §6.1.2),
* `CaPerRttOk` (RFC 5681 §3.1),
* `CwndBoundOk` (RFC 5681 §§2, 3.1, 3.2; RFC 3042),
* `EceTimerOk` (RFC 3168 §6.1.2),
* `EcnResponseOk` (RFC 3168 §§5, 6.1.2),
* `CwndReducedOk` (RFC 3168 §§6.1.1, 6.1.2),
* `LossRecoveryOk` (RFC 5681 §4.3),
* `LossDetectedOk` (RFC 5681 §§3.1, 3.2, 4.3; RFC 6298 §5; RFC 6675 §§4, 5.1).

These rules read rfc/tcp's own definitions only; the RFC 6675 scoreboard
(`TcpProtoSpec.SackRecovery`), RFC 6582 NewReno (`TcpProtoSpec.NewReno`) and RFC
9438 CUBIC (`TcpProtoSpec.Cubic`) modules take no `Agreed`, and the rules read
CUBIC only through `cubicOn`, which reads the user calls. `CwndBoundOk` and
`EceTimerOk` hold outright under `NoProc`: the first constrains only segments
sent once ESTABLISHED, which needs the peer's SYN processed, and the second
only processed ECN-Echo ACKs.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon
  TcpLayerTopHandshakeSynSentAgreedCongFns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedCongRules

variable {Message : Type}

/-- RFC 5681 §2: no segment is sent while ESTABLISHED before the peer's SYN is processed. -/
theorem cwndBoundOk_noProc (a : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    CwndBoundOk a tr := by
  unfold CwndBoundOk
  intro pe hpe
  rcases pe with ⟨q, e⟩
  have hq : NoProc (proj q) := np_prefixes h hpe
  cases e
  case sent x m =>
    intro _ _ hE
    rw [established_false a hq] at hE
    exact absurd hE Bool.false_ne_true
  all_goals trivial

theorem cwndBoundOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (_H : CwndBoundOk a tr) : CwndBoundOk a' tr :=
  cwndBoundOk_noProc a' h

/-- RFC 3168 §6.1.2: the retransmit timer rule follows a processed ECN-Echo ACK; there is none. -/
theorem eceTimerOk_noProc (p : RtoProfile) (a : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : EceTimerOk p a tr := by
  unfold EceTimerOk
  exact ⟨fun _ _ _ hi hp => absurd hp (notProc_of_getElem h hi),
    fun _ _ _ hi hp => absurd hp (notProc_of_getElem h hi)⟩

theorem eceTimerOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (_H : EceTimerOk p a tr) : EceTimerOk p a' tr :=
  eceTimerOk_noProc p a' h

theorem smssCap_agreed_noProc (lcfg : LocalConfig) (net : Network) (a a' : Agreed)
    {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    smssCap lcfg net a tr = smssCap lcfg net a' tr := by
  simp only [smssCap, sendMssNow_noProc net.version a a' h, tsOkNow_noProc a h,
    tsOkNow_noProc a' h]

private theorem onlyZeroWindowProbeOutstanding_take (a a' : Agreed)
    {tr : List (Entry Message)} (h : NoProc (proj tr)) (i : Nat) :
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) =
      onlyZeroWindowProbeOutstanding a' (proj (tr.take i)) := by
  have ht := TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h i
  have zero : ∀ {q : List Event}, NoProc q → adoptedZero a q = adoptedZero a' q := by
    intro q hq; unfold adoptedZero effectiveWindow; rw [sndState_agreed_noProc a a' q hq]
  unfold onlyZeroWindowProbeOutstanding
  dsimp only
  rw [zero ht, flightSize_eqA a a' ht]
  congr 1
  apply TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem
  intro acc pe hpe
  have hp := noProc_fst_of_mem_withPrefix ht hpe
  simp only [sndState_agreed_noProc a a' _ hp, zero hp, sndStep_eqA a a' pe hp]

theorem congestionRecordsOk_agreed (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a a' : Agreed)
    {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : CongestionRecordsOk lcfg p net a tr) :
    CongestionRecordsOk lcfg p net a' tr := by
  unfold CongestionRecordsOk at H ⊢
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨fun pe hpe => ?_, ?_, ?_, ?_⟩
  · have hq := np_prefixes h hpe
    simpa only [congestionStepOk_eqA a a' hq, smssCap_agreed_noProc lcfg net a a' hq, IdleRestartStepOk,
      TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc a a' p hq] using H1 pe hpe
  · simpa only [established_take a a' h, earliestOutstanding_take a a' h, streamSend_take a a' h,
      resentByTimer_take a a' h, flightSize_take a a' h, onlyZeroWindowProbeOutstanding_take a a' h] using H2
  · simpa only [acksNew_take a a' h, inRecovery_take a a' h, lossEpisode_take a a' h,
      streamSend_take a a' h] using H3
  · have caps (i : Nat) := smssCap_agreed_noProc lcfg net a a'
      (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h i)
    simpa only [caps, streamSend_take a a' h] using H4

theorem caPerRttOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : CaPerRttOk a tr) : CaPerRttOk a' tr := by
  unfold CaPerRttOk at H ⊢
  simpa only [streamSend_take a a' h, sndState_take a a' h, caGrowth_take a a' h] using H

theorem ecnResponseOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : EcnResponseOk a tr) : EcnResponseOk a' tr := by
  unfold EcnResponseOk at H ⊢
  simpa only [established_take a a' h, reducedThisWindow_take a a' h, streamSend_take a a' h,
    flightSize_take a a' h] using H

theorem cwndReducedOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : CwndReducedOk a tr) : CwndReducedOk a' tr := by
  unfold CwndReducedOk at H ⊢
  simpa only [isRecoveryDeflation_take a a' h, established_take a a' h, newData_take a a' h,
    isProbe_take a a' h, reducedThisWindow_take a a' h, earliestOutstanding_take a a' h,
    onlyZeroWindowProbeOutstanding_take a a' h] using H

theorem lossEpisodeStart_eqA (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : lossEpisodeStart a tr = lossEpisodeStart a' tr := by
  unfold lossEpisodeStart
  rw [lossEpisode_eqA a a' h]
  congr 3
  apply List.filter_congr
  intro pe hp
  have hq := np_prefixes h hp
  cases pe.2 <;> simp only [lossEpisode_eqA a a' hq]

theorem recoveryRoundOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) : RecoveryRoundOk a tr p = RecoveryRoundOk a' tr p := by
  have noProcTake (i : Nat) := TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h i
  have rounds (i : Nat) := lossEpisodeStart_eqA a a' (noProcTake i)
  have clocks (i : Nat) := TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc a a' p (noProcTake i)
  have afterReceive (i : Nat) (x : Rx) := sndState_snoc_eqA a a' (noProcTake i) (.received x)
  have ack (i j : Nat) (x : Rx) : recoveryRoundAck a tr i j x = recoveryRoundAck a' tr i j x := by
    simp only [recoveryRoundAck, recoveryAckCovers, streamSend_take a a' h,
      sndState_take a a' h, afterReceive]
  simp only [RecoveryRoundOk, recoveryRoundBound, lossEpisode_take a a' h,
    streamSend_take a a' h, rounds, clocks, ack]

theorem lossRecoveryOk_agreed (p : RtoProfile) (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : LossRecoveryOk a tr p) : LossRecoveryOk a' tr p := by
  unfold LossRecoveryOk at H ⊢
  have hs : ∀ i, lossEpisodeStart a (tr.take i) = lossEpisodeStart a' (tr.take i) :=
    fun i => lossEpisodeStart_eqA a a' (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h i)
  have ack (i j : Nat) (x : Rx) : recoveryRoundAck a tr i j x = recoveryRoundAck a' tr i j x := by
    have afterReceive (i : Nat) (x : Rx) := sndState_snoc_eqA a a' (TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h i) (.received x)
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

theorem lossDetectedOk_agreed (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : LossDetectedOk a tr) : LossDetectedOk a' tr := by
  unfold LossDetectedOk at H ⊢
  intro pe hpe
  have hq := np_prefixes h hpe
  have noFast (t : Nat) (y : UInt32) : fastRetransmitLoss a pe.1 t y = fastRetransmitLoss a' pe.1 t y := by
    rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitLoss_noProc a hq t y,
      TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitLoss_noProc a' hq t y]
  simpa only [noFast, sndState_agreed_noProc a a' _ hq, dupAcks_eqA a a' hq, sackDupAcks_eqA a a' hq, sackIsLost_eqA a a' hq,
    lossEpisode_eqA a a' hq, acksNew_take a a' hq, rtoRecoveryPoint_eqA a a' hq] using H pe hpe

/-- All eight congestion, ECN and loss rules at once: each reads the same for any two `Agreed`
while no received segment was processed (RFC 9293 §3.10.7.3). -/
theorem congRules_agreed (lcfg : LocalConfig) (net : Network) (p : RtoProfile) (a a' : Agreed)
    {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : CongestionRecordsOk lcfg p net a tr ∧ CaPerRttOk a tr ∧ CwndBoundOk a tr ∧ EceTimerOk p a tr ∧
      EcnResponseOk a tr ∧ CwndReducedOk a tr ∧ LossRecoveryOk a tr p ∧ LossDetectedOk a tr) :
    CongestionRecordsOk lcfg p net a' tr ∧ CaPerRttOk a' tr ∧ CwndBoundOk a' tr ∧ EceTimerOk p a' tr ∧
      EcnResponseOk a' tr ∧ CwndReducedOk a' tr ∧ LossRecoveryOk a' tr p ∧ LossDetectedOk a' tr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  exact ⟨congestionRecordsOk_agreed lcfg p net a a' h h1, caPerRttOk_agreed a a' h h2,
    cwndBoundOk_agreed a a' h h3, eceTimerOk_agreed p a a' h h4, ecnResponseOk_agreed a a' h h5,
    cwndReducedOk_agreed a a' h h6, lossRecoveryOk_agreed p a a' h h7, lossDetectedOk_agreed a a' h h8⟩

end TcpLayerTopHandshakeSynSentAgreedCongRules
