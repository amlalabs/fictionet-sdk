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
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.AgreedIndep

/-! # The RTT, RTO, retransmission and timeout rules under `Same`

On a log `a` and `a'` read the same (`Same a a' (proj tr)`), these rules of the
endpoint log hold for `a'` once they hold for `a`:

* `rttClearOk_agreed_same` (RFC 6298 section 5, clearing SRTT and RTTVAR),
* `retransmitTimingOk_agreed_same` (RFC 6298 section 5, RFC 5681 sections
  3.2, 4.3, RFC 6675 section 4),
* `timerExpiryOk_agreed_same` (RFC 6298 section 5, RFC 9293 section 3.8.3 (a)),
* `timeoutResendOk_agreed_same` (RFC 2018 section 5.1, RFC 6298 section 5.4),
* `rttSamplesOk_agreed_same` (RFC 6298 section 3, Karn's algorithm; RFC 7323
  section 4.1),
* `rttPerRttOk_agreed_same` (RFC 6298 section 3, one measurement per RTT),
* `r1Ok_agreed_same` (RFC 9293 section 3.8.3 (b), (e)),
* `r2Ok_agreed_same` (RFC 9293 section 3.8.3 (c), section 3.8.6.1 MUST-37),
* `timeoutCloseOk_agreed_same` (RFC 9293 sections 3.8.3, 3.8.4, 3.9.1.1),
* `keepAliveOk_agreed_same` (RFC 9293 section 3.8.4),
* `userTimeoutOk_agreed_same` (RFC 9293 section 3.10.8).

First the functions behind R1, R2, zero-window probes and the user timeout,
then every value at each `tr.take n`, the form the rules read them in, then
the rules.
-/

open TcpProtoSpec
open TcpLayerTopAgreedSameBase
open TcpLayerTopAgreedSameRttFns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameRttRules

variable {Message : Type} (a a' : Agreed)

open TcpLayerTopAgreedSameUserTimers (transmissions_same stalledSince_same
  effectiveTransmissions_same reached_same thresholds_same userTimeoutExpiredAt_same)

theorem r2ReachedAtTimeout_same {q : List (Entry Message)} (h : Same a a' (proj q))
    (y : UInt32) (now : Nat) (threshold : Threshold) :
    r2ReachedAtTimeout a q y now threshold = r2ReachedAtTimeout a' q y now threshold := by
  have same : proj (q ++ [.timerExpired now]) = proj q := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have after : Same a a' (proj (q ++ [.timerExpired now])) := same ▸ h
  induction threshold with
  | both b c ihb ihc => simp only [r2ReachedAtTimeout, ihb, ihc]
  | _ => simp only [r2ReachedAtTimeout, reached_same a a' h, reached_same a a' after]

/-! ## Every `tr.take n` of a log with `Same a a' (proj tr)` -/

section Take

variable {tr : List (Entry Message)} (h : Same a a' (proj tr))
include h

theorem take_sndState (n : Nat) :
    sndState a (proj (tr.take n)) = sndState a' (proj (tr.take n)) :=
  sndState_agreed_same a a' _ (same_take h n)

theorem take_sndState_snoc (n : Nat) (e : Event) :
    sndState a (proj (tr.take n) ++ [e]) = sndState a' (proj (tr.take n) ++ [e]) :=
  sndState_snoc_same a a' (same_take h n) e

theorem take_streamSend (n : Nat) (s : Segment) :
    streamSend a (proj (tr.take n)) s = streamSend a' (proj (tr.take n)) s :=
  streamSend_same a a' (same_take h n) s

theorem take_retransmits (n : Nat) (s : Segment) (y : UInt32) :
    retransmits a (proj (tr.take n)) s y = retransmits a' (proj (tr.take n)) s y :=
  retransmits_same a a' (same_take h n) s y

theorem take_earliestOutstanding (n : Nat) :
    earliestOutstanding a (proj (tr.take n)) = earliestOutstanding a' (proj (tr.take n)) :=
  earliestOutstanding_same a a' (same_take h n)

theorem take_awaitingSynAck (n : Nat) :
    awaitingSynAck a (proj (tr.take n)) = awaitingSynAck a' (proj (tr.take n)) :=
  awaitingSynAck_same a a' (same_take h n)

theorem take_zeroWindowRegime (n : Nat) :
    zeroWindowRegime a (proj (tr.take n)) = zeroWindowRegime a' (proj (tr.take n)) :=
  zeroWindowRegime_agreed_same a a' (same_take h n)

theorem take_peerAckWindow (n : Nat) :
    peerAckWindow a (proj (tr.take n)) = peerAckWindow a' (proj (tr.take n)) :=
  peerAckWindow_same a a' (same_take h n)

theorem take_acksNew (n : Nat) (x : Rx) :
    acksNew a (proj (tr.take n)) x = acksNew a' (proj (tr.take n)) x :=
  acksNew_same a a' (same_take h n) x

theorem take_tsOkNow (n : Nat) :
    tsOkNow a (proj (tr.take n)) = tsOkNow a' (proj (tr.take n)) :=
  tsOkNow_same' a a' (same_take h n)

theorem take_probesAnswered (n : Nat) :
    probesAnswered a (proj (tr.take n)) = probesAnswered a' (proj (tr.take n)) :=
  probesAnswered_same a a' (same_take h n)

theorem take_keepAlivesUnanswered (n : Nat) :
    keepAlivesUnanswered a (tr.take n) = keepAlivesUnanswered a' (tr.take n) :=
  keepAlivesUnanswered_same (a := a) (a' := a') (same_take h n)

theorem take_lastKeepAliveTime (n : Nat) :
    lastKeepAliveTime a (tr.take n) = lastKeepAliveTime a' (tr.take n) :=
  lastKeepAliveTime_same (a := a) (a' := a') (same_take h n)

theorem take_windowWaits (n : Nat) : windowWaits a (tr.take n) = windowWaits a' (tr.take n) :=
  TcpLayerTopAgreedSameUserTimers.windowWaits_same a a' (same_take h n)

theorem take_isWindowProbe (n : Nat) (s : Segment) :
    isWindowProbe a (tr.take n) s = isWindowProbe a' (tr.take n) s :=
  TcpLayerTopAgreedSameUserTimers.isWindowProbe_same a a' (same_take h n) s

theorem take_windowProbes (n : Nat) : windowProbes a (tr.take n) = windowProbes a' (tr.take n) :=
  TcpLayerTopAgreedSameUserTimers.windowProbes_same a a' (same_take h n)

theorem take_windowProbesAnswered (n : Nat) :
    windowProbesAnswered a (tr.take n) = windowProbesAnswered a' (tr.take n) :=
  TcpLayerTopAgreedSameUserTimers.windowProbesAnswered_same a a' (same_take h n)

theorem take_windowProbesReached (n : Nat) (now : Nat) (th : Threshold) :
    windowProbesReached a (tr.take n) now th = windowProbesReached a' (tr.take n) now th :=
  TcpLayerTopAgreedSameUserTimers.windowProbesReached_same a a' (same_take h n) now th

theorem take_rtoAfter (p : RtoProfile) (n : Nat) :
    rtoAfter p a (tr.take n) = rtoAfter p a' (tr.take n) :=
  rtoAfter_same a a' p (same_take h n)

theorem take_transmissions (n : Nat) (y : UInt32) :
    transmissions a (tr.take n) y = transmissions a' (tr.take n) y :=
  transmissions_same a a' (same_take h n) y

theorem take_stalledSince (n : Nat) (y : UInt32) :
    stalledSince a (tr.take n) y = stalledSince a' (tr.take n) y :=
  stalledSince_same a a' (same_take h n) y

theorem take_effectiveTransmissions (n : Nat) (y : UInt32) :
    effectiveTransmissions a (tr.take n) y = effectiveTransmissions a' (tr.take n) y :=
  effectiveTransmissions_same a a' (same_take h n) y

theorem take_reached (n : Nat) (y : UInt32) (now : Nat) (th : Threshold) :
    reached a (tr.take n) y now th = reached a' (tr.take n) y now th :=
  reached_same a a' (same_take h n) y now th

theorem take_r2ReachedAtTimeout (n : Nat) (y : UInt32) (now : Nat) (threshold : Threshold) :
    r2ReachedAtTimeout a (tr.take n) y now threshold =
      r2ReachedAtTimeout a' (tr.take n) y now threshold :=
  r2ReachedAtTimeout_same a a' (same_take h n) y now threshold

theorem take_deferredRtoOrigin (n : Nat) :
    deferredRtoOrigin a (tr.take n) = deferredRtoOrigin a' (tr.take n) :=
  TcpLayerTopAgreedSameUserTimers.deferredRtoOrigin_same a a' (same_take h n)

theorem take_earliestRtoPosition (n : Nat) :
    earliestRtoPosition a (tr.take n) = earliestRtoPosition a' (tr.take n) :=
  TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same a a' (same_take h n)

theorem take_rtoStallSince (n : Nat) (y : UInt32) :
    rtoStallSince a (tr.take n) y = rtoStallSince a' (tr.take n) y :=
  TcpLayerTopAgreedSameUserTimers.rtoStallSince_same a a' (same_take h n) y

theorem take_ordinaryRtoStallSince (n : Nat) (y : UInt32) :
    ordinaryRtoStallSince a (tr.take n) y = ordinaryRtoStallSince a' (tr.take n) y := by
  simp only [ordinaryRtoStallSince, take_deferredRtoOrigin a a' h n, take_stalledSince a a' h n]

theorem take_thresholds (cfg : EndpointConfig) (n : Nat) (y : UInt32) :
    thresholds cfg a (tr.take n) y = thresholds cfg a' (tr.take n) y :=
  thresholds_same cfg a a' (same_take h n) y

theorem take_userTimeoutExpiredAt (n : Nat) (t : Nat) :
    userTimeoutExpiredAt a (tr.take n) t = userTimeoutExpiredAt a' (tr.take n) t :=
  userTimeoutExpiredAt_same a a' (same_take h n) t

end Take

/-! ## RFC 6298 §3 (Karn's algorithm) and RFC 9293 §3.8.3 stalls -/

theorem sentOnce_same {q : List (Entry Message)} (h : Same a a' (proj q)) (i : Nat) (s : Tx) :
    sentOnce a q i s ↔ sentOnce a' q i s := by
  unfold sentOnce
  simp only [take_streamSend a a' h, take_sndState a a' h]

theorem sameStall_same {tr : List (Entry Message)} (h : Same a a' (proj tr)) (y : UInt32)
    (k j : Nat) : sameStall a tr y k j ↔ sameStall a' tr y k j := by
  unfold sameStall
  simp only [take_sndState a a' h, take_zeroWindowRegime a a' h]

theorem sameR1Stall_same {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (y : UInt32) (k j : Nat) : sameR1Stall a tr y k j ↔ sameR1Stall a' tr y k j := by
  simp only [sameR1Stall, sameStall_same a a' h, sameDeferredSynStall,
    take_deferredRtoOrigin a a' h, take_earliestRtoPosition a a' h,
    take_ordinaryRtoStallSince a a' h, take_zeroWindowRegime a a' h]

theorem take_sentOnce {tr : List (Entry Message)} (h : Same a a' (proj tr)) (n i : Nat) (s : Tx) :
    sentOnce a (tr.take n) i s ↔ sentOnce a' (tr.take n) i s :=
  sentOnce_same a a' (same_take h n) i s

theorem take_lossEpisode {tr : List (Entry Message)} (h : Same a a' (proj tr)) (n : Nat) :
    lossEpisode a (tr.take n) = lossEpisode a' (tr.take n) :=
  lossEpisode_same a a' (same_take h n)

theorem take_sackIsLost {tr : List (Entry Message)} (h : Same a a' (proj tr)) (n : Nat)
    (y : UInt32) : sackIsLost a (tr.take n) y = sackIsLost a' (tr.take n) y :=
  sackIsLost_same a a' (same_take h n) y

/-- RFC 6298 §5: clearing SRTT and RTTVAR "after backing off the timer
multiple times" reads the same RTO state under `a` and `a'` on a log they
read the same. -/
theorem rttClearOk_agreed_same (p : RtoProfile) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : RttClearOk p a tr) : RttClearOk p a' tr := by
  unfold RttClearOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> first | trivial | simpa only [rtoAfter_same a a' p h1] using H'

theorem lastTxOf_same {tr : List (Entry Message)} (h : Same a a' (proj tr)) (y : UInt32) :
    lastTxOf a tr y = lastTxOf a' tr y := by
  unfold lastTxOf
  apply foldl_congr_mem
  intro pe member acc
  have hpre := same_pe1 h member
  cases pe.2 <;> simp only [streamSend_same a a' hpre]

/-- RFC 6298 §5: "a segment is never retransmitted too early", with the
exemptions of RFC 5681 §§3.2, 4.3 and RFC 6675 §4, for `a'` on a log `a` and `a'`
read the same. -/
theorem retransmitTimingOk_agreed_same (p : RtoProfile) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) {profile : Bool}
    (H : RetransmitTimingOkFor p a tr profile) : RetransmitTimingOkFor p a' tr profile := by
  unfold RetransmitTimingOkFor at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  have sameCut (j : Nat) (y : UInt32) (limit : Nat) :
      PathMtuRetryCut a (r.take j) y limit ↔ PathMtuRetryCut a' (r.take j) y limit := by
    have sendState := take_sndState a a' h1 j
    have lastTransmission := lastTxOf_same a a' (same_take h1 j) y
    constructor
    · intro cut
      exact ⟨by rw [← sendState]; exact cut.outstandingAtCut,
        by rw [← lastTransmission]; exact cut.oversizedBeforeCut⟩
    · intro cut
      exact ⟨by rw [sendState]; exact cut.outstandingAtCut,
        by rw [lastTransmission]; exact cut.oversizedBeforeCut⟩
  cases e <;> first
    | trivial
    | simpa only [RetransmitTimingAtSend, sameCut, fastRetransmit_same a a' h1, retransmits_same a a' h1,
        lossEpisode_same a a' h1, episodeRetransmitted_same a a' h1,
        sackIsLost_same a a' h1, sndState_agreed_same a a' (proj r) h1,
        dupAcks_same a a' h1, sackDupAcks_same a a' h1, take_lossEpisode a a' h1, take_acksNew a a' h1,
        take_sndState a a' h1, lastSend_same a a' p h1, isProbe_same a a' h1,
        take_streamSend a a' h1, take_earliestOutstanding a a' h1, lastTxOf_same a a' h1,
        take_sackIsLost a a' h1, take_retransmits a a' h1,
        TcpLayerTopAgreedSameUserCommon.owedReplies_same a a' h1] using H'

/-- No timeout comes too early (RFC 6298 §5, RFC 9293 §3.8.3 (a)), under `a'` on a log `a` and `a'`
read the same. -/
theorem timerExpiryOk_agreed_same (p : RtoProfile) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : TimerExpiryOk p a tr) : TimerExpiryOk p a' tr := by
  rintro ⟨r, e⟩ hpe
  have H' := H _ hpe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> first
    | trivial
    | simpa only [ExpiryAfterSend, TimeoutCountTakesTime, sndState_agreed_same a a' (proj r) h1,
        zeroWindowRegime_agreed_same a a' h1, earliestOutstanding_same a a' h1, lastSend_same a a' p h1,
        TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same a a' h1,
        TcpLayerTopAgreedSameUserTimers.rtoStallSince_same a a' h1,
        TcpLayerTopAgreedSameUserTimers.retransmissionTimeouts_same a a' h1] using H'

/-- RFC 2018 §5.1: after a timeout "the data sender MUST ignore prior SACK
information in determining which data to retransmit", under `a'` on a log `a` and `a'`
read the same. -/
theorem timeoutResendOk_agreed_same {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : TimeoutResendOk a tr) : TimeoutResendOk a' tr := by
  unfold TimeoutResendOk at H ⊢
  simpa only [take_earliestOutstanding a a' h, take_sndState a a' h, take_retransmits a a' h,
    take_streamSend a a' h] using H

/-- RFC 6298 §3: RTT samples by Karn's algorithm (or from timestamps, RFC
7323 §4.1), under `a'` on a log `a` and `a'` read the same. -/
theorem rttSamplesOk_agreed_same {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : RttSamplesOk a tr) : RttSamplesOk a' tr := by
  unfold RttSamplesOk at H ⊢
  intro k t r hk
  obtain ⟨j, x, m, hjk, htrig, hno, rest⟩ := H k t r hk
  have hj : tr[j]? = some (.received x m) := by
    simpa [List.getElem?_take, hjk] using lastTrigger_getElem? htrig
  have hts : tsOkNow a (proj (tr.take j) ++ [.received x]) =
      tsOkNow a' (proj (tr.take j) ++ [.received x]) :=
    tsOkNow_same' a a' (TcpLayerTopAgreedSameUserCommon.same_take_received h hj)
  refine ⟨j, x, m, hjk, htrig, hno, ?_⟩
  simpa only [take_acksNew a a' h, take_streamSend a a' h, take_sndState a a' h,
    take_sndState_snoc a a' h, take_sentOnce a a' h, hts] using rest

theorem rttSamplingPossible_same {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (i j : Nat) :
    RttSamplingPossible a tr i j ↔ RttSamplingPossible a' tr i j := by
  unfold RttSamplingPossible
  simp only [take_tsOkNow a a' h, take_streamSend a a' h, take_sndState a a' h,
    take_sentOnce a a' h, take_retransmits a a' h]

/-- RFC 6298 §3: "at least one RTT measurement per RTT", under `a'` on a log `a` and `a'`
read the same. -/
theorem rttPerRttOk_agreed_same {tr : List (Entry Message)} (h : Same a a' (proj tr))
    {cookie : Bool} (H : RttPerRttOkWith cookie a tr) : RttPerRttOkWith cookie a' tr := by
  unfold RttPerRttOkWith at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_sentOnce a a' h,
    take_tsOkNow a a' h, take_retransmits a a' h, rttSamplingPossible_same a a' h] using H

/-- RFC 9293 §3.8.3 (b), (e): negative advice and the report once R1 is
reached, under `a'` on a log `a` and `a'` read the same. -/
theorem r1Ok_agreed_same (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : R1Ok cfg a tr) : R1Ok cfg a' tr := by
  unfold R1Ok at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_reached a a' h,
    take_thresholds a a' h, take_probesAnswered a a' h, sameR1Stall_same a a' h,
    take_isWindowProbe a a' h, take_windowProbesReached a a' h, take_windowProbesAnswered a a' h,
    TcpLayerTopAgreedSameUserTimers.sameProbeStall_same a a' h,
    TcpLayerTopAgreedSameUserTimers.probeTimedOut_same a a' h] using H

/-- RFC 9293 §3.8.3 (c): no transmission past R2, and the close when the
timer next expires, under `a'` on a log `a` and `a'` read the same. -/
theorem r2Ok_agreed_same (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : R2Ok cfg a tr) : R2Ok cfg a' tr := by
  unfold R2Ok at H ⊢
  have retry (pe : List (Entry Message) × Entry Message) (member : pe ∈ prefixes tr) :
      (match pe.2 with | .sent x _ => RetryAckThresholdOk cfg a pe.1 x | _ => True) →
      (match pe.2 with | .sent x _ => RetryAckThresholdOk cfg a' pe.1 x | _ => True) := by
    have hp := same_pe1 h member
    cases pe with
    | mk history entry =>
      cases entry <;> try exact id
      case sent x m =>
        simp only [RetryAckThresholdOk, TcpLayerTopAgreedSameEventCommon.retryAckForm_agreed a a' hp,
          TcpLayerTopAgreedSameEventCommon.owedReplies_agreed a a' hp, sndState_agreed_same a a' _ hp,
          TcpLayerTopAgreedSameUserTimers.earliestRtoPosition_same a a' hp, thresholds_same cfg a a' hp,
          reached_same a a' hp, probesAnswered_same a a' hp]
        exact id
  refine ⟨?_, ?_, fun pe member => retry pe member (H.2.2.1 pe member), ?_, ?_⟩
  · simpa only [take_streamSend a a' h, take_sndState a a' h, take_thresholds a a' h,
    take_effectiveTransmissions a a' h, take_reached a a' h, take_r2ReachedAtTimeout a a' h,
    take_probesAnswered a a' h, take_earliestRtoPosition a a' h,
    TcpLayerTopDataAgreedIndep.phase_agreed_indep a a',
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a'] using H.1
  · simpa only [take_streamSend a a' h, take_sndState a a' h, take_thresholds a a' h,
      take_effectiveTransmissions a a' h, take_reached a a' h, take_r2ReachedAtTimeout a a' h,
      take_probesAnswered a a' h, take_earliestRtoPosition a a' h,
      TcpLayerTopDataAgreedIndep.phase_agreed_indep a a',
      TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a'] using H.2.1
  · simpa only [take_isWindowProbe a a' h, take_windowProbes a a' h, take_windowProbesReached a a' h,
      take_windowProbesAnswered a a' h] using H.2.2.2.1
  · simpa only [take_windowProbesReached a a' h, take_windowProbesAnswered a a' h,
      TcpLayerTopAgreedSameUserTimers.probeTimedOut_same a a' h] using H.2.2.2.2

/-- RFC 9293 §§3.8.3, 3.8.4, 3.9.1.1: a timeout closes the connection only for
R2, the user timeout or keep-alives, under `a'` on a log `a` and `a'` read the
same. -/
theorem timeoutCloseOk_agreed_same (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : TimeoutCloseOk cfg a tr) : TimeoutCloseOk cfg a' tr := by
  unfold TimeoutCloseOk at H ⊢
  simpa only [take_probesAnswered a a' h, take_earliestOutstanding a a' h,
    take_thresholds a a' h, take_reached a a' h, take_awaitingSynAck a a' h,
    take_earliestRtoPosition a a' h, take_rtoStallSince a a' h, take_ordinaryRtoStallSince a a' h,
    take_stalledSince a a' h, take_keepAlivesUnanswered a a' h,
    take_lastKeepAliveTime a a' h, take_rtoAfter a a' h, take_windowWaits a a' h,
    take_windowProbesAnswered a a' h, take_windowProbesReached a a' h,
    take_windowProbes a a' h, TcpLayerTopAgreedSameUserTimers.probeTimedOut_same a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a',
    fun n y => TcpLayerTopAgreedSameUserTimers.retransmissionTimeouts_same a a'
      (same_take h n) y] using H

/-- RFC 9293 §3.8.4: keep-alives only when on, idle, and spaced by the RTO,
under `a'` on a log `a` and `a'` read the same. -/
theorem keepAliveOk_agreed_same (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (H : KeepAliveOk cfg a tr) : KeepAliveOk cfg a' tr := by
  unfold KeepAliveOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : Same a a' (proj r) := same_pe1 h hpe
  cases e <;> first
    | trivial
    | simpa only [sndState_agreed_same a a' (proj r) h1,
        lastKeepAliveTime_same (a := a) (a' := a') h1,
        TcpLayerTopAgreedSameUserTimers.isWindowProbe_same a a' h1,
        rtoAfter_same a a' cfg.rto h1] using H'

/-- RFC 9293 §3.10.8: the user timeout aborts the connection and reports it,
under `a'` on a log `a` and `a'` read the same. -/
theorem userTimeoutOk_agreed_same {tr : List (Entry Message)} (h : Same a a' (proj tr))
    (H : UserTimeoutOk a tr) : UserTimeoutOk a' tr := by
  unfold UserTimeoutOk at H ⊢
  simpa only [take_userTimeoutExpiredAt a a' h] using H

end TcpLayerTopAgreedSameRttRules
