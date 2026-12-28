import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers

/-! # SYN-SENT `Agreed` independence: the RTT, RTO, retransmission and timeout rules

Before the peer's SYN is processed (RFC 9293 §3.10.7.3), no received segment
of the log was processed (`NoProc (proj tr)`), and these rules of the
endpoint log read the same for any two `Agreed` values (`R a tr → R a' tr`):

* `rttClearOk_agreed_noProc` (RFC 6298 §5, clearing SRTT and RTTVAR),
* `retransmitTimingOk_agreed_noProc` (RFC 6298 §5, RFC 5681 §§3.2, 4.3,
  RFC 6675 §4),
* `timerExpiryOk_agreed_noProc` (RFC 6298 §5, RFC 9293 §3.8.3 (a)),
* `timeoutResendOk_agreed_noProc` (RFC 2018 §5.1, RFC 6298 §5.4),
* `rttSamplesOk_agreed_noProc` (RFC 6298 §3, Karn's algorithm; RFC 7323 §4.1),
* `rttPerRttOk_agreed_noProc` (RFC 6298 §3, one measurement per RTT),
* `r1Ok_agreed_noProc` (RFC 9293 §3.8.3 (b), (e)),
* `r2Ok_agreed_noProc` (RFC 9293 §3.8.3 (c), §3.8.6.1 MUST-37),
* `timeoutCloseOk_agreed_noProc` (RFC 9293 §§3.8.3, 3.8.4, 3.9.1.1),
* `keepAliveOk_agreed_noProc` (RFC 9293 §3.8.4),
* `userTimeoutOk_agreed_noProc` (RFC 9293 §3.10.8).

First the functions behind R1, R2, zero-window probes and the user timeout
(`transmissions`, `stalledSince`, `probeTransmissions`,
`effectiveTransmissions`, `reached`, `thresholds`, `userTimeoutExpiredAt`,
`sentOnce`, `sameStall`), then every value at each `tr.take n`, the form the
rules read them in, then the rules.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedRttFns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttRules

variable {Message : Type} (a a' : Agreed)

open TcpLayerTopHandshakeSynSentAgreedUserTimers (transmissions_noProc stalledSince_noProc
  effectiveTransmissions_noProc reached_noProc thresholds_noProc userTimeoutExpiredAt_noProc isWindowProbe_noProc
  windowProbes_noProc windowProbesAnswered_noProc windowProbesReached_noProc sameProbeStall_noProc)

theorem r2ReachedAtTimeout_noProc {q : List (Entry Message)} (h : NoProc (proj q))
    (y : UInt32) (now : Nat) (threshold : Threshold) :
    r2ReachedAtTimeout a q y now threshold = r2ReachedAtTimeout a' q y now threshold := by
  have same : proj (q ++ [.timerExpired now]) = proj q := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have after : NoProc (proj (q ++ [.timerExpired now])) := same ▸ h
  induction threshold with
  | both b c ihb ihc => simp only [r2ReachedAtTimeout, ihb, ihc]
  | _ => simp only [r2ReachedAtTimeout, reached_noProc a a' h, reached_noProc a a' after]

/-! ## Every `tr.take n` of a log with `NoProc (proj tr)` -/

section Take

variable {tr : List (Entry Message)} (h : NoProc (proj tr))
include h

theorem take_sndState (n : Nat) :
    sndState a (proj (tr.take n)) = sndState a' (proj (tr.take n)) :=
  sndState_agreed_noProc a a' _ (noProc_take h n)

theorem take_sndState_snoc (n : Nat) (e : Event) :
    sndState a (proj (tr.take n) ++ [e]) = sndState a' (proj (tr.take n) ++ [e]) :=
  sndState_snoc_noProc a a' (noProc_take h n) e

theorem take_streamSend (n : Nat) (s : Segment) :
    streamSend a (proj (tr.take n)) s = streamSend a' (proj (tr.take n)) s :=
  streamSend_noProc a a' (noProc_take h n) s

theorem take_retransmits (n : Nat) (s : Segment) (y : UInt32) :
    retransmits a (proj (tr.take n)) s y = retransmits a' (proj (tr.take n)) s y :=
  retransmits_noProc a a' (noProc_take h n) s y

theorem take_earliestOutstanding (n : Nat) :
    earliestOutstanding a (proj (tr.take n)) = earliestOutstanding a' (proj (tr.take n)) :=
  earliestOutstanding_noProc a a' (noProc_take h n)

theorem take_awaitingSynAck (n : Nat) :
    awaitingSynAck a (proj (tr.take n)) = awaitingSynAck a' (proj (tr.take n)) :=
  awaitingSynAck_noProc a a' (noProc_take h n)

theorem take_zeroWindowRegime (n : Nat) :
    zeroWindowRegime a (proj (tr.take n)) = zeroWindowRegime a' (proj (tr.take n)) :=
  zeroWindowRegime_agreed_noProc a a' (noProc_take h n)

theorem take_peerAckWindow (n : Nat) :
    peerAckWindow a (proj (tr.take n)) = peerAckWindow a' (proj (tr.take n)) :=
  peerAckWindow_noProc a a' (noProc_take h n)

theorem take_acksNew (n : Nat) (x : Rx) :
    acksNew a (proj (tr.take n)) x = acksNew a' (proj (tr.take n)) x :=
  acksNew_noProc a a' (noProc_take h n) x

theorem take_tsOkNow (n : Nat) :
    tsOkNow a (proj (tr.take n)) = tsOkNow a' (proj (tr.take n)) :=
  tsOkNow_noProc' a a' (noProc_take h n)

theorem take_probesAnswered (n : Nat) :
    probesAnswered a (proj (tr.take n)) = probesAnswered a' (proj (tr.take n)) :=
  probesAnswered_noProc a a' (noProc_take h n)

theorem take_keepAlivesUnanswered (n : Nat) :
    keepAlivesUnanswered a (tr.take n) = keepAlivesUnanswered a' (tr.take n) :=
  keepAlivesUnanswered_noProc a a' (noProc_take h n)

theorem take_lastKeepAliveTime (n : Nat) :
    lastKeepAliveTime a (tr.take n) = lastKeepAliveTime a' (tr.take n) :=
  lastKeepAliveTime_noProc a a' (noProc_take h n)

theorem take_isWindowProbe (n : Nat) (s : Segment) :
    isWindowProbe a (tr.take n) s = isWindowProbe a' (tr.take n) s :=
  isWindowProbe_noProc a a' (noProc_take h n) s

theorem take_windowProbesReached (n now : Nat) (th : Threshold) :
    windowProbesReached a (tr.take n) now th = windowProbesReached a' (tr.take n) now th :=
  windowProbesReached_noProc a a' (noProc_take h n) now th

theorem take_windowProbesAnswered (n : Nat) :
    windowProbesAnswered a (tr.take n) = windowProbesAnswered a' (tr.take n) :=
  windowProbesAnswered_noProc a a' (noProc_take h n)

theorem take_windowProbes (n : Nat) :
    windowProbes a (tr.take n) = windowProbes a' (tr.take n) :=
  windowProbes_noProc a a' (noProc_take h n)

theorem take_windowWaits (n : Nat) :
    windowWaits a (tr.take n) = windowWaits a' (tr.take n) := by
  rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.windowWaits_noProc a (noProc_take h n),
    TcpLayerTopHandshakeSynSentAgreedUserTimers.windowWaits_noProc a' (noProc_take h n)]

theorem take_rtoAfter (p : RtoProfile) (n : Nat) :
    rtoAfter p a (tr.take n) = rtoAfter p a' (tr.take n) :=
  rtoAfter_noProc a a' p (noProc_take h n)

theorem take_transmissions (n : Nat) (y : UInt32) :
    transmissions a (tr.take n) y = transmissions a' (tr.take n) y :=
  transmissions_noProc a a' (noProc_take h n) y

theorem take_stalledSince (n : Nat) (y : UInt32) :
    stalledSince a (tr.take n) y = stalledSince a' (tr.take n) y :=
  stalledSince_noProc a a' (noProc_take h n) y

theorem take_effectiveTransmissions (n : Nat) (y : UInt32) :
    effectiveTransmissions a (tr.take n) y = effectiveTransmissions a' (tr.take n) y :=
  effectiveTransmissions_noProc a a' (noProc_take h n) y

theorem take_reached (n : Nat) (y : UInt32) (now : Nat) (th : Threshold) :
    reached a (tr.take n) y now th = reached a' (tr.take n) y now th :=
  reached_noProc a a' (noProc_take h n) y now th

theorem take_r2ReachedAtTimeout (n : Nat) (y : UInt32) (now : Nat) (threshold : Threshold) :
    r2ReachedAtTimeout a (tr.take n) y now threshold =
      r2ReachedAtTimeout a' (tr.take n) y now threshold :=
  r2ReachedAtTimeout_noProc a a' (noProc_take h n) y now threshold

theorem take_deferredRtoOrigin (n : Nat) :
    deferredRtoOrigin a (tr.take n) = deferredRtoOrigin a' (tr.take n) :=
  TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a a' (noProc_take h n)

theorem take_earliestRtoPosition (n : Nat) :
    earliestRtoPosition a (tr.take n) = earliestRtoPosition a' (tr.take n) :=
  TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc a a' (noProc_take h n)

theorem take_rtoStallSince (n : Nat) (y : UInt32) :
    rtoStallSince a (tr.take n) y = rtoStallSince a' (tr.take n) y :=
  TcpLayerTopHandshakeSynSentAgreedUserTimers.rtoStallSince_noProc a a' (noProc_take h n) y

theorem take_ordinaryRtoStallSince (n : Nat) (y : UInt32) :
    ordinaryRtoStallSince a (tr.take n) y = ordinaryRtoStallSince a' (tr.take n) y := by
  simp only [ordinaryRtoStallSince, take_deferredRtoOrigin a a' h n, take_stalledSince a a' h n]

theorem take_thresholds (cfg : EndpointConfig) (n : Nat) (y : UInt32) :
    thresholds cfg a (tr.take n) y = thresholds cfg a' (tr.take n) y :=
  thresholds_noProc cfg a a' (noProc_take h n) y

theorem take_userTimeoutExpiredAt (n : Nat) (t : Nat) :
    userTimeoutExpiredAt a (tr.take n) t = userTimeoutExpiredAt a' (tr.take n) t :=
  userTimeoutExpiredAt_noProc a a' (noProc_take h n) t

end Take

/-! ## RFC 6298 §3 (Karn's algorithm) and RFC 9293 §3.8.3 stalls -/

theorem sentOnce_noProc {q : List (Entry Message)} (h : NoProc (proj q)) (i : Nat) (s : Tx) :
    sentOnce a q i s ↔ sentOnce a' q i s := by
  unfold sentOnce
  simp only [take_streamSend a a' h, take_sndState a a' h]

theorem sameStall_noProc {tr : List (Entry Message)} (h : NoProc (proj tr)) (y : UInt32)
    (k j : Nat) : sameStall a tr y k j ↔ sameStall a' tr y k j := by
  unfold sameStall
  simp only [take_sndState a a' h, take_zeroWindowRegime a a' h]

theorem sameR1Stall_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (y : UInt32) (k j : Nat) : sameR1Stall a tr y k j ↔ sameR1Stall a' tr y k j := by
  simp only [sameR1Stall, sameStall_noProc a a' h, sameDeferredSynStall,
    take_deferredRtoOrigin a a' h, take_earliestRtoPosition a a' h,
    take_ordinaryRtoStallSince a a' h, take_zeroWindowRegime a a' h]

theorem take_sentOnce {tr : List (Entry Message)} (h : NoProc (proj tr)) (n i : Nat) (s : Tx) :
    sentOnce a (tr.take n) i s ↔ sentOnce a' (tr.take n) i s :=
  sentOnce_noProc a a' (noProc_take h n) i s

theorem take_lossEpisode {tr : List (Entry Message)} (h : NoProc (proj tr)) (n : Nat) :
    lossEpisode a (tr.take n) = lossEpisode a' (tr.take n) :=
  lossEpisode_noProc a a' (noProc_take h n)

theorem take_sackIsLost {tr : List (Entry Message)} (h : NoProc (proj tr)) (n : Nat)
    (y : UInt32) : sackIsLost a (tr.take n) y = sackIsLost a' (tr.take n) y :=
  sackIsLost_noProc a a' (noProc_take h n) y

/-- RFC 6298 §5: clearing SRTT and RTTVAR "after backing off the timer
multiple times" reads the same RTO state for any `Agreed` before a segment is
processed. -/
theorem rttClearOk_agreed_noProc (p : RtoProfile) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : RttClearOk p a tr) : RttClearOk p a' tr := by
  unfold RttClearOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first | trivial | simpa only [rtoAfter_noProc a a' p h1] using H'

theorem lastTxOf_noProc {tr : List (Entry Message)} (h : NoProc (proj tr)) (y : UInt32) :
    lastTxOf a tr y = lastTxOf a' tr y := by
  unfold lastTxOf
  apply foldl_congr_mem
  intro pe member acc
  have hpre := noProc_pe1 h member
  cases pe.2 <;> simp only [streamSend_noProc a a' hpre]

/-- RFC 6298 §5: "a segment is never retransmitted too early", with the
exemptions of RFC 5681 §§3.2, 4.3 and RFC 6675 §4, for any `Agreed` before a
segment is processed. -/
theorem retransmitTimingOk_agreed_noProc (p : RtoProfile) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) {profile : Bool}
    (H : RetransmitTimingOkFor p a tr profile) : RetransmitTimingOkFor p a' tr profile := by
  unfold RetransmitTimingOkFor at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  have sameCut (j : Nat) (y : UInt32) (limit : Nat) :
      PathMtuRetryCut a (r.take j) y limit ↔ PathMtuRetryCut a' (r.take j) y limit := by
    have sendState := take_sndState a a' h1 j
    have lastTransmission := lastTxOf_noProc a a' (noProc_take h1 j) y
    constructor
    · intro cut
      exact ⟨by rw [← sendState]; exact cut.outstandingAtCut,
        by rw [← lastTransmission]; exact cut.oversizedBeforeCut⟩
    · intro cut
      exact ⟨by rw [sendState]; exact cut.outstandingAtCut,
        by rw [lastTransmission]; exact cut.oversizedBeforeCut⟩
  cases e <;> first
    | trivial
    | simpa only [RetransmitTimingAtSend, sameCut, fastRetransmit_noProc a a' h1, retransmits_noProc a a' h1,
        lossEpisode_noProc a a' h1, episodeRetransmitted_noProc a a' h1,
        sackIsLost_noProc a a' h1, sndState_agreed_noProc a a' (proj r) h1,
        dupAcks_noProc a a' h1, sackDupAcks_noProc a a' h1, take_lossEpisode a a' h1, take_acksNew a a' h1,
        take_sndState a a' h1, lastSend_noProc a a' p h1, isProbe_noProc a a' h1,
        take_streamSend a a' h1, take_earliestOutstanding a a' h1, lastTxOf_noProc a a' h1,
        take_sackIsLost a a' h1, take_retransmits a a' h1,
        TcpLayerTopHandshakeSynSentAgreedEventCommon.owedReplies_agreed a a' h1] using H'

/-- No timeout comes too early (RFC 6298 §5, RFC 9293 §3.8.3 (a)), for any `Agreed` before a
segment is processed. -/
theorem timerExpiryOk_agreed_noProc (p : RtoProfile) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : TimerExpiryOk p a tr) : TimerExpiryOk p a' tr := by
  rintro ⟨r, e⟩ hpe
  have H' := H _ hpe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first
    | trivial
    | simpa only [ExpiryAfterSend, TimeoutCountTakesTime, sndState_agreed_noProc a a' (proj r) h1,
        zeroWindowRegime_agreed_noProc a a' h1, earliestOutstanding_noProc a a' h1, lastSend_noProc a a' p h1,
        TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc a a' h1,
        TcpLayerTopHandshakeSynSentAgreedUserTimers.rtoStallSince_noProc a a' h1,
        TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a a' h1] using H'

/-- RFC 2018 §5.1: after a timeout "the data sender MUST ignore prior SACK
information in determining which data to retransmit", for any `Agreed`
before a segment is processed. -/
theorem timeoutResendOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : TimeoutResendOk a tr) : TimeoutResendOk a' tr := by
  unfold TimeoutResendOk at H ⊢
  simpa only [take_earliestOutstanding a a' h, take_sndState a a' h, take_retransmits a a' h,
    take_streamSend a a' h] using H

/-- RFC 6298 §3: RTT samples by Karn's algorithm (or from timestamps, RFC
7323 §4.1), for any `Agreed` before a segment is processed. -/
theorem rttSamplesOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : RttSamplesOk a tr) : RttSamplesOk a' tr := by
  unfold RttSamplesOk at H ⊢
  intro k t r hk
  obtain ⟨j, x, m, hjk, htrig, hnr, hacks, hdisj⟩ := H k t r hk
  have hmem : Entry.received x m ∈ tr :=
    List.mem_of_mem_take (List.mem_of_getElem? (lastTrigger_getElem? htrig))
  have hnp : NoProc (proj (tr.take j) ++ [.received x]) := fun r hr => by
    rw [rxs_append'] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact noProc_take h j r hr
    · simp only [rxs, List.filterMap_cons, List.filterMap_nil, Event.rx?, List.mem_singleton] at hr
      rw [hr]
      exact h x (by
        simp only [rxs, proj, List.mem_filterMap]
        exact ⟨.received x, ⟨.received x m, hmem, rfl⟩, rfl⟩)
  rw [tsOkNow_noProc' a a' hnp] at hdisj
  refine ⟨j, x, m, hjk, htrig, hnr, ?_⟩
  simpa only [take_acksNew a a' h, take_streamSend a a' h, take_sndState a a' h,
    take_sndState_snoc a a' h, take_sentOnce a a' h] using And.intro hacks hdisj

theorem rttSamplingPossible_noProc {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (i j : Nat) :
    RttSamplingPossible a tr i j ↔ RttSamplingPossible a' tr i j := by
  unfold RttSamplingPossible
  simp only [take_tsOkNow a a' h, take_streamSend a a' h, take_sndState a a' h,
    take_sentOnce a a' h, take_retransmits a a' h]

/-- RFC 6298 §3: "at least one RTT measurement per RTT", for any `Agreed`
before a segment is processed. -/
theorem rttPerRttOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    {cookie : Bool} (H : RttPerRttOkWith cookie a tr) : RttPerRttOkWith cookie a' tr := by
  unfold RttPerRttOkWith at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_sentOnce a a' h,
    take_tsOkNow a a' h, take_retransmits a a' h, rttSamplingPossible_noProc a a' h] using H

/-- RFC 9293 §3.8.3 (b), (e): negative advice and the report once R1 is
reached, for any `Agreed` before a segment is processed. -/
theorem r1Ok_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : R1Ok cfg a tr) : R1Ok cfg a' tr := by
  unfold R1Ok at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_reached a a' h,
    take_thresholds a a' h, take_probesAnswered a a' h, sameR1Stall_noProc a a' h,
    take_isWindowProbe a a' h, take_windowProbesReached a a' h, take_windowProbesAnswered a a' h,
    sameProbeStall_noProc a a' h,
    TcpLayerTopHandshakeSynSentAgreedUserTimers.probeTimedOut_noProc a a' h] using H

/-- RFC 9293 §3.8.3 (c): no transmission past R2, and the close when the
timer next expires, for any `Agreed` before a segment is processed. -/
theorem r2Ok_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : R2Ok cfg a tr) : R2Ok cfg a' tr := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [take_streamSend a a' h, take_sndState a a' h, take_thresholds a a' h,
      take_effectiveTransmissions a a' h, take_reached a a' h, take_probesAnswered a a' h,
      take_isWindowProbe a a' h, take_windowProbesReached a a' h,
      take_windowProbesAnswered a a' h] using H.1
  · simpa only [take_earliestRtoPosition a a' h, take_thresholds a a' h,
      take_r2ReachedAtTimeout a a' h, take_probesAnswered a a' h,
      take_isWindowProbe a a' h, take_windowProbesReached a a' h, take_windowProbesAnswered a a' h,
      TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a'] using H.2.1
  · intro pe member
    have prior := noProc_pe1 h member
    obtain ⟨before, event⟩ := pe
    cases event with
    | sent tx more =>
      simp [RetryAckThresholdOk, Replies.retryAckForm_of_no_received (receiveState_none_of_noProc a' (proj before) prior)]
    | _ => trivial
  · simpa only [take_isWindowProbe a a' h, take_windowProbesReached a a' h,
      take_windowProbesAnswered a a' h, take_windowProbes a a' h,
      TcpLayerTopHandshakeSynSentAgreedUserTimers.probeTimedOut_noProc a a' h] using H.2.2.2

/-- RFC 9293 §§3.8.3, 3.8.4, 3.9.1.1: a timeout closes the connection only for
R2, the user timeout or keep-alives, for any `Agreed` before a segment is
processed. -/
theorem timeoutCloseOk_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : TimeoutCloseOk cfg a tr) : TimeoutCloseOk cfg a' tr := by
  unfold TimeoutCloseOk at H ⊢
  simpa only [take_probesAnswered a a' h, take_earliestOutstanding a a' h,
    take_thresholds a a' h, take_reached a a' h, take_awaitingSynAck a a' h,
    take_earliestRtoPosition a a' h, take_rtoStallSince a a' h, take_ordinaryRtoStallSince a a' h,
    take_stalledSince a a' h, take_keepAlivesUnanswered a a' h,
    take_lastKeepAliveTime a a' h, take_rtoAfter a a' h,
    take_windowWaits a a' h, take_windowProbesAnswered a a' h, take_windowProbesReached a a' h,
    take_windowProbes a a' h, take_isWindowProbe a a' h,
    TcpLayerTopHandshakeSynSentAgreedUserTimers.probeTimedOut_noProc a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a',
    fun n y => TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a a'
      (noProc_take h n) y] using H

/-- RFC 9293 §3.8.4: keep-alives only when on, idle, and spaced by the RTO,
for any `Agreed` before a segment is processed. -/
theorem keepAliveOk_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : KeepAliveOk cfg a tr) : KeepAliveOk cfg a' tr := by
  unfold KeepAliveOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first
    | trivial
    | simpa only [sndState_agreed_noProc a a' (proj r) h1, lastKeepAliveTime_noProc a a' h1,
        isWindowProbe_noProc a a' h1, rtoAfter_noProc a a' cfg.rto h1] using H'

/-- RFC 9293 §3.10.8: the user timeout aborts the connection and reports it,
for any `Agreed` before a segment is processed. -/
theorem userTimeoutOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : UserTimeoutOk a tr) : UserTimeoutOk a' tr := by
  unfold UserTimeoutOk at H ⊢
  simpa only [take_userTimeoutExpiredAt a a' h] using H

end TcpLayerTopHandshakeSynSentAgreedRttRules
