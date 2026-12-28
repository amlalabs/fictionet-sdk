import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Rules
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers

/-! # SYN-SENT `Agreed` independence: the user-call, data and report rules

RFC 9293 §3.10.7.3: in SYN-SENT only the peer's SYN is processed, so before it
no received segment of the log was processed (`NoProc`). For every
user-call, data and report rule of `rfc/tcp` (`TcpProtoSpec.EndpointTrace`)
and for `NoPendingEndpointObligations`, this module proves `R a tr → R a' tr`
for any two `Agreed` values `a` and `a'` when `NoProc (proj tr)`: the rules
do not depend on the values the SYN exchange fixes before that exchange.

The rules that require a processed segment (`UrgentReportOk`, the urgent
report of `ReportSoundOk` and of `NoPendingEndpointObligations`) hold for
`a'` because no entry of the log meets their premise. The others read values
that `TcpLayerTopHandshakeSynSentAgreedUserCommon` and
`TcpLayerTopHandshakeSynSentAgreedUserTimers` show are the same for `a` and
`a'`.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedUserCommon
  TcpLayerTopHandshakeSynSentAgreedUserTimers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedUserRules

variable {Message : Type}

theorem newIndex_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) (i : Nat) :
    newIndex a p s i = newIndex a' p s i := by
  unfold newIndex; simp only [sentBefore_noProc a a' h]

/-! ## Rules read at every prefix -/

theorem userCallsStateOk_noProc (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : NoProc (proj tr)) (hR : UserCallsStateOk a tr reopened) :
    UserCallsStateOk a' tr reopened := by
  unfold UserCallsStateOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [connectionLive_noProc a a' h1, peerFinSeq_noProc a a' h1, rcvdData_noProc a a' h1]
    using this

theorem pushOk_noProc (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : PushOk cfg a tr) : PushOk cfg a' tr := by
  unfold PushOk at hR ⊢
  intro hc pe hm
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := noProc_mem_prefixes h hm
  have := hR hc (q, e) hm
  simpa only [newOctets_noProc a a' h1, queued_noProc a a' h2] using this

theorem sendDataOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : SendDataOk a tr) : SendDataOk a' tr := by
  unfold SendDataOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [streamSend_noProc a a' h1, sentBefore_noProc a a' h1, sentNew_noProc a a' h1,
    newIndex_noProc a a' h1] using this

theorem sendUrgentOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : SendUrgentOk a tr) : SendUrgentOk a' tr := by
  unfold SendUrgentOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [sndState_agreed_noProc a a' _ h1, ackedStreamOffset_noProc a a' h1,
    segStreamOffset_noProc a a' h1] using this

theorem finAfterCloseOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : FinAfterCloseOk a tr) : FinAfterCloseOk a' tr := by
  unfold FinAfterCloseOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [sentNew_noProc a a' h1, newOctets_noProc a a' h1] using this

theorem receiveDataOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : ReceiveDataOk a tr) : ReceiveDataOk a' tr := by
  unfold ReceiveDataOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [rcvdData_noProc a a' h1, peerOctets_noProc a a' h1, acceptedBytes_noProc a a' h1]
    using this

theorem allReceived_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    allReceived a tr ↔ allReceived a' tr := by
  unfold allReceived; rw [rcvdData_noProc a a' h]

theorem endsWith_noProc (a a' : Agreed) {p : List Event} (h : NoProc p) (e : CallError) :
    endsWith a p e = endsWith a' p e := by
  unfold endsWith
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun pe => and_congr_right fun hm => ?_
  obtain ⟨q, ev⟩ := pe
  simp only [sndState_agreed_noProc a a' q (noProc_mem_withPrefix h hm).1]

theorem endReportOk_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
    (e : CallError) : EndReportOk a tr e ↔ EndReportOk a' tr e := by
  unfold EndReportOk
  rw [allReceived_noProc a a' h, peerFinSeq_noProc a a' h, endsWith_noProc a a' h]

theorem nothingLeft_noProc (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    NothingLeft a tr ↔ NothingLeft a' tr := by
  unfold NothingLeft
  simp only [allReceived_noProc a a' h, peerFinSeq_noProc a a' h, endsWith_noProc a a' h]

theorem refusedOk_noProc (net : Network) (a a' : Agreed) {tr : List (Entry Message)}
    (reopened : Bool) (h : NoProc (proj tr)) (hR : RefusedOk net a tr reopened) :
    RefusedOk net a' tr reopened := by
  unfold RefusedOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [connectionLive_noProc a a' h1, peerFinSeq_noProc a a' h1,
    allReceived_noProc a a' h1, endReportOk_noProc a a' h1, nothingLeft_noProc a a' h1] using this

theorem synRequiresOpenOk_noProc (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : NoProc (proj tr)) (hR : SynRequiresOpenOk a tr reopened) :
    SynRequiresOpenOk a' tr reopened := by
  unfold SynRequiresOpenOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (noProc_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [phase_noProc a a' h1] using this

/-! ## Rules read at an index of the log -/

/-- `UrgentReportOk` is about processed segments; under `NoProc` there are none. -/
theorem urgentReportOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (_hR : UrgentReportOk a tr) : UrgentReportOk a' tr := by
  unfold UrgentReportOk
  intro i x m hi _ hproc
  exact absurd hproc (action_ne_process h hi)

theorem windowUpdateBackedOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : WindowUpdateBackedOk a tr) : WindowUpdateBackedOk a' tr := by
  unfold WindowUpdateBackedOk at hR ⊢
  have hb : ∀ j (s : Segment), bareAck a (proj (tr.take j)) s = bareAck a' (proj (tr.take j)) s :=
    fun j s => bareAck_noProc a a' (noProc_take h j) s
  have hw : ∀ j (s : Segment),
      windowUpdate a (proj (tr.take j)) s = windowUpdate a' (proj (tr.take j)) s :=
    fun j s => windowUpdate_noProc a a' (noProc_take h j) s
  have ha : ∀ j, ackAllowance a (proj (tr.take j)) = ackAllowance a' (proj (tr.take j)) :=
    fun j => ackAllowance_noProc a a' (noProc_take h j)
  simpa only [hb, hw, ha] using hR

theorem abortCloseOk_noProc {lcfg : TcpProtoSpec.LocalConfig} (net : Network) (a a' : Agreed) {tr : List (Entry Message)}
    {keepAliveAbortCfg : Option EndpointConfig}
    (h : NoProc (proj tr)) (hR : AbortCloseOk net lcfg a tr keepAliveAbortCfg) :
    AbortCloseOk net lcfg a' tr keepAliveAbortCfg := by
  unfold AbortCloseOk at hR ⊢
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_noProc a a' (noProc_take h j) e
  have hr : ∀ j, rcvdData a (proj (tr.take j)) = rcvdData a' (proj (tr.take j)) :=
    fun j => rcvdData_noProc a a' (noProc_take h j)
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_noProc a a' (noProc_take h j)
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_noProc a a' _ (noProc_take h j)
  have hn : ∀ j x, synSentNoRoomAbort net lcfg a (proj (tr.take j)) x =
      synSentNoRoomAbort net lcfg a' (proj (tr.take j)) x := by
    intro j x
    unfold synSentNoRoomAbort
    rw [hp j, hst j]
  have heo : ∀ j, earliestOutstanding a (proj (tr.take j)) =
      earliestOutstanding a' (proj (tr.take j)) :=
    fun j => earliestOutstanding_noProc a a' (noProc_take h j)
  have hku : ∀ j, keepAlivesUnanswered a (tr.take j) =
      keepAlivesUnanswered a' (tr.take j) :=
    fun j => TcpLayerTopHandshakeSynSentAgreedRttFns.keepAlivesUnanswered_noProc a a' (noProc_take h j)
  have hlk : ∀ j, lastKeepAliveTime a (tr.take j) =
      lastKeepAliveTime a' (tr.take j) :=
    fun j => TcpLayerTopHandshakeSynSentAgreedRttFns.lastKeepAliveTime_noProc a a' (noProc_take h j)
  have hrto : ∀ (p : RtoProfile) j, rtoAfter p a (tr.take j) = rtoAfter p a' (tr.take j) :=
    fun p j => TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc a a' p (noProc_take h j)
  simpa only [hs, hr, hst, hn, heo, hku, hlk, hrto] using hR

theorem closeCallOk_noProc (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : NoProc (proj tr)) (hR : CloseCallOk a tr reopened) : CloseCallOk a' tr reopened := by
  unfold CloseCallOk at hR ⊢
  have hl : ∀ j, connectionLive a (tr.take j) reopened = connectionLive a' (tr.take j) reopened :=
    fun j => connectionLive_noProc a a' (noProc_take h j) reopened
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_noProc a a' (noProc_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_noProc a a' (noProc_take h j)
  simpa only [hl, hp, hq] using hR

theorem icmpOk_noProc (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : IcmpOk cfg a tr) : IcmpOk cfg a' tr := by
  unfold IcmpOk at hR ⊢
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_noProc a a' (noProc_take h j) e
  have ho : ∀ j, owedReplies a (proj (tr.take j)) = owedReplies a' (proj (tr.take j)) :=
    fun j => TcpLayerTopHandshakeSynSentAgreedEventCommon.owedReplies_agreed a a' (noProc_take h j)
  simpa only [hs, ho] using hR

theorem closeReportOk_noProc (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : CloseReportOk a tr) : CloseReportOk a' tr := by
  unfold CloseReportOk resetReport at hR ⊢
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_noProc a a' (noProc_take h j)
  have hw : ∀ (b : Agreed) j, timeWait b (proj (tr.take j)) = false :=
    fun b j => TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false b (noProc_take h j)
  simpa only [hp, hw] using hR

theorem reportSoundOk_noProc (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (hR : ReportSoundOk cfg a tr) : ReportSoundOk cfg a' tr := by
  unfold ReportSoundOk at hR ⊢
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_noProc a a' (noProc_take h j)
  have hw : ∀ (b : Agreed) j, timeWait b (proj (tr.take j)) = false :=
    fun b j => TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false b (noProc_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_noProc a a' (noProc_take h j)
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_noProc a a' (noProc_take h j) e
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_noProc a a' _ (noProc_take h j)
  have hre : ∀ j y now th, reached a (tr.take j) y now th = reached a' (tr.take j) y now th :=
    fun j y now th => reached_noProc a a' (noProc_take h j) y now th
  have hth : ∀ j y, thresholds cfg a (tr.take j) y = thresholds cfg a' (tr.take j) y :=
    fun j y => thresholds_noProc cfg a a' (noProc_take h j) y
  have hpa : ∀ j, probesAnswered a (proj (tr.take j)) = probesAnswered a' (proj (tr.take j)) :=
    fun j => probesAnswered_noProc a a' (noProc_take h j)
  have hu : ∀ j t, userTimeoutExpiredAt a (tr.take j) t = userTimeoutExpiredAt a' (tr.take j) t :=
    fun j t => userTimeoutExpiredAt_noProc a a' (noProc_take h j) t
  have he := TcpLayerTopHandshakeSynSentAgreedRttRules.take_earliestRtoPosition a a' h
  intro i t r hi
  have := hR i t r hi
  cases r with
  | urgent _ =>
    obtain ⟨j, x, m, _, _, hj, hproc, _⟩ := this
    exact absurd hproc (action_ne_process h hj)
  | _ => simpa only [hp, hw, hq, hs, hst, hre, hth, hpa, hu, he,
      TcpLayerTopHandshakeSynSentAgreedRttRules.take_windowWaits a a' h,
      TcpLayerTopHandshakeSynSentAgreedRttRules.take_windowProbesAnswered a a' h,
      TcpLayerTopHandshakeSynSentAgreedRttRules.take_windowProbesReached a a' h] using this

/-! ## No pending obligations -/

theorem noPendingEndpointObligations_noProc {cookie : Bool}(cfg : EndpointConfig) (a a' : Agreed)
    {tr : List (Entry Message)} (reopened : Bool) (h : NoProc (proj tr))
    (hR : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a' tr reopened (cookie := cookie) := by
  unfold NoPendingEndpointObligations at hR ⊢
  obtain ⟨c1, c2, _, c4, c5, c6, cw, c7, c8, c9, c10, c11, c12⟩ := hR
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_noProc a a' (noProc_take h j) e
  have hl : ∀ j, connectionLive a (tr.take j) reopened = connectionLive a' (tr.take j) reopened :=
    fun j => connectionLive_noProc a a' (noProc_take h j) reopened
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_noProc a a' (noProc_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_noProc a a' (noProc_take h j)
  have he := TcpLayerTopHandshakeSynSentAgreedRttRules.take_earliestRtoPosition a a' h
  have hth : ∀ j y, thresholds cfg a (tr.take j) y = thresholds cfg a' (tr.take j) y :=
    fun j y => thresholds_noProc cfg a a' (noProc_take h j) y
  have hre : ∀ j y now th, reached a (tr.take j) y now th = reached a' (tr.take j) y now th :=
    fun j y now th => reached_noProc a a' (noProc_take h j) y now th
  have hpa : ∀ j, probesAnswered a (proj (tr.take j)) = probesAnswered a' (proj (tr.take j)) :=
    fun j => probesAnswered_noProc a a' (noProc_take h j)
  have hle : ∀ j, lossEpisode a (tr.take j) = lossEpisode a' (tr.take j) :=
    fun j => lossEpisode_noProc a a' (noProc_take h j)
  have hf : ∀ j, flightSize a (proj (tr.take j)) = flightSize a' (proj (tr.take j)) :=
    fun j => flightSize_noProc a a' (noProc_take h j)
  have hc : ∀ j y, sendCount a (proj (tr.take j)) y = sendCount a' (proj (tr.take j)) y :=
    fun j y => sendCount_noProc a a' (noProc_take h j) y
  have hss : ∀ j (g : Segment), streamSend a (proj (tr.take j)) g = streamSend a' (proj (tr.take j)) g :=
    fun j g => streamSend_noProc a a' (noProc_take h j) g
  have hso : ∀ j i (s : Tx), sentOnce a (tr.take j) i s = sentOnce a' (tr.take j) i s :=
    fun j i s => sentOnce_noProc a a' (noProc_take h j) i s
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_noProc a a' _ (noProc_take h j)
  have hu : ∀ j t, userTimeoutExpiredAt a (tr.take j) t = userTimeoutExpiredAt a' (tr.take j) t :=
    fun j t => userTimeoutExpiredAt_noProc a a' (noProc_take h j) t
  refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hproc
    exact absurd hproc (action_ne_process h hi)
  · simpa only [hs] using c4
  · simpa only [hl, hp, hq] using c5
  · simpa only [he, hth, hre, hpa,
      TcpLayerTopHandshakeSynSentAgreedRttRules.take_r2ReachedAtTimeout a a' h] using c6
  · simpa only [TcpLayerTopHandshakeSynSentAgreedRttRules.take_windowProbesReached a a' h,
      TcpLayerTopHandshakeSynSentAgreedRttRules.take_windowProbesAnswered a a' h,
      TcpLayerTopHandshakeSynSentAgreedUserTimers.probeTimedOut_noProc a a' h] using cw
  · simpa only [hle, hf] using c7
  · intro i x m hi hrep
    exact c8 i x m hi (by rwa [repairs_noProc a a' (noProc_take_received h hi)])
  · simpa only [hle, hc, hf] using c9
  · unfold PendingRttSamplesOkWith at c10 ⊢
    simpa only [hss, hso, hst,
      TcpLayerTopHandshakeSynSentAgreedRttRules.rttSamplingPossible_noProc a a' h] using c10
  · simpa only [hu] using c11
  · simpa only [hu] using c12

end TcpLayerTopHandshakeSynSentAgreedUserRules
