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
import TcpLayer.Lemmas.AgreedSame.Rtt.Rules
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.AgreedIndep

/-! # The user-call, data and report rules under `Same`

For every user-call, data and report rule of `rfc/tcp`
(`TcpProtoSpec.EndpointTrace`) and for `NoPendingEndpointObligations`, this
module proves `R a tr → R a' tr` when `Same a a' (proj tr)`: the rules read
values that `TcpLayerTopAgreedSameUserCommon`, `TcpLayerTopAgreedSameUserTimers`
and `TcpLayerTopAgreedSameRttRules` show are the same under `a` and `a'`.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase TcpLayerTopAgreedSameUserCommon
  TcpLayerTopAgreedSameUserTimers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameUserRules

variable {Message : Type}

variable {a a' : Agreed}

theorem newIndex_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) (i : Nat) :
    newIndex a p s i = newIndex a' p s i := by
  unfold newIndex; simp only [sentBefore_same a a' h]

/-! ## Rules read at every prefix -/

theorem userCallsStateOk_same (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : Same a a' (proj tr)) (hR : UserCallsStateOk a tr reopened) :
    UserCallsStateOk a' tr reopened := by
  unfold UserCallsStateOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [connectionLive_same a a' h1, peerFinSeq_same a a' h1, rcvdData_same a a' h1]
    using this

theorem pushOk_same (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : PushOk cfg a tr) : PushOk cfg a' tr := by
  unfold PushOk at hR ⊢
  intro hc pe hm
  obtain ⟨q, e⟩ := pe
  obtain ⟨h1, h2⟩ := same_mem_prefixes h hm
  have := hR hc (q, e) hm
  simpa only [newOctets_same a a' h1, queued_same a a' h2] using this

theorem sendDataOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : SendDataOk a tr) : SendDataOk a' tr := by
  unfold SendDataOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [streamSend_same a a' h1, sentBefore_same a a' h1, sentNew_same a a' h1,
    newIndex_same a a' h1] using this

theorem sendUrgentOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : SendUrgentOk a tr) : SendUrgentOk a' tr := by
  unfold SendUrgentOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [sndState_agreed_same a a' _ h1, ackedStreamOffset_same a a' h1,
    segStreamOffset_same a a' h1] using this

theorem finAfterCloseOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : FinAfterCloseOk a tr) : FinAfterCloseOk a' tr := by
  unfold FinAfterCloseOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [sentNew_same a a' h1, newOctets_same a a' h1] using this

theorem receiveDataOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : ReceiveDataOk a tr) : ReceiveDataOk a' tr := by
  unfold ReceiveDataOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [rcvdData_same a a' h1, peerOctets_same a a' h1, acceptedBytes_same a a' h1]
    using this

/-- How a connection ended reads the agreed values only through the log. -/
theorem endsWith_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (e : CallError) :
    endsWith a p e = endsWith a' p e := by
  have agree : ∀ pe ∈ withPrefix p, sndState a pe.1 = sndState a' pe.1 := fun pe hm =>
    sndState_agreed_same a a' _ (same_mem_withPrefix h hm).1
  unfold endsWith
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor <;> rintro ⟨pe, hm, found⟩ <;> refine ⟨pe, hm, ?_⟩
  · rwa [← agree pe hm]
  · rwa [agree pe hm]

theorem refusedOk_same (net : Network) (a a' : Agreed) {tr : List (Entry Message)}
    (reopened : Bool) (h : Same a a' (proj tr)) (hR : RefusedOk net a tr reopened) :
    RefusedOk net a' tr reopened := by
  unfold RefusedOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [EndReportOk, NothingLeft, allReceived, endsWith_same a a' h1,
    connectionLive_same a a' h1, peerFinSeq_same a a' h1, rcvdData_same a a' h1] using this

theorem synRequiresOpenOk_same (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : Same a a' (proj tr)) (hR : SynRequiresOpenOk a tr reopened) :
    SynRequiresOpenOk a' tr reopened := by
  unfold SynRequiresOpenOk at hR ⊢
  intro pe hm
  obtain ⟨q, e⟩ := pe
  have h1 := (same_mem_prefixes h hm).1
  have := hR (q, e) hm
  simpa only [phase_same a a' h1] using this

/-! ## Rules read at an index of the log -/

theorem urgentReportOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : UrgentReportOk a tr) : UrgentReportOk a' tr := by
  unfold UrgentReportOk at hR ⊢
  intro i x m hi hend hproc
  have h1 := same_take h i
  simpa only [TcpLayerTopDataAgreedIndep.phase_agreed_indep a a', peerFinSeq_same a a' h1,
      rxUrgentOffset_same a a' h1, rcvUpOffset_same a a' h1] using hR i x m hi hend hproc

theorem windowUpdateBackedOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : WindowUpdateBackedOk a tr) : WindowUpdateBackedOk a' tr := by
  unfold WindowUpdateBackedOk at hR ⊢
  have hb : ∀ j (s : Segment), bareAck a (proj (tr.take j)) s = bareAck a' (proj (tr.take j)) s :=
    fun j s => bareAck_same a a' (same_take h j) s
  have hw : ∀ j (s : Segment),
      windowUpdate a (proj (tr.take j)) s = windowUpdate a' (proj (tr.take j)) s :=
    fun j s => windowUpdate_same a a' (same_take h j) s
  have ha : ∀ j, ackAllowance a (proj (tr.take j)) = ackAllowance a' (proj (tr.take j)) :=
    fun j => ackAllowance_same a a' (same_take h j)
  simpa only [hb, hw, ha] using hR

theorem abortCloseOk_same {lcfg : TcpProtoSpec.LocalConfig} (net : Network) (a a' : Agreed) {tr : List (Entry Message)}
    {keepAliveAbortCfg : Option EndpointConfig}
    (h : Same a a' (proj tr)) (hR : AbortCloseOk net lcfg a tr keepAliveAbortCfg) :
    AbortCloseOk net lcfg a' tr keepAliveAbortCfg := by
  unfold AbortCloseOk at hR ⊢
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_same a a' (same_take h j) e
  have hr : ∀ j, rcvdData a (proj (tr.take j)) = rcvdData a' (proj (tr.take j)) :=
    fun j => rcvdData_same a a' (same_take h j)
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_same a a' (same_take h j)
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_same a a' _ (same_take h j)
  have hn : ∀ j x, synSentNoRoomAbort net lcfg a (proj (tr.take j)) x =
      synSentNoRoomAbort net lcfg a' (proj (tr.take j)) x := by
    intro j x
    unfold synSentNoRoomAbort
    rw [hp j, hst j]
  have heo : ∀ j, earliestOutstanding a (proj (tr.take j)) =
      earliestOutstanding a' (proj (tr.take j)) :=
    fun j => earliestOutstanding_same a a' (same_take h j)
  have hku : ∀ j, keepAlivesUnanswered a (tr.take j) = keepAlivesUnanswered a' (tr.take j) :=
    TcpLayerTopAgreedSameRttRules.take_keepAlivesUnanswered a a' h
  have hlk : ∀ j, lastKeepAliveTime a (tr.take j) = lastKeepAliveTime a' (tr.take j) :=
    TcpLayerTopAgreedSameRttRules.take_lastKeepAliveTime a a' h
  have hrto : ∀ (p : RtoProfile) j, rtoAfter p a (tr.take j) = rtoAfter p a' (tr.take j) :=
    fun p j => TcpLayerTopAgreedSameRttFns.rtoAfter_same a a' p (same_take h j)
  simpa only [hs, hr, hn, heo, hku, hlk, hrto, hst] using hR

theorem closeCallOk_same (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : Same a a' (proj tr)) (hR : CloseCallOk a tr reopened) : CloseCallOk a' tr reopened := by
  unfold CloseCallOk at hR ⊢
  have hl : ∀ j, connectionLive a (tr.take j) reopened = connectionLive a' (tr.take j) reopened :=
    fun j => connectionLive_same a a' (same_take h j) reopened
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_same a a' (same_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_same a a' (same_take h j)
  simpa only [hl, hp, hq] using hR

theorem icmpOk_same (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : IcmpOk cfg a tr) : IcmpOk cfg a' tr := by
  unfold IcmpOk at hR ⊢
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_same a a' (same_take h j) e
  have ho : ∀ j, owedReplies a (proj (tr.take j)) = owedReplies a' (proj (tr.take j)) :=
    fun j => owedReplies_same a a' (same_take h j)
  simpa only [hs, ho] using hR

theorem closeReportOk_same (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : CloseReportOk a tr) : CloseReportOk a' tr := by
  unfold CloseReportOk resetReport at hR ⊢
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_same a a' (same_take h j)
  have hw : ∀ j, timeWait a (proj (tr.take j)) = timeWait a' (proj (tr.take j)) :=
    fun j => TcpLayerTopAgreedSameEventCommon.timeWait_agreed a a' (same_take h j)
  simpa only [hp, hw] using hR

theorem reportSoundOk_same (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)}
    (h : Same a a' (proj tr)) (hR : ReportSoundOk cfg a tr) : ReportSoundOk cfg a' tr := by
  unfold ReportSoundOk at hR ⊢
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_same a a' (same_take h j)
  have hw : ∀ j, timeWait a (proj (tr.take j)) = timeWait a' (proj (tr.take j)) :=
    fun j => TcpLayerTopAgreedSameEventCommon.timeWait_agreed a a' (same_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_same a a' (same_take h j)
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_same a a' (same_take h j) e
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_same a a' _ (same_take h j)
  have hre : ∀ j y now th, reached a (tr.take j) y now th = reached a' (tr.take j) y now th :=
    fun j y now th => reached_same a a' (same_take h j) y now th
  have hth : ∀ j y, thresholds cfg a (tr.take j) y = thresholds cfg a' (tr.take j) y :=
    fun j y => thresholds_same cfg a a' (same_take h j) y
  have hpa : ∀ j, probesAnswered a (proj (tr.take j)) = probesAnswered a' (proj (tr.take j)) :=
    fun j => probesAnswered_same a a' (same_take h j)
  have hu : ∀ j t, userTimeoutExpiredAt a (tr.take j) t = userTimeoutExpiredAt a' (tr.take j) t :=
    fun j t => userTimeoutExpiredAt_same a a' (same_take h j) t
  have he := TcpLayerTopAgreedSameRttRules.take_earliestRtoPosition a a' h
  intro i t r hi
  have := hR i t r hi
  cases r with
  | urgent _ =>
    obtain ⟨j, x, m, hji, hie, hj, hproc, rest⟩ := this
    have h1 := same_take h j
    refine ⟨j, x, m, hji, hie, hj, hproc, ?_⟩
    simpa only [TcpLayerTopDataAgreedIndep.phase_agreed_indep a a', peerFinSeq_same a a' h1,
      rxUrgentOffset_same a a' h1, rcvUpOffset_same a a' h1] using rest
  | _ => simpa only [hp, hw, hq, hs, hst, hre, hth, hpa, hu, he,
      TcpLayerTopAgreedSameRttRules.take_windowWaits a a' h,
      TcpLayerTopAgreedSameRttRules.take_windowProbesAnswered a a' h,
      TcpLayerTopAgreedSameRttRules.take_windowProbesReached a a' h] using this

/-! ## No pending obligations -/

theorem noPendingEndpointObligations_same {cookie : Bool}(cfg : EndpointConfig) (a a' : Agreed)
    {tr : List (Entry Message)} (reopened : Bool) (h : Same a a' (proj tr))
    (hR : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a' tr reopened (cookie := cookie) := by
  unfold NoPendingEndpointObligations at hR ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, cw, c7, c8, c9, c10, c11, c12⟩ := hR
  have hs : ∀ j (e : IcmpError Message),
      e.seqInFlight a (proj (tr.take j)) = e.seqInFlight a' (proj (tr.take j)) :=
    fun j e => seqInFlight_same a a' (same_take h j) e
  have hl : ∀ j, connectionLive a (tr.take j) reopened = connectionLive a' (tr.take j) reopened :=
    fun j => connectionLive_same a a' (same_take h j) reopened
  have hp : ∀ j, phase a (proj (tr.take j)) = phase a' (proj (tr.take j)) :=
    fun j => phase_same a a' (same_take h j)
  have hq : ∀ j, queued a (tr.take j) = queued a' (tr.take j) :=
    fun j => queued_same a a' (same_take h j)
  have he := TcpLayerTopAgreedSameRttRules.take_earliestRtoPosition a a' h
  have hth : ∀ j y, thresholds cfg a (tr.take j) y = thresholds cfg a' (tr.take j) y :=
    fun j y => thresholds_same cfg a a' (same_take h j) y
  have hre : ∀ j y now th, reached a (tr.take j) y now th = reached a' (tr.take j) y now th :=
    fun j y now th => reached_same a a' (same_take h j) y now th
  have hpa : ∀ j, probesAnswered a (proj (tr.take j)) = probesAnswered a' (proj (tr.take j)) :=
    fun j => probesAnswered_same a a' (same_take h j)
  have hle : ∀ j, lossEpisode a (tr.take j) = lossEpisode a' (tr.take j) :=
    fun j => lossEpisode_same a a' (same_take h j)
  have hf : ∀ j, flightSize a (proj (tr.take j)) = flightSize a' (proj (tr.take j)) :=
    fun j => flightSize_same a a' (same_take h j)
  have hc : ∀ j y, sendCount a (proj (tr.take j)) y = sendCount a' (proj (tr.take j)) y :=
    fun j y => sendCount_same a a' (same_take h j) y
  have hss : ∀ j (g : Segment), streamSend a (proj (tr.take j)) g = streamSend a' (proj (tr.take j)) g :=
    fun j g => streamSend_same a a' (same_take h j) g
  have hso : ∀ j i (s : Tx), sentOnce a (tr.take j) i s = sentOnce a' (tr.take j) i s :=
    fun j i s => sentOnce_same a a' (same_take h j) i s
  have hst : ∀ j, sndState a (proj (tr.take j)) = sndState a' (proj (tr.take j)) :=
    fun j => sndState_agreed_same a a' _ (same_take h j)
  have hu : ∀ j t, userTimeoutExpiredAt a (tr.take j) t = userTimeoutExpiredAt a' (tr.take j) t :=
    fun j t => userTimeoutExpiredAt_same a a' (same_take h j) t
  refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hproc
    have h1 := same_take h i
    simpa only [TcpLayerTopDataAgreedIndep.phase_agreed_indep a a', peerFinSeq_same a a' h1,
      rxUrgentOffset_same a a' h1, rcvUpOffset_same a a' h1] using c3 i x m hi hproc
  · simpa only [hs] using c4
  · simpa only [hl, hp, hq] using c5
  · simpa only [he, hth, hre, hpa,
      TcpLayerTopAgreedSameRttRules.take_r2ReachedAtTimeout a a' h] using c6
  · simpa only [TcpLayerTopAgreedSameRttRules.take_windowProbesReached a a' h,
      TcpLayerTopAgreedSameRttRules.take_windowProbesAnswered a a' h,
      TcpLayerTopAgreedSameUserTimers.probeTimedOut_same a a' h] using cw
  · simpa only [hle, hf] using c7
  · intro i x m hi hrep
    exact c8 i x m hi (by rwa [repairs_same a a' (same_take_received h hi)])
  · simpa only [hle, hc, hf] using c9
  · unfold PendingRttSamplesOkWith at c10 ⊢
    simpa only [hss, hso, hst,
      TcpLayerTopAgreedSameRttRules.rttSamplingPossible_same a a' h] using c10
  · simpa only [hu] using c11
  · simpa only [hu] using c12

end TcpLayerTopAgreedSameUserRules
