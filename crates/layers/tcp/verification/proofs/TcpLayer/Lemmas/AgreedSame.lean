import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.AgreedSame.Cong.Rules
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.Event.Trace
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.Rtt.Rules
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Rules

/-! # Every endpoint rule under two `Agreed` values that read the log the same

A crossed handshake can fix Timestamps or window scaling only with the peer's
`<SYN,ACK>`, after the peer's `<SYN>` was processed (RFC 7323 sections 2.2 and
3.2). From then on the connection's log is read under the value the
`<SYN,ACK>` completes. A log that is correct under `a` is correct under `a'`
where the two read it the same (`TcpLayerTopAgreedSameBase.Same`) and every
prefix allows `a'` (`AgreedOk`):

* `endpointTraceUntimed_agreed_same`;
* `noPendingEndpointObligations_agreed_same`.

The rule groups are proved in `TcpLayerTopAgreedSameEventTrace` (the
per-event rules and `ValidTraceUntimed`), `...RttRules` (RTT, RTO,
retransmission, keep-alive and user timeout), `...CongRules` (congestion, ECN,
loss) and `...UserRules` (user calls, data, reports and
`NoPendingEndpointObligations`).
-/

open TcpProtoSpec
open TcpLayerTopAgreedSameBase
open TcpLayerTopAgreedSameEventCommon
open TcpLayerTopAgreedSameEventTrace
open TcpLayerTopAgreedSameRttRules
open TcpLayerTopAgreedSameCongRules
open TcpLayerTopAgreedSameUserRules

set_option autoImplicit false

namespace TcpLayerTopAgreedSame

variable {Message : Type}

variable {a a' : Agreed}

theorem endpointTraceUntimed_agreed_same {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : Same a a' (proj tr))
    (hag : ∀ pe ∈ withPrefix (proj tr),
      AgreedOk net.version (cfgOf secret).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (H : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hclk : a'.tsOk = true →
      (txs (proj tr)).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent (proj tr)) mslMs) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' tr reopened staleOffer handedOff cookie := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44⟩ := H
  obtain ⟨c15, c16, c17, c18, c19, c20, c30, c41⟩ :=
    congRules_agreed (cfgOf secret) net cfg.rto a a' h ⟨h15, h16, h17, h18, h19, h20, h30, h41⟩
  have hpath : IcmpPathMtuOk (cfgOf secret) a' tr := by
    refine ⟨fun i t e found => ?_, h28.2.2⟩
    have hn := TcpLayerTopAgreedSameRttFns.same_take h i
    have feedback (limit : Nat) : e.pathMtuFeedback a (proj (tr.take i)) limit =
        e.pathMtuFeedback a' (proj (tr.take i)) limit := by
      simp only [IcmpError.pathMtuFeedback, TcpLayerTopAgreedSameUserCommon.seqInFlight_same a a' hn,
        tsOkNow_same a a' hn, sendMssNow_same .v4 a a' hn]
    simpa only [feedback] using h28.2.1 i t e found
  refine ⟨h1, h2, h3, h4,
    validTraceUntimed_agreed cfgOf secret net tolPpm a a' h hag h5 hclk,
    rttClearOk_agreed_same a a' cfg.rto h h6,
    ⟨retransmitTimingOk_agreed_same a a' cfg.rto h h7.1, timerExpiryOk_agreed_same a a' cfg.rto h h7.2⟩,
    timeoutResendOk_agreed_same a a' h h8,
    rttSamplesOk_agreed_same a a' h h9,
    rttPerRttOk_agreed_same a a' h h10,
    r1Ok_agreed_same a a' cfg h h11,
    r2Ok_agreed_same a a' cfg h h12,
    timeoutCloseOk_agreed_same a a' cfg h h13,
    keepAliveOk_agreed_same a a' cfg h h14,
    c15, c16, c17, c18, c19, c20, closeReportOk_same a a' h h21,
    urgentReportOk_same a a' h h22,
    sendUrgentOk_same a a' h h23,
    windowUpdateBackedOk_same a a' h h24,
    userCallsStateOk_same a a' reopened h h25,
    h26,
    pushOk_same cfg a a' h h27,
    ⟨icmpOk_same cfg a a' h h28.1, hpath⟩,
    h29, c30, h31, h32,
    sendDataOk_same a a' h h33,
    h34,
    finAfterCloseOk_same a a' h h35,
    h36,
    receiveDataOk_same a a' h h37,
    abortCloseOk_same net a a' h h38,
    refusedOk_same net a a' reopened h h39,
    closeCallOk_same a a' reopened h h40,
    c41,
    synRequiresOpenOk_same a a' reopened h h42,
    userTimeoutOk_agreed_same a a' h h43,
    ⟨reportSoundOk_same cfg a a' h h44.1, ?_, ?_, ?_, ?_⟩⟩
  · constructor
    · intro j x m hj hsa hpass s hs
      simpa only [passiveSynOffer, tsOfferSetting] using h44.2.1.1 j x m hj hsa hpass s hs
    · intro i x m hi phaseOrTimeWait
      have same := TcpLayerTopAgreedSameRttFns.same_take h i
      have before := h44.2.1.2 i x m hi
        (by rw [timeWait_agreed a a' same, phase_agreed a a' same]; exact phaseOrTimeWait)
      have drop : isTwSynDrop a (proj (tr.take i)) x = isTwSynDrop a' (proj (tr.take i)) x := by
        unfold isTwSynDrop
        rw [timeWait_agreed a a' same]
      simpa only [drop, tsOfferSetting] using before
  · have phases (i : Nat) : phase a (proj (tr.take i)) = phase a' (proj (tr.take i)) :=
      phase_agreed a a' (TcpLayerTopAgreedSameRttFns.same_take h i)
    have relisten (i : Nat) : relistens a (proj (tr.take i)) = relistens a' (proj (tr.take i)) := by
      unfold relistens
      rw [phases i]
    have paced (i : Nat) (t : Nat) :
        invalidAckPaced (cfgOf secret) a (proj (tr.take i)) t =
          invalidAckPaced (cfgOf secret) a' (proj (tr.take i)) t :=
      invalidAckPaced_agreed (cfgOf secret) a a' (TcpLayerTopAgreedSameRttFns.same_take h i) t
    simpa only [ChallengeThrottleOk, challengeAnswered, phases, relisten, paced] using h44.2.2.1
  · intro ordinary ck fresh pe member
    obtain ⟨pre, entry⟩ := pe
    have hn := TcpLayerTopAgreedSameRttFns.same_pe1 h member
    have was := h44.2.2.2.1 ordinary ck fresh (pre, entry) member
    cases entry <;> first | trivial |
      simpa only [IsnFormulaOk, sndState_agreed_same a a' _ hn] using was
  · refine h44.2.2.2.2.of_same_reads (fun n => finWait2_agreed a a'
      (TcpLayerTopAgreedSameRttFns.same_take h n)) ?_
    intro k j
    unfold rtoAtReaction
    have hp := TcpLayerTopAgreedSameRttFns.same_take h k
    rw [TcpLayerTopAgreedSameRttFns.rtoAfter_same (a := a) (a' := a') cfg.rto
      (TcpLayerTopAgreedSameRttFns.same_take hp _)]

theorem noPendingEndpointObligations_agreed_same {cookie : Bool}(cfg : EndpointConfig) (a a' : Agreed)
    {tr : List (Entry Message)} (reopened : Bool) (h : Same a a' (proj tr))
    (H : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a' tr reopened (cookie := cookie) :=
  noPendingEndpointObligations_same cfg a a' reopened h H

end TcpLayerTopAgreedSame
