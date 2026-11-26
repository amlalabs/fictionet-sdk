import TcpLayerTopHandshakeSynSentAgreedEventTrace
import TcpLayerTopHandshakeSynSentAgreedRttRules
import TcpLayerTopHandshakeSynSentAgreedCongRules
import TcpLayerTopHandshakeSynSentAgreedUserRules
import TcpLayerTopHandshakeSynSentOwed
import TcpProtoSpec.Progress

/-! # SYN-SENT: the `Agreed` values are free until the peer's SYN is processed

An active OPEN starts its log with one `Agreed` value, but the values the
connection really runs with (SendMSS, the window shifts, timestamps) are fixed
by the peer's `<SYN,ACK>` or crossing `<SYN>` (RFC 9293 section 3.10.7.3,
RFC 7323 sections 2.2 and 3.2). Until a received segment is processed, no rule
of the endpoint log depends on the `Agreed` value it is read with, so a log
that is correct under one `Agreed` is correct under every other:

* `endpointTraceUntimed_agreed_noProc` and
  `noPendingEndpointObligations_agreed_noProc`: from `NoProc (proj tr)`;
* `noProc_of_peerSyn_none`: a correct log with no peer SYN processed has no
  processed segment at all (in phases start and SYN-SENT only a SYN is
  processed);
* `endpointTraceUntimed_agreed_of_peerSyn_none`: the two together, from
  `peerSyn (proj tr) = none`.

The rule groups are proved in `TcpLayerTopHandshakeSynSentAgreedEventTrace`
(the per-event rules and `ValidTraceUntimed`), `...RttRules` (RTT, RTO,
retransmission, keep-alive and user timeout), `...CongRules` (congestion,
ECN, loss) and `...UserRules` (user calls, data, reports and
`NoPendingEndpointObligations`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakeSynSentAgreedEventTrace
open TcpLayerTopHandshakeSynSentAgreedRttRules
open TcpLayerTopHandshakeSynSentAgreedCongRules
open TcpLayerTopHandshakeSynSentAgreedUserRules

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentAgreed

variable {Message : Type}

theorem endpointTraceUntimed_agreed_noProc {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (h : NoProc (proj tr))
    (H : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' tr reopened := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44⟩ := H
  obtain ⟨c15, c16, c17, c18, c19, c20, c30, c41⟩ :=
    congRules_agreed net cfg.rto a a' h ⟨h15, h16, h17, h18, h19, h20, h30, h41⟩
  refine ⟨h1, h2, h3, h4,
    validTraceUntimed_agreed cfgOf secret net tolPpm a a' h h5,
    rttClearOk_agreed_noProc a a' cfg.rto h h6,
    retransmitTimingOk_agreed_noProc a a' cfg.rto h h7,
    timeoutResendOk_agreed_noProc a a' h h8,
    rttSamplesOk_agreed_noProc a a' h h9,
    rttPerRttOk_agreed_noProc a a' h h10,
    r1Ok_agreed_noProc a a' cfg h h11,
    r2Ok_agreed_noProc a a' cfg h h12,
    timeoutCloseOk_agreed_noProc a a' cfg h h13,
    keepAliveOk_agreed_noProc a a' cfg h h14,
    c15, c16, c17, c18, c19, c20, closeReportOk_noProc a a' h h21,
    urgentReportOk_noProc a a' h h22,
    sendUrgentOk_noProc a a' h h23,
    windowUpdateBackedOk_noProc a a' h h24,
    userCallsStateOk_noProc a a' reopened h h25,
    h26,
    pushOk_noProc cfg a a' h h27,
    icmpOk_noProc cfg a a' h h28,
    h29, c30, h31, h32,
    sendDataOk_noProc a a' h h33,
    h34,
    finAfterCloseOk_noProc a a' h h35,
    h36,
    receiveDataOk_noProc a a' h h37,
    abortCloseOk_noProc net a a' h h38,
    refusedOk_noProc net a a' reopened h h39,
    closeCallOk_noProc a a' reopened h h40,
    c41,
    synRequiresOpenOk_noProc a a' reopened h h42,
    userTimeoutOk_agreed_noProc a a' h h43,
    ⟨reportSoundOk_noProc cfg a a' h h44.1, ?_, ?_⟩⟩
  · intro j x m _ _ _ s hs
    have hp := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take h j
    have hnone : peerInitialSyn (proj (tr.take j)) = none := by
      unfold peerInitialSyn
      suffices hfind : ((rxs (proj (tr.take j))).find?
          (fun r => r.seg.isInitialSyn && r.d.action == .process)) = none by
        rw [hfind]
        rfl
      rw [List.find?_eq_none]
      intro r hr hsyn
      simp only [Bool.and_eq_true, beq_iff_eq] at hsyn
      exact hp r hr hsyn.2
    rw [hnone] at hs
    cases hs
  · intro i x m _ htw
    rw [timeWait_false a' (TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take h i)] at htw
    cases htw

theorem noPendingEndpointObligations_agreed_noProc (cfg : EndpointConfig) (a a' : Agreed)
    {tr : List (Entry Message)} (reopened : Bool) (h : NoProc (proj tr))
    (H : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a' tr reopened :=
  noPendingEndpointObligations_noProc cfg a a' reopened h H

/-- A log whose every event is allowed and in which no peer SYN was processed has
no processed segment: before the peer's SYN only a SYN is processed
(RFC 9293 section 3.10.7.3), and a processed SYN is the peer's SYN. -/
theorem noProc_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List Event} (hev : ∀ pe ∈ withPrefix tr, EventOk net cfg a pe)
    (hps : peerSyn tr = none) : NoProc tr := by
  induction tr using List.reverseRecOn with
  | nil => intro r hr; simp [rxs] at hr
  | append_singleton p e ih =>
    rw [TcpProtoSpec.Progress.withPrefix_append] at hev
    have hp : NoProc p :=
      ih (fun pe hm => hev pe (List.mem_append_left _ hm))
        (TcpLayerTopHandshakeSynSentOwed.peerSyn_none_of_snoc hps)
    refine noProc_snoc_of_ne hp ?_
    rintro x rfl hproc
    have hok := hev (p, .received x) (List.mem_append_right _ (List.mem_singleton_self _))
    have hrecv : RecvOk net cfg a p x := hok.2.2.2.2.2.2
    rcases TcpLayerTopHandshakeSynSentOwed.action_of_peerSyn_none hrecv
        (TcpLayerTopHandshakeSynSentOwed.peerSyn_none_of_snoc hps) with h0 | h0 | h0 | ⟨-, hsyn⟩
    · rw [hproc] at h0; cases h0
    · rw [hproc] at h0; cases h0
    · rw [hproc] at h0; cases h0
    · have := TcpLayerTopHandshakeSynSentOwed.peerSyn_snoc_received_none hps
      rw [hsyn, hproc] at this
      simp at this

theorem endpointTraceUntimed_agreed_of_peerSyn_none {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a a' : Agreed) {tr : List (Entry Message)} (reopened : Bool)
    (H : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (HN : NoPendingEndpointObligations cfg a tr reopened)
    (hps : peerSyn (proj tr) = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' tr reopened ∧
      NoPendingEndpointObligations cfg a' tr reopened := by
  have h : NoProc (proj tr) := noProc_of_peerSyn_none H.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hps
  exact ⟨endpointTraceUntimed_agreed_noProc cfgOf secret net tolPpm cfg a a' reopened h H,
    noPendingEndpointObligations_agreed_noProc cfg a a' reopened h HN⟩

end TcpLayerTopHandshakeSynSentAgreed
