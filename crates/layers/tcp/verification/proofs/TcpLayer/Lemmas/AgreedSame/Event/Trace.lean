import RfcFormTcpReading
import TcpLayer.Lemmas.Data.AgreedIndep
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.User.Common

/-! # `EventOk` and `ValidTraceUntimed` under two `Agreed` values that read the log the same

A crossed handshake can fix Timestamps or window scaling only with the peer's
`<SYN,ACK>`, after the peer's `<SYN>` was processed (RFC 7323 sections 2.2 and
3.2), so the log read so far has to stay correct under the new value. Where
`a` and `a'` read the log the same (`TcpLayerTopAgreedSameBase.Same`), every
per-entry rule (`EventOk`) but `AgreedOk`, the ACK count (`AckCountOk`, RFC
5681 section 4.2) and so the untimed log rules (`ValidTraceUntimed`) hold for
`a'` once they hold for `a`; `AgreedOk` of `a'` at each prefix is a premise.

* Received segments: `rxEffect`, `InvalidateOk`, `ReceiveQueueOk`, `RttmOk`,
  `SyncedActionOk`, `rstEchoAccepted`, `rfc6191Honor`, `ActionOk`, `RecvOk`;
  `recvOk_agreed_of_noSample`: `RecvOk` of a segment with no RTT sample needs
  `Same` of the log before it only.
* Sent segments: `ReplyOk`, `DataWindowOk`, `SendSequenceOk`, `SendRules`,
  `PathMtuSendOk`, `SendOk`.
* The log: `CloseOk`, `EventOk`, `AckCountOk`, `ValidTraceUntimed`.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase TcpLayerTopAgreedSameEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameEventTrace

variable {a a' : Agreed}

/-! ## Received segments -/

theorem rxEffect_agreed (a a' : Agreed) {p : List Event} {x : Rx}
    (hx : Same a a' (p ++ [.received x])) (c : Option TsConn) :
    rxEffect a c p x = rxEffect a' c p x :=
  rxEffect_agreed_same a a' hx c

theorem invalidateOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    InvalidateOk a p x = InvalidateOk a' p x := by
  unfold InvalidateOk; simp only [tsState_agreed_same a a' p h, h.paws, tsOkNow_same a a' h]

theorem receiveQueueOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    ReceiveQueueOk a p x = ReceiveQueueOk a' p x := by
  unfold ReceiveQueueOk
  rw [receiveState_agreed_same a a' p h, receiveArrival_agreed a a' h]

theorem rttmOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Rx} (hx : Same a a' (p ++ [.received x])) :
    RttmOk net cfg a p x = RttmOk net cfg a' p x := by
  have h := same_append_left hx
  unfold RttmOk
  simp only [tsOkNow_agreed a a' hx, sndState_agreed_same a a' p h,
    sndState_agreed_same a a' _ hx]

/-- The ACK check's reach reads the send state, the phase and the octets acknowledged, which `a` and
`a'` read alike. -/
theorem ackReach_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) : ackReach cfg a p = ackReach cfg a' p := by
  unfold ackReach
  simp only [sndState_agreed_same a a' p h, phase_agreed a a' h,
    TcpLayerTopAgreedSameUserCommon.ackedStreamOffset_same a a' h]

/-- SND.UNA as the check reads it, likewise. -/
theorem ackCheckUna_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) : ackCheckUna cfg a p = ackCheckUna cfg a' p := by
  unfold ackCheckUna
  simp only [sndState_agreed_same a a' p h, phase_agreed a a' h]

theorem rstEchoAccepted_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (x : Rx) : rstEchoAccepted cfg a p x = rstEchoAccepted cfg a' p x := by
  unfold rstEchoAccepted
  simp only [phase_agreed a a' h, tsOkNow_agreed a a' h]

theorem rfc6191Honor_agreed (tsForNew : Bool) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (s : Segment) : rfc6191Honor tsForNew a p s = rfc6191Honor tsForNew a' p s := by
  unfold rfc6191Honor
  simp only [peerFinSeq_agreed a a' h, tsOkNow_agreed a a' h,
    lastTsVal_agreed a a' h]

theorem invalidAckPaceEligible_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (x : Rx) :
    invalidAckPaceEligible cfg a p x = invalidAckPaceEligible cfg a' p x := by
  unfold invalidAckPaceEligible
  simp only [phase_agreed a a' h, rstEchoAccepted_agreed cfg a a' h,
    effectiveRcvWnd_agreed a a' h, timeWait_agreed a a' h,
    TcpLayerTopDataAgreedIndep.passiveSynRetry_agreed_indep a a' p x,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p,
    rfc6191Honor_agreed _ a a' h, sndState_agreed_same a a' p h,
    ackReach_agreed cfg a a' h, ackCheckUna_agreed cfg a a' h]

theorem invalidAckAt_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) : invalidAckAt cfg a p = invalidAckAt cfg a' p := by
  unfold invalidAckAt
  cases cfg.invalidAckPaceMs with
  | none => rfl
  | some pace =>
    refine foldl_withPrefix_congr h ?_ _
    intro stamp ⟨prior, event⟩ same
    cases event with
    | received x =>
      simp only [invalidAckAtStep, invalidAckPaceEligible_agreed cfg a a' (same_append_left same)]
    | _ => rfl

theorem invalidAckPaced_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (t : Nat) : invalidAckPaced cfg a p t = invalidAckPaced cfg a' p t := by
  unfold invalidAckPaced
  rw [invalidAckAt_agreed cfg a a' h]

theorem syncedActionOk_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (x : Rx) (act : RxAction) :
    SyncedActionOk cfg a p x act = SyncedActionOk cfg a' p x act := by
  unfold SyncedActionOk
  simp only [sndState_agreed_same a a' p h, phase_agreed a a' h,
    TcpLayerTopDataAgreedIndep.passiveSynRetry_agreed_indep a a' p x,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p,
    effectiveRcvWnd_agreed a a' h, synInWindow_agreed a a' h,
    ackReach_agreed cfg a a' h, ackCheckUna_agreed cfg a a' h, invalidAckPaced_agreed cfg a a' h]

theorem actionOk_agreed {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (x : Rx) : ActionOk net cfg a p x = ActionOk net cfg a' p x := by
  unfold ActionOk
  simp only [sndState_agreed_same a a' p h, phase_agreed a a' h,
    TcpLayerTopDataAgreedIndep.passiveSynRetry_agreed_indep a a' p x,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p,
    rstEchoAccepted_agreed cfg a a' h, timeWait_agreed a a' h,
    peerFinSeq_agreed a a' h, rfc6191Honor_agreed _ a a' h,
    syncedActionOk_agreed cfg a a' h, invalidAckPaced_agreed cfg a a' h]

theorem rcvWndOffered_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (space : Nat) (next : UInt32)
    (wnd : Nat) : RcvWndOffered space a p next wnd = RcvWndOffered space a' p next wnd := by
  unfold RcvWndOffered; rw [sentAcks_agreed a a' h]

theorem rcvWndUnscaled_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (space wnd : Nat) :
    RcvWndUnscaled space a p wnd = RcvWndUnscaled space a' p wnd := by
  unfold RcvWndUnscaled; rw [TcpLayerTopAgreedSameUserCommon.peerOctets_same a a' h]

/-- `RecvOk` of a segment, after a log `a` and `a'` read the same with the
segment appended. -/
theorem recvOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Rx} (hx : Same a a' (p ++ [.received x])) :
    RecvOk net cfg a p x = RecvOk net cfg a' p x := by
  have h := same_append_left hx
  unfold RecvOk
  simp only [synced_agreed a a' h, tsOkNow_agreed a a' h,
    tsState_agreed_same a a' p h, rxEffect_agreed a a' hx,
    missingTs_agreed a a' h, invalidateOk_agreed a a' h,
    receiveQueueOk_agreed a a' h, rttmOk_agreed net cfg a a' hx,
    actionOk_agreed cfg a a' h, sentAcks_agreed a a' h, rcvNxtOk_agreed a a' h,
    rcvWndOffered_agreed a a' h, rcvWndUnscaled_agreed a a' h]

/-- The verdict a received segment gets reads the log before it only: under
`Same a a' p` it is the same, whatever the segment does to the timestamp
state. -/
theorem rxEffect_fst_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p)
    (c : Option TsConn) (x : Rx) : (rxEffect a c p x).1 = (rxEffect a' c p x).1 := by
  cases c with
  | none =>
    unfold rxEffect
    by_cases hc : (peerSyn p).isNone = true
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
  | some c => simp only [rxEffect, tsOkNow_agreed a a' h, h.paws]

/-- `RecvOk` of a segment with no RTT sample reads the `Agreed` value at the log
before it only (its verdict, the timestamp, window and action rules), so it
holds for `a'` once it holds for `a` and `a`, `a'` read that log the same,
even where the segment itself makes them differ. -/
theorem recvOk_agreed_of_noSample (net : Network) (cfg : LocalConfig) (a a' : Agreed)
    {p : List Event} {x : Rx} (h : Same a a' p) (hs : x.d.rttSampleTicks = none)
    (hok : RecvOk net cfg a p x) : RecvOk net cfg a' p x := by
  have hr : ∀ b : Agreed, RttmOk net cfg b p x := fun b => by unfold RttmOk; rw [hs]; trivial
  unfold RecvOk at hok ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11⟩ := hok
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, hr a', ?_, ?_, ?_, ?_⟩
  · rwa [← tsOkNow_agreed a a' h]
  · rwa [← tsState_agreed a a' h, ← rxEffect_fst_agreed a a' h, ← missingTs_agreed a a' h]
  · rwa [← invalidateOk_agreed a a' h]
  · rwa [← receiveQueueOk_agreed a a' h]
  · rwa [← actionOk_agreed cfg a a' h]
  · rwa [← synced_agreed a a' h]
  · rwa [← synced_agreed a a' h]
  · rwa [← synced_agreed a a' h, ← sentAcks_agreed a a' h, ← rcvNxtOk_agreed a a' h,
      ← rcvWndOffered_agreed a a' h, ← rcvWndUnscaled_agreed a a' h]

/-! ## Sent segments -/

theorem replyOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment)
    (r : Reply) : ReplyOk a p s r = ReplyOk a' p s r := by
  cases r <;> simp only [ReplyOk, phase_agreed a a' h, sndState_agreed_same a a' p h, rcvNxtOk_agreed a a' h]

theorem finSends_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    finSends a p = finSends a' p := by
  unfold finSends
  refine List.filterMap_congr fun pe hpe => ?_
  simp only [peerAckWindow_agreed a a' (same_fst_of_mem_withPrefix h hpe)]

theorem dataWindowOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    DataWindowOk a p s = DataWindowOk a' p s := by
  unfold DataWindowOk FinWindowOk
  simp only [finSends_agreed a a' h, sndState_agreed_same a a' p h, peerAckWindow_agreed a a' h,
    sentBefore_agreed a a' h, origInWindow_agreed a a' h, sendCount_agreed a a' h,
    sndShiftNow_agreed a a' h]

theorem sendSequenceOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    SendSequenceOk a p s = SendSequenceOk a' p s := by
  unfold SendSequenceOk
  simp only [sndState_agreed_same a a' p h, sentOctets_agreed a a' h]

theorem maxOfferedEdge_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    maxOfferedEdge a p = maxOfferedEdge a' p := by
  unfold maxOfferedEdge
  refine foldl_withPrefix_congr h (fun e pe hpe => ?_) none
  have h1 := same_append_left hpe
  simp only [offeredEdge, sndState_agreed_same a a' pe.1 h1, sndShiftNow_agreed a a' h1]

theorem offeredEdgeOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    OfferedEdgeOk a p s = OfferedEdgeOk a' p s := by
  unfold OfferedEdgeOk adoptedZero effectiveWindow
  simp only [sndState_agreed_same a a' p h, maxOfferedEdge_agreed a a' h, peerAckWindow_agreed a a' h,
    finSends_agreed a a' h]

theorem emptySeq_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    emptySeq a p = emptySeq a' p := by
  unfold emptySeq adoptedZero effectiveWindow
  simp only [sndState_agreed_same a a' p h, peerAckWindow_agreed a a' h]

theorem sendRules_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : Same a a' p) (x : Tx) : SendRules net cfg a p x = SendRules net cfg a' p x := by
  unfold SendRules
  simp only [retryAckForm_agreed a a' h, sndState_agreed_same a a' p h, isProbe_agreed a a' h, emptySeq_agreed a a' h,
    sendSequenceOk_agreed a a' h, owedReplies_agreed a a' h, replyOk_agreed a a' h,
    abortMayRst_agreed a a' h, phase_agreed a a' h,
    synced_agreed a a' h, rcvNxtOk_agreed a a' h,
    rcvShiftNow_agreed a a' h, tsOkNow_agreed a a' h, tsState_agreed_same a a' p h,
    established_agreed a a' h, sackTrigger_agreed a a' h,
    sackPriorQueued_agreed_fun a a' h, receiveState_agreed_same a a' p h, dataWindowOk_agreed a a' h, sentBefore_agreed a a' h,
    cwrPending_agreed a a' h, newData_agreed a a' h, offeredEdgeOk_agreed a a' h]

/-- The path MTU rule (RFC 7323 §5.7) reads the PAWS policy and whether
timestamps are in use. -/
theorem pathMtuSendOk_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event} {x : Tx}
    (hx : Same a a' (p ++ [.sent x])) : PathMtuSendOk cfg a p x = PathMtuSendOk cfg a' p x := by
  unfold PathMtuSendOk
  rw [hx.paws, tsOkNow_agreed a a' hx]

/-- `SendOk` after a log `a` and `a'` read the same with the segment
appended. -/
theorem sendOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Tx} (hx : Same a a' (p ++ [.sent x])) (hs : SendOk net cfg a p x) :
    SendOk net cfg a' p x := by
  have h := same_append_left hx
  obtain ⟨henc, hrules, hpm, h1, h2, hsize⟩ := hs
  refine ⟨henc, (sendRules_agreed net cfg a a' h x) ▸ hrules,
    (pathMtuSendOk_agreed (cfg.pathVersion net.version) a a' hx) ▸ hpm, h1, h2, ?_⟩
  rw [← sendMssNow_same net.version a a' h]
  exact hsize

/-! ## The log -/

theorem closeOk_agreed (a a' : Agreed) {p : List Event} (h : Same a a' p) (t : Nat)
    (c : CloseCause) : CloseOk a p t c = CloseOk a' p t c := by
  cases c <;> simp only [CloseOk, abortMayRst_agreed a a' h,
    pendingAbort_agreed a a' h, timeWait_agreed a a' h,
    lastAck_agreed a a' h, ourFinAcked_agreed a a' h,
    twAnchor_agreed a a' h, phase_agreed a a' h, finWait2_agreed a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p]

/-- One entry's rules, read with `a'`, when `a` and `a'` read the log up to and
including it the same and `a'` is allowed there (`AgreedOk`). -/
theorem eventOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed)
    {pe : List Event × Event} (hpe : Same a a' (pe.1 ++ [pe.2]))
    (hag : AgreedOk net.version cfg.rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hok : EventOk net cfg a pe) :
    EventOk net cfg a' pe := by
  obtain ⟨p, e⟩ := pe
  dsimp only at hpe hok ⊢
  have h := same_append_left hpe
  obtain ⟨_, hend, hawait, hpend, hlast, htw, hev⟩ := hok
  refine ⟨hag, hend, hawait, ?_, ?_, ?_, ?_⟩
  · rw [← pendingAbort_agreed a a' h]; exact hpend
  · rw [← lastAck_agreed a a' h, ← ourFinAcked_agreed a a' h]; exact hlast
  · rw [← timeWait_agreed a a' h, ← twAnchor_agreed a a' h]; exact htw
  · cases e with
    | sent x => exact sendOk_agreed net cfg a a' hpe hev
    | received x => exact cast (recvOk_agreed net cfg a a' hpe) hev
    | cwndReduced _ => exact hev
    | closeRequested _ => exact hev
    | pathMtuReduced _ _ => exact hev
    | pathMtuConfirmed _ _ => exact hev
    | pathProbeRequested _ seq n =>
      obtain ⟨h1, h2, h3, h4⟩ := hev
      exact ⟨by rw [← sndState_agreed_same a a' p h]; exact h1, h2, h3, h4⟩
    | closed t c => exact cast (closeOk_agreed a a' h t c) hev

/-- RFC 5681 §4.2's ACK count, read with `a'`, on a log `a` and `a'` read the
same. -/
theorem ackCountOk_agreed (a a' : Agreed) {tr : List Event} (h : Same a a' tr)
    (hok : AckCountOk a tr) : AckCountOk a' tr := by
  obtain ⟨h1, h2⟩ := hok
  refine ⟨fun n => ?_, fun pe hm => ?_⟩
  · rw [← acksSpent_agreed a a' (same_take h n)]; exact h1 n
  · have hp := same_fst_of_mem_withPrefix h hm
    have h2' := h2 pe hm
    obtain ⟨p, e⟩ := pe
    cases e with
    | sent t =>
      simp only [bareAck_agreed a a' hp, windowUpdate_agreed a a' hp,
        ackAllowance_agreed a a' hp] at h2'
      exact h2'
    | _ => trivial

/-- The untimed log rules (`ValidTraceUntimed`) of a log `a` and `a'` read the
same hold for `a'` once they hold for `a`, where every prefix allows `a'`. -/
theorem validTraceUntimed_agreed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (a a' : Agreed) {tr : List Event}
    (h : Same a a' tr)
    (hag : ∀ pe ∈ withPrefix tr,
      AgreedOk net.version (cfgOf secret).rcvShiftWanted (pe.1 ++ [pe.2]) a')
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    (hclk : a'.tsOk = true →
      (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent tr) mslMs) :
    ValidTraceUntimed cfgOf secret net tolPpm a' tr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := hv
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, hclk, h9, ackCountOk_agreed a a' h h10,
    fun pe hm => eventOk_agreed net (cfgOf secret) a a' (same_of_mem_withPrefix h hm) (hag pe hm)
      (h11 pe hm)⟩
  intro cap hcap
  rw [← sndState_agreed_same a a' tr h]
  exact h4 cap hcap

end TcpLayerTopAgreedSameEventTrace
