import RfcFormTcpReading
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # Phase 1 (`Handshake`), SYN-SENT: `EventOk` and `ValidTraceUntimed` before a segment is processed

An active OPEN starts its log before any peer SYN, with a placeholder
`Agreed`; when the peer's SYN is processed (RFC 9293 §3.10.7.3) the log is
read with the values that exchange fixes (RFC 9293 §3.7.1, RFC 7323 §2.2,
§3.2). This module shows the log read so far stays correct under the new
values: every per-entry rule (`EventOk`), the ACK count (`AckCountOk`,
RFC 5681 §4.2) and so the untimed log rules (`ValidTraceUntimed`) hold for
any `Agreed` once they hold for one, as long as no received segment of the
log was processed (`NoProc`).

Before the peer's SYN is processed the timestamp state is unset, nothing is
synchronized, the send MSS is the default (RFC 9293 §3.7.1, MUST-15), the
window shifts are zero (RFC 7323 §2.2) and Snd.TS.OK is off (RFC 7323 §3.2),
so no rule reads a negotiated value; the path MTU rule, which applies only
once timestamps are in use (RFC 7323 §5.7), holds for every `Agreed`.

* Received segments: `rxEffect`, `InvalidateOk`, `ReceiveQueueOk`, `RttmOk`,
  `SyncedActionOk`, `rstEchoAccepted`, `rfc6191Honor`, `ActionOk`, `RecvOk`.
* Sent segments: `ReplyOk`, `DataWindowOk`, `SendSequenceOk`, `SendRules`,
  `PathMtuSendOk`, `SendOk`.
* The log: `CloseOk`, `EventOk`, `AckCountOk`, `ValidTraceUntimed`.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedEventTrace

/-! ## Received segments -/

theorem rxEffect_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (c : Option TsConn)
    (x : Rx) : rxEffect a c p x = rxEffect a' c p x := by
  unfold rxEffect; simp [peerSyn_none_of_noProc h]

theorem invalidateOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    InvalidateOk a p x = InvalidateOk a' p x := by
  unfold InvalidateOk; rw [tsState_none a p h, tsState_none a' p h]

theorem receiveQueueOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) {x : Rx}
    (hx : x.d.action ≠ .process) : ReceiveQueueOk a p x = ReceiveQueueOk a' p x := by
  unfold ReceiveQueueOk
  rw [receiveArrival_of_ne a p _ hx, receiveArrival_of_ne a' p _ hx,
    receiveState_none_of_noProc a p h, receiveState_none_of_noProc a' p h]

theorem rttmOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Rx} (hx : NoProc (p ++ [.received x])) :
    RttmOk net cfg a p x = RttmOk net cfg a' p x := by
  have h := noProc_append_left hx
  unfold RttmOk
  simp only [tsOkNow_agreed a a' hx, sndState_agreed_noProc a a' p h,
    sndState_agreed_noProc a a' _ hx]

theorem rstEchoAccepted_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) : rstEchoAccepted cfg a p x = rstEchoAccepted cfg a' p x := by
  unfold rstEchoAccepted
  simp only [phase_agreed a a' h, tsOkNow_agreed a a' h]

theorem rfc6191Honor_agreed (tsForNew : Bool) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (s : Segment) : rfc6191Honor tsForNew a p s = rfc6191Honor tsForNew a' p s := by
  unfold rfc6191Honor
  simp only [peerFinSeq_none a h, peerFinSeq_none a' h, tsOkNow_agreed a a' h,
    lastTsVal_none a h, lastTsVal_none a' h]

theorem invalidAckPaceEligible_false_of_noProc (cfg : LocalConfig) (a : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) : invalidAckPaceEligible cfg a p x = false := by
  unfold invalidAckPaceEligible
  have hph : phase a p = .start ∨ phase a p = .synSent := by
    unfold phase established
    rw [peerSyn_none_of_noProc h]
    cases (ourSyns p).isEmpty <;> simp
  rcases hph with hph | hph <;> simp [hph]

theorem invalidAckAt_none_of_noProc (cfg : LocalConfig) (a : Agreed) {p : List Event}
    (h : NoProc p) : invalidAckAt cfg a p = none := by
  unfold invalidAckAt
  cases cfg.invalidAckPaceMs with
  | none => rfl
  | some pace =>
    calc
      _ = (withPrefix p).foldl (fun (stamp : Option Nat) _ => stamp) none := by
        refine foldl_withPrefix_congr h ?_ _
        intro stamp ⟨prior, event⟩ noProcess
        cases event with
        | received x =>
          simp [invalidAckAtStep, invalidAckPaceEligible_false_of_noProc cfg a (noProc_append_left noProcess)]
        | _ => rfl
      _ = none := by simp

theorem invalidAckPaced_false_of_noProc (cfg : LocalConfig) (a : Agreed) {p : List Event}
    (h : NoProc p) (t : Nat) : invalidAckPaced cfg a p t = false := by
  unfold invalidAckPaced
  rw [invalidAckAt_none_of_noProc cfg a h]
  cases cfg.invalidAckPaceMs <;> rfl

theorem invalidAckPaced_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (t : Nat) : invalidAckPaced cfg a p t = invalidAckPaced cfg a' p t := by
  rw [invalidAckPaced_false_of_noProc cfg a h, invalidAckPaced_false_of_noProc cfg a' h]

theorem syncedActionOk_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) (act : RxAction) :
    SyncedActionOk cfg a p x act = SyncedActionOk cfg a' p x act := by
  unfold SyncedActionOk
  simp only [sndState_agreed_noProc a a' p h, phase_agreed a a' h,
    TcpLayerTopDataAgreedIndep.passiveSynRetry_agreed_indep a a' p x,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p,
    effectiveRcvWnd_agreed a a' h, synInWindow_agreed a a' h,
    ackReach_agreed_noProc cfg a a' h, ackCheckUna_agreed_noProc cfg a a' h, invalidAckPaced_agreed cfg a a' h]

theorem actionOk_agreed {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) : ActionOk net cfg a p x = ActionOk net cfg a' p x := by
  unfold ActionOk
  simp only [sndState_agreed_noProc a a' p h, phase_agreed a a' h,
    TcpLayerTopDataAgreedIndep.passiveSynRetry_agreed_indep a a' p x,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p, rstEchoAccepted_agreed cfg a a' h, timeWait_false a h, timeWait_false a' h,
    peerFinSeq_none a h, peerFinSeq_none a' h, rfc6191Honor_agreed _ a a' h,
    syncedActionOk_agreed cfg a a' h, invalidAckPaced_agreed cfg a a' h,
    Bool.false_eq_true, false_and, false_or]

/-- `RecvOk` of a segment that is not processed, after a log where no
received segment was processed, does not depend on `Agreed`. -/
theorem recvOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Rx} (hx : NoProc (p ++ [.received x])) :
    RecvOk net cfg a p x = RecvOk net cfg a' p x := by
  have h := noProc_append_left hx
  have hne := noProc_snoc_received hx
  unfold RecvOk
  simp only [synced_false a h, synced_false a' h, tsOkNow_agreed a a' h,
    tsState_none a p h, tsState_none a' p h, rxEffect_agreed a a' h,
    missingTs_false a h, missingTs_false a' h, invalidateOk_agreed a a' h,
    receiveQueueOk_agreed a a' h hne, rttmOk_agreed net cfg a a' hx,
    actionOk_agreed cfg a a' h, sentAcks_agreed a a' h, rcvShiftNow_agreed a a' h,
    rcvNxtOk_true a h, rcvNxtOk_true a' h]

/-! ## Sent segments -/

theorem replyOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment)
    (r : Reply) : ReplyOk a p s r = ReplyOk a' p s r := by
  cases r <;> simp only [ReplyOk, phase_agreed a a' h, sndState_agreed_noProc a a' p h, rcvNxtOk_true a h,
    rcvNxtOk_true a' h]

theorem finSends_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    finSends a p = finSends a' p := by
  unfold finSends
  refine List.filterMap_congr fun pe hpe => ?_
  simp only [peerAckWindow_agreed a a' (noProc_append_left (noProc_of_mem_withPrefix h hpe))]

theorem dataWindowOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    DataWindowOk a p s = DataWindowOk a' p s := by
  unfold DataWindowOk FinWindowOk
  simp only [finSends_agreed a a' h, sndState_agreed_noProc a a' p h, peerAckWindow_agreed a a' h,
    sentBefore_agreed a a' h, origInWindow_agreed a a' h, sendCount_agreed a a' h,
    sndShiftNow_agreed a a' h]

theorem sendSequenceOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    SendSequenceOk a p s = SendSequenceOk a' p s := by
  unfold SendSequenceOk
  simp only [sndState_agreed_noProc a a' p h, sentOctets_agreed a a' h]

theorem maxOfferedEdge_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    maxOfferedEdge a p = maxOfferedEdge a' p := by
  unfold maxOfferedEdge
  refine foldl_withPrefix_congr h (fun e pe hpe => ?_) none
  have h1 := noProc_append_left hpe
  simp only [offeredEdge, sndState_agreed_noProc a a' pe.1 h1, sndShiftNow_agreed a a' h1]

theorem offeredEdgeOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    OfferedEdgeOk a p s = OfferedEdgeOk a' p s := by
  unfold OfferedEdgeOk adoptedZero effectiveWindow
  simp only [sndState_agreed_noProc a a' p h, maxOfferedEdge_agreed a a' h, peerAckWindow_agreed a a' h,
    finSends_agreed a a' h]

theorem emptySeq_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) :
    emptySeq a p = emptySeq a' p := by
  unfold emptySeq adoptedZero effectiveWindow
  simp only [sndState_agreed_noProc a a' p h, peerAckWindow_agreed a a' h]

theorem sendRules_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Tx) : SendRules net cfg a p x = SendRules net cfg a' p x := by
  unfold SendRules
  simp only [Replies.retryAckForm_of_no_received (receiveState_none_of_noProc _ p h),
    sndState_agreed_noProc a a' p h, isProbe_agreed a a' h, emptySeq_agreed a a' h,
    sendSequenceOk_agreed a a' h, owedReplies_agreed a a' h, replyOk_agreed a a' h,
    abortMayRst_false a h, abortMayRst_false a' h, phase_agreed a a' h,
    synced_false a h, synced_false a' h, rcvNxtOk_true a h, rcvNxtOk_true a' h,
    rcvShiftNow_agreed a a' h, tsOkNow_agreed a a' h, tsState_none a p h, tsState_none a' p h,
    established_false a h, established_false a' h, sackTrigger_agreed a a' h,
    sackPriorQueued_agreed_fun a a' h, receiveState_none_of_noProc a p h,
    receiveState_none_of_noProc a' p h, dataWindowOk_agreed a a' h, sentBefore_agreed a a' h,
    cwrPending_agreed a a' h, newData_agreed a a' h, offeredEdgeOk_agreed a a' h]

/-- The path MTU rule (RFC 7323 §5.7) applies once timestamps are in use,
which they are not before the peer's SYN is processed. -/
theorem pathMtuSendOk_noProc (cfg : LocalConfig) (a : Agreed) {p : List Event} {x : Tx}
    (hx : NoProc (p ++ [.sent x])) : PathMtuSendOk cfg a p x := by
  intro _ hts
  rw [tsOkNow_noProc a hx] at hts
  cases hts

/-- `SendOk` after a log where no received segment was processed does not
depend on `Agreed`. -/
theorem sendOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    {x : Tx} (hx : NoProc (p ++ [.sent x])) (hs : SendOk net cfg a p x) :
    SendOk net cfg a' p x := by
  have h := noProc_append_left hx
  obtain ⟨henc, hrules, _, h1, h2, hsize⟩ := hs
  refine ⟨henc, (sendRules_agreed net cfg a a' h x) ▸ hrules, pathMtuSendOk_noProc (cfg.pathVersion net.version) a' hx,
    h1, h2, ?_⟩
  rw [← sendMssNow_noProc net.version a a' h]
  exact hsize

/-! ## The log -/

theorem closeOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (t : Nat)
    (c : CloseCause) : CloseOk a p t c = CloseOk a' p t c := by
  cases c <;> simp only [CloseOk, abortMayRst_false a h, abortMayRst_false a' h,
    pendingAbort_agreed a a' h, timeWait_false a h, timeWait_false a' h,
    lastAck_false a h, lastAck_false a' h, ourFinAcked_agreed a a' h,
    twAnchor_agreed a a' h, phase_agreed a a' h, finWait2_agreed a a' h,
    TcpLayerTopDataAgreedIndep.relistens_agreed_indep a a' p]

/-- One entry's rules, read with any `Agreed`, when no received segment up to
and including it was processed. -/
theorem eventOk_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed)
    {pe : List Event × Event} (hpe : NoProc (pe.1 ++ [pe.2])) (hok : EventOk net cfg a pe) :
    EventOk net cfg a' pe := by
  obtain ⟨p, e⟩ := pe
  dsimp only at hpe hok ⊢
  have h := noProc_append_left hpe
  obtain ⟨_, hend, hawait, hpend, hlast, htw, hev⟩ := hok
  refine ⟨agreedOk_noProc net.version cfg.rcvShiftWanted a' hpe, hend, hawait, ?_, ?_, ?_, ?_⟩
  · rw [← pendingAbort_agreed a a' h]; exact hpend
  · rw [lastAck_false a' h]; intro hf; cases hf
  · rw [timeWait_false a' h]; intro hf; cases hf
  · cases e with
    | sent x => exact sendOk_agreed net cfg a a' hpe hev
    | received x => exact cast (recvOk_agreed net cfg a a' hpe) hev
    | cwndReduced _ => exact hev
    | closeRequested _ => exact hev
    | pathMtuReduced _ _ => exact hev
    | pathMtuConfirmed _ _ => exact hev
    | pathProbeRequested _ seq n =>
      obtain ⟨h1, h2, h3, h4⟩ := hev
      exact ⟨by rw [← sndState_agreed_noProc a a' p h]; exact h1, h2, h3, h4⟩
    | closed t c => exact cast (closeOk_agreed a a' h t c) hev

/-- RFC 5681 §4.2's ACK count, read with any `Agreed`, on a log where no
received segment was processed. -/
theorem ackCountOk_agreed (a a' : Agreed) {tr : List Event} (h : NoProc tr)
    (hok : AckCountOk a tr) : AckCountOk a' tr := by
  obtain ⟨h1, h2⟩ := hok
  refine ⟨fun n => ?_, fun pe hm => ?_⟩
  · rw [← acksSpent_agreed a a' (noProc_take h n)]; exact h1 n
  · have hp := noProc_fst_of_mem_withPrefix h hm
    have h2' := h2 pe hm
    obtain ⟨p, e⟩ := pe
    cases e with
    | sent t =>
      simp only [bareAck_agreed a a' hp, windowUpdate_agreed a a' hp,
        ackAllowance_agreed a a' hp] at h2'
      exact h2'
    | _ => trivial

/-- The untimed log rules (`ValidTraceUntimed`) of a log where no received
segment was processed hold for any `Agreed` once they hold for one. -/
theorem validTraceUntimed_agreed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (a a' : Agreed) {tr : List Event}
    (h : NoProc tr) (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    (hclk : a'.tsOk = true →
      (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent tr) mslMs) :
    ValidTraceUntimed cfgOf secret net tolPpm a' tr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := hv
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, hclk, h9, ackCountOk_agreed a a' h h10,
    fun pe hm => eventOk_agreed net (cfgOf secret) a a' (noProc_of_mem_withPrefix h hm) (h11 pe hm)⟩
  intro cap hcap
  rw [← sndState_agreed_noProc a a' tr h]
  exact h4 cap hcap

/-- RFC 7323 section 5.4's clock clause for a log that sends no octet, read with any
`Agreed`, for the stack's 1 ms clock (`{ ticks := id, offset := 0 }`, `tolPpm = 0`). -/
theorem tsClockClause_of_bytes_zero {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (a' : Agreed) (tr : List Event)
    (hc : (cfgOf secret).clock = { ticks := id, offset := 0 })
    (hz : ∀ t, bytesSent tr t = 0) :
    a'.tsOk = true →
      (txs tr).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock 0 (bytesSent tr) mslMs := by
  intro _ _
  rw [hc]
  refine ⟨⟨by omega, 1, 1, by omega, by omega, by omega, by omega, fun t₁ t₂ _ => ?_⟩,
    fun _ _ h => h, fun t₁ t₂ h => ⟨by dsimp only [id]; omega, by dsimp only [id]; omega⟩,
    by rw [hz]; omega, fun t₁ t₂ _ => by rw [hz, hz]; omega,
    fun t₁ t₂ _ h2 => by unfold mslMs at h2; dsimp only [id]; omega⟩
  dsimp only [id]
  omega

end TcpLayerTopHandshakeSynSentAgreedEventTrace
