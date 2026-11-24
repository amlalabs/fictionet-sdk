import TcpLayerTopHandshakeSynSentAgreedEventCommon

/-! # Phase 1 (`Handshake`), SYN-SENT: a received segment's rules before a segment is processed

`RecvOk` (the decision on an arriving segment, RFC 9293 §3.10.7, RFC 7323
§3.2, §5.3, §5.5, RFC 5961) reads the same for any two `Agreed` values after
a log where no received segment was processed, for a segment that is not
processed itself (`NoProc (p ++ [.received x])`). Before the peer's SYN is
processed the timestamp state is unset, nothing is synchronized and the
window shifts are zero (RFC 7323 §2.2, §3.2), so no rule reads a negotiated
value.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedEventRecv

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

theorem syncedActionOk_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) (act : RxAction) :
    SyncedActionOk cfg a p x act = SyncedActionOk cfg a' p x act := by
  unfold SyncedActionOk
  simp only [sndState_agreed_noProc a a' p h, phase_agreed a a' h,
    effectiveRcvWnd_agreed a a' h, synInWindow_agreed a a' h]

theorem rstEchoAccepted_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) : rstEchoAccepted cfg a p x = rstEchoAccepted cfg a' p x := by
  unfold rstEchoAccepted
  simp only [phase_agreed a a' h, tsOkNow_agreed a a' h]

theorem rfc6191Honor_agreed (tsForNew : Bool) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (s : Segment) : rfc6191Honor tsForNew a p s = rfc6191Honor tsForNew a' p s := by
  unfold rfc6191Honor
  simp only [peerFinSeq_none a h, peerFinSeq_none a' h, tsOkNow_agreed a a' h,
    lastTsVal_none a h, lastTsVal_none a' h]

theorem actionOk_agreed (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Rx) : ActionOk cfg a p x = ActionOk cfg a' p x := by
  unfold ActionOk
  simp only [sndState_agreed_noProc a a' p h, phase_agreed a a' h,
    rstEchoAccepted_agreed cfg a a' h, timeWait_false a h, timeWait_false a' h,
    peerFinSeq_none a h, peerFinSeq_none a' h, rfc6191Honor_agreed _ a a' h,
    syncedActionOk_agreed cfg a a' h]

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

end TcpLayerTopHandshakeSynSentAgreedEventRecv
