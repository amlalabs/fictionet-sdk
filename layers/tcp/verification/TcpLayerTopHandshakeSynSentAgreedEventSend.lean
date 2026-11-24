import TcpLayerTopHandshakeSynSentAgreedEventCommon

/-! # Phase 1 (`Handshake`), SYN-SENT: a sent segment's rules before a segment is processed

`SendOk` (the sending rules of RFC 9293 §3.1-§3.10, RFC 7323, RFC 2018,
RFC 3168 and the path MTU rule of RFC 7323 §5.7) reads the same for any two
`Agreed` values after a log where no received segment was processed. Before
the peer's SYN is processed the send MSS is the default (RFC 9293 §3.7.1,
MUST-15), the window shifts are zero (RFC 7323 §2.2) and Snd.TS.OK is off
(RFC 7323 §3.2), so no rule reads a negotiated value; the path MTU rule,
which applies only once timestamps are in use, holds for every `Agreed`.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedEventSend

theorem replyOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment)
    (r : Reply) : ReplyOk a p s r = ReplyOk a' p s r := by
  cases r <;> simp only [ReplyOk, sndState_agreed_noProc a a' p h, rcvNxtOk_true a h,
    rcvNxtOk_true a' h]

theorem dataWindowOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    DataWindowOk a p s = DataWindowOk a' p s := by
  unfold DataWindowOk
  simp only [sndState_agreed_noProc a a' p h, peerAckWindow_agreed a a' h,
    sentBefore_agreed a a' h, origInWindow_agreed a a' h, sendCount_agreed a a' h,
    sndShiftNow_agreed a a' h]

theorem sendSequenceOk_agreed (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    SendSequenceOk a p s = SendSequenceOk a' p s := by
  unfold SendSequenceOk
  simp only [sndState_agreed_noProc a a' p h, sentOctets_agreed a a' h]

theorem sendRules_agreed (net : Network) (cfg : LocalConfig) (a a' : Agreed) {p : List Event}
    (h : NoProc p) (x : Tx) : SendRules net cfg a p x = SendRules net cfg a' p x := by
  unfold SendRules
  simp only [sndState_agreed_noProc a a' p h, isProbe_agreed a a' h,
    sendSequenceOk_agreed a a' h, owedReplies_agreed a a' h, replyOk_agreed a a' h,
    abortMayRst_false a h, abortMayRst_false a' h, phase_agreed a a' h,
    synced_false a h, synced_false a' h, rcvNxtOk_true a h, rcvNxtOk_true a' h,
    rcvShiftNow_agreed a a' h, tsOkNow_agreed a a' h, tsState_none a p h, tsState_none a' p h,
    established_false a h, established_false a' h, sackTrigger_agreed a a' h,
    sackPriorQueued_agreed_fun a a' h, receiveState_none_of_noProc a p h,
    receiveState_none_of_noProc a' p h, dataWindowOk_agreed a a' h, sentBefore_agreed a a' h,
    cwrPending_agreed a a' h, newData_agreed a a' h]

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
  obtain ⟨henc, hrules, _, h1, h2, h3, h4, hsize⟩ := hs
  refine ⟨henc, (sendRules_agreed net cfg a a' h x) ▸ hrules, pathMtuSendOk_noProc cfg a' hx,
    h1, h2, h3, h4, ?_⟩
  rw [← sendMssNow_noProc net.version a a' h]
  exact hsize

end TcpLayerTopHandshakeSynSentAgreedEventSend
