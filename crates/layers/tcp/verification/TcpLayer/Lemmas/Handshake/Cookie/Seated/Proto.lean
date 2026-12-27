import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.ReplyWithheld

/-!
# The seated connection's protocol log: the rebuilt <SYN> and <SYN,ACK>

Between the seat and the confirming <ACK> (RFC 4987 §3.6) the record's
protocol log is the rebuilt <SYN> `r` and the rebuilt <SYN,ACK> `s`
(`[.received r, .sent s]`). The state functions read it as RFC 9293
§3.10.7.2 reads a passive open after its <SYN,ACK> went out: the peer's SYN
taken (RCV.NXT = SEG.SEQ+1 of `r`), ISS = SEG.SEQ of `s`, SND.NXT one past
it, nothing owed, and the one window `s` announced (window 0 at its ACK).
`Shape r s y` (P4) names what is read from the segments; the lemmas here add
what the rebuilt <SYN>'s decision and the <SYN,ACK>'s send record carry
(`r.d.verdict`, `r.d.queued`, `r.d.ceHonored`, `s.ect`).
-/

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises

open TcpProtoSpec TcpLayerCookieTrace

variable {r : Rx} {s : Tx} {y : Rx}

theorem rxs_rs : rxs [Event.received r, .sent s] = [r] := rfl
theorem txs_rs : txs [Event.received r, .sent s] = [s] := rfl

theorem r_isInitialSyn' (sh : Shape r s y) : r.seg.isInitialSyn = true := r_isInitialSyn sh

theorem ourSyns_rs (sh : Shape r s y) : ourSyns [Event.received r, .sent s] = [s.seg] := by
  simp [ourSyns, txs_rs, Segment.isSyn, sh.s_flags, Cookie.synAckOnly]

theorem peerSyns_rs (sh : Shape r s y) : peerSyns [Event.received r, .sent s] = [r.seg] := by
  simp [peerSyns, rxs_rs, withPrefix_rs, r_isInitialSyn sh, sh.r_taken, Segment.isSynAck,
    sh.r_flags, Cookie.synOnly]

theorem peerInitialSyn_rs (sh : Shape r s y) : peerInitialSyn [Event.received r, .sent s] = some r.seg := by
  simp [peerInitialSyn, rxs_rs, r_isInitialSyn sh, sh.r_taken]

theorem crossingSyns_rs (sh : Shape r s y) : crossingSyns [Event.received r, .sent s] = false := by
  simp [crossingSyns, ourSyns_rs sh, s_isInitialSyn sh]

theorem passiveOpen_rs (sh : Shape r s y) (passive : r.d.activeOpen = false) :
    passiveOpen [Event.received r, .sent s] = true := by
  simp [passiveOpen, peerSyn_rs sh, passive]

theorem reopenedLog_rs (sh : Shape r s y) (fresh : r.d.reopen = false) :
    reopenedLog [Event.received r, .sent s] = false := by
  simp [reopenedLog, peerSyn_rs sh, fresh]

theorem bytesSent_rs (sh : Shape r s y) (t : Nat) : bytesSent [Event.received r, .sent s] t = 0 := by
  unfold bytesSent
  rw [txs_rs]
  by_cases h : s.t ≤ t <;> simp [h, sh.s_data]

theorem ended_rs (sh : Shape r s y) : ended [Event.received r, .sent s] = false := by
  simp [ended, withPrefix_rs, sh.r_taken, awaitingRstClose, lastRxTx]

theorem awaitingRstClose_rs : awaitingRstClose [Event.received r, .sent s] = false := by
  simp [awaitingRstClose, lastRxTx]

theorem pendingAbort_rs (a : Agreed) (sh : Shape r s y) :
    pendingAbort a [Event.received r, .sent s] = false := by
  simp [pendingAbort, sh.s_flags, Cookie.synAckOnly]

theorem ectEver_rs (ect : s.ect = false) : ectEver [Event.received r, .sent s] = false := by
  simp [ectEver, txs_rs, ect]

theorem eceOn_rs (ce : r.d.ceHonored = false) : eceOn [Event.received r, .sent s] = false := by
  simp [eceOn, rxs_rs, ce]

/-- RCV.NXT is SEG.SEQ+1 of the rebuilt <SYN>; nothing is held and no FIN is seen. -/
theorem receiveState_rs (a : Agreed) (sh : Shape r s y) (accepted : r.d.verdict = .accept)
    (queued : r.d.queued = []) :
    receiveState a [Event.received r, .sent s] =
      some { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have h1 := TcpLayerTopHandshakeListenSynTrace.receiveState_listen_syn a r sh.r_taken accepted queued
    (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl)
    (by rw [sh.r_data]; decide)
  have split : [Event.received r, .sent s] = [Event.received r] ++ [.sent s] := rfl
  rw [split]
  unfold receiveState
  rw [withPrefix_snoc', List.foldl_append]
  change receiveStep a (receiveState a [.received r]) ([.received r], .sent s) = _
  rw [h1]
  rfl

/-- Nothing is owed: the <SYN,ACK> the <SYN> demanded went out. -/
theorem owedReplies_rs (a : Agreed) (sh : Shape r s y) :
    owedReplies a [Event.received r, .sent s] = [] := by
  have hphase : phase a ([] : List Event) = .start := phase_nil a
  have hdem : demandedReply a [] r = some .synAck := by
    simp [demandedReply, sh.r_taken, hphase]
  have hsettle : settleOwed a [] r [] = [] := by
    simp [settleOwed]
  unfold owedReplies
  rw [withPrefix_rs]
  simp only [List.foldl_cons, List.foldl_nil]
  have step1 : owedStep a [] ([], .received r) = [.synAck] := by
    unfold owedStep
    simp [sh.r_taken, hdem, hsettle, queueDemand]
  rw [step1]
  unfold owedStep
  simp [s_rst sh, retryAckForm_syn a _ (s_syn sh)]

/-- The one window announced: the <SYN,ACK>'s, window 0 at its ACK. -/
theorem sentAcks_rs (a : Agreed) (sh : Shape r s y) (window : s.seg.header.window = 0) :
    sentAcks a [Event.received r, .sent s] = [(s.seg.header.ack, 0)] := by
  unfold sentAcks
  rw [withPrefix_rs]
  simp [peerSyn_nil, sh.s_flags, Cookie.synAckOnly, Segment.isSyn, window]

/-- One ACK credit: the <SYN> received, and the <SYN,ACK> is no bare ACK. -/
theorem ackAllowance_rs (a : Agreed) (sh : Shape r s y) (accepted : r.d.verdict = .accept) :
    ackAllowance a [Event.received r, .sent s] = (1, false) := by
  unfold ackAllowance
  rw [withPrefix_rs]
  simp [bareAck_syn a _ (s_syn sh), s_syn sh, TcpLayerReplyWithheld.answered_of_accepted accepted]

end TcpLayerCookieSeatedPremises
