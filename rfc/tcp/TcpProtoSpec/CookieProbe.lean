import TcpProtoSpec.Cookie
import TcpSerialEquivalence

/-!
# A cookie open from a window probe stays SYN-RECEIVED

A cookie <SYN,ACK> offers window 0 (`rebuiltSynAck`), so the active side may
probe the closed window with no octet at SND.UNA-1, its ISN. That probe
confirms the cookie with the ISN SEG.SEQ (`confirms`, the second route), and
the record rebuilds the <SYN> at that ISN and the <SYN,ACK> acknowledging
ISN+1. The probe is then not acceptable (RFC 9293 §3.10.7.4 first check:
below RCV.NXT = ISN+1, and the only window announced, the <SYN,ACK>'s, is
closed), so it is answered with an <ACK> or dropped, and the connection stays
SYN-RECEIVED.

* `confirms_isn`: the ISN a confirmation reads is SEG.SEQ-1 (the <ACK>) or
  SEG.SEQ (the probe); `rebuiltSyn_seq`: the rebuilt <SYN> is at that ISN.
* `cookie_probe_trace`: after the rebuilt <SYN> and <SYN,ACK>, a probe at the
  ISN that meets the event rules is answered with an <ACK> (owed: `.ack`
  ISN+1) or silently dropped, never processed, and the connection is
  SYN-RECEIVED.
-/

set_option autoImplicit false

namespace TcpProtoSpec.Cookie

variable {r : Rx} {s : Tx} {y : Rx}

/-- A segment that confirms a cookie is an <ACK> without SYN or RST. -/
theorem flags_of_confirms {tag : Tag} {net : Network} {t : Nat} {x : Segment} {m : Nat × UInt32}
    (h : confirms tag net t x = some m) :
    x.header.flags.ack = true ∧ x.header.flags.syn = false ∧ x.header.flags.rst = false := by
  unfold confirms at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h

/-- The ISN a confirmation reads is SEG.SEQ-1 (an <ACK>) or SEG.SEQ (a
window probe). -/
theorem confirms_isn {tag : Tag} {net : Network} {t : Nat} {x : Segment} {m : Nat}
    {isn : UInt32} (h : confirms tag net t x = some (m, isn)) :
    isn = x.header.seq - 1 ∨ isn = x.header.seq := by
  unfold confirms at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact Or.inl rfl
    · split at h
      · cases h; exact Or.inr rfl
      · cases h
  · cases h

/-- The rebuilt <SYN> is at the ISN the confirmation read. -/
theorem rebuiltSyn_seq (net : Network) (x : Segment) (isn : UInt32) (mss : Nat) :
    (rebuiltSyn net x isn mss).header.seq = isn := rfl

/-- After the rebuilt <SYN>, taken, RCV.NXT is its SEG.SEQ+1. -/
theorem rcvNext_rs (a : Agreed) (synTaken : r.d.action = .process)
    (synAccepted : r.d.verdict = .accept) :
    (receiveState a [.received r, .sent s]).map (·.next) = some (r.seg.header.seq + 1) := by
  have hest : established a [.received r] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, Rx.taken, synTaken,
    synAccepted, hest, peerSyn, rxs]

/-- SYN-RECEIVED after the rebuilt <SYN> and <SYN,ACK>. -/
theorem phase_rs (a : Agreed) (synFlags : r.seg.header.flags = synOnly)
    (synTaken : r.d.action = .process) (synAckFlags : s.seg.header.flags = synAckOnly) :
    phase a [.received r, .sent s] = .synReceived := by
  simp [phase, established, peerSyn, rxs, Event.rx?, Segment.isSyn, synFlags, synOnly, synTaken,
    ourFinSeq, txs, Event.tx?, synAckFlags, synAckOnly, sndState, withPrefix, withPrefixAux,
    sndStep, SndState.init]
  split <;> rfl

/-- Not TIME-WAIT after them. -/
theorem timeWait_rs (a : Agreed) (synAckFlags : s.seg.header.flags = synAckOnly) :
    timeWait a [.received r, .sent s] = false := by
  simp [timeWait, activeClose, ourFinAcked, peerFinSeq, withPrefix, withPrefixAux, synAckFlags,
    synAckOnly]

/-- No window scaling after them: the <SYN,ACK> offers none. -/
theorem rcvShiftNow_rs (a : Agreed) (m : Nat)
    (synAckOpts : s.seg.options = [.mss (UInt16.ofNat m)]) :
    rcvShiftNow a [.received r, .sent s] = 0 := by
  simp [rcvShiftNow, windowScaleSeen, ourSyns, txs, Event.tx?, Segment.wsValues, synAckOpts]

/-- The one window announced is the <SYN,ACK>'s, closed. -/
theorem sentAcks_rs (a : Agreed) (synAckWnd : s.seg.header.window = 0)
    (synAckFlags : s.seg.header.flags = synAckOnly) :
    sentAcks a [.received r, .sent s] = [(s.seg.header.ack, 0)] := by
  simp [sentAcks, withPrefix, withPrefixAux, synAckWnd, synAckFlags, synAckOnly]

theorem succ_succ_ne (k : UInt32) : k ≠ k + 1 + 1 := by
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, UInt32.toNat_add] at h2
  have := k.toNat_lt
  simp at h2
  omega

theorem succ_ne (k : UInt32) : k ≠ k + 1 := by
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_add] at h2
  have := k.toNat_lt
  simp at h2
  omega

/-- The probe at the ISN is outside the window: empty and below RCV.NXT =
ISN+1, or not empty at RCV.WND 0. -/
theorem probe_outside {overlap rightEdge : Bool} {irs : UInt32} {w : Nat} {x : Segment}
    (seq : x.header.seq = irs) (closed : x.segLen = 0 ∨ w = 0) (small : w < 65536) :
    acceptableWith overlap rightEdge (irs + 1) w x = false := by
  unfold acceptableWith
  rcases closed with len | zero
  case inr => simp [zero, seq]
  simp only [len, ↓reduceIte]
  split
  · simp [seq]
  · rw [← SerialEquivalence.inRange32_eq]
    simp only [Before.inRange32, seq, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    have e : irs - (irs + 1) = 4294967295 := by
      have h := irs.toNat_lt
      apply UInt32.toNat_inj.mp
      simp [UInt32.toNat_sub, UInt32.toNat_add]
      omega
    refine ⟨by rw [e]; simp; omega, ?_⟩
    right
    intro h
    have h2 := congrArg UInt32.toNat h
    have := irs.toNat_lt
    simp [UInt32.toNat_add, UInt32.toNat_ofNat] at h2
    omega

/-- **A cookie open from a window probe stays SYN-RECEIVED.** The probe `y`
confirms a cookie of `tag` with the ISN `irs` at its SEG.SEQ; the record took
the <SYN> rebuilt at `irs` (`r`) and sent the <SYN,ACK> rebuilt from `y`
(`s`). If the probe, empty or met with RCV.WND = 0, meets the event rules after
them, it is answered with an <ACK> or silently dropped, not processed; the
connection is SYN-RECEIVED; and the replies owed are the <ACK> of RCV.NXT =
`irs`+1 when it is answered, none when dropped. -/
theorem cookie_probe_trace {net : Network} {cfg : LocalConfig} {a : Agreed} {tag : Tag}
    {peerMss localMss : Nat} {irs : UInt32}
    (conf : confirms tag net y.t y.seg = some (peerMss, irs))
    (probe : y.seg.header.seq = irs) (closed : y.seg.segLen = 0 ∨ y.d.rcvWnd = 0)
    (synSeg : r.seg = rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : s.seg = rebuiltSynAck net y.seg irs localMss)
    (synTaken : r.d.action = .process) (synAccepted : r.d.verdict = .accept)
    (event : EventOk net cfg a ([.received r, .sent s], .received y)) :
    (y.d.action = .replyAck ∨ y.d.action = .dropSilent) ∧
    phase a [.received r, .sent s, .received y] = .synReceived ∧
    owedReplies a [.received r, .sent s, .received y] =
      (if y.d.action = .replyAck then [.ack (irs + 1)] else []) := by
  obtain ⟨hack, hsyn, hrst⟩ := flags_of_confirms conf
  have synFlags : r.seg.header.flags = synOnly := by rw [synSeg]; rfl
  have synSeq : r.seg.header.seq = irs := by rw [synSeg]; rfl
  have synAckFlags : s.seg.header.flags = synAckOnly := by rw [synAckSeg]; rfl
  have synAckWnd : s.seg.header.window = 0 := by rw [synAckSeg]; rfl
  have synAckAck : s.seg.header.ack = irs + 1 := by rw [synAckSeg]; rfl
  have synAckOpts : s.seg.options = [.mss (UInt16.ofNat localMss)] := by rw [synAckSeg]; rfl
  have ph := phase_rs (s := s) a synFlags synTaken synAckFlags
  have recv := event.recv_ok
  have sy : synced a [.received r, .sent s] = true := by simp [synced, ph]
  obtain ⟨_, _, _, _, _, _, _, act, _, _, window⟩ := recv
  obtain ⟨inWin, nxtOk, wndLt, -⟩ := window sy
  have nxt : y.d.rcvNxt = irs + 1 := by
    have h := rcvNext_rs (s := s) a synTaken synAccepted
    unfold RcvNxtOk at nxtOk
    revert nxtOk h
    cases receiveState a [.received r, .sent s] <;> simp [synSeq]
    intro h1 h2; rw [h1, h2]
  have shift := rcvShiftNow_rs (r := r) a localMss synAckOpts
  have acks := sentAcks_rs (r := r) a synAckWnd synAckFlags
  rw [shift] at wndLt
  have outside : y.d.inWindow = false := by
    cases w : y.d.inWindow
    · rfl
    · exfalso
      have h := (inWin.mp w)
      rw [nxt, acks, synAckAck, probe_outside probe closed (Nat.lt_succ_of_le (by simpa using wndLt))] at h
      simp [remainingWindow, le32] at h
  have tw := timeWait_rs (r := r) a synAckFlags
  have action : y.d.action = .replyAck ∨ y.d.action = .dropSilent := by
    split at act
    · exact Or.inr act
    · unfold ActionOk at act
      simp only [ph, hrst, hsyn, tw, outside, nxt, probe,
        Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, false_and, false_or, succ_ne irs, succ_succ_ne irs,
        and_false, or_false] at act
      revert act
      split
      · split <;> intro act <;> simp [act]
      · split
        · intro act; exact Or.inr act
        · split <;> intro act <;> simp [act]
  have notProc : y.d.action ≠ .process := by rcases action with h | h <;> simp [h]
  have estY : established a [.received r, .sent s, .received y] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init, notProc]
    split
    · intro _; rfl
    · intro _; split <;> rfl
  have phase0 : phase a [] = .start := rfl
  refine ⟨action, ?_, ?_⟩
  · have hf : ourFinSeq [.received r, .sent s, .received y] = none := by
      simp [ourFinSeq, txs, Event.tx?, synAckFlags, synAckOnly]
    have hp : (peerSyn [.received r, .sent s, .received y]).isSome = true := by
      simp [peerSyn, rxs, Event.rx?, Segment.isSyn, synFlags, synOnly, synTaken]
    simp [phase, estY, hf, hp]
  · simp [owedReplies, withPrefix, withPrefixAux, owedStep, demandedReply, synTaken, synAckFlags,
      synAckOnly, retryAckForm, bareAck]
    rcases action with h | h <;>
      simp [h, passiveSynRetry, hsyn, nxt, settleOwed, queueDemand, phase0, entersEstablished, estY]

end TcpProtoSpec.Cookie
