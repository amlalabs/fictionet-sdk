import TcpProtoSpec.HandshakeRun

/-!
# The passive open need not complete: the zero-window allowance is a SHOULD

RFC 9293 §3.10.7.4, first check: "If the RCV.WND is zero, no segments will
be acceptable, but special allowance should be made to accept valid ACKs,
URGs, and RSTs." Only the RST and URG fields are a MUST there (RFC 9293 §3.4
MUST-66: "A TCP receiver MUST process the RST and URG fields of all incoming
segments, even when the receive window is zero"). `ActionOk` keeps that: a segment
with data that begins at RCV.NXT, arriving at a zero window, may be answered
with an ACK and dropped, or have its ACK processed.

So the segment rules (`TcpProtoSpec`) do not make the passive side of a
handshake reach ESTABLISHED, and a liveness theorem for it needs the
allowance as a premise. Two endless runs, each a correct log at every prefix, joined
both ways by a network that delivers every segment, each no earlier than it
was sent, meet every premise of `Handshake.active_established`, and more:
the active side also sends every reply it owes and sends no reset. Yet the
passive side never becomes established (`stall`):

* the active side (10.0.0.1): its <SYN>; the <SYN,ACK> announcing a zero
  window (`ZeroWindow.zeroSynAck`); the ACK completing the open, which is
  also the one-octet window probe at SND.UNA that the zero window calls for
  (§3.10.7.3: "Data or controls that were queued for transmission MAY be
  included"; §3.8.6.1, MUST-36); the passive side's ACK;
* the passive side (10.0.0.2): that <SYN> in LISTEN; its <SYN,ACK> with a
  zero window; the probe, not acceptable at a zero window (Table 6), so
  answered with an ACK and dropped (§3.10.7.4: "If an incoming segment is
  not acceptable, an acknowledgment should be sent in reply"); that ACK.

Both then idle for ever, owing nothing. The one thing that would have
completed the open is the SHOULD: the same passive side, taking the probe's
ACK under the zero-window allowance instead, is established
(`allowance_established`).
-/

namespace TcpProtoSpec.PassiveStall

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.Progress
  TcpProtoSpec.Replies TcpProtoSpec.Handshake TcpProtoSpec.HandshakeRun

/-! ## The segments -/

/-- The ACK completing the open, carrying the one-octet window probe "h" at
SND.UNA = 1001. -/
def probeAck : Tx := ZeroWindow.probeAt 11

/-- The passive side's ACK of the probe: SEQ = SND.NXT = 5001, ACK = RCV.NXT
= 1001, a zero window. -/
def zeroAckBytes : Bytes := wire rp lp 5001 1001 16 0 [] []

/-- The passive side's receive inputs: a zero receive window. -/
def locZero : SendLocal := { loc with rcvWnd := 0 }

/-- The <SYN,ACK> with a zero window, as the passive side sends it. -/
def zeroSynAckSent : Tx :=
  { t := 6, bytes := ZeroWindow.zeroSynAck.bytes, seg := ZeroWindow.zeroSynAck.seg, ect := false,
    loc := locZero }

/-- The probe at the passive side: RCV.NXT 1001, RCV.WND 0, not acceptable,
answered with an ACK. -/
def probeRejected : Rx :=
  { t := 12, bytes := probeAck.bytes, arrival := { segment := probeAck.seg },
    d := { rcvNxt := 1001, rcvWnd := 0, inWindow := false, tsVal := none, invalidate := false,
           verdict := .outsideWindow, action := .replyAck, ceHonored := false } }

/-- The passive side's ACK, sent. -/
def zeroAckSent : Tx :=
  { t := 13, bytes := zeroAckBytes, seg := segOf zeroAckBytes [], ect := false, loc := locZero }

/-- That ACK, as the active side takes it. -/
def zeroAckTaken : Rx := rx 14 zeroAckBytes [] 5001

/-! ## The logs -/

def activeLog : List Event :=
  [.sent openSyn, .received ZeroWindow.zeroSynAck, .sent probeAck, .received zeroAckTaken]

def passiveLog : List Event :=
  [.received synTaken, .sent zeroSynAckSent, .received probeRejected, .sent zeroAckSent]

theorem peerIsn6 :
    UInt32.ofNat (peerConfig.isnClock zeroSynAckSent.t + peerConfig.isnOffset peerNet 80 12345) = 5000 :=
  peerIsn

theorem a0 : EventOk exNet exWireConfig agreed ([], .sent openSyn) := ev0

theorem a1 : EventOk exNet exWireConfig agreed (activeLog.take 1, .received ZeroWindow.zeroSynAck) :=
  ZeroWindow.ev1

theorem a2 : EventOk exNet exWireConfig agreed (activeLog.take 2, .sent probeAck) := by
  have h1 : probeAck.loc.held = fun _ => false := rfl
  have h2 : probeAck.seg.sackValues = [] := rfl
  have h3 : probeAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (activeLog.take 2) = [.ackData] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem a3 : EventOk exNet exWireConfig agreed (activeLog.take 3, .received zeroAckTaken) := by
  event_rules []

theorem b0 : EventOk peerNet peerConfig peerAgreed ([], .received synTaken) := HandshakeRun.b0

theorem b1 : EventOk peerNet peerConfig peerAgreed (passiveLog.take 1, .sent zeroSynAckSent) := by
  have h1 : zeroSynAckSent.loc.held = fun _ => false := rfl
  have h2 : zeroSynAckSent.seg.sackValues = [] := rfl
  have h3 : zeroSynAckSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (passiveLog.take 1) = [.synAck] := by decide +kernel
  event_rules [h1, h2, h3, h4, peerIsn6]

theorem b2 : EventOk peerNet peerConfig peerAgreed (passiveLog.take 2, .received probeRejected) := by
  event_rules []

theorem b3 : EventOk peerNet peerConfig peerAgreed (passiveLog.take 3, .sent zeroAckSent) := by
  have h1 : zeroAckSent.loc.held = fun _ => false := rfl
  have h2 : zeroAckSent.seg.sackValues = [] := rfl
  have h3 : zeroAckSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (passiveLog.take 3) = [.ack 1001] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem activeLog_valid : ValidTrace exWireCfgOf 0 exNet 0 agreed activeLog := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · intro pe hpe
    simp only [activeLog, withPrefix, withPrefixAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3

theorem passiveLog_valid : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed passiveLog := by
  unfold ValidTrace
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · intro pe hpe
    simp only [passiveLog, withPrefix, withPrefixAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact b0
    · exact b1
    · exact b2
    · exact b3

/-! ## The endless runs -/

def activeRun : Nat → Event := extend activeLog
def passiveRun : Nat → Event := extend passiveLog

/-- The arrivals of a log that need an ACK got one in time, in the form
`extend_valid` takes. -/
theorem acked_of {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {l : List Event} (hf : ValidFinishedTrace cfgOf secret net tolPpm a l)
    (hend : ∀ k < l.length, ended (l.take (k + 1)) = false) :
    ∀ i r, l[i]? = some (.received r) → needsAck a (l.take i) r = true →
      ∃ k t, i < k ∧ k < l.length ∧ l[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx a (l.take i) r t = true := by
  intro i r hi hn
  rcases hf.2.2.2.1 i r hi hn with ⟨k, t, hik, hk, ht, hacks⟩ | ⟨k, e, _, hk, _, hended⟩
  · exact ⟨k, t, hik, (List.getElem?_eq_some_iff.1 hk).1, hk, ht, hacks⟩
  · rw [hend k (List.getElem?_eq_some_iff.1 hk).1] at hended
    cases hended

theorem activeLog_finished : ValidFinishedTrace exWireCfgOf 0 exNet 0 agreed activeLog := by
  refine ⟨activeLog_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

theorem passiveLog_finished : ValidFinishedTrace peerCfgOf 0 peerNet 0 peerAgreed passiveLog := by
  refine ⟨passiveLog_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

theorem activeRun_valid (n : Nat) : ValidTrace exWireCfgOf 0 exNet 0 agreed (pre activeRun n) :=
  extend_valid activeLog_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (acked_of activeLog_finished (by decide +kernel)) n

theorem passiveRun_valid (n : Nat) : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (pre passiveRun n) :=
  extend_valid passiveLog_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (acked_of passiveLog_finished (by decide +kernel)) n

theorem passiveRun_passive (n : Nat) : !(ourSyns (pre passiveRun n)).any (·.isInitialSyn) = true := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [show pre passiveRun n = pre (extend passiveLog) n from rfl,
      extend_pre_le passiveLog n (by simp [passiveLog]; omega)]
    have : ∀ n < 4, !(ourSyns (passiveLog.take n)).any (·.isInitialSyn) = true := by decide +kernel
    exact this n h
  · obtain ⟨d, rfl⟩ : ∃ d, n = 4 + d := ⟨n - 4, by omega⟩
    rw [show pre passiveRun (4 + d) = pre (extend passiveLog) (passiveLog.length + d) from rfl, extend_pre_ge]
    induction d with
    | zero => simp only [tailOf, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
    | succ d ih =>
      rw [tailOf_snoc, ourSyns_notSent _ _ rfl]
      exact ih (by omega)

/-- After its log, a run owes nothing for ever. -/
theorem repliesSent_of {a : Agreed} {l : List Event} (hl : ∀ n < l.length, owedReplies a (l.take n) ≠ [] →
      ∃ k < l.length, n ≤ k ∧ (l[k]?.bind Event.tx?).any (fun x =>
        match owedReplies a (l.take k) with
        | q :: _ => decide (ReplyOk a (l.take k) x.seg q)
        | [] => false) = true)
    (hend : ended l = false) (haw : awaitingRstClose l = false) (hpa : pendingAbort a l = false)
    (hla : lastAck a l = false) (htw : timeWait a l = false) (howed : owedReplies a l = []) :
    RepliesSent a (extend l) := by
  intro _ n hne
  dsimp only at hne
  rcases Nat.lt_or_ge n l.length with h | h
  · rw [show (List.range n).map (extend l) = pre (extend l) n from rfl, extend_pre_le l n (by omega)] at hne
    obtain ⟨k, hk, hnk, hx⟩ := hl n h hne
    rw [List.getElem?_eq_getElem hk] at hx
    have hek : extend l k = l[k] := by simp only [extend, hk, ↓reduceDIte]
    cases hlk : l[k] with
    | sent x =>
      rw [hlk] at hx; simp only [Event.tx?, Option.bind_some, Option.any_some] at hx
      refine .inl ⟨k, x, hnk, by rw [hek, hlk], ?_⟩
      dsimp only
      rw [show (List.range k).map (extend l) = pre (extend l) k from rfl, extend_pre_le l k (by omega)]
      cases ho : owedReplies a (l.take k) with
      | nil => rw [ho] at hx; cases hx
      | cons q rest => rw [ho] at hx; exact of_decide_eq_true hx
    | _ => rw [hlk] at hx; simp [Event.tx?] at hx
  · obtain ⟨d, rfl⟩ : ∃ d, n = l.length + d := ⟨n - l.length, by omega⟩
    rw [show (List.range (l.length + d)).map (extend l) = pre (extend l) (l.length + d) from rfl,
      extend_pre_ge, (extend_invariants (a := a) hend haw hpa hla htw d).2.2.2.1, howed] at hne
    exact absurd rfl hne

theorem activeRun_repliesSent : RepliesSent agreed activeRun :=
  repliesSent_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem passiveRun_repliesSent : RepliesSent peerAgreed passiveRun :=
  repliesSent_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The network, in time order -/

theorem carries_ab : Carries activeRun passiveRun where
  taken := by
    intro j y hj
    match j with
    | 0 => cases hj; exact ⟨0, openSyn, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | 1 => cases hj
    | 2 => cases hj; exact ⟨2, probeAck, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | 3 => cases hj
    | n + 4 => simp [passiveRun, extend, passiveLog] at hj
  fair := by
    intro i x hi
    match i with
    | 0 => cases hi; exact ⟨0, synTaken, rfl, rfl, rfl, by decide⟩
    | 1 => cases hi
    | 2 => cases hi; exact ⟨2, probeRejected, rfl, rfl, rfl, by decide⟩
    | 3 => cases hi
    | n + 4 => simp [activeRun, extend, activeLog] at hi

theorem carries_ba : Carries passiveRun activeRun where
  taken := by
    intro j y hj
    match j with
    | 0 => cases hj
    | 1 => cases hj; exact ⟨1, zeroSynAckSent, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | 2 => cases hj
    | 3 => cases hj; exact ⟨3, zeroAckSent, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | n + 4 => simp [activeRun, extend, activeLog] at hj
  fair := by
    intro i x hi
    match i with
    | 0 => cases hi
    | 1 => cases hi; exact ⟨1, ZeroWindow.zeroSynAck, rfl, rfl, rfl, by decide⟩
    | 2 => cases hi
    | 3 => cases hi; exact ⟨3, zeroAckTaken, rfl, rfl, rfl, by decide⟩
    | n + 4 => simp [passiveRun, extend, passiveLog] at hi

/-- Each segment is taken no earlier than it was sent, on one clock. -/
theorem in_time :
    (∀ j y, passiveRun j = .received y → ∃ i x, activeRun i = .sent x ∧ y.seg = x.seg ∧ x.t ≤ y.t) ∧
    (∀ j y, activeRun j = .received y → ∃ i x, passiveRun i = .sent x ∧ y.seg = x.seg ∧ x.t ≤ y.t) := by
  constructor
  · intro j y hj
    match j with
    | 0 => cases hj; exact ⟨0, openSyn, rfl, rfl, by decide⟩
    | 1 => cases hj
    | 2 => cases hj; exact ⟨2, probeAck, rfl, rfl, by decide⟩
    | 3 => cases hj
    | n + 4 => simp [passiveRun, extend, passiveLog] at hj
  · intro j y hj
    match j with
    | 0 => cases hj
    | 1 => cases hj; exact ⟨1, zeroSynAckSent, rfl, rfl, by decide⟩
    | 2 => cases hj
    | 3 => cases hj; exact ⟨3, zeroAckSent, rfl, rfl, by decide⟩
    | n + 4 => simp [activeRun, extend, activeLog] at hj

/-! ## The passive side never becomes established -/

theorem passive_never (n : Nat) : established peerAgreed (pre passiveRun n) = false := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [show pre passiveRun n = pre (extend passiveLog) n from rfl,
      extend_pre_le passiveLog n (by simp [passiveLog]; omega)]
    have : ∀ n < 5, established peerAgreed (passiveLog.take n) = false := by decide +kernel
    exact this n (by omega)
  · obtain ⟨d, rfl⟩ : ∃ d, n = 4 + d := ⟨n - 4, by omega⟩
    rw [show pre passiveRun (4 + d) = pre (extend passiveLog) (passiveLog.length + d) from rfl, extend_pre_ge]
    induction d with
    | zero => simp only [tailOf, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
    | succ d ih =>
      rw [tailOf_snoc]
      have hq : Quiet (.cwndReduced (1000 * (passiveLog.length + d))) := ⟨rfl, rfl⟩
      unfold established at ih ⊢
      rw [peerSyn_quiet hq, sndState_quiet hq]
      exact ih (by omega)

theorem active_sends_no_reset (i : Nat) (x : Tx) (hx : activeRun i = .sent x) :
    x.seg.header.flags.rst = false := by
  match i with
  | 0 => cases hx; decide +kernel
  | 1 => cases hx
  | 2 => cases hx; decide +kernel
  | 3 => cases hx
  | n + 4 => simp [activeRun, extend, activeLog] at hx

/-- **The passive open need not complete.** Every premise of
`Handshake.active_established` holds, with the active side's <SYN> sent;
the active side also sends every reply it owes and no reset; the network
delivers each segment no earlier than it was sent. The active side is
established, and the passive side never is. -/
theorem stall :
    (∀ n, ValidTrace exWireCfgOf 0 exNet 0 agreed (pre activeRun n)) ∧
    (∀ n, ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (pre passiveRun n)) ∧
    (∀ n, !(ourSyns (pre passiveRun n)).any (·.isInitialSyn) = true) ∧
    exNet.localGroup = false ∧ peerNet.localGroup = false ∧
    Carries activeRun passiveRun ∧ Carries passiveRun activeRun ∧
    (∀ t, ∃ n, t ≤ (passiveRun n).time) ∧ RepliesSent peerAgreed passiveRun ∧
    (∀ t, ∃ n, t ≤ (activeRun n).time) ∧ RepliesSent agreed activeRun ∧
    (∀ i x, activeRun i = .sent x → x.seg.header.flags.rst = false) ∧
    activeRun 0 = .sent openSyn ∧ openSyn.seg.isInitialSyn = true ∧
    established agreed (pre activeRun 3) = true ∧
    ∀ n, established peerAgreed (pre passiveRun n) = false :=
  ⟨activeRun_valid, passiveRun_valid, passiveRun_passive, by decide, by decide, carries_ab, carries_ba,
    extend_time passiveLog, passiveRun_repliesSent, extend_time activeLog, activeRun_repliesSent,
    active_sends_no_reset, rfl, by decide +kernel,
    by rw [show pre activeRun 3 = pre (extend activeLog) 3 from rfl, extend_pre_le activeLog 3 (by decide)]
       decide +kernel,
    passive_never⟩

/-! ## With the allowance, the open completes -/

/-- The probe at the passive side, its ACK taken under the zero-window
allowance: not in window (its data is not taken), but processed. -/
def probeAllowed : Rx :=
  { probeRejected with d := { probeRejected.d with action := .process } }

def allowedLog : List Event := [.received synTaken, .sent zeroSynAckSent, .received probeAllowed]

theorem c2 : EventOk peerNet peerConfig peerAgreed (allowedLog.take 2, .received probeAllowed) := by
  event_rules []

/-- **The SHOULD is what was missing.** The same passive side, taking the
probe's ACK under the zero-window allowance ("special allowance should be
made to accept valid ACKs"), has a correct log and is established; the
probe's octet is not taken. -/
theorem allowance_established :
    ValidTrace peerCfgOf 0 peerNet 0 peerAgreed allowedLog ∧
    established peerAgreed allowedLog = true ∧ probeAllowed.taken = false := by
  refine ⟨?_, by decide +kernel, by decide⟩
  unfold ValidTrace
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · intro pe hpe
    simp only [allowedLog, withPrefix, withPrefixAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact b0
    · exact b1
    · exact c2

#print axioms stall
#print axioms allowance_established

end TcpProtoSpec.PassiveStall
