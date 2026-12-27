import TcpProtoSpec.Handshake

/-!
# The premises of the handshake liveness can hold

Two endless runs, joined both ways by the network, meet every premise of
`Handshake.active_established`, with the active side's <SYN> actually sent:

* the active side, 10.0.0.1 port 12345 (`activeRun`): its <SYN>
  (`Satisfiable.openSyn`), the peer's <SYN,ACK> (`Satisfiable.peerSynAck`),
  the ACK that completes the open (`ZeroWindow.openAck`);
* the passive side, 10.0.0.2 port 80 (`passiveRun`): that <SYN> taken in
  LISTEN, its <SYN,ACK> with ISS 5000 sent, that ACK taken;

each followed by congestion window reductions every second for ever, so the
clocks grow. Each run is a correct log at every prefix
(`activeRun_valid`, `passiveRun_valid`), the network carries every segment
both ways (`carries_ab`, `carries_ba`), each segment taken no earlier than
it was sent (`in_time`), the passive side sends the reply it owes
(`passiveRun_repliesSent`), and both connections become established
(`witness`).
-/

namespace TcpProtoSpec.HandshakeRun

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.Progress
  TcpProtoSpec.ResetProgress TcpProtoSpec.Replies TcpProtoSpec.Handshake

/-! ## An endless run from a log -/

/-- The log `l`, then a congestion window reduction every second for ever. -/
def extend (l : List Event) (n : Nat) : Event :=
  if h : n < l.length then l[n] else .cwndReduced (1000 * n)

/-- The reductions after `l`. -/
def tailOf (l : List Event) (d : Nat) : List Event :=
  (List.range d).map (fun j => .cwndReduced (1000 * (l.length + j)))

theorem extend_pre_le (l : List Event) (n : Nat) (h : n ≤ l.length) : pre (extend l) n = l.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [pre, List.getElem_map, List.getElem_range, List.getElem_take, extend]
    simp only [show m < l.length from by simp at h1; omega, ↓reduceDIte]

theorem extend_pre_ge (l : List Event) (d : Nat) : pre (extend l) (l.length + d) = l ++ tailOf l d := by
  induction d with
  | zero => rw [Nat.add_zero, extend_pre_le l _ (Nat.le_refl _), List.take_length]; simp [tailOf]
  | succ d ih =>
    rw [← Nat.add_assoc, pre_succ, ih]
    simp [tailOf, List.range_succ, extend]

theorem tailOf_snoc (l : List Event) (d : Nat) :
    l ++ tailOf l (d + 1) = (l ++ tailOf l d) ++ [.cwndReduced (1000 * (l.length + d))] := by
  simp [tailOf, List.range_succ, List.append_assoc]

theorem extend_time (l : List Event) (t : Nat) : ∃ n, t ≤ (extend l n).time :=
  ⟨t + l.length, by simp [extend, Event.time]; omega⟩

section

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {l : List Event}

theorem extend_invariants (hend : ended l = false) (haw : awaitingRstClose l = false)
    (hpa : pendingAbort a l = false) (hla : lastAck a l = false) (htw : timeWait a l = false) (d : Nat) :
    ended (l ++ tailOf l d) = false ∧ awaitingRstClose (l ++ tailOf l d) = false ∧
      pendingAbort a (l ++ tailOf l d) = false ∧ owedReplies a (l ++ tailOf l d) = owedReplies a l ∧
      lastAck a (l ++ tailOf l d) = false ∧ timeWait a (l ++ tailOf l d) = false := by
  induction d with
  | zero => simp [tailOf, hend, haw, hpa, hla, htw]
  | succ d ih =>
    obtain ⟨he, ha, _, ho, hl, ht⟩ := ih
    have hq : Quiet (.cwndReduced (1000 * (l.length + d))) := ⟨rfl, rfl⟩
    rw [tailOf_snoc]
    refine ⟨?_, ?_, ?_, ?_, by rw [lastAck_quiet hq]; exact hl, by rw [timeWait_quiet hq]; exact ht⟩
    · rw [ended_append, he]; rfl
    · unfold awaitingRstClose at ha ⊢
      rw [lastRxTx_append]
      exact ha
    · simp [pendingAbort]
    · rw [owedReplies_append, ho]; rfl

/-- **Every prefix of the extended run is a correct log**, for a correct log
that has not ended, owes no closing reset and no deletion, whose times are
at most `1000 * l.length`, and whose every arrival that needs an ACK got one
in time. -/
theorem extend_valid (hv : ValidTrace cfgOf secret net tolPpm a l)
    (hend : ended l = false) (haw : awaitingRstClose l = false) (hpa : pendingAbort a l = false)
    (hla : lastAck a l = false) (htw : timeWait a l = false)
    (htimes : ∀ e ∈ l, e.time ≤ 1000 * l.length)
    (hacked : ∀ i r, l[i]? = some (.received r) → needsAck a (l.take i) r = true →
      ∃ k t, i < k ∧ k < l.length ∧ l[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧
        acksRx a (l.take i) r t = true) :
    ∀ n, ValidTrace cfgOf secret net tolPpm a (pre (extend l) n) := by
  intro n
  rcases Nat.lt_or_ge n l.length with h | h
  · rw [extend_pre_le l n (by omega)]
    exact validTrace_take n hv
  · obtain ⟨d, rfl⟩ : ∃ d, n = l.length + d := ⟨n - l.length, by omega⟩
    rw [extend_pre_ge]
    induction d with
    | zero => simpa [tailOf] using hv
    | succ d ih =>
      rw [tailOf_snoc]
      have hq : Quiet (.cwndReduced (1000 * (l.length + d))) := ⟨rfl, rfl⟩
      have hih := ih (by omega)
      obtain ⟨he, ha, hp, _, hl, ht⟩ := extend_invariants (a := a) hend haw hpa hla htw d
      refine validTrace_quiet hq hih ?_ ?_ ?_
      · intro x hx
        have hm := List.mem_of_getLast? hx
        rcases List.mem_append.1 hm with hm | hm
        · have := htimes x hm
          show x.time ≤ 1000 * (l.length + d)
          omega
        · simp only [tailOf, List.mem_map, List.mem_range] at hm
          obtain ⟨j, hj, rfl⟩ := hm
          simp only [Event.time]
          omega
      · intro i r hi hn _
        rcases Nat.lt_or_ge i l.length with hil | hil
        · rw [List.getElem?_append_left hil] at hi
          rw [List.take_append_of_le_length (by omega)] at hn ⊢
          obtain ⟨k, t, hik, hkl, hk, ht, hacks⟩ := hacked i r hi hn
          exact ⟨k, t, hik, by rw [List.length_append]; omega, by rw [List.getElem?_append_left hkl]; exact hk,
            ht, hacks⟩
        · rw [List.getElem?_append_right hil] at hi
          have hm : Event.received r ∈ tailOf l d := List.mem_of_getElem? hi
          simp only [tailOf, List.mem_map] at hm
          obtain ⟨j, _, hj⟩ := hm
          cases hj
      · refine ⟨(agreedOk_quiet hq _ _ _ a).2 (agreedOk_of_valid hih), he, ?_, ?_, ?_, ?_, trivial⟩
        · intro h'; rw [ha] at h'; cases h'
        · intro h'; rw [hp] at h'; cases h'
        · intro h'; rw [hl] at h'; cases h'
        · intro h'; rw [ht] at h'; cases h'

end

/-! ## The two endpoints -/

/-- The passive side's network: it is 10.0.0.2, its peer 10.0.0.1. -/
def peerNet : Network := .ipv4 0x0a000002#32 0x0a000001#32

/-- The passive side's ISN timer, with its origin picked so that its ISS at
6 ms is 5000 for the secret 0. -/
def peerConfig : LocalConfig :=
  { initialPathLimit := 1500, mmsR := 1500, rcvBuff := 65535, rcvShiftWanted := 7,
    clock := { ticks := fun t => t, offset := 0 },
    isnClock := fun t => t / 4 + (2 ^ 32 + 3500 - exWireOffset 0 peerNet 80 12345),
    isnOffset := exWireOffset 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false,
    maxSndWndCap := none }

/-- One public timer for every secret; only F() changes with the secret. -/
def peerCfgOf (secret : Nat) : LocalConfig := { peerConfig with isnOffset := exWireOffset secret }

theorem peerCfgOf_zero : peerCfgOf 0 = peerConfig := rfl

theorem peerKeyed : IsnKeyedOk peerCfgOf :=
  isnKeyedOk_exWireOffset peerConfig

/-- The active side's <SYN>, as the passive side takes it in LISTEN. -/
def synTaken : Rx :=
  { t := 5, bytes := openSyn.bytes, arrival := { segment := openSyn.seg },
    d := { rcvNxt := 1001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- The passive side's <SYN,ACK>, ISS 5000, at 6 ms: the octets the active
side takes as `Satisfiable.peerSynAck`. -/
def synAckSent : Tx :=
  { t := 6, bytes := peerSynAck.bytes, seg := peerSynAck.seg, ect := false, loc := loc }

/-- The ACK completing the open, as the passive side takes it. -/
def ackTaken : Rx :=
  { t := 12, bytes := ZeroWindow.openAck.bytes, arrival := { segment := ZeroWindow.openAck.seg },
    d := { rcvNxt := 1001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- The active side's log. -/
def activeLog : List Event := [.sent openSyn, .received peerSynAck, .sent ZeroWindow.openAck]

/-- The passive side's log. -/
def passiveLog : List Event := [.received synTaken, .sent synAckSent, .received ackTaken]

/-- What the passive side's handshake agreed: the active side's MSS of
1460, no scaling, no timestamps. -/
def peerAgreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

def activeRun : Nat → Event := extend activeLog
def passiveRun : Nat → Event := extend passiveLog

/-! ## Each log is correct -/

theorem a0 : EventOk exNet exWireConfig agreed ([], .sent openSyn) := ev0

theorem a1 : EventOk exNet exWireConfig agreed ([.sent openSyn], .received peerSynAck) := ev1

theorem a2 : EventOk exNet exWireConfig agreed ([.sent openSyn, .received peerSynAck], .sent ZeroWindow.openAck) := by
  have h1 : ZeroWindow.openAck.loc.held = fun _ => false := rfl
  have h2 : ZeroWindow.openAck.seg.sackValues = [] := rfl
  have h3 : ZeroWindow.openAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed [.sent openSyn, .received peerSynAck] = [.ackData] := by decide +kernel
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
    rcases hpe with rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2

theorem peerIsn :
    UInt32.ofNat (peerConfig.isnClock (1000 * synAckSent.t) + peerConfig.isnOffset peerNet 80 12345) = 5000 := by
  have bound := exWireOffset_lt 0
  have e : exWireOffset 0 peerNet 80 12345 = exWireOffset 0 exNet 12345 80 := by unfold exWireOffset; rfl
  change UInt32.ofNat (1000 * 6 / 4 + (2 ^ 32 + 3500 - exWireOffset 0 peerNet 80 12345) +
    exWireOffset 0 peerNet 80 12345) = 5000
  rw [e, show 1000 * 6 / 4 + (2 ^ 32 + 3500 - exWireOffset 0 exNet 12345 80) +
    exWireOffset 0 exNet 12345 80 = 2 ^ 32 + 5000 by omega]
  decide

theorem b0 : EventOk peerNet peerConfig peerAgreed ([], .received synTaken) := by
  event_rules []

theorem b1 : EventOk peerNet peerConfig peerAgreed ([.received synTaken], .sent synAckSent) := by
  have h1 : synAckSent.loc.held = fun _ => false := rfl
  have h2 : synAckSent.seg.sackValues = [] := rfl
  have h3 : synAckSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed [.received synTaken] = [.synAck] := by decide +kernel
  event_rules [h1, h2, h3, h4, peerIsn]

theorem b2 : EventOk peerNet peerConfig peerAgreed ([.received synTaken, .sent synAckSent], .received ackTaken) := by
  event_rules []

/-- The opening SYN is repeated after our SYN-ACK, just before the final ACK. -/
private def duplicateSyn : Rx :=
  { synTaken with t := 8, d := { synTaken.d with inWindow := false, verdict := .outsideWindow, action := .replyAck } }

/-- A valid completing ACK consumes a pending repeat; unrelated replies retain their positions. -/
theorem final_ack_settles_retry :
    let sent := [Event.received synTaken, .sent synAckSent]
    let pending := sent ++ [.received duplicateSyn]
    EventOk peerNet peerConfig peerAgreed (sent, .received duplicateSyn) ∧
    EventOk peerNet peerConfig peerAgreed (pending, .received ackTaken) ∧
    owedReplies peerAgreed pending = [.synAck] ∧
    owedReplies peerAgreed (pending ++ [.received ackTaken]) = [] ∧
    ∀ n s, settleOwed peerAgreed pending ackTaken [.ack n, .synAck, .rst s] = [.ack n, .rst s] := by
  dsimp only
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · event_rules []
  · event_rules []
  · intro n s
    rw [settleOwed_retry _ (by decide +kernel) (by decide +kernel)]
    rfl

/-- The unpaced retry covers the handshake window on the wire. The completing
ACK keeps that cover before another byte of the stream has gone. -/
theorem repeated_syn_ack_covers_establishment (rx : RecvMore) (tx : SendMore) :
    let first : List (Entry Unit) := [.received synTaken rx, .sent synAckSent tx]
    let pending := first ++ [.received duplicateSyn rx]
    let resend := { synAckSent with t := 9 }
    let sent := pending ++ [.sent resend tx]
    let opened := sent ++ [.received ackTaken rx]
    lastReductionOffset peerAgreed first = none ∧ lastReductionOffset peerAgreed pending = none ∧
      EventOk peerNet peerConfig peerAgreed (proj pending, .sent resend) ∧
      EventOk peerNet peerConfig peerAgreed (proj sent, .received ackTaken) ∧
      lastReductionOffset peerAgreed sent = some 0 ∧ reducedThisWindow peerAgreed sent = true ∧
      established peerAgreed (proj opened) = true ∧
      lastReductionOffset peerAgreed opened = some 0 ∧ reducedThisWindow peerAgreed opened = true := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have held : synAckSent.loc.held = fun _ => false := rfl
    have sack : synAckSent.seg.sackValues = [] := rfl
    have stamp : synAckSent.seg.tsValues = [] := rfl
    change EventOk peerNet peerConfig peerAgreed
      ([.received synTaken, .sent synAckSent, .received duplicateSyn], .sent { synAckSent with t := 9 })
    have owed : owedReplies peerAgreed [.received synTaken, .sent synAckSent, .received duplicateSyn] = [.synAck] := by decide +kernel
    event_rules [held, sack, stamp, owed]
  · change EventOk peerNet peerConfig peerAgreed
      ([.received synTaken, .sent synAckSent, .received duplicateSyn, .sent { synAckSent with t := 9 }], .received ackTaken)
    event_rules []

/-- The first retransmission timeout and its physical SYN,ACK response record
the same stream boundary while the SYN is still unacknowledged. -/
theorem timed_syn_ack_covers_same_window (rx : RecvMore) (more : SendMore) :
    let first : List (Entry Unit) := [.received synTaken rx, .sent synAckSent more]
    let timed := first ++ [.timerExpired 1006]
    let retry := { synAckSent with t := 1006 }
    let sent := timed ++ [.sent retry more]
    earliestRtoPosition peerAgreed first = some 5000 ∧
      inResponse sent 2 3 = true ∧ EventOk peerNet peerConfig peerAgreed (proj timed, .sent retry) ∧
      repeatsOutstandingSynAck peerAgreed (proj timed) retry.seg = true ∧
      lastReductionOffset peerAgreed first = none ∧
      lastReductionOffset peerAgreed timed = some (sentNew peerAgreed timed) ∧
      lastReductionOffset peerAgreed sent = lastReductionOffset peerAgreed timed ∧
      reducedThisWindow peerAgreed sent = true := by
  dsimp only
  refine ⟨rfl, inResponse_next _ _, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have held : synAckSent.loc.held = fun _ => false := rfl
  have sack : synAckSent.seg.sackValues = [] := rfl
  have stamp : synAckSent.seg.tsValues = [] := rfl
  change EventOk peerNet peerConfig peerAgreed
    ([.received synTaken, .sent synAckSent], .sent { synAckSent with t := 1006 })
  have owed : owedReplies peerAgreed [.received synTaken, .sent synAckSent] = [] := by decide +kernel
  event_rules [held, sack, stamp, owed]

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
    rcases hpe with rfl | rfl | rfl
    · exact b0
    · exact b1
    · exact b2

/-! ## The endless runs -/

theorem activeRun_valid (n : Nat) : ValidTrace exWireCfgOf 0 exNet 0 agreed (pre activeRun n) :=
  extend_valid activeLog_valid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by
      have h := finishedAcks_of_acked agreed activeLog (by decide +kernel)
      intro i r hi hn
      rcases h i r hi hn with ⟨k, t, hik, hk, ht, hacks⟩ | ⟨k, e, hik, hk, _, hended⟩
      · exact ⟨k, t, hik, (List.getElem?_eq_some_iff.1 hk).1, hk, ht, hacks⟩
      · exfalso
        have hkl : k < 3 := (List.getElem?_eq_some_iff.1 hk).1
        have : ∀ k < 3, ended (activeLog.take (k + 1)) = false := by decide +kernel
        rw [this k hkl] at hended
        cases hended) n

theorem passiveRun_valid (n : Nat) : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (pre passiveRun n) :=
  extend_valid passiveLog_valid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by
      have h := finishedAcks_of_acked peerAgreed passiveLog (by decide +kernel)
      intro i r hi hn
      rcases h i r hi hn with ⟨k, t, hik, hk, ht, hacks⟩ | ⟨k, e, hik, hk, _, hended⟩
      · exact ⟨k, t, hik, (List.getElem?_eq_some_iff.1 hk).1, hk, ht, hacks⟩
      · exfalso
        have hkl : k < 3 := (List.getElem?_eq_some_iff.1 hk).1
        have : ∀ k < 3, ended (passiveLog.take (k + 1)) = false := by decide +kernel
        rw [this k hkl] at hended
        cases hended) n

/-- The passive side never sends an initial <SYN>. -/
theorem passiveRun_passive (n : Nat) : !(ourSyns (pre passiveRun n)).any (·.isInitialSyn) = true := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [show pre passiveRun n = pre (extend passiveLog) n from rfl, extend_pre_le passiveLog n (by simp [passiveLog]; omega)]
    have : ∀ n < 3, !(ourSyns (passiveLog.take n)).any (·.isInitialSyn) = true := by decide +kernel
    exact this n h
  · obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
    rw [show pre passiveRun (3 + d) = pre (extend passiveLog) (passiveLog.length + d) from rfl, extend_pre_ge]
    induction d with
    | zero => simp only [tailOf, List.range_zero, List.map_nil, List.append_nil]; decide +kernel
    | succ d ih =>
      rw [tailOf_snoc, ourSyns_notSent _ _ rfl]
      exact ih (by omega)

/-- The passive side sends the <SYN,ACK> it owes. -/
theorem passiveRun_repliesSent : RepliesSent peerAgreed passiveRun := by
  intro _ n hne
  dsimp only at hne
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [show (List.range n).map passiveRun = pre (extend passiveLog) n from rfl,
      extend_pre_le passiveLog n (by simp [passiveLog]; omega)] at hne
    have hall : ∀ n < 3, owedReplies peerAgreed (passiveLog.take n) ≠ [] → n ≤ 1 := by decide +kernel
    have ho1 : owedReplies peerAgreed ((List.range 1).map passiveRun) = [.synAck] := by decide +kernel
    refine .inl ⟨1, synAckSent, hall n h hne, rfl, ?_⟩
    dsimp only
    rw [ho1]
    decide +kernel
  · obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
    rw [show (List.range (3 + d)).map passiveRun = pre (extend passiveLog) (passiveLog.length + d) from rfl,
      extend_pre_ge, (extend_invariants (a := peerAgreed) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) d).2.2.2.1] at hne
    exact absurd (show owedReplies peerAgreed passiveLog = [] by decide +kernel) hne

/-! ## The network -/

theorem carries_ab : Carries activeRun passiveRun where
  taken := by
    intro j y hj
    match j with
    | 0 => cases hj; exact ⟨0, openSyn, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | 1 => cases hj
    | 2 => cases hj; exact ⟨2, ZeroWindow.openAck, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | n + 3 => simp [passiveRun, extend, passiveLog] at hj
  fair := by
    intro i x hi
    match i with
    | 0 => cases hi; exact ⟨0, synTaken, rfl, rfl, rfl, by decide⟩
    | 1 => cases hi
    | 2 => cases hi; exact ⟨2, ackTaken, rfl, rfl, rfl, by decide⟩
    | n + 3 => simp [activeRun, extend, activeLog] at hi

theorem carries_ba : Carries passiveRun activeRun where
  taken := by
    intro j y hj
    match j with
    | 0 => cases hj
    | 1 => cases hj; exact ⟨1, synAckSent, rfl, rfl, rfl, rfl, rfl, by decide⟩
    | 2 => cases hj
    | n + 3 => simp [activeRun, extend, activeLog] at hj
  fair := by
    intro i x hi
    match i with
    | 0 => cases hi
    | 1 => cases hi; exact ⟨1, peerSynAck, rfl, rfl, rfl, by decide⟩
    | 2 => cases hi
    | n + 3 => simp [passiveRun, extend, passiveLog] at hi

/-- Each segment is taken no earlier than it was sent, on one clock: the
<SYN> sent at 1 ms is taken at 5 ms, the <SYN,ACK> sent at 6 ms is taken at
10 ms, and the ACK sent at 11 ms is taken at 12 ms. -/
theorem in_time :
    (∀ j y, passiveRun j = .received y → ∃ i x, activeRun i = .sent x ∧ y.seg = x.seg ∧ x.t ≤ y.t) ∧
    (∀ j y, activeRun j = .received y → ∃ i x, passiveRun i = .sent x ∧ y.seg = x.seg ∧ x.t ≤ y.t) := by
  constructor
  · intro j y hj
    match j with
    | 0 => cases hj; exact ⟨0, openSyn, rfl, rfl, by decide⟩
    | 1 => cases hj
    | 2 => cases hj; exact ⟨2, ZeroWindow.openAck, rfl, rfl, by decide⟩
    | n + 3 => simp [passiveRun, extend, passiveLog] at hj
  · intro j y hj
    match j with
    | 0 => cases hj
    | 1 => cases hj; exact ⟨1, synAckSent, rfl, rfl, by decide⟩
    | 2 => cases hj
    | n + 3 => simp [activeRun, extend, activeLog] at hj

/-- The active side leaves room for data for the <SYN,ACK> it takes, at its
MMS_S then (`noSendRoom` is false for it). -/
theorem activeRun_room (i : Nat) (y : Rx) (hi : activeRun i = .received y)
    (_ : y.seg.header.flags.syn = true) :
    noSendRoom (pathLimit ((exWireCfgOf 0).pathVersion exNet.version) (pre activeRun i)) true y.seg =
      false := by
  match i with
  | 0 => cases hi
  | 1 => cases hi; decide +kernel
  | 2 => cases hi
  | n + 3 => simp [activeRun, extend, activeLog] at hi

/-- The passive side leaves room for data for the <SYN> it takes, at its
MMS_S then (`noSendRoom` is false for it). -/
theorem passiveRun_room (j : Nat) (y : Rx) (hj : passiveRun j = .received y)
    (hs : y.seg.header.flags.syn = true) :
    noSendRoom (pathLimit ((peerCfgOf 0).pathVersion peerNet.version) (pre passiveRun j)) true y.seg =
      false := by
  match j with
  | 0 => cases hj; decide +kernel
  | 1 => cases hj
  | 2 => cases hj; exact absurd hs (by decide +kernel)
  | n + 3 => simp [passiveRun, extend, passiveLog] at hj

/-- The passive side's <SYN,ACK> acknowledges the active side's ISN + 1. -/
theorem passiveRun_synAck_ack (m : Nat) (z : Tx) (hz : passiveRun m = .sent z)
    (_ : z.seg.header.flags.syn = true) :
    ∀ ps, peerSyn (pre passiveRun m) = some ps → z.seg.header.ack = ps.seg.header.seq + 1 := by
  match m with
  | 0 => cases hz
  | 1 =>
    cases hz
    intro ps hps
    rw [show pre passiveRun 1 = pre (extend passiveLog) 1 from rfl,
      extend_pre_le passiveLog 1 (by decide)] at hps
    have h1 : (peerSyn (passiveLog.take 1)).map (fun r => r.seg.header.seq) =
        some synTaken.seg.header.seq := by decide +kernel
    rw [hps] at h1
    have h2 : ps.seg.header.seq = synTaken.seg.header.seq := Option.some.inj h1
    rw [h2]
    decide +kernel
  | 2 => cases hz
  | n + 3 => simp [passiveRun, extend, passiveLog] at hz

/-- **The premises of `active_established` hold**, with the active side's
<SYN> sent (entry 0), and the theorem applies: the active side's connection
becomes established. Both connections are in fact established after the
third entry of each run. -/
theorem witness :
    (∀ n, ValidTrace exWireCfgOf 0 exNet 0 agreed (pre activeRun n)) ∧
    (∀ n, ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (pre passiveRun n)) ∧
    (∀ n, !(ourSyns (pre passiveRun n)).any (·.isInitialSyn) = true) ∧
    exNet.localGroup = false ∧ peerNet.localGroup = false ∧
    Carries activeRun passiveRun ∧ Carries passiveRun activeRun ∧
    (∀ t, ∃ n, t ≤ (passiveRun n).time) ∧ RepliesSent peerAgreed passiveRun ∧
    activeRun 0 = .sent openSyn ∧ openSyn.seg.isInitialSyn = true ∧
    (∃ n, established agreed (pre activeRun n) = true) ∧
    established agreed (pre activeRun 3) = true ∧ established peerAgreed (pre passiveRun 3) = true := by
  have hest := active_established activeRun_valid passiveRun_valid passiveRun_passive (by decide) (by decide)
    carries_ab carries_ba (extend_time passiveLog) passiveRun_repliesSent passiveRun_room activeRun_room
    passiveRun_synAck_ack (fun _ _ _ h => by cases h) 0 openSyn rfl
    (by decide +kernel)
  refine ⟨activeRun_valid, passiveRun_valid, passiveRun_passive, by decide, by decide, carries_ab, carries_ba,
    extend_time passiveLog, passiveRun_repliesSent, rfl, by decide +kernel, hest, ?_, ?_⟩
  · rw [show pre activeRun 3 = pre (extend activeLog) 3 from rfl, extend_pre_le activeLog 3 (by decide)]
    decide +kernel
  · rw [show pre passiveRun 3 = pre (extend passiveLog) 3 from rfl, extend_pre_le passiveLog 3 (by decide)]
    decide +kernel

end TcpProtoSpec.HandshakeRun
