import TcpProtoSpec.ZeroWindow

/-!
# The endpoint rules are satisfiable by an application's whole connection

`TcpProtoSpec.Satisfiable` gives a protocol log that meets `ValidTrace` and
is finished. Here the same connection is an endpoint log (`Entry`) with the
application on top and the endpoint's own observations between the
segments, and it meets every MUST rule of `EndpointTrace` and is
`EndpointFinished`:

* the application opens actively, IP selects the local address (MUST-44);
* it SENDs "hello", which goes out as the five octets of one segment with PSH
  (`SendDataOk`, MUST-61);
* the peer's "world!" arrives, is acknowledged within 500 ms, and RECEIVE
  returns exactly those six octets (`ReceiveDataOk`);
* the application CLOSEs, and the FIN goes out after all its data
  (`FinAfterCloseOk`);
* each acknowledged segment gives an RTT measurement (RFC 6298, MUST-18),
  the congestion window is set from the initial window (RFC 5681 §3.1), and
  the connection is deleted after TIME-WAIT and the application told it
  closed normally (MUST-12).

Then the do-nothing endpoint: the application SENDs and CLOSEs, and the
endpoint sends nothing more. Its log is correct as far as it goes, but it is
not finished (`EndpointFinished`), since §3.10.4 requires the FIN. Likewise
after an active OPEN with no SYN (§3.10.1, `open_silent_not_finished`), an
ABORT with no deletion, and a timer expiry with no retransmission.
-/

namespace TcpProtoSpec.EndpointSatisfiable

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow

/-! ## Sequence ranges are finite -/

/-- A position in `[lo, lo + n)` of sequence space is `lo + k` for some
`k < n`. -/
theorem inRange32_some {lo : UInt32} {n : Nat} {y : UInt32} (h : inRange32 lo n y = true) :
    ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

/-- A property of every position a segment occupies holds once it holds at
each of its `segLen` positions. -/
theorem forall_occupies (s : Segment) (P : UInt32 → Prop)
    (h : ∀ k < s.segLen, P (s.header.seq + UInt32.ofNat k)) :
    ∀ y, occupies s y = true → P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := inRange32_some hy
  exact h k hk

/-- Nothing is outstanding when SND.UNA = SND.NXT. -/
theorem not_outstanding_of_eq (st : SndState) (h : st.una = st.nxt) (y : UInt32) :
    outstanding st y = false := by
  unfold outstanding
  rw [h, UInt32.sub_self]
  cases hi : st.iss.isSome
  · rfl
  · show inRange32 st.nxt (0 : UInt32).toNat y = false
    cases h' : inRange32 st.nxt (0 : UInt32).toNat y
    · rfl
    · obtain ⟨k, hk, _⟩ := inRange32_some h'
      simp at hk

/-- Nothing is outstanding before ISS is chosen. -/
theorem not_outstanding_of_none (st : SndState) (h : st.iss = none) (y : UInt32) :
    outstanding st y = false := by
  simp [outstanding, h]

/-! ## The connection, with the application -/

/-- What this endpoint fixes: RFC 6298's weights 1/8 and 1/4, a 1 ms clock,
the one-second initial RTO and floor, no maximum; R1 three transmissions,
R2 100 s for data and 3 minutes for a SYN (MUST-23); keep-alives every two
hours (MUST-28), no PUSH flag on SEND (so MUST-61 applies), Nagle on, TTL
64, Fs = Fr = 1/2. -/
def ecfg : EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .count 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

/-- The congestion state set when the connection is established: the RFC
5681 §3.1 initial window for SMSS 1460, min(4*SMSS, max(2*SMSS, 4380)). -/
def cwnd0 : CongestionVars := { cwnd := 4380, ssthresh := 65535, smss := 1460 }

/-- "hello" and "world!". -/
def hello5 : Bytes := [104, 101, 108, 108, 111]
def world6 : Bytes := [119, 111, 114, 108, 100, 33]

/-- The deletion after TIME-WAIT. -/
def twEnd : Nat := 51 + 2 * mslMs

/-- The endpoint log: the protocol log `conn` with the application's calls,
the local address IP selected, the RTT measurements, the congestion state
and the report of the normal close between its segments. -/
def wit : List (Entry Unit) :=
  [.user 0 (.openActive none false none),
   .sourceSelected 0 (.v4 0x0a000001#32),
   .sent openSyn sendMore,
   .received peerSynAck recvMore,
   .rtt 10 9,
   .congestion 10 cwnd0,
   .user 10 (.send hello5 false true),
   .sent hello sendMore,
   .received helloAcked recvMore,
   .rtt 20 9,
   .received world recvMore,
   .sent worldAck sendMore,
   .user 22 (.receive world6),
   .user 30 .close,
   .sent ourFin sendMore,
   .received finAcked recvMore,
   .rtt 40 10,
   .received peerFin recvMore,
   .sent peerFinAck sendMore,
   .wire (.closed twEnd .timeWaitDone),
   .report twEnd .closedNormally]

def witProto : List Event := proj wit

/-- The application releases its name after the peer's ACK of our FIN.
The peer's FIN has not arrived when the orphan timer expires. -/
def orphanWit (t : Nat) : List (Entry Unit) :=
  (wit.take 17 ++ [.user 50 .release]) ++ orphanCloseEntries t

theorem witProto_withPrefix : withPrefix witProto =
    [([], .sent openSyn), (witProto.take 1, .received peerSynAck), (witProto.take 2, .sent hello),
     (witProto.take 3, .received helloAcked), (witProto.take 4, .received world),
     (witProto.take 5, .sent worldAck), (witProto.take 6, .closeRequested 30),
     (witProto.take 7, .sent ourFin), (witProto.take 8, .received finAcked),
     (witProto.take 9, .received peerFin), (witProto.take 10, .sent peerFinAck),
     (witProto.take 11, .closed twEnd .timeWaitDone)] := rfl

theorem wev6 : EventOk exNet exWireConfig agreed (witProto.take 6, .closeRequested 30) := by
  event_rules []

theorem wev7 : EventOk exNet exWireConfig agreed (witProto.take 7, .sent ourFin) := by
  have h1 : ourFin.loc.held = fun _ => false := rfl
  have h2 : ourFin.seg.sackValues = [] := rfl
  have h3 : ourFin.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (witProto.take 7) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem wev8 : EventOk exNet exWireConfig agreed (witProto.take 8, .received finAcked) := by
  event_rules []

theorem wev9 : EventOk exNet exWireConfig agreed (witProto.take 9, .received peerFin) := by
  event_rules []

theorem wev10 : EventOk exNet exWireConfig agreed (witProto.take 10, .sent peerFinAck) := by
  have h1 : peerFinAck.loc.held = fun _ => false := rfl
  have h2 : peerFinAck.seg.sackValues = [] := rfl
  have h3 : peerFinAck.seg.tsValues = [] := rfl
  have h4 : owedReplies agreed (witProto.take 10) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem wev11 : EventOk exNet exWireConfig agreed (witProto.take 11, .closed twEnd .timeWaitDone) := by
  event_rules []

theorem wit_proto_valid : ValidTrace exWireCfgOf 0 exNet 0 agreed (proj wit) := by
  show ValidTrace exWireCfgOf 0 exNet 0 agreed witProto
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
  · rw [witProto_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, wev6, wev7, wev8, wev9, wev10, wev11⟩

theorem wit_proto_finished : ValidFinishedTrace exWireCfgOf 0 exNet 0 agreed (proj wit) := by
  refine ⟨wit_proto_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

theorem wit_length : wit.length = 21 := rfl

theorem wit_prefixes : prefixes wit =
    [([], ((.user 0 (.openActive none false none)) : Entry Unit)),
     (wit.take 1, ((.sourceSelected 0 (.v4 0x0a000001#32)) : Entry Unit)),
     (wit.take 2, ((.sent openSyn sendMore) : Entry Unit)),
     (wit.take 3, ((.received peerSynAck recvMore) : Entry Unit)),
     (wit.take 4, ((.rtt 10 9) : Entry Unit)),
     (wit.take 5, ((.congestion 10 cwnd0) : Entry Unit)),
     (wit.take 6, ((.user 10 (.send hello5 false true)) : Entry Unit)),
     (wit.take 7, ((.sent hello sendMore) : Entry Unit)),
     (wit.take 8, ((.received helloAcked recvMore) : Entry Unit)),
     (wit.take 9, ((.rtt 20 9) : Entry Unit)),
     (wit.take 10, ((.received world recvMore) : Entry Unit)),
     (wit.take 11, ((.sent worldAck sendMore) : Entry Unit)),
     (wit.take 12, ((.user 22 (.receive world6)) : Entry Unit)),
     (wit.take 13, ((.user 30 .close) : Entry Unit)),
     (wit.take 14, ((.sent ourFin sendMore) : Entry Unit)),
     (wit.take 15, ((.received finAcked recvMore) : Entry Unit)),
     (wit.take 16, ((.rtt 40 10) : Entry Unit)),
     (wit.take 17, ((.received peerFin recvMore) : Entry Unit)),
     (wit.take 18, ((.sent peerFinAck sendMore) : Entry Unit)),
     (wit.take 19, ((.wire (.closed twEnd .timeWaitDone)) : Entry Unit)),
     (wit.take 20, ((.report twEnd .closedNormally) : Entry Unit))] := rfl

theorem w0 : wit[0]? = some ((.user 0 (.openActive none false none)) : Entry Unit) := rfl
theorem w1 : wit[1]? = some ((.sourceSelected 0 (.v4 0x0a000001#32)) : Entry Unit) := rfl
theorem w2 : wit[2]? = some ((.sent openSyn sendMore) : Entry Unit) := rfl
theorem w3 : wit[3]? = some ((.received peerSynAck recvMore) : Entry Unit) := rfl
theorem w4 : wit[4]? = some ((.rtt 10 9) : Entry Unit) := rfl
theorem w5 : wit[5]? = some ((.congestion 10 cwnd0) : Entry Unit) := rfl
theorem w6 : wit[6]? = some ((.user 10 (.send hello5 false true)) : Entry Unit) := rfl
theorem w7 : wit[7]? = some ((.sent hello sendMore) : Entry Unit) := rfl
theorem w8 : wit[8]? = some ((.received helloAcked recvMore) : Entry Unit) := rfl
theorem w9 : wit[9]? = some ((.rtt 20 9) : Entry Unit) := rfl
theorem w10 : wit[10]? = some ((.received world recvMore) : Entry Unit) := rfl
theorem w11 : wit[11]? = some ((.sent worldAck sendMore) : Entry Unit) := rfl
theorem w12 : wit[12]? = some ((.user 22 (.receive world6)) : Entry Unit) := rfl
theorem w13 : wit[13]? = some ((.user 30 .close) : Entry Unit) := rfl
theorem w14 : wit[14]? = some ((.sent ourFin sendMore) : Entry Unit) := rfl
theorem w15 : wit[15]? = some ((.received finAcked recvMore) : Entry Unit) := rfl
theorem w16 : wit[16]? = some ((.rtt 40 10) : Entry Unit) := rfl
theorem w17 : wit[17]? = some ((.received peerFin recvMore) : Entry Unit) := rfl
theorem w18 : wit[18]? = some ((.sent peerFinAck sendMore) : Entry Unit) := rfl
theorem w19 : wit[19]? = some ((.wire (.closed twEnd .timeWaitDone)) : Entry Unit) := rfl
theorem w20 : wit[20]? = some ((.report twEnd .closedNormally) : Entry Unit) := rfl
theorem wnone (i : Nat) (h : 21 ≤ i) : wit[i]? = none := List.getElem?_eq_none (by rw [wit_length]; exact h)


/-- Split `h : wit[i]? = some e` into the entries `wit` holds, with `i`
fixed in each. -/
macro "wit_at" i:ident h:ident : tactic => `(tactic| (
  have hlt := (List.getElem?_eq_some_iff.1 $h).1
  rw [wit_length] at hlt
  rcases (show $i:ident = 0 ∨ $i:ident = 1 ∨ $i:ident = 2 ∨ $i:ident = 3 ∨ $i:ident = 4 ∨ $i:ident = 5 ∨ $i:ident = 6 ∨ $i:ident = 7 ∨ $i:ident = 8 ∨ $i:ident = 9 ∨ $i:ident = 10 ∨ $i:ident = 11 ∨ $i:ident = 12 ∨ $i:ident = 13 ∨ $i:ident = 14 ∨ $i:ident = 15 ∨ $i:ident = 16 ∨ $i:ident = 17 ∨ $i:ident = 18 ∨ $i:ident = 19 ∨ $i:ident = 20 by omega) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
  rw [hi] at $h:ident <;>
  simp only [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19,
    w20, Option.some.injEq, reduceCtorEq, Entry.sent.injEq, Entry.received.injEq, Entry.user.injEq,
    Entry.wire.injEq, Entry.report.injEq, Entry.rtt.injEq, Entry.congestion.injEq,
    Entry.timerExpired.injEq, Entry.icmp.injEq, Entry.lossDetected.injEq, Event.closed.injEq,
    and_false, false_and] at $h:ident <;>
  subst hi <;>
  try (exfalso; omega)))

theorem orphanWit_getElem?_wit {t i : Nat} (before : i < 17) :
    (orphanWit t)[i]? = wit[i]? := by
  rw [orphanWit, List.append_assoc, List.getElem?_append_left (by simpa [wit_length] using before),
    List.getElem?_take_of_lt before]

theorem orphan_close_at_deadline : OrphanCloseOk ecfg agreed (orphanWit 60050) := by
  intro i t closed
  have inLog := (List.getElem?_eq_some_iff.1 closed).1
  change i < 20 at inLog
  have atEnd : i = 19 := by
    by_cases before : i < 17
    · rw [orphanWit_getElem?_wit before] at closed
      wit_at i closed
    · rcases (show i = 17 ∨ i = 18 ∨ i = 19 by omega) with rfl | rfl | rfl <;>
        simp [orphanWit, orphanCloseEntries, wit] at closed ⊢
  subst i
  obtain rfl : t = 60050 := by simpa [orphanWit, orphanCloseEntries, wit] using closed.symm
  refine ⟨18, 17, 15, 50, .received finAcked recvMore, inResponse_next _ _, rfl,
    by decide, rfl, by decide +kernel, rfl, by decide +kernel, ?_, ?_, ?_⟩
  · intro m entered beforeExpiry
    rcases (show m = 16 ∨ m = 17 ∨ m = 18 by omega) with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem orphan_close_before_deadline_rejected : ¬ OrphanCloseOk ecfg agreed (orphanWit 60049) := by
  intro ok
  obtain ⟨k, j, n, released, entry, _, _, _, release, _, _, _, _, bound, _⟩ :=
    ok 19 60049 rfl
  have inLog := (List.getElem?_eq_some_iff.1 release).1
  change j < 20 at inLog
  have atRelease : j = 17 := by
    by_cases before : j < 17
    · rw [orphanWit_getElem?_wit before] at release
      wit_at j release
    · rcases (show j = 17 ∨ j = 18 ∨ j = 19 by omega) with rfl | rfl | rfl <;>
        simp [orphanWit, orphanCloseEntries, wit] at release ⊢
  subst j
  obtain rfl : released = 50 := by simpa [orphanWit, orphanCloseEntries, wit] using release.symm
  have : (settingsNow ecfg ((orphanWit 60049).take 17)).finTimeoutMs = 60000 := rfl
  omega

/-- Release precedes the FIN ACK. The RTT sample from that ACK raises the
RTO above its floor and determines when the zero-setting deadline expires. -/
theorem orphan_close_uses_entry_reaction :
    let beforeExpiry := wit.take 13 ++ [.user 23 (.setFinTimeout 0)] ++ (wit.drop 13).take 2 ++
      [.user 31 .release, .received { finAcked with t := 1030 } recvMore, .rtt 1030 1000]
    OrphanCloseAt ecfg agreed (beforeExpiry ++ orphanCloseEntries 4999) 20 4999 ∧
      (4998 : Rat) < (1030 : Rat) + (7 / 2 : Rat) * rtoAtReaction ecfg.rto agreed beforeExpiry 17 := by
  dsimp only
  refine ⟨OrphanCloseAt.of_deadline (j := 16) (n := 17) (releaseTime := 31)
    (entry := .received { finAcked with t := 1030 } recvMore) ?_ (Nat.le_refl _), ?_⟩
  · refine ⟨by decide, rfl, by decide, rfl, by decide +kernel, ?_, ?_, ?_⟩
    · intro m entered beforeExpiry
      change m ≤ 19 at beforeExpiry
      rcases (show m = 18 ∨ m = 19 by omega) with rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

/-- The rules that range over the prefixes of the log, one entry at a time. -/
macro "wit_prefix_rule" : tactic => `(tactic| (
  rw [wit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

theorem ecfg_valid : ecfg.Valid := by
  unfold EndpointConfig.Valid
  refine ⟨by unfold ecfg; decide +kernel, by unfold ecfg; decide +kernel,
    by unfold ecfg; decide +kernel, by unfold ecfg; decide +kernel,
    by unfold ecfg; decide +kernel, by unfold ecfg; decide +kernel,
    by unfold ecfg; decide +kernel, by unfold ecfg; decide +kernel,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, by unfold ecfg; decide +kernel⟩
  · intro cap h
    simp [ecfg] at h
  · intro n h
    simp only [ecfg, Threshold.count.injEq] at h
    omega
  · intro n h
    simp only [ecfg, Threshold.count.injEq] at h
    omega
  · intro r2 h
    simp only [ecfg, Option.some.injEq] at h
    subst h
    trivial
  · intro r2 h
    simp only [ecfg, Option.some.injEq] at h
    subst h
    trivial
  · intro ms h
    simp only [ecfg, Option.some.injEq, Threshold.elapsed.injEq] at h
    omega
  · intro n h
    simp [ecfg] at h

theorem wit_shape : ShapeOk wit := by
  intro e he
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> trivial

theorem wit_times : EntryTimesOk wit := by
  intro i j hij x y hx hy
  have := (List.getElem?_eq_some_iff.1 hy).1
  rw [wit_length] at this
  wit_at i hx <;> wit_at j hy <;> (try subst hx) <;> (try subst hy) <;> first | omega | decide +kernel

theorem wit_sendData : SendDataOk agreed wit := by
  unfold SendDataOk
  wit_prefix_rule

theorem wit_closeReport : CloseReportOk agreed wit := by
  intro i hi
  rw [wit_length] at hi
  constructor
  · intro x m h
    wit_at i h
    all_goals (obtain ⟨rfl, rfl⟩ := h; intro ha; exact absurd ha (by decide +kernel))
  · intro t c h hc
    wit_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨20, twEnd, by decide +kernel, rfl⟩

/-- Before each segment this side sends in `wit`, nothing is outstanding:
ISS is not yet chosen, or SND.UNA = SND.NXT. So no send retransmits. -/
theorem retransmits_none (a : Agreed) (p : List Event) (s : Segment)
    (h : (sndState a p).iss = none ∨ (sndState a p).una = (sndState a p).nxt) (y : UInt32) :
    retransmits a p s y = false := by
  unfold retransmits
  rcases h with h | h
  · rw [not_outstanding_of_none _ h]
    simp
  · rw [not_outstanding_of_eq _ h]
    simp

theorem ne_some_of_isNone {α : Type} {o : Option α} (h : o.isNone = true) (u : α) : o ≠ some u := by
  intro h'
  rw [h'] at h
  cases h

/-- Refute `∃ y, occupies s y = true ∧ P y` by checking the positions of `s`. -/
theorem no_occupied (s : Segment) (P : UInt32 → Prop)
    (h : ∀ k < s.segLen, ¬P (s.header.seq + UInt32.ofNat k)) :
    ¬∃ y, occupies s y = true ∧ P y := by
  rintro ⟨y, hy, hp⟩
  exact forall_occupies s (fun y => ¬P y) h y hy hp

theorem wit_rttClear : RttClearOk ecfg.rto agreed wit := by
  unfold RttClearOk
  wit_prefix_rule

theorem wit_retransmitTiming : RetransmitTimingOk ecfg.rto agreed wit := by
  unfold RetransmitTimingOk
  rw [wit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals
    intro _ y hy
    rw [retransmits_none _ _ _ (by decide +kernel) y] at hy
    cases hy

theorem wit_timerExpiry : TimerExpiryOk ecfg.rto agreed wit := by
  unfold TimerExpiryOk
  wit_prefix_rule

theorem wit_timeoutResend : TimeoutResendOk agreed wit := by
  intro i j t _ h
  wit_at i h

/-- The three RTT measurements: the SYN, "hello" and the FIN, each sent once
and acknowledged, measured on the arrival of its acknowledgment. -/
theorem wit_rttSamples : RttSamplesOk agreed wit := by
  intro k t r h
  wit_at k h
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨3, peerSynAck, recvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨2, openSyn, sendMore, by decide, rfl,
      by decide +kernel, ⟨1000, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj3 : j < 3 := hj
    have hz' : wit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj3] at hz
      exact hz
    wit_at j hz'
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨8, helloAcked, recvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨7, hello, sendMore, by decide, rfl,
      by decide +kernel, ⟨1001, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj8 : j < 8 := hj
    have hz' : wit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj8] at hz
      exact hz
    wit_at j hz'
    all_goals
      obtain ⟨rfl, rfl⟩ := hz'
      exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨15, finAcked, recvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨14, ourFin, sendMore, by decide, rfl,
      by decide +kernel, ⟨1006, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj15 : j < 15 := hj
    have hz' : wit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj15] at hz
      exact hz
    wit_at j hz'
    all_goals
      obtain ⟨rfl, rfl⟩ := hz'
      exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy

/-- Every segment sent once and acknowledged is measured: the SYN at 4,
"hello" at 9, the FIN at 16. -/
theorem wit_rttPerRtt : RttPerRttOk agreed wit := by
  intro i j s n x m hij hj hs hx _ _ hex _
  wit_at i hs <;> wit_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    first
    | (refine ⟨4, by decide, ?_, _, _, rfl⟩; decide +kernel)
    | (refine ⟨9, by decide, ?_, _, _, rfl⟩; decide +kernel)
    | (refine ⟨16, by decide, ?_, _, _, rfl⟩; decide +kernel)

/-- No two segments `wit` sends occupy a common position. -/
theorem wit_r1 : R1Ok ecfg agreed wit := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz _ hox _ hoz
  wit_at i hx <;> wit_at j hz
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals obtain ⟨rfl, rfl⟩ := hz
  all_goals
    exact absurd ⟨y, hox, hoz⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))

theorem wit_r2 : R2Ok ecfg agreed wit := by
  refine ⟨?_, ?_, ?_, fun _ _ _ sent probe => (by
      rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  · intro j z n hz _ y _ hout
    wit_at j hz
    all_goals obtain ⟨rfl, rfl⟩ := hz
    all_goals
      first
      | rw [not_outstanding_of_none _ (by decide +kernel)] at hout
      | rw [not_outstanding_of_eq _ (by decide +kernel)] at hout
    all_goals cases hout
  · intro i t h
    wit_at i h
  · rw [wit_prefixes]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros <;> dsimp only [RetryAckThresholdOk] <;>
      exact fun form => absurd form (by decide +kernel)

theorem wit_timeoutClose : TimeoutCloseOk ecfg agreed wit := by
  intro i t c hc h
  rcases hc with rfl | rfl <;> wit_at i h

theorem wit_keepAlive : KeepAliveOk ecfg agreed wit := by
  unfold KeepAliveOk
  wit_prefix_rule

theorem wit_congestion : CongestionRecordsOk (exWireCfgOf 0) ecfg.rto exNet agreed wit := by
  unfold CongestionRecordsOk CongestionStepOk
  refine ⟨?_, fun i t h => by wit_at i h, ?_, fun i t n h => by wit_at i h⟩
  · wit_prefix_rule
  · intro i x m h _ hrec
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrec (by decide +kernel)

/-- The sums of `CaPerRttOk` are all zero: the one congestion record comes
before any acknowledgment it could follow. -/
theorem wit_caPerRtt : CaPerRttOk agreed wit := by
  intro i j s n x m hij hs hx _ _
  wit_at i hs <;> wit_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals exact Nat.le_trans (Nat.le_of_eq (by decide +kernel)) (Nat.zero_le _)

theorem wit_cwndBound : CwndBoundOk agreed wit := by
  unfold CwndBoundOk
  wit_prefix_rule

theorem wit_eceTimer : EceTimerOk ecfg.rto agreed wit := by
  refine ⟨?_, ?_⟩
  · intro i x m h _ hece
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)
  · intro i x m h _ hece
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem wit_ecnResponse : EcnResponseOk agreed wit := by
  intro i x m pc h _ hece
  wit_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hece (by decide +kernel)

theorem wit_cwndReduced : CwndReducedOk agreed wit := by
  refine ⟨?_, fun i t h => by wit_at i h, ?_, fun i t h => by wit_at i h⟩
  · intro i t c pc h hpc
    wit_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hpc (ne_some_of_isNone (by decide +kernel) pc)
  · intro i x m pc h _ hece
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem wit_urgentReport : UrgentReportOk agreed wit := by
  intro i x m h _ _ _ _ _ _ uOff hu
  wit_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)

theorem wit_sendUrgent : SendUrgentOk agreed wit := by
  unfold SendUrgentOk
  rw [wit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (intro _ _ _ iss _; rfl)

theorem wit_windowUpdateBacked : WindowUpdateBackedOk agreed wit := by
  intro i x m h _ hba _ h0
  wit_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact absurd hba (by decide +kernel)
    | exact absurd h0 (by decide +kernel)

theorem wit_userCallsState : UserCallsStateOk agreed wit := by
  unfold UserCallsStateOk
  wit_prefix_rule

theorem wit_open : OpenOk exNet wit := by
  refine ⟨?_, fun i t c e h => by wit_at i h⟩
  intro i t c h
  wit_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals try first
    | (rintro l (⟨b, r, h⟩ | h) <;> cases h)
    | (intro b r h; cases h; done)
    | (intro l b r h; cases h; done)
  · intro b r h _ _ j x m hij hx hsyn _
    cases h
    wit_at j hx
    all_goals obtain ⟨rfl, rfl⟩ := hx
    all_goals first
      | exact absurd hsyn (by decide +kernel)
      | exact ⟨1, 0, .v4 0x0a000001#32, by decide, by decide, rfl, fun n hn => by
          rw [w2] at hn
          cases hn
          rfl⟩
  · intro l b r h
    cases h
    exact ⟨rfl, by decide +kernel⟩

theorem wit_push : PushOk ecfg agreed wit := by
  intro _
  wit_prefix_rule

theorem wit_icmp : IcmpOk ecfg agreed wit := by
  refine ⟨fun i t c h => by wit_at i h, fun i t e h => by wit_at i h⟩

theorem wit_ipFields : IpFieldsOk ecfg wit := by
  unfold IpFieldsOk
  rw [wit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals
    split
    · next r hr => exact absurd hr (ne_some_of_isNone (by decide +kernel) r)
    · intro _ hr
      exact absurd hr (by decide +kernel)

theorem wit_lossRecovery : LossRecoveryOk agreed wit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y h
    wit_at i h
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m h hr
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i x m h hr
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i j s n x m h hr
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i t y h
    wit_at i h
  · intro i s n e r hi _ he _ hlen7
    wit_at i hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals exact absurd (congrArg Option.isSome he) (by rw [Option.isSome_some]; decide +kernel)

theorem wit_localAddress : LocalAddressOk wit := by
  intro i j x m hij hx
  wit_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩ <;> wit_at i hy <;> obtain ⟨rfl, rfl⟩ := hy <;> rfl

theorem wit_returnRoute : ReturnRouteFromOptionOk wit := by
  intro x m h hr
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq,
    false_or, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact absurd hr (by decide +kernel)

theorem wit_sendAfterClose : SendAfterCloseOk wit := by
  unfold SendAfterCloseOk
  wit_prefix_rule

theorem wit_finAfterClose : FinAfterCloseOk agreed wit := by
  unfold FinAfterCloseOk
  wit_prefix_rule

theorem wit_abortCall : AbortCallOk wit := by
  unfold AbortCallOk
  wit_prefix_rule

theorem wit_receiveData : ReceiveDataOk agreed wit := by
  unfold ReceiveDataOk
  wit_prefix_rule

theorem wit_abortClose : AbortCloseOk exNet TcpProtoSpec.exWireConfig agreed wit := by
  intro i t h
  wit_at i h

theorem wit_refused : RefusedOk exNet agreed wit := by
  unfold RefusedOk
  wit_prefix_rule

theorem wit_closeCall : CloseCallOk agreed wit := by
  refine ⟨fun i t h => by wit_at i h, ?_⟩
  intro i t h _ hph
  wit_at i h
  all_goals exact absurd hph (by decide +kernel)

theorem wit_lossDetected : LossDetectedOk agreed wit := by
  unfold LossDetectedOk
  wit_prefix_rule

theorem wit_synRequiresOpen : SynRequiresOpenOk agreed wit := by
  unfold SynRequiresOpenOk
  wit_prefix_rule

theorem wit_userTimeout : UserTimeoutOk agreed wit := by
  refine ⟨fun i t h => by rcases h with h | h <;> wit_at i h, fun i t h => by wit_at i h⟩

theorem wit_reportSound : ReportSoundOk ecfg agreed wit := by
  intro i t r h
  wit_at i h
  obtain ⟨rfl, rfl⟩ := h
  exact .inl ⟨19, twEnd, .timeWaitDone, by decide +kernel, rfl, Or.inr (Or.inl rfl)⟩

/-- The active side sends no <SYN,ACK>. -/
theorem wit_timestampOffer : TimestampOfferOk agreed wit false := by
  refine ⟨fun j x m h hsa => ?_, fun i x m h _ => ?_⟩
  · wit_at j h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hsa (by decide +kernel)
  · wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals decide +kernel

theorem wit_challengeThrottle : ChallengeThrottleOk (exWireCfgOf 0) ecfg agreed wit := by
  intro i x m h
  wit_at i h <;> (obtain ⟨rfl, rfl⟩ := h
                  exact ⟨fun hh => absurd hh (by decide), fun hth => absurd hth (by decide)⟩)

/-- MUST-8: the SYN's ISS is the clock plus F() (`IsnFormulaOk`). -/
theorem wit_isnClockDriven : IsnClockDrivenOk exNet (exWireCfgOf 0) agreed wit false := by
  intro _
  unfold IsnFormulaOk
  wit_prefix_rule


end TcpProtoSpec.EndpointSatisfiable
