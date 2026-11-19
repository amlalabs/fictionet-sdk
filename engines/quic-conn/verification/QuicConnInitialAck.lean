import QuicConnSettle

/-!
# QUIC connection: a client's owed Initial ACK at the smallest table (review 1441 QUIC-H2)

A client's later Initial ACK goes in a packet padded to 1200 bytes (RFC 9000
section 14.1). PADDING counts in flight (RFC 9002 section 2), so the packet
takes a row, and `Step.send`'s `room` keeps the last row for the PTO probe
(RFC 9002 section 6.2.4). With `sentLimit = 2` and one row held no in-flight
packet can carry the ACK at once (`later_owed_no_row`, QuicConnDutiesWitness).
With Handshake keys installed RFC 9001 section 4.9 also forbids a PING in the
Initial packet unless it is the probe (`OldLevelFrame`). A packet that is not in
flight cannot carry it either: `Step.send` allows one ACK frame, far short of
1200 bytes (`later_owed_not_enabled`, QuicConnInitialAckWitness), so the ACK
waits for the PTO probe.

This file proves that the row is never what holds the ACK back for long. While
the client handshakes with its Initial keys kept, every Initial packet it sends
carries an ACK frame (`ackPiggyback`, `ackOnly`), and that frame covers the
largest processed packet (`AckCurrent`); every Handshake packet it sends
discards the Initial space and the duty with it (RFC 9001 section 4.9.1). So
the only way the client's own steps get past an expired PTO is a send that
meets the duty.

* `initial_send_acks`, `handshake_send_discards`, `client_send_escapes`: the
  sends.
* `initial_ack_by`: under `Urgent` and `Punctual`, the owed ACK of the largest
  processed Initial packet is sent, or the Initial space is discarded, by
  `InitialAckBound`: two waits, each the larger of the time threshold and one
  PTO period, the second at one more backoff. The escapes are the peer's (a
  packet or a Retry arrives), the handshake's end, a stuck PTO or probe, or the
  ACK stuck while two rows are free (then `ack_enabled` names what is
  missing: none of it is the table). The table is not among them.
-/

namespace QuicConnSpec

open QuicSpec

/-! ## The client's sends while it waits -/

/-- RFC 9000 sections 13.2.1 and 13.2.3: every Initial packet a live client
sends while it owes an acknowledgment carries an ACK frame, and that frame
covers the largest processed packet. So when the owed number is the largest
processed one, every Initial send meets the duty. A send past the number
space or past the keys closes the connection silently. -/
theorem initial_send_acks {s t : Machine} {number x bytes d : Nat} {header : Header}
    {frames : List Frame} {out : List Effect} (r : Reachable s) (live : Live s.phase)
    (h : Step s (.send .initial x bytes header frames) out t)
    (owed : s.ackOwed .initial number = some d)
    (ready : (Space.initial, number) ∉ s.pendingStreamPackets)
    (top : ∀ j, Processed s .initial j → j ≤ number) :
    Meets s (.ack .initial number) (.send .initial x bytes header frames) out ∨ ¬ Live t.phase := by
  match h with
  | .send ok _ =>
      have framesValid := ok.framesValid
      have ackOnly := ok.ackOnly
      have ackPiggyback := ok.ackPiggyback
      left
      have frame : ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ frames := by
        by_cases el : frames.any Eliciting = true
        · exact ackPiggyback live el ⟨number, d, owed, ready⟩
        · exact ackOnly live (by simpa using el)
      obtain ⟨largest, delay, first, ranges, ecn, mem⟩ := frame
      have proc : Processed s .initial number :=
        ⟨reachable_owed_received r .initial number (by rw [owed]; simp), ready⟩
      have current := (framesValid _ mem).2.2.2.1 number proc top
      obtain ⟨lo, hi, inR, loLe, leHi⟩ := current
      refine ⟨x, bytes, header, frames, rfl, by simp, _, mem, ?_⟩
      simp only [Frame.ackCovers, Frame.ackRanges, List.any_eq_true, decide_eq_true_eq]
      exact ⟨(lo, hi), inR, loLe, leHi⟩
  | .exhaust .. => exact .inr (by simp [silence, Live])
  | .keysExhausted .. => exact .inr (by simp [silence, Live])

/-- RFC 9001 section 4.9.1: "a client MUST discard Initial keys when it first
sends a Handshake packet". A send past the number space or the keys closes
the connection silently. -/
theorem handshake_send_discards {s t : Machine} {x bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect} (client : s.role = .client)
    (h : Step s (.send .handshake x bytes header frames) out t) :
    t.discarded .initial = true ∨ ¬ Live t.phase := by
  cases h with
  | send =>
      left
      simp [recordSend, client, discard]
  | exhaust => exact .inr (by simp [silence, Live])
  | keysExhausted => exact .inr (by simp [silence, Live])

/-- A live client sends no 1-RTT packet while it handshakes (`applicationReady`);
a send past the number space or the keys closes the connection silently. -/
theorem application_send_closes {s t : Machine} {x bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect} (client : s.role = .client)
    (handshaking : s.phase = .handshaking)
    (h : Step s (.send .application x bytes header frames) out t) : ¬ Live t.phase := by
  match h with
  | .send ok _ =>
      have ready := ok.applicationReady
      rcases ready rfl with ne | server
      · exact absurd handshaking ne
      · rw [client] at server; cases server
  | .exhaust .. => simp [silence, Live]
  | .keysExhausted .. => simp [silence, Live]

/-- Every send of a live handshaking client that owes the acknowledgment of
its largest processed Initial packet meets that duty, discards the Initial
space, or ends the connection. -/
theorem client_send_escapes {s t : Machine} {sp : Space} {number x bytes d : Nat}
    {header : Header} {frames : List Frame} {out : List Effect} (r : Reachable s)
    (live : Live s.phase) (client : s.role = .client) (handshaking : s.phase = .handshaking)
    (h : Step s (.send sp x bytes header frames) out t)
    (owed : s.ackOwed .initial number = some d)
    (ready : (Space.initial, number) ∉ s.pendingStreamPackets)
    (top : ∀ j, Processed s .initial j → j ≤ number) :
    Meets s (.ack .initial number) (.send sp x bytes header frames) out ∨
      t.discarded .initial = true ∨ ¬ Live t.phase := by
  cases sp with
  | initial =>
      rcases initial_send_acks r live h owed ready top with m | l
      · exact .inl m
      · exact .inr (.inr l)
  | handshake => exact .inr (handshake_send_discards client h)
  | application => exact .inr (.inr (application_send_closes client handshaking h))

#print axioms initial_send_acks
#print axioms handshake_send_discards
#print axioms application_send_closes
#print axioms client_send_escapes

/-! ## What the other steps keep -/

/-- No step but a packet from the peer records a received number. -/
theorem step_received_back {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (np : ∀ p, ev ≠ .packet p) {sp : Space} {j : Nat} (got : t.received sp j = true) :
    s.received sp j = true := by
  cases h
  case send => rwa [record_send_fields.2.1] at got
  case acked => rwa [(acknowledge_fields _ _ _).2.1] at got
  case lost => rwa [(lose_fields _ _).2.1] at got
  case completeServer => simpa [discard] using got
  all_goals first | exact got | exact absurd rfl (np _)

theorem acknowledge_pending (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).pendingStreamPackets = s.pendingStreamPackets := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_pending (s : Machine) (record : Sent) :
    (lose s record).pendingStreamPackets = s.pendingStreamPackets := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_pending (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).pendingStreamPackets = s.pendingStreamPackets := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_pending (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    (recordSend s space number bytes header frames).pendingStreamPackets = s.pendingStreamPackets := by
  have base := send_frames_pending header.address s frames
  simp only [recordSend]
  split
  · simpa [discard] using base
  · simpa using base

/-- No step but a packet from the peer adds a packet waiting for the stream
engine. -/
theorem step_pending_back {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (np : ∀ p, ev ≠ .packet p) {x : Space × Nat} (pending : x ∈ t.pendingStreamPackets) :
    x ∈ s.pendingStreamPackets := by
  cases h
  case streamProcessed => exact List.mem_of_mem_erase pending
  case send => rwa [record_send_pending] at pending
  case acked => rwa [acknowledge_pending] at pending
  case lost => rwa [lose_pending] at pending
  case completeServer => simpa [discard] using pending
  all_goals first | exact pending | exact absurd rfl (np _)


/-- A client's step that is not a send, a loss, a probe, a packet from the peer
or a Retry keeps the time the recovery timer was set. -/
theorem step_timer_set {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (client : s.role = .client) (np : ∀ p, ev ≠ .packet p)
    (nr : ∀ peer token, ev ≠ .retry peer token)
    (ns : ∀ sp x bytes header frames, ev ≠ .send sp x bytes header frames)
    (nl : ∀ sp x, ev ≠ .lost sp x) (npr : ∀ sp, ev ≠ .probe sp) : t.timerSet = s.timerSet := by
  cases h
  case acked => exact congrArg (fun v => v.2.1) (acknowledge_timer_view _ _ _)
  case completeServer => exact absurd (client.symm.trans ‹s.role = .server›) (by decide)
  all_goals first
    | rfl
    | exact absurd rfl (np _)
    | exact absurd rfl (nr _ _)
    | exact absurd rfl (ns _ _ _ _ _)
    | exact absurd rfl (nl _ _)
    | exact absurd rfl (npr _)

/-- An owed probe stays owed across a client's step that is not a send or a
packet from the peer, while the connection stays live. -/
theorem step_probe_kept {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (client : s.role = .client) (np : ∀ p, ev ≠ .packet p)
    (nr : ∀ peer token, ev ≠ .retry peer token)
    (ns : ∀ sp x bytes header frames, ev ≠ .send sp x bytes header frames)
    {sp : Space} (owed : s.probeOwed = some sp) (live : Live t.phase) :
    ∃ sp', t.probeOwed = some sp' := by
  cases h
  case acked => exact ⟨sp, by rw [← owed]; exact congrArg (fun v => v.2.2.2.2.2) (acknowledge_watched _ _ _)⟩
  case lost => exact ⟨sp, by rw [← owed]; exact congrArg (fun v => v.2.2.2.2.2) (lose_watched _ _)⟩
  case probe => exact ⟨_, rfl⟩
  case completeServer => exact absurd (client.symm.trans ‹s.role = .server›) (by decide)
  all_goals first
    | exact ⟨sp, owed⟩
    | exact absurd rfl (np _)
    | exact absurd rfl (nr _ _)
    | exact absurd rfl (ns _ _ _ _ _)
    | exact absurd live (by simp [Live, silence, closing, draining])

/-- RFC 9002 section 6.2.1: before confirmation the PTO period is the same in
every space and carries no ACK delay. -/
theorem pto_period_unconfirmed (rtt : Rtt) (space : Space) (mad count : Nat) :
    PtoPeriod rtt space false mad count = PtoPeriod rtt .initial false 0 count := by
  simp [PtoPeriod, RttSpec.Quic.pto]

theorem pto_period_mono (rtt : Rtt) {a b : Nat} (ab : a ≤ b) :
    PtoPeriod rtt .initial false 0 a ≤ PtoPeriod rtt .initial false 0 b := by
  rw [pto_period_pow rtt .initial false 0 a, pto_period_pow rtt .initial false 0 b]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ab)

/-! ## The wait -/

/-- One wait of `initial_ack_by`: the larger of the time threshold and the PTO
period at backoff `count`, from the RTT estimate of `s`. -/
def AckWait (s : Machine) (count : Nat) : Nat :=
  max (LossDelay s.rtt) (PtoPeriod s.rtt .initial false 0 count)

/-- The time by which `initial_ack_by` promises the ACK, from the state where it
became owed: two waits, the second one backoff later (a PTO loss can come
first when the table is full). -/
def InitialAckBound (s : Machine) : Nat :=
  s.now + AckWait s s.ptoCount + AckWait s (s.ptoCount + 1)

/-- RFC 9002 Appendix A.8: a live handshaking client that has no proof the
server validated its address has a wake time no later than the time
threshold after its oldest held packet or one PTO period after its last
ack-eliciting send or its timer; and once that time has come, a PTO or a loss
is due. `rowsBy`, `lastBy` and `timerBy` bound those times. -/
theorem wake_bound {s : Machine} (r : Reachable s) (live : Live s.phase)
    (client : s.role = .client) (handshaking : s.phase = .handshaking)
    (waiting : ¬ PeerValidated s) {T X c : Nat}
    (rowsBy : ∀ sp x rec, s.sent sp x = some rec → rec.acknowledged = false → rec.lost = false →
      rec.time ≤ T)
    (lastBy : ∀ sp l, s.lastEliciting sp = some l → l ≤ T) (timerBy : s.timerSet ≤ X)
    (countBy : s.ptoCount ≤ c) :
    ∃ d, WakeAt s d ∧ d ≤ max (T + LossDelay s.rtt) (max T X + PtoPeriod s.rtt .initial false 0 c) ∧
      (d ≤ s.now → (∃ sp, PtoDue s sp) ∨ ∃ sp x, Due s (.loss sp x)) := by
  have notBlocked : ¬ AmplificationBlocked s := fun b => by rw [b.1] at client; cases client
  have unconf : decide (s.phase = .confirmed) = false := by simp [handshaking]
  have period : PtoPeriod s.rtt .initial false 0 s.ptoCount ≤ PtoPeriod s.rtt .initial false 0 c :=
    pto_period_mono s.rtt countBy
  have due_of : ∀ sp d, PtoAt s sp d → d ≤ s.now → ∃ sp, PtoDue s sp := fun sp d at_ le => by
    obtain ⟨sp', d', at', le', least⟩ := earliest_pto at_
    exact ⟨sp', d', at', by omega, least⟩
  by_cases lp : LossPending s
  · obtain ⟨sp, x, rec, later, -, row, ua, ul, fl, pa, lt, acked⟩ := lp
    have time := rowsBy sp x rec row ua ul
    refine ⟨_, .lossTime row ua ul fl pa lt acked, ?_, fun le => .inr ⟨sp, x, live, rec, row,
      ua, ul, fl, pa, later, lt, acked, .inr le⟩⟩
    exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  by_cases elig : ∃ sp, PtoEligible s sp
  · obtain ⟨sp, el⟩ := elig
    obtain ⟨x, rec, row, ua, ul, eli⟩ := el.2.1
    obtain ⟨last, hl, -⟩ := timer_armed r row ua ul eli
    have at_ : PtoAt s sp (last + PtoPeriod s.rtt sp (decide (s.phase = .confirmed))
        (peerMaxAckDelay s) s.ptoCount) := ⟨live, notBlocked, lp, .inl ⟨el, last, hl, rfl⟩⟩
    refine ⟨_, .pto at_, ?_, fun le => .inl (due_of _ _ at_ le)⟩
    rw [unconf, pto_period_unconfirmed]
    have := lastBy sp last hl
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
  · have at_ : PtoAt s (if s.writeKeys .handshake = true then .handshake else .initial)
        (s.timerSet + PtoPeriod s.rtt (if s.writeKeys .handshake = true then .handshake else .initial)
          false 0 s.ptoCount) :=
      ⟨live, notBlocked, lp, .inr ⟨waiting, fun other e => elig ⟨other, e⟩, rfl, rfl⟩⟩
    refine ⟨_, .pto at_, ?_, fun le => .inl (due_of _ _ at_ le)⟩
    rw [pto_period_unconfirmed]
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

#print axioms step_timer_set
#print axioms step_probe_kept
#print axioms wake_bound

/-! ## The guarantee -/

/-- How `initial_ack_by` can end at step `k` without the clock reaching its
bound: the ACK is sent; the Initial space is discarded (the duty goes with
it); the client is no longer handshaking (completed, closing or closed); the
peer acts (a packet or a Retry arrives); an expired PTO or an owed probe could
not be acted on (`Stuck`); or the ACK could not be sent while two rows were
free, which `ack_enabled` puts on the peer, the path and the window, never on
the table. -/
def AckEscape (tr : Trace) (k number : Nat) : Prop :=
  Meets (tr.state k) (.ack .initial number) (tr.event k) (tr.output k) ∨
  (tr.state (k + 1)).discarded .initial = true ∨
  (tr.state (k + 1)).phase ≠ .handshaking ∨
  (∃ p, tr.event k = .packet p) ∨ (∃ peer token, tr.event k = .retry peer token) ∨
  (Stuck tr k (.ack .initial number) ∧
    AtMost (SentHeld (tr.state k)) ((tr.state k).config.sentLimit - 2)) ∨
  (∃ sp, Stuck tr k (.pto sp)) ∨ (∃ sp, Stuck tr k (.probe sp))

/-- What holds at every step `j` of the window that starts at `n`, before any
escape. -/
structure AckWaiting (tr : Trace) (n number j : Nat) : Prop where
  le : n ≤ j
  role : (tr.state j).role = .client
  phase : (tr.state j).phase = .handshaking
  owed : ∃ d, (tr.state j).ackOwed .initial number = some d ∧ d ≤ (tr.state n).now
  received : ∀ x, (tr.state j).received .initial x = true → (tr.state n).received .initial x = true
  ready : (Space.initial, number) ∉ (tr.state j).pendingStreamPackets
  peer : PeerView (tr.state j) = PeerView (tr.state n)
  last : ∀ sp, LastKept (tr.state n) (tr.state j) sp
  rows : ∀ sp x rec, (tr.state j).sent sp x = some rec → rec.acknowledged = false →
    rec.lost = false → (tr.state n).sent sp x = some rec
  config : (tr.state j).config = (tr.state n).config

/-- The four stages of the window: before any row is freed (A); after one
row is freed by a loss, with one more backoff (B); with two rows free (C); with
a probe owed (P). In each the clock is within its bound. -/
def AckStage (tr : Trace) (n j : Nat) : Prop :=
  let s0 := tr.state n
  let s := tr.state j
  let b1 := s0.now + AckWait s0 s0.ptoCount
  (s.ptoCount ≤ s0.ptoCount ∧ s.timerSet ≤ s0.now ∧ s.now ≤ b1) ∨
  (s.ptoCount ≤ s0.ptoCount + 1 ∧ s.timerSet ≤ b1 ∧ s.now ≤ InitialAckBound s0 ∧
    AtMost (SentHeld s) (s0.config.sentLimit - 1)) ∨
  (AtMost (SentHeld s) (s0.config.sentLimit - 2) ∧ s.now ≤ InitialAckBound s0) ∨
  ((∃ sp, s.probeOwed = some sp) ∧ s.now ≤ InitialAckBound s0)

theorem ack_stage_now {tr : Trace} {n j : Nat} (st : AckStage tr n j) :
    (tr.state j).now ≤ InitialAckBound (tr.state n) := by
  simp only [AckStage, InitialAckBound] at st ⊢
  omega


/-- What a loss does to the backoff, the timer, the owed probe and the row. -/
theorem lost_facts {s t : Machine} {sp : Space} {x : Nat} {out : List Effect}
    (h : Step s (.lost sp x) out t) :
    t.ptoCount ≤ s.ptoCount + 1 ∧ t.timerSet = s.now ∧ t.probeOwed = s.probeOwed ∧
      SentHeld s (sp, x) := by
  cases h with
  | lost live sent unacked once cause =>
      refine ⟨?_, ?_, ?_, ⟨_, sent, unacked, once⟩⟩
      · rw [lose_backoff]
        rcases cause with ⟨_, c⟩ | ⟨_, c⟩ <;> simp only [c] <;> omega
      · exact congrArg (fun v => v.2.1) (lose_timer_view _ _)
      · exact congrArg (fun v => v.2.2.2.2.2) (lose_watched _ _)

/-- One step of the window: unless step `j` is an escape, the facts of
`AckWaiting` and a stage of `AckStage` carry to step `j + 1`. -/
theorem ack_waiting_step (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {n number j : Nat} (jlt : j < tr.steps) (w : AckWaiting tr n number j)
    (st : AckStage tr n j) (notEsc : ¬ AckEscape tr j number)
    (top : ∀ x, (tr.state n).received .initial x = true → x ≤ number)
    (waiting : ¬ PeerValidated (tr.state n)) :
    AckWaiting tr n number (j + 1) ∧ AckStage tr n (j + 1) := by
  classical
  have h := tr.step jlt
  have r := tr.reachable (Nat.le_of_lt jlt)
  have n_le : n ≤ tr.steps := by have := w.le; omega
  have r0 := tr.reachable n_le
  have live : Live (tr.state j).phase := .inl w.phase
  simp only [AckEscape, not_or, not_exists, not_and] at notEsc
  obtain ⟨noMeet, kept, hs, np, nr, noAckStuck, noPto, noProbe⟩ := notEsc
  have phase' : (tr.state (j + 1)).phase = .handshaking := Classical.not_not.mp hs
  obtain ⟨d, owedJ, dle⟩ := w.owed
  have topJ : ∀ x, Processed (tr.state j) .initial x → x ≤ number :=
    fun x p => top x (w.received x p.1)
  have ns : ∀ sp x b hd f, tr.event j ≠ .send sp x b hd f := by
    intro sp x b hd f e
    rw [e] at h
    rcases client_send_escapes r live w.role w.phase h owedJ w.ready topJ with m | dis | l
    · exact noMeet (by rw [e]; exact m)
    · exact kept dis
    · exact l (.inl phase')
  have heldSub : ∀ x, SentHeld (tr.state (j + 1)) x → SentHeld (tr.state j) x := by
    intro x ⟨rec, at_, ua, ul⟩
    rcases step_held h at_ ua ul with old | ⟨_, _, _, e, _⟩
    · exact ⟨rec, old, ua, ul⟩
    · exact absurd e (ns _ _ _ _ _)
  have w' : AckWaiting tr n number (j + 1) := by
    refine ⟨by have := w.le; omega, (step_role h).trans w.role, phase', ?_,
      fun x got => w.received x (step_received_back h np got),
      fun pend => w.ready (step_pending_back h np pend),
      (step_peer_view h np nr).trans w.peer, fun sp => ?_, fun sp x rec at_ ua ul => ?_,
      (step_config h).trans w.config⟩
    · rcases step_owed (reachable_owed_received r) h owedJ with ⟨d', o', le'⟩ | m | g
      · exact ⟨d', o', by omega⟩
      · exact absurd m noMeet
      · exact absurd g kept
    · rcases step_last_eliciting h sp with k | ⟨_, _, _, _, e, _⟩
      · exact (w.last sp).trans k
      · exact absurd e (ns _ _ _ _ _)
    · rcases step_held (k := (sp, x)) h at_ ua ul with old | ⟨_, _, _, e, _⟩
      · exact w.rows sp x rec old ua ul
      · exact absurd e (ns _ _ _ _ _)
  refine ⟨w', ?_⟩
  -- The facts `wake_bound` reads at step `j`.
  have f0 := reachable_timer_facts r0
  have rowsBy : ∀ sp x rec, (tr.state j).sent sp x = some rec → rec.acknowledged = false →
      rec.lost = false → rec.time ≤ (tr.state n).now :=
    fun sp x rec at_ ua ul => f0.rowsPast sp x rec (w.rows sp x rec at_ ua ul)
  have lastBy : ∀ sp l, (tr.state j).lastEliciting sp = some l → l ≤ (tr.state n).now := by
    intro sp l hl
    rcases w.last sp with same | gone
    · rw [same] at hl; exact f0.lastPast sp l hl
    · rw [gone] at hl; cases hl
  have rttEq : (tr.state j).rtt = (tr.state n).rtt := congrArg Prod.snd w.peer
  have waitingJ : ¬ PeerValidated (tr.state j) := by
    rintro (srv | conf | ⟨x, acked⟩)
    · rw [w.role] at srv; cases srv
    · rw [w.phase] at conf; cases conf
    · have e : (tr.state j).peerAcked = (tr.state n).peerAcked := congrArg Prod.fst w.peer
      rw [e] at acked
      exact waiting (.inr (.inr ⟨x, acked⟩))
  have nowNJ : (tr.state n).now ≤ (tr.state j).now := trace_now_mono tr w.le (Nat.le_of_lt jlt)
  have configJ : (tr.state j).config.sentLimit = (tr.state n).config.sentLimit := by rw [w.config]
  simp only [AckStage] at st ⊢
  by_cases adv : Advances tr j
  · obtain ⟨_, c', ev, fwd⟩ := adv
    have adv : Advances tr j := ⟨jlt, c', ev, fwd⟩
    have dueAck : Due (tr.state j) (.ack .initial number) := ⟨live, d, owedJ, by omega⟩
    have full : ¬ AtMost (SentHeld (tr.state j)) ((tr.state n).config.sentLimit - 2) := by
      intro am
      rw [← configJ] at am
      exact noAckStuck ⟨adv, dueAck, urgent j adv _ trivial dueAck⟩ am
    have noOwedProbe : ∀ sp, (tr.state j).probeOwed ≠ some sp := fun sp o =>
      noProbe sp ⟨adv, ⟨live, o⟩, urgent j adv _ trivial ⟨live, o⟩⟩
    have advance : ∀ X c, (tr.state j).timerSet ≤ X → (tr.state j).ptoCount ≤ c →
        c' ≤ max ((tr.state n).now + LossDelay (tr.state n).rtt)
          (max (tr.state n).now X + PtoPeriod (tr.state n).rtt .initial false 0 c) := by
      intro X c tb cb
      obtain ⟨d0, wake, bound, passed⟩ := wake_bound r live w.role w.phase waitingJ rowsBy lastBy tb cb
      rw [rttEq] at bound
      by_cases early : (tr.state j).now < d0
      · exact Nat.le_trans (punctual j c' jlt ev d0 wake early) bound
      · rcases passed (by omega) with ⟨sp, pd⟩ | ⟨sp, x, ld⟩
        · exact absurd ⟨adv, pd, urgent j adv (.pto sp) trivial pd⟩ (noPto sp)
        · exact absurd (loss_enabled ld) (urgent j adv _ trivial ld)
    have tle : (tr.state (j + 1)).now ≤ max (tr.state j).now c' := by
      rcases step_now h with same | ⟨c2, e2, t2⟩
      · rw [same]; exact Nat.le_max_left _ _
      · rw [ev] at e2
        cases e2
        exact Nat.le_of_eq t2
    have count : (tr.state (j + 1)).ptoCount ≤ (tr.state j).ptoCount := by
      rcases step_backoff h with le | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩
      · exact le
      · rw [ev] at e; cases e
      · rw [ev] at e; cases e
    have timer : (tr.state (j + 1)).timerSet = (tr.state j).timerSet :=
      step_timer_set h w.role np nr ns (fun _ _ e => by rw [ev] at e; cases e)
        (fun _ e => by rw [ev] at e; cases e)
    have wait0 : PtoPeriod (tr.state n).rtt .initial false 0 (tr.state n).ptoCount ≤
        AckWait (tr.state n) (tr.state n).ptoCount := Nat.le_max_right _ _
    have wait1 : PtoPeriod (tr.state n).rtt .initial false 0 ((tr.state n).ptoCount + 1) ≤
        AckWait (tr.state n) ((tr.state n).ptoCount + 1) := Nat.le_max_right _ _
    have loss0 : LossDelay (tr.state n).rtt ≤ AckWait (tr.state n) (tr.state n).ptoCount :=
      Nat.le_max_left _ _
    rcases st with ⟨cA, tA, nA⟩ | ⟨cB, tB, nB, hB⟩ | ⟨hC, -⟩ | ⟨⟨sp, o⟩, -⟩
    · have b := advance _ _ tA cA
      rw [Nat.max_self] at b
      left
      refine ⟨by omega, by omega, Nat.le_trans tle (Nat.max_le.mpr ⟨nA, ?_⟩)⟩
      exact Nat.le_trans b (Nat.max_le.mpr ⟨by omega, by omega⟩)
    · have b := advance _ _ tB cB
      rw [Nat.max_eq_right (Nat.le_add_right _ _)] at b
      right; left
      refine ⟨by omega, by omega, Nat.le_trans tle (Nat.max_le.mpr ⟨nB, ?_⟩),
        AtMost.mono heldSub hB⟩
      simp only [InitialAckBound]
      exact Nat.le_trans b (Nat.max_le.mpr ⟨by omega, by omega⟩)
    · exact absurd hC full
    · exact absurd o (noOwedProbe sp)
  · have tnow : (tr.state (j + 1)).now = (tr.state j).now := by
      rcases step_now h with same | ⟨c2, e2, t2⟩
      · exact same
      · rw [t2]
        refine Nat.max_eq_left (Nat.le_of_not_lt fun lt => adv ⟨jlt, c2, e2, lt⟩)
    have bound : (tr.state (j + 1)).now ≤ InitialAckBound (tr.state n) := by
      rw [tnow]; exact ack_stage_now (by simpa only [AckStage] using st)
    by_cases isProbe : ∃ sp, tr.event j = .probe sp
    · obtain ⟨sp, e⟩ := isProbe
      rw [e] at h
      right; right; right
      exact ⟨⟨sp, (probe_step h).1⟩, bound⟩
    by_cases isLost : ∃ sp x, tr.event j = .lost sp x
    · obtain ⟨sp, x, e⟩ := isLost
      rw [e] at h
      obtain ⟨cl, tl, pl, heldX⟩ := lost_facts h
      have within := fun y hy => lost_unheld h (x := y) hy
      rcases st with ⟨cA, tA, nA⟩ | ⟨cB, tB, nB, hB⟩ | ⟨hC, nC⟩ | ⟨⟨sp', o⟩, nP⟩
      · right; left
        have all := reachable_sent_held r
        rw [configJ] at all
        exact ⟨by omega, by rw [tl]; simp only [InitialAckBound] at bound ⊢; omega, bound,
          AtMost.remove all heldX within⟩
      · right; right; left
        have rem := AtMost.remove hB heldX within
        rw [Nat.sub_sub] at rem
        exact ⟨rem, bound⟩
      · right; right; left
        exact ⟨AtMost.mono (fun y hy => (within y hy).1) hC, bound⟩
      · right; right; right
        exact ⟨⟨sp', by rw [pl]; exact o⟩, bound⟩
    · have count : (tr.state (j + 1)).ptoCount ≤ (tr.state j).ptoCount := by
        rcases step_backoff h with le | ⟨sp, e, _⟩ | ⟨sp, x, _, e, _⟩
        · exact le
        · exact absurd ⟨sp, e⟩ isProbe
        · exact absurd ⟨sp, x, e⟩ isLost
      have timer : (tr.state (j + 1)).timerSet = (tr.state j).timerSet :=
        step_timer_set h w.role np nr ns (fun sp x e => isLost ⟨sp, x, e⟩)
          (fun sp e => isProbe ⟨sp, e⟩)
      rcases st with ⟨cA, tA, nA⟩ | ⟨cB, tB, nB, hB⟩ | ⟨hC, nC⟩ | ⟨⟨sp', o⟩, nP⟩
      · left; exact ⟨by omega, by omega, by omega⟩
      · right; left; exact ⟨by omega, by omega, bound, AtMost.mono heldSub hB⟩
      · right; right; left; exact ⟨AtMost.mono heldSub hC, bound⟩
      · right; right; right
        exact ⟨step_probe_kept h w.role np nr ns o (.inl phase'), bound⟩

/-- RFC 9000 sections 13.2.1 and 14.1; RFC 9001 section 4.9; RFC 9002 sections
6.2.1, 6.2.2.1 and 6.2.4 (review 1441 QUIC-H2, at `sentLimit = 2` and with
Handshake keys or without): a handshaking client owes the acknowledgment of
its largest processed Initial packet at step `n`, and the server has not yet
validated its address. Under `Urgent` and `Punctual`, before the clock passes
`InitialAckBound` some step sends the ACK, discards the Initial space, or is
one of the other escapes of `AckEscape`. None of them is the table: the row
the PTO probe keeps is not a reason the clock can pass the bound. -/
theorem initial_ack_by (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {n number d : Nat} (n_le : n ≤ tr.steps)
    (client : (tr.state n).role = .client) (handshaking : (tr.state n).phase = .handshaking)
    (waiting : ¬ PeerValidated (tr.state n))
    (owed : (tr.state n).ackOwed .initial number = some d) (due : d ≤ (tr.state n).now)
    (top : ∀ x, (tr.state n).received .initial x = true → x ≤ number)
    (ready : (Space.initial, number) ∉ (tr.state n).pendingStreamPackets) :
    ∀ m, n ≤ m → m ≤ tr.steps → InitialAckBound (tr.state n) < (tr.state m).now →
      ∃ k, n ≤ k ∧ k < m ∧ AckEscape tr k number := by
  intro m nm m_le late
  have claim : ∀ j, n ≤ j → j ≤ m →
      (∃ k, n ≤ k ∧ k < j ∧ AckEscape tr k number) ∨
        (AckWaiting tr n number j ∧ AckStage tr n j) := by
    intro j nj
    induction nj with
    | refl =>
        intro _
        refine .inr ⟨⟨Nat.le_refl _, client, handshaking, ⟨d, owed, due⟩, fun _ h => h, ready, rfl,
          fun _ => .inl rfl, fun _ _ _ old _ _ => old, rfl⟩, .inl ⟨Nat.le_refl _, ?_, ?_⟩⟩
        · exact (reachable_timer_facts (tr.reachable n_le)).timerPast
        · exact Nat.le_add_right _ _
    | @step j nj ih =>
        have nj : n ≤ j := nj
        intro jm
        rcases ih (by omega) with ⟨k, nk, kj, esc⟩ | ⟨w, st⟩
        · exact .inl ⟨k, nk, by omega, esc⟩
        by_cases esc : AckEscape tr j number
        · exact .inl ⟨j, nj, by omega, esc⟩
        · exact .inr (ack_waiting_step tr urgent punctual (by omega) w st esc top waiting)
  rcases claim m nm (Nat.le_refl _) with found | ⟨-, st⟩
  · exact found
  · exact absurd (ack_stage_now st) (by omega)

/-- The bound in closed form: at most three PTO periods at the starting
backoff past the step where the ACK became owed, when the time threshold is
below one period. -/
theorem initial_ack_bound_le (s : Machine)
    (short : LossDelay s.rtt ≤ PtoPeriod s.rtt .initial false 0 s.ptoCount) :
    InitialAckBound s = s.now + 3 * PtoPeriod s.rtt .initial false 0 s.ptoCount := by
  have double : PtoPeriod s.rtt .initial false 0 (s.ptoCount + 1) =
      2 * PtoPeriod s.rtt .initial false 0 s.ptoCount := by
    rw [pto_period_pow, pto_period_pow s.rtt .initial false 0 s.ptoCount, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ s.ptoCount) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
  simp only [InitialAckBound, AckWait]
  rw [Nat.max_eq_right short, double, Nat.max_eq_right (by omega)]
  omega

#print axioms lost_facts
#print axioms ack_waiting_step
#print axioms initial_ack_by
#print axioms initial_ack_bound_le

end QuicConnSpec
