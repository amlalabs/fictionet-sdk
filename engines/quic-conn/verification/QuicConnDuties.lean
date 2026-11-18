import QuicConnMemory

/-!
# QUIC connection: duties and the urgency contract (spec done check 6)

Every progress rule in RFC 9000 and RFC 9001 has the form "when this local
condition holds, do this now". None says "eventually". So the connection's
liveness is a set of duties that are predicates on the state (`Due`), the
steps that meet each one (`Meets`), and one rule for the engine, checked on
finite traces: the clock does not move forward while a duty is due and a step
that meets it exists (`Urgent`). An engine that does nothing breaks it at the
first clock tick after it owes an ACK (`stalledRun`, QuicConnDutiesWitness).

`Enabled` is defined by `Step`, so a duty never asks for a packet that the
amplification limit, the window, the key limits or the table capacity forbid.

This file is the first part of the design (Fable, 2026-11-18): the duties that
need no timer state, the contract, and the first timed theorems
(`ack_by_deadline`, `probe_sent`). The PTO and loss duties wait for RFC 9002's
sender state in `Machine`.

Liveness statements are over finite traces (`Trace`); `Run` stays only under
the safety proofs, which reach a trace through `Trace.run`.
-/

namespace QuicConnSpec

open QuicSpec

/-! ## Finite traces -/

/-- A finite execution of the connection. Nothing is claimed past `steps`. -/
structure Trace where
  steps : Nat
  state : Nat → Machine
  event : Nat → Event
  output : Nat → List Effect
  start : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions ∧
        -- Engine choice (RFC 9000 sections 8.1.2, 8.1.3, 14.1): `Reachable.start`.
        InitialTokenFits localId token)) ∧
    state 0 = initial role aead config localId original peer token address validatedToken
  valid : ∀ n, n < steps → Step (state n) (event n) (output n) (state (n + 1))

/-- The trace as a run: after `steps` the last state stays, by `Step.buffer`
while it is retained and by the closed stutter once it is closed. Every safety
theorem about `Run` applies to a trace through it. -/
def Trace.run (tr : Trace) : Run where
  state n := tr.state (min n tr.steps)
  event n := if n < tr.steps then tr.event n else .buffer
  output n := if n < tr.steps then tr.output n else []
  start := by
    obtain ⟨role, aead, config, localId, original, peer, token, address, validatedToken, ok, first⟩ :=
      tr.start
    exact ⟨role, aead, config, localId, original, peer, token, address, validatedToken,
      ⟨ok.1, ok.2.1, fun c => ⟨(ok.2.2 c).1, (ok.2.2 c).2.1⟩⟩,
      by simpa using first⟩
  valid n := by
    by_cases lt : n < tr.steps
    · left
      rw [Nat.min_eq_left (Nat.le_of_lt lt), Nat.min_eq_left (show n + 1 ≤ tr.steps from lt)]
      simp only [lt, ↓reduceIte]
      exact tr.valid n lt
    · rw [Nat.min_eq_right (by omega : tr.steps ≤ n), Nat.min_eq_right (by omega : tr.steps ≤ n + 1)]
      simp only [lt, ↓reduceIte]
      by_cases closed : (tr.state tr.steps).phase = .closed
      · exact .inr (by simp [closed])
      · exact .inl (.buffer closed)

theorem Trace.run_state (tr : Trace) {n : Nat} (h : n ≤ tr.steps) : tr.run.state n = tr.state n := by
  simp [Trace.run, Nat.min_eq_left h]

/-- Every state of a trace is reachable. -/
theorem Trace.reachable (tr : Trace) {n : Nat} (h : n ≤ tr.steps) : Reachable (tr.state n) := by
  induction n with
  | zero =>
      obtain ⟨_, _, _, _, _, _, _, _, _, ⟨choice, valid, client⟩, first⟩ := tr.start
      rw [first]
      exact .start valid choice fun c => (client c).2.2
  | succ n ih => exact .step (ih (by omega)) (tr.valid n (by omega))

/-- The trace's step `k` and its successor are a `Step`. -/
theorem Trace.step (tr : Trace) {k : Nat} (h : k < tr.steps) :
    Step (tr.state k) (tr.event k) (tr.output k) (tr.state (k + 1)) := tr.valid k h

/-- A prefix of a run: the same states, events and outputs up to `steps`. -/
def Trace.Within (tr : Trace) (run : Run) : Prop :=
  (∀ n, n ≤ tr.steps → tr.state n = run.state n) ∧
  ∀ n, n < tr.steps → tr.event n = run.event n ∧ tr.output n = run.output n

/-! ## Fields the bookkeeping helpers keep -/

/-- The fields the duty theorems follow: the clock, the received numbers, the
owed acknowledgments, the discarded spaces and the phase. -/
def Watched (s : Machine) :=
  (s.now, s.received, s.ackOwed, s.discarded, s.phase, s.probeOwed)

theorem acknowledge_watched (s : Machine) (space : Space) (frames : List Frame) :
    Watched (acknowledge s space frames) = Watched s := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame, Watched] using h

theorem lose_watched (s : Machine) (record : Sent) : Watched (lose s record) = Watched s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame, Watched] using h

theorem send_frames_watched (address : Address) (s : Machine) (frames : List Frame) :
    Watched (frames.foldl (sendFrameState address) s) = Watched s := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState, Watched] using h

theorem frame_now (h : FrameStep s p frame out t) : t.now = s.now := by
  cases h <;> rfl

theorem frames_now (h : Frames s p frames (.ok out t)) : t.now = s.now := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ frame _ ih =>
      cases result
      exact (ih rfl).trans (frame_now frame)
  | later => cases result
  | fail => cases result

theorem record_send_now : (recordSend s space number bytes header frames).now = s.now := by
  have base := congrArg (·.1) (send_frames_watched header.address s frames)
  simp only [Watched] at base
  simp only [recordSend]
  split <;> exact base

theorem apply_generation_now (s : Machine) (p : Packet) : (applyGeneration s p).now = s.now := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- RFC 9000 sections 10.1 and 10.2: only a clock step moves time, and never
backwards. -/
theorem step_now (h : Step s e out t) :
    t.now = s.now ∨ ∃ now, e = .clock now ∧ t.now = max s.now now := by
  cases h
  case clock => exact .inr ⟨_, rfl, rfl⟩
  case expire => exact .inr ⟨_, rfl, rfl⟩
  case idle => exact .inr ⟨_, rfl, rfl⟩
  case receive frames _ _ =>
    left
    have same := frames_now frames
    rw [apply_generation_now] at same
    simp only [creditNew, observePath]
    split <;> simp [discard, recordReceive, same]
  case send => exact .inl record_send_now
  case acked => exact .inl (congrArg (·.1) (acknowledge_watched _ _ _))
  case lost => exact .inl (congrArg (·.1) (lose_watched _ _))
  all_goals exact .inl rfl

/-! ## Owed acknowledgments

RFC 9000 section 13.2.1. An acknowledgment is owed only for a number the
connection has received (`reachable_owed_received`). Its deadline only moves
earlier (an immediate acknowledgment), until an ACK frame covering it is sent
or its space is discarded (`step_owed`). -/

/-- RFC 9000 section 13.2.1: an acknowledgment is owed only for a packet
number that was received. -/
def OwedReceived (s : Machine) : Prop :=
  ∀ space number, s.ackOwed space number ≠ none → s.received space number = true

/-- What processing frames does to the acknowledgment state. -/
structure OwedFacts (s t : Machine) : Prop where
  owed : ∀ space number, t.ackOwed space number = s.ackOwed space number ∨ t.discarded space = true
  fresh : ∀ space number, t.ackOwed space number ≠ none → s.ackOwed space number ≠ none
  received : t.received = s.received
  discarded : ∀ space, s.discarded space = true → t.discarded space = true

theorem OwedFacts.of_eq (owed : t.ackOwed = s.ackOwed) (received : t.received = s.received)
    (discarded : t.discarded = s.discarded) : OwedFacts s t :=
  ⟨fun _ _ => .inl (by rw [owed]), fun _ _ h => by rwa [owed] at h, received,
    fun _ h => by rwa [discarded]⟩

theorem OwedFacts.trans (ab : OwedFacts a b) (bc : OwedFacts b c) : OwedFacts a c where
  owed space number := by
    rcases bc.owed space number with same | gone
    · rcases ab.owed space number with same' | gone'
      · exact .inl (same.trans same')
      · exact .inr (bc.discarded space gone')
    · exact .inr gone
  fresh space number h := ab.fresh space number (bc.fresh space number h)
  received := bc.received.trans ab.received
  discarded space h := bc.discarded space (ab.discarded space h)

theorem discard_facts (s : Machine) (sp : Space) : OwedFacts s (discard s sp) where
  owed space number := by
    by_cases same : space = sp
    · subst same; right; simp [discard]
    · left; simp [discard, setAt_other _ _ _ _ same]
  fresh space number h := by
    by_cases same : space = sp
    · subst same; simp [discard] at h
    · simpa [discard, setAt_other _ _ _ _ same] using h
  received := rfl
  discarded space h := by
    by_cases same : space = sp
    · subst same; simp [discard]
    · simpa [discard, setAt_other _ _ _ _ same] using h

/-- `discard` after a step that left the acknowledgment state alone. -/
theorem discard_after {s x : Machine} (owed : x.ackOwed = s.ackOwed) (received : x.received = s.received)
    (discarded : x.discarded = s.discarded) (sp : Space) : OwedFacts s (discard x sp) :=
  (OwedFacts.of_eq owed received discarded).trans (discard_facts x sp)

theorem frame_owed_facts (h : FrameStep s p frame out t) : OwedFacts s t := by
  cases h
  case ackConfirms => exact discard_after (by rfl) (by rfl) (by rfl) _
  case handshakeDone => exact discard_after (by rfl) (by rfl) (by rfl) _
  all_goals exact OwedFacts.of_eq rfl rfl rfl

theorem frames_owed_facts (h : Frames s p frames (.ok out t)) : OwedFacts s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact OwedFacts.of_eq rfl rfl rfl
  | stop => cases result; exact OwedFacts.of_eq rfl rfl rfl
  | cons _ frame _ ih =>
      cases result
      exact (frame_owed_facts frame).trans (ih rfl)
  | later => cases result
  | fail => cases result

theorem apply_generation_owed (s : Machine) (p : Packet) :
    (applyGeneration s p).ackOwed = s.ackOwed ∧ (applyGeneration s p).received = s.received ∧
      (applyGeneration s p).discarded = s.discarded := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- RFC 9000 section 13.2.1: receiving a packet only brings an owed
acknowledgment forward (an immediate acknowledgment) and owes one for the new
number. -/
theorem record_receive_owed (x : Machine) (p : Packet) (v : Bool) {sp : Space} {n d : Nat}
    (other : ¬ (sp = p.space ∧ n = p.number)) (owed : x.ackOwed sp n = some d) :
    ∃ d', (recordReceive x p v).ackOwed sp n = some d' ∧ d' ≤ d := by
  by_cases space : sp = p.space
  · subst space
    have ne : n ≠ p.number := fun e => other ⟨rfl, e⟩
    by_cases e : p.frames.any Eliciting = true
    · by_cases imm : ImmediateAck x p
      · exact ⟨min x.now d, by simp [recordReceive, setAt, e, imm, ne, owed], Nat.min_le_right _ _⟩
      · exact ⟨d, by simp [recordReceive, setAt, e, imm, ne, owed], Nat.le_refl _⟩
    · exact ⟨d, by simp [recordReceive, setAt, e, owed], Nat.le_refl _⟩
  · exact ⟨d, by simp [recordReceive, setAt_other _ _ _ _ space, owed], Nat.le_refl _⟩

theorem record_receive_received (x : Machine) (p : Packet) (v : Bool) (sp : Space) (n : Nat)
    (had : x.received sp n = true) : (recordReceive x p v).received sp n = true := by
  by_cases space : sp = p.space
  · subst space
    by_cases e : n = p.number
    · subst e; simp [recordReceive]
    · simp [recordReceive, setAt, e, had]
  · simp [recordReceive, setAt_other _ _ _ _ space, had]

theorem record_receive_owed_received (x : Machine) (p : Packet) (v : Bool) (inv : OwedReceived x) :
    OwedReceived (recordReceive x p v) := by
  intro sp n h
  by_cases here : sp = p.space ∧ n = p.number
  · obtain ⟨rfl, rfl⟩ := here
    simp [recordReceive, setAt]
  · apply record_receive_received _ _ _ _ _ (inv sp n _)
    intro none_
    apply h
    by_cases space : sp = p.space
    · subst space
      have ne : n ≠ p.number := fun e => here ⟨rfl, e⟩
      simp only [recordReceive, setAt_same]
      split <;> simp [setAt, ne, none_]
    · simp [recordReceive, setAt_other _ _ _ _ space, none_]

theorem owed_received_facts (inv : OwedReceived s) (facts : OwedFacts s t) : OwedReceived t := by
  intro sp n h
  rw [facts.received]
  exact inv sp n (facts.fresh sp n h)

theorem owed_received_of_eq (inv : OwedReceived s) (owed : t.ackOwed = s.ackOwed)
    (received : t.received = s.received) : OwedReceived t := by
  intro sp n h
  rw [received]
  rw [owed] at h
  exact inv sp n h

/-- The acknowledgment state `recordSend` leaves: ACK frames clear what they
cover, and a client's first Handshake packet discards the Initial space. -/
def sentOwed (s : Machine) (space : Space) (frames : List Frame) : Space → Nat → Option Nat :=
  setAt s.ackOwed space (fun n => if frames.any (fun f => f.ackCovers n) then none else s.ackOwed space n)

theorem record_send_fields :
    (recordSend s space number bytes header frames).ackOwed =
      (if s.role = .client ∧ space = .handshake
       then setAt (sentOwed s space frames) .initial (fun _ => none) else sentOwed s space frames) ∧
    (recordSend s space number bytes header frames).received = s.received ∧
    (recordSend s space number bytes header frames).discarded =
      (if s.role = .client ∧ space = .handshake
       then setAt s.discarded .initial true else s.discarded) := by
  have base := send_frames_watched header.address s frames
  simp only [Watched, Prod.mk.injEq] at base
  obtain ⟨_, received, _, discarded, _, _⟩ := base
  by_cases c : s.role = .client ∧ space = .handshake
  · simp only [recordSend, c, and_self, ↓reduceIte]
    refine ⟨rfl, received, ?_⟩
    show setAt (List.foldl (sendFrameState header.address) s frames).discarded .initial true = _
    rw [discarded]
  · simp only [recordSend, c, ↓reduceIte]
    exact ⟨rfl, received, discarded⟩

/-- RFC 9000 section 13.2.1: a send keeps an owed acknowledgment unless one of
its ACK frames covers it, or the client's first Handshake packet discards the
Initial space (RFC 9001 section 4.9.1). -/
theorem record_send_owed {sp : Space} {n d : Nat} (owed : s.ackOwed sp n = some d) :
    (recordSend s space number bytes header frames).ackOwed sp n = some d ∨
      (sp = space ∧ ∃ f ∈ frames, f.ackCovers n = true) ∨
      (recordSend s space number bytes header frames).discarded sp = true := by
  obtain ⟨owedEq, _, discardedEq⟩ :=
    record_send_fields (s := s) (space := space) (number := number) (bytes := bytes)
      (header := header) (frames := frames)
  rw [owedEq, discardedEq]
  by_cases cov : sp = space ∧ ∃ f ∈ frames, f.ackCovers n = true
  · exact .inr (.inl cov)
  have kept : sentOwed s space frames sp n = some d := by
    by_cases same : sp = space
    · subst same
      have none_ : ¬ ∃ f ∈ frames, f.ackCovers n = true := fun h => cov ⟨rfl, h⟩
      simp only [sentOwed, setAt_same]
      have : (frames.any fun f => f.ackCovers n) = false := by
        apply Bool.eq_false_iff.mpr
        intro any
        exact none_ (List.any_eq_true.mp any)
      simp [this, owed]
    · simp [sentOwed, setAt_other _ _ _ _ same, owed]
  split
  · by_cases ini : sp = .initial
    · subst ini; right; right; simp
    · left; simpa [setAt_other _ _ _ _ ini] using kept
  · exact .inl kept

theorem record_send_owed_received (inv : OwedReceived s) :
    OwedReceived (recordSend s space number bytes header frames) := by
  obtain ⟨owedEq, receivedEq, _⟩ :=
    record_send_fields (s := s) (space := space) (number := number) (bytes := bytes)
      (header := header) (frames := frames)
  have target : ∀ sp n, sentOwed s space frames sp n ≠ none → s.ackOwed sp n ≠ none := by
    intro sp n h
    by_cases same : sp = space
    · subst same
      simp only [sentOwed, setAt_same] at h
      split at h
      · exact absurd rfl h
      · exact h
    · simpa [sentOwed, setAt_other _ _ _ _ same] using h
  intro sp n h
  rw [receivedEq]
  rw [owedEq] at h
  split at h
  · by_cases ini : sp = .initial
    · subst ini; simp at h
    · exact inv sp n (target sp n (by simpa [setAt_other _ _ _ _ ini] using h))
  · exact inv sp n (target sp n h)

theorem acknowledge_fields (x : Machine) (sp : Space) (fs : List Frame) :
    (acknowledge x sp fs).ackOwed = x.ackOwed ∧ (acknowledge x sp fs).received = x.received ∧
      (acknowledge x sp fs).discarded = x.discarded := by
  have w := acknowledge_watched x sp fs
  simp only [Watched, Prod.mk.injEq] at w
  exact ⟨w.2.2.1, w.2.1, w.2.2.2.1⟩

theorem lose_fields (x : Machine) (record : Sent) :
    (lose x record).ackOwed = x.ackOwed ∧ (lose x record).received = x.received ∧
      (lose x record).discarded = x.discarded := by
  have w := lose_watched x record
  simp only [Watched, Prod.mk.injEq] at w
  exact ⟨w.2.2.1, w.2.1, w.2.2.2.1⟩

/-- The state after `Step.receive`, as the step builds it. -/
theorem receive_owed_received (inv : OwedReceived s)
    (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) :
    OwedReceived (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates) p migrate)) := by
  have gen := apply_generation_owed s p
  have start : OwedReceived (applyGeneration s p) := owed_received_of_eq inv gen.1 gen.2.1
  have rr := record_receive_owed_received target p validates
    (owed_received_facts start (frames_owed_facts frames))
  show OwedReceived (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates)
  split
  · exact owed_received_facts rr (discard_facts _ _)
  · exact rr

/-- `Step.receive` on an owed acknowledgment of another number. -/
theorem receive_owed (inv : OwedReceived s) (fresh : Fresh s p)
    (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) {sp : Space} {n d : Nat}
    (owed : s.ackOwed sp n = some d) :
    (∃ d', (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates) p migrate)).ackOwed sp n = some d' ∧ d' ≤ d) ∨
    (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates) p migrate)).discarded sp = true := by
  have gen := apply_generation_owed s p
  have facts := frames_owed_facts frames
  have recv : s.received sp n = true := inv sp n (by rw [owed]; simp)
  have other : ¬ (sp = p.space ∧ n = p.number) := by
    rintro ⟨rfl, rfl⟩
    rw [fresh.2] at recv
    cases recv
  have rest : (∃ d', (recordReceive target p validates).ackOwed sp n = some d' ∧ d' ≤ d) ∨
      (recordReceive target p validates).discarded sp = true := by
    rcases facts.owed sp n with same | gone
    · rw [gen.1] at same
      exact .inl (record_receive_owed target p validates other (same.trans owed))
    · exact .inr gone
  show (∃ d', (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p validates) .initial
      else recordReceive target p validates).ackOwed sp n = some d' ∧ d' ≤ d) ∨
    (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p validates) .initial
      else recordReceive target p validates).discarded sp = true
  split
  · by_cases ini : sp = .initial
    · subst ini; right; simp [discard]
    · rcases rest with ⟨d', kept, le⟩ | gone
      · exact .inl ⟨d', by simpa [discard, setAt_other _ _ _ _ ini] using kept, le⟩
      · exact .inr (by simpa [discard, setAt_other _ _ _ _ ini] using gone)
  · exact rest

/-- RFC 9000 section 13.2.1: every step keeps owed acknowledgments to received
numbers. -/
theorem step_owed_received (inv : OwedReceived s) (h : Step s e out t) : OwedReceived t := by
  cases h
  case receive frames _ _ => exact receive_owed_received inv frames
  case send => exact record_send_owed_received inv
  case acked => exact owed_received_of_eq inv (acknowledge_fields _ _ _).1 (acknowledge_fields _ _ _).2.1
  case lost => exact owed_received_of_eq inv (lose_fields _ _).1 (lose_fields _ _).2.1
  case completeServer => exact owed_received_facts inv (discard_after (by rfl) (by rfl) (by rfl) _)
  all_goals exact owed_received_of_eq inv rfl rfl

theorem reachable_owed_received (r : Reachable s) : OwedReceived s := by
  induction r with
  | start => intro sp n h; simp [initial] at h
  | step _ h ih => exact step_owed_received ih h

/-! ## Duties -/

/-- The connection's duties that need no timer state. The PTO (RFC 9002
sections 6.2.1 and 6.2.4) and loss (RFC 9002 sections 6.1 and 7.4) duties
need RFC 9002's sender state in `Machine` and come with it. -/
inductive Duty where
  /-- RFC 9000 section 12.2: a built datagram is emitted. -/
  | flush
  /-- RFC 9000 section 13.2.1: an owed acknowledgment is sent. -/
  | ack (space : Space) (number : Nat)
  /-- RFC 9002 section 6.2.4: an owed probe is sent. -/
  | probe (space : Space)
  /-- RFC 9002 Appendix A.7: a newly acknowledged packet is processed. -/
  | verdict (space : Space) (number : Nat)
  /-- RFC 9001 section 4.1.2: HANDSHAKE_DONE is sent "as soon as the handshake
  is complete". -/
  | done
  /-- RFC 9000 section 8.2.2: a PATH_RESPONSE is not delayed. -/
  | response (address : Address) (data : List UInt8)
  /-- RFC 9000 sections 10.2 and 11.1: a queued close is sent. -/
  | close (space : Space)
  /-- RFC 9001 section 4.1.3: in-order CRYPTO bytes go to TLS. -/
  | deliver (space : Space)
  /-- RFC 9000 section 13.3: CRYPTO data is retransmitted until acknowledged. -/
  | crypto (space : Space) (offset : Nat)
  /-- RFC 9000 sections 5.1.2 and 13.3: a queued RETIRE_CONNECTION_ID is sent. -/
  | retire (sequence : Nat)
  /-- RFC 9000 section 13.3: a queued NEW_CONNECTION_ID is sent. -/
  | announce (sequence : Nat)
  /-- RFC 9000 sections 8.1.3 and 13.3: a queued NEW_TOKEN is sent. -/
  | token (token : List UInt8)
  /-- RFC 9000 section 13.3: a queued stream frame is sent. -/
  | stream (frame : Frame)
  /-- RFC 9000 sections 13.1 and 13.2.1: a received packet's frames are processed,
  so that it can be acknowledged in time. Owner: the streams layer, which answers
  each packet with `.streamProcessed`. -/
  | process (space : Space) (number : Nat)

/-- RFC 9000 sections 10.2, 12.2, 13.2.1; RFC 9001 sections 4.1.2, 4.1.3; RFC
9002 section 6.2.4: the duties whose instant the RFC fixes. The others (the
retransmission and queue duties) are timed by the engine (RFC 9002 section
7.7), see `Eager`. -/
def Duty.Timed : Duty → Prop
  | .crypto .. | .retire _ | .announce _ | .token _ | .stream _ => False
  | _ => True

/-- RFC 9000 section 13.3: a CRYPTO byte carried by a packet that has no
verdict yet. -/
def InFlightByte (s : Machine) (space : Space) (offset : Nat) : Prop :=
  ∃ n record, s.sent space n = some record ∧ record.acknowledged = false ∧ record.lost = false ∧
    CarriesByte record.frames offset

/-- RFC (per constructor, see `Duty`): when each duty is due, as a predicate on
the state. -/
def Due (s : Machine) : Duty → Prop
  | .flush => s.datagram ≠ []
  | .ack space number => Live s.phase ∧
      ∃ deadline, s.ackOwed space number = some deadline ∧ deadline ≤ s.now
  | .probe space => Live s.phase ∧ s.probeOwed = some space
  | .verdict space number => Live s.phase ∧ ∃ record, s.sent space number = some record ∧
      s.peerAcked space number = true ∧ record.acknowledged = false
  | .done => Live s.phase ∧ s.donePending = true
  | .response address data => Live s.phase ∧ (address, data) ∈ s.pathResponses
  | .close space => s.phase = .closing ∧ s.closePending = true ∧ s.writeKeys space = true ∧
      (s.discarded .handshake = true → space = .application)
  | .deliver space => Live s.phase ∧ space = s.tlsReadLevel ∧
      ∃ data target, data ≠ [] ∧ data.length ≤ s.readCredit space ∧ Deliver (s.crypto space) data target
  | .crypto space offset => Live s.phase ∧ offset < s.sendOffset space ∧
      s.sendAcked space offset = false ∧ s.discarded space = false ∧ ¬ InFlightByte s space offset
  | .retire sequence => Live s.phase ∧ s.retireQueue sequence = true
  | .announce sequence => Live s.phase ∧ s.localQueue sequence = true
  | .token token => Live s.phase ∧ token ∈ s.tokenQueue
  | .stream frame => Live s.phase ∧ frame ∈ s.streamQueue
  | .process space number => Live s.phase ∧ (space, number) ∈ s.pendingStreamPackets

/-- A transmitted packet of `space` whose frames and header satisfy `ok`. -/
def Sends (space : Space) (ok : List Frame → Header → Prop) (e : Event) (out : List Effect) : Prop :=
  ∃ number bytes header frames, e = .send space number bytes header frames ∧
    Effect.transmit space number bytes header frames ∈ out ∧ ok frames header

/-- RFC (per constructor, see `Duty`): the steps that meet each duty. -/
def Meets (s : Machine) : Duty → Event → List Effect → Prop
  -- RFC 9000 sections 12.2 and 14.1: the datagram is emitted; or a datagram
  -- that is not yet ready is completed by a coalesced packet; or one that no
  -- packet can complete is not sent (`Step.dropDatagram`).
  | .flush, e, _ => (∃ bytes, e = .flush bytes) ∨ e = .dropDatagram ∨
      ∃ space number bytes header frames, e = .send space number bytes header frames ∧
        ¬ FlushOk s ∧ FlushOk (recordSend s space number bytes header frames)
  | .ack space number, e, out => Sends space (fun fr _ => ∃ f ∈ fr, f.ackCovers number = true) e out
  | .probe space, e, out => Sends space (fun fr _ => fr.any Eliciting = true) e out
  | .verdict space number, e, _ => e = .acked space number
  | .done, e, out => Sends .application (fun fr _ => Frame.handshakeDone ∈ fr) e out
  | .response address data, e, out =>
      Sends .application (fun fr h => h.address = address ∧ Frame.pathResponse data ∈ fr) e out
  | .close space, e, out =>
      Sends space (fun fr _ => ∃ f ∈ fr, CloseFrame space s.closeError s.closeReason f) e out
  | .deliver space, e, _ => ∃ data, data ≠ [] ∧ e = .deliver space data
  | .crypto space offset, e, out => Sends space (fun fr _ => CarriesByte fr offset) e out
  | .retire sequence, e, out =>
      Sends .application (fun fr _ => Frame.retireConnectionId sequence ∈ fr) e out
  | .announce sequence, e, out => Sends .application
      (fun fr _ => ∃ r c t, Frame.newConnectionId sequence r c t ∈ fr) e out
  | .token token, e, out => Sends .application (fun fr _ => Frame.newToken token ∈ fr) e out
  | .stream frame, e, out => Sends .application (fun fr _ => frame ∈ fr) e out
  | .process space number, e, _ => ∃ result, e = .streamProcessed space number result

/-- Some step of the connection meets the duty now. -/
def Enabled (s : Machine) (d : Duty) : Prop := ∃ e out t, Step s e out t ∧ Meets s d e out

/-- No duty satisfying `P` is both due and enabled. -/
def SettledOn (P : Duty → Prop) (s : Machine) : Prop := ∀ d, P d → Due s d → ¬ Enabled s d

/-- No duty is both due and enabled. -/
def Settled (s : Machine) : Prop := SettledOn (fun _ => True) s

/-! ## The contract -/

/-- Step `k` moves the clock forward. -/
def Advances (tr : Trace) (k : Nat) : Prop :=
  k < tr.steps ∧ ∃ now, tr.event k = .clock now ∧ (tr.state k).now < now

/-- RFC 9000 sections 10.2, 12.2, 13.2.1; RFC 9001 sections 4.1.2, 4.1.3; RFC
9002 section 6.2.4: time does not pass a duty that is due and can be met. -/
def Urgent (tr : Trace) : Prop := ∀ k, Advances tr k → SettledOn Duty.Timed (tr.state k)

/-- Engine choice (RFC 9002 section 7.7, which lets a sender limit bursts in
place of pacing): the same for the data duties. A pacing stack meets `Urgent`
and not this. -/
def Eager (tr : Trace) : Prop := ∀ k, Advances tr k → SettledOn (fun d => ¬ d.Timed) (tr.state k)

/-- Time moved on at step `k` while the duty was due and no step could meet it. -/
def Stuck (tr : Trace) (k : Nat) (d : Duty) : Prop :=
  Advances tr k ∧ Due (tr.state k) d ∧ ¬ Enabled (tr.state k) d

/-- RFC 9000 section 13.2.1, the scheduler's half for acknowledgments: the
clock never passes an owed acknowledgment's deadline it has not stopped at.
This is the acknowledgment part of the scheduler contract `Punctual`, which
comes with the timer state. -/
def AckPunctual (tr : Trace) : Prop :=
  ∀ k now, k < tr.steps → tr.event k = .clock now →
    ∀ space number d, (tr.state k).ackOwed space number = some d → (tr.state k).now < d → now ≤ d

/-- RFC 9000 section 8.2.2: "An endpoint MUST NOT delay transmission of a
packet containing a PATH_RESPONSE frame unless constrained by congestion
control": every 1-RTT packet sent to the challenger's address within the
congestion window while a response is queued carries it. (The duty to send
it at all is `Duty.response`.) -/
def ResponseCarried (tr : Trace) : Prop :=
  ∀ n m address data number bytes header frames, n ≤ m → m < tr.steps →
    (∀ k, n ≤ k → k ≤ m → (address, data) ∈ (tr.state k).pathResponses) →
    tr.event m = .send .application number bytes header frames →
    Effect.transmit .application number bytes header frames ∈ tr.output m →
    header.address = address →
    (tr.state m).inFlight + bytes ≤ (tr.state m).window →
    Frame.pathResponse data ∈ frames

/-- RFC 9000 section 13.2.1: a step keeps an owed acknowledgment with a
deadline no later than before, sends an ACK frame covering it, or discards its
space. -/
theorem step_owed (inv : OwedReceived s) (h : Step s e out t) {sp : Space} {n d : Nat}
    (owed : s.ackOwed sp n = some d) :
    (∃ d', t.ackOwed sp n = some d' ∧ d' ≤ d) ∨ Meets s (.ack sp n) e out ∨ t.discarded sp = true := by
  cases h
  case receive =>
    rcases receive_owed inv ‹Fresh s _› ‹Frames _ _ _ (.ok _ _)› owed with kept | gone
    · exact .inl kept
    · exact .inr (.inr gone)
  case send =>
    rcases record_send_owed owed with kept | ⟨same, f, mem, covers⟩ | gone
    · exact .inl ⟨d, kept, Nat.le_refl d⟩
    · subst same
      exact .inr (.inl ⟨_, _, _, _, rfl, by simp, f, mem, covers⟩)
    · exact .inr (.inr gone)
  case acked => exact .inl ⟨d, by rw [(acknowledge_fields _ _ _).1]; exact owed, Nat.le_refl d⟩
  case lost => exact .inl ⟨d, by rw [(lose_fields _ _).1]; exact owed, Nat.le_refl d⟩
  case completeServer =>
    have facts : OwedFacts s (discard { s with
        phase := .confirmed, validated := setAt s.validated s.peerAddress true,
        lastValidated := s.peerAddress, donePending := true,
        tlsReadLevel := .application } .handshake) := discard_after (by rfl) (by rfl) (by rfl) _
    rcases facts.owed sp n with same | gone
    · exact .inl ⟨d, by rw [same]; exact owed, Nat.le_refl d⟩
    · exact .inr (.inr gone)
  all_goals exact .inl ⟨d, owed, Nat.le_refl d⟩

/-! ## A connection that is not live stays so -/

theorem record_send_phase : (recordSend s space number bytes header frames).phase = s.phase := by
  have base := send_frames_watched header.address s frames
  simp only [Watched, Prod.mk.injEq] at base
  obtain ⟨_, _, _, _, phase, _⟩ := base
  by_cases c : s.role = .client ∧ space = .handshake
  · simp only [recordSend, c, and_self, ↓reduceIte]; exact phase
  · simp only [recordSend, c, ↓reduceIte]; exact phase

/-- RFC 9000 section 10.2: no step returns a closing, draining or closed
connection to a live phase. -/
theorem step_not_live (h : Step s e out t) (dead : ¬ Live s.phase) : ¬ Live t.phase := by
  have phase : t.phase = s.phase ∨ ¬ Live t.phase ∨ Live s.phase := by
    cases h
    case send => exact .inl record_send_phase
    all_goals first
      | exact .inl rfl
      | (right; right; assumption)
      | (right; left; simp [Live, silence, draining, closing]; done)
      | (right; right; simp_all [Live]; done)
  rcases phase with same | gone | live
  · rw [same]; exact dead
  · exact gone
  · exact absurd live dead

/-! ## Timed theorems -/

/-- RFC 9000 section 13.2.1: an owed acknowledgment is on the wire by its
deadline. Under `Urgent` and `AckPunctual`, before the clock passes the
deadline some step at or before it sends an ACK frame covering the number,
discards its space, ends the live connection, or is a clock step at which the
acknowledgment was due and no step could send it (`Stuck`). -/
theorem ack_by_deadline (tr : Trace) (urgent : Urgent tr) (stops : AckPunctual tr)
    {n deadline number : Nat} {space : Space} (n_le : n ≤ tr.steps)
    (owed : (tr.state n).ackOwed space number = some deadline)
    (early : (tr.state n).now ≤ deadline) :
    ∀ m, n ≤ m → m ≤ tr.steps → deadline < (tr.state m).now →
      ∃ k, n ≤ k ∧ k < m ∧ (tr.state k).now ≤ deadline ∧
        (Meets (tr.state k) (.ack space number) (tr.event k) (tr.output k) ∨
          (tr.state (k + 1)).discarded space = true ∨ ¬ Live (tr.state (k + 1)).phase ∨
          Stuck tr k (.ack space number)) := by
  intro m nm m_le late
  have nm' : n < m := by
    rcases Nat.lt_or_ge n m with lt | ge
    · exact lt
    · have : m = n := by omega
      subst this; omega
  by_cases live : Live (tr.state n).phase
  case neg =>
    exact ⟨n, Nat.le_refl _, nm', early,
      .inr (.inr (.inl (step_not_live (tr.step (by omega)) live)))⟩
  have claim : ∀ j, n ≤ j → j ≤ m →
      (∃ k, n ≤ k ∧ k < j ∧ (tr.state k).now ≤ deadline ∧
        (Meets (tr.state k) (.ack space number) (tr.event k) (tr.output k) ∨
          (tr.state (k + 1)).discarded space = true ∨ ¬ Live (tr.state (k + 1)).phase ∨
          Stuck tr k (.ack space number))) ∨
      (Live (tr.state j).phase ∧ (tr.state j).now ≤ deadline ∧
        ∃ d, (tr.state j).ackOwed space number = some d ∧ d ≤ deadline) := by
    intro j nj
    induction nj with
    | refl => intro _; exact .inr ⟨live, early, deadline, owed, Nat.le_refl _⟩
    | @step j nj ih =>
      have nj : n ≤ j := nj
      intro jm
      rcases ih (by omega) with found | ⟨liveJ, nowJ, d, owedJ, dle⟩
      · obtain ⟨k, nk, kj, rest⟩ := found
        exact .inl ⟨k, nk, by omega, rest⟩
      have jlt : j < tr.steps := by omega
      have h := tr.step jlt
      have inv := reachable_owed_received (tr.reachable (Nat.le_of_lt jlt))
      rcases step_owed inv h owedJ with ⟨d', owed', le'⟩ | meets | gone
      · by_cases live' : Live (tr.state (j + 1)).phase
        case neg => exact .inl ⟨j, nj, by omega, nowJ, .inr (.inr (.inl live'))⟩
        rcases step_now h with same | ⟨c, ev, tnow⟩
        · exact .inr ⟨live', by rw [same]; exact nowJ, d', owed', Nat.le_trans le' dle⟩
        · by_cases fits : max (tr.state j).now c ≤ deadline
          · exact .inr ⟨live', by rw [tnow]; exact fits, d', owed', Nat.le_trans le' dle⟩
          · have forward : (tr.state j).now < c := by
              have := Nat.lt_of_not_le fits
              rcases Nat.le_total c (tr.state j).now with lec | lec
              · rw [Nat.max_eq_left lec] at this; omega
              · omega
            have reached : d ≤ (tr.state j).now := by
              apply Nat.le_of_not_lt
              intro before
              have := stops j c jlt ev space number d owedJ before
              apply fits
              exact Nat.max_le.mpr ⟨nowJ, Nat.le_trans this dle⟩
            have adv : Advances tr j := ⟨jlt, c, ev, forward⟩
            have due : Due (tr.state j) (.ack space number) := ⟨liveJ, d, owedJ, reached⟩
            exact .inl ⟨j, nj, by omega, nowJ,
              .inr (.inr (.inr ⟨adv, due, urgent j adv _ trivial due⟩))⟩
      · exact .inl ⟨j, nj, by omega, nowJ, .inl meets⟩
      · exact .inl ⟨j, nj, by omega, nowJ, .inr (.inl gone)⟩
  rcases claim m nm (Nat.le_refl _) with found | ⟨_, nowM, _⟩
  · exact found
  · omega

theorem probe_step (h : Step s (.probe space) out t) :
    t.probeOwed = some space ∧ t.phase = s.phase ∧ t.now = s.now ∧ Live s.phase := by
  cases h with
  | probe live => exact ⟨rfl, rfl, rfl, live⟩

/-- RFC 9002 section 6.2.4: "When a PTO timer expires, a sender MUST send at
least one ack-eliciting packet in the packet number space as a probe." Under
`Urgent`, before the clock moves past the expiry some step at that clock value
sends an ack-eliciting packet in the space, the probe stops being owed, the
connection stops being live (RFC 9000 section 10.2: a closing connection sends
only CONNECTION_CLOSE), or time moved on while the probe was owed and no step
could send it (`Stuck`). -/
theorem probe_sent (tr : Trace) (urgent : Urgent tr) {k : Nat} {space : Space}
    (k_lt : k < tr.steps) (fired : tr.event k = .probe space) :
    ∀ m, k < m → m ≤ tr.steps → (tr.state k).now < (tr.state m).now →
      ∃ j, k < j ∧ j < m ∧ (tr.state j).now = (tr.state k).now ∧
        (Meets (tr.state j) (.probe space) (tr.event j) (tr.output j) ∨
          (tr.state (j + 1)).probeOwed ≠ some space ∨ ¬ Live (tr.state (j + 1)).phase ∨
          Stuck tr j (.probe space)) := by
  intro m km m_le later
  have first := tr.step k_lt
  rw [fired] at first
  obtain ⟨owed0, phase0, now0, live0⟩ := probe_step first
  have claim : ∀ j, k + 1 ≤ j → j ≤ m →
      (∃ i, k < i ∧ i < j ∧ (tr.state i).now = (tr.state k).now ∧
        (Meets (tr.state i) (.probe space) (tr.event i) (tr.output i) ∨
          (tr.state (i + 1)).probeOwed ≠ some space ∨ ¬ Live (tr.state (i + 1)).phase ∨
          Stuck tr i (.probe space))) ∨
      (Live (tr.state j).phase ∧ (tr.state j).probeOwed = some space ∧
        (tr.state j).now = (tr.state k).now) := by
    intro j kj
    induction kj with
    | refl => intro _; exact .inr ⟨by rw [phase0]; exact live0, owed0, now0⟩
    | @step j kj ih =>
      have kj : k + 1 ≤ j := kj
      intro jm
      rcases ih (by omega) with found | ⟨liveJ, owedJ, nowJ⟩
      · obtain ⟨i, ki, ij, rest⟩ := found
        exact .inl ⟨i, ki, by omega, rest⟩
      have jlt : j < tr.steps := by omega
      have h := tr.step jlt
      by_cases owed' : (tr.state (j + 1)).probeOwed = some space
      case neg => exact .inl ⟨j, by omega, by omega, nowJ, .inr (.inl owed')⟩
      by_cases live' : Live (tr.state (j + 1)).phase
      case neg => exact .inl ⟨j, by omega, by omega, nowJ, .inr (.inr (.inl live'))⟩
      rcases step_now h with same | ⟨c, ev, tnow⟩
      · exact .inr ⟨live', owed', by rw [same]; exact nowJ⟩
      · by_cases still : (tr.state j).now < c
        · have adv : Advances tr j := ⟨jlt, c, ev, still⟩
          have due : Due (tr.state j) (.probe space) := ⟨liveJ, owedJ⟩
          exact .inl ⟨j, by omega, by omega, nowJ,
            .inr (.inr (.inr ⟨adv, due, urgent j adv _ trivial due⟩))⟩
        · exact .inr ⟨live', owed', by rw [tnow, Nat.max_eq_left (by omega)]; exact nowJ⟩
  rcases claim m km (Nat.le_refl _) with found | ⟨_, _, nowM⟩
  · exact found
  · omega

/-! ## The duties can be met -/

/-- RFC 9002 Appendix A.7: a newly acknowledged packet can always be processed. -/
theorem verdict_enabled (due : Due s (.verdict space number)) : Enabled s (.verdict space number) := by
  obtain ⟨live, record, sent, observed, first⟩ := due
  exact ⟨_, _, _, .acked live sent observed first, rfl⟩

/-! ## Built datagrams (RFC 9000 sections 12.2 and 14.1) -/

theorem apply_generation_phase (s : Machine) (p : Packet) : (applyGeneration s p).phase = s.phase := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

set_option linter.unusedSimpArgs false in
theorem frame_open (h : FrameStep s p frame out t) (open_ : s.phase ≠ .closed) : t.phase ≠ .closed := by
  cases h <;> first
    | exact open_
    | (simp [draining, closing, discard, acknowledge, addPeerId] ; done)
    | (simp_all [draining, closing, discard, addPeerId]; done)
    | (intro c; simp_all [draining, closing, discard, addPeerId]; done)

theorem frames_open (h : Frames s p frames (.ok out t)) (open_ : s.phase ≠ .closed) :
    t.phase ≠ .closed := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact open_
  | stop => cases result; exact open_
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_open frame open_) rfl
  | later => cases result
  | fail => cases result

theorem acknowledge_phase (x : Machine) (sp : Space) (fs : List Frame) :
    (acknowledge x sp fs).phase = x.phase :=
  congrArg (fun w : Nat × (Space → Nat → Bool) × (Space → Nat → Option Nat) × (Space → Bool) ×
    State × Option Space => w.2.2.2.2.1) (acknowledge_watched x sp fs)

theorem lose_phase (x : Machine) (record : Sent) : (lose x record).phase = x.phase :=
  congrArg (fun w : Nat × (Space → Nat → Bool) × (Space → Nat → Option Nat) × (Space → Bool) ×
    State × Option Space => w.2.2.2.2.1) (lose_watched x record)

/-- A send appends one packet to the datagram. -/
theorem record_send_datagram : ∃ q, (recordSend s space number bytes header frames).datagram =
    s.datagram ++ [q] := by
  by_cases c : s.role = .client ∧ space = .handshake
  · simp only [recordSend, c, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [recordSend, c, ↓reduceIte]; exact ⟨_, rfl⟩

set_option linter.unusedSimpArgs false in
/-- RFC 9000 sections 10.1 and 12.3: the only way into `closed` is `silence`,
which holds no datagram. -/
theorem step_closed_empty (h : Step s e out t) (closed : t.phase = .closed) : t.datagram = [] := by
  have open_ : s.phase ≠ .closed := fun c => closed_no_step h c
  cases h
  case send => exact absurd (record_send_phase.symm.trans closed) open_
  case receive frames _ _ =>
    exfalso
    have inner := frames_open frames (by rw [apply_generation_phase]; exact open_)
    simp only [creditNew, observePath] at closed
    split at closed <;> simp_all [discard, recordReceive]
  case acked =>
    rw [acknowledge_phase] at closed
    exact absurd closed open_
  case lost =>
    rw [lose_phase] at closed
    exact absurd closed open_
  all_goals first
    | rfl
    | exact absurd closed open_
    | (exfalso; simp_all [draining, closing, discard, silence]; done)
    | (simp_all [silence]; done)

/-- RFC 9000 sections 10.1 and 12.3: a reachable connection that holds a
built datagram is not closed. -/
theorem reachable_open (r : Reachable s) (built : s.datagram ≠ []) : s.phase ≠ .closed := by
  cases r with
  | step _ h => exact fun c => built (step_closed_empty h c)
  | _ => simp_all [initial]

/-- RFC 9000 sections 12.2 and 14.1: the connection's own sends never leave a
datagram that can neither be flushed nor completed. -/
theorem send_flushable (h : Step s (.send space number bytes header frames) out t) :
    t.datagram = [] ∨ FlushOk t ∨ Coalescable t := by
  cases h
  case send padded => exact .inr padded
  all_goals exact .inl rfl

/-- So `Step.dropDatagram` is never enabled right after a send. -/
theorem send_no_drop (h : Step s (.send space number bytes header frames) out t) :
    ¬ ∃ u, Step t .dropDatagram [] u := by
  rintro ⟨u, drop⟩
  cases drop with
  | dropDatagram _ built unsized alone =>
      rcases send_flushable h with empty | ok | more
      · exact built empty
      · exact unsized ok
      · exact alone more

/-- RFC 9000 section 12.2: a datagram that meets `FlushOk` is flushed. -/
theorem flush_ok_step (built : s.datagram ≠ []) (ok : FlushOk s) :
    ∃ bytes out t, Step s (.flush bytes) out t ∧ t.datagram = [] := by
  obtain ⟨sending, single, ⟨address, to, pathFrames⟩, clientInitial, serverInitial⟩ := ok
  exact ⟨_, _, _, .flush sending built single rfl to clientInitial serverInitial pathFrames, rfl⟩

/-- RFC 9000 sections 12.2 and 14.1: a coalescable datagram is completed by a
send after which it meets `FlushOk`. -/
theorem coalescable_step (co : Coalescable s) :
    ∃ space number bytes header frames out t,
      Step s (.send space number bytes header frames) out t ∧ FlushOk t ∧
        t = recordSend s space number bytes header frames := by
  obtain ⟨space, number, after, bytes, header, frames, sending, keys, reserve, skip, applicationReady,
    fresh, usable, nonempty, version, negotiated, framesValid, encoded, oldLevel, headerOk, path,
    preferredId, closingRate, noAckLoop, ackOnly, ackPiggyback, closeContents, closeLevel,
    pathUsable, oneChallenge, challengeRate, challengeRoom, room, responseCount, doneFirst,
    firstCrypto, lastShort, onePerLevel, sameId, packetSize, permit, done⟩ := co
  exact ⟨space, number, bytes, header, frames, _, _,
    .send sending keys reserve skip applicationReady fresh usable nonempty version negotiated
      framesValid encoded oldLevel headerOk path preferredId closingRate noAckLoop ackOnly
      ackPiggyback closeContents closeLevel pathUsable oneChallenge challengeRate challengeRoom
      room responseCount doneFirst firstCrypto lastShort onePerLevel sameId packetSize permit
      (.inl done), done, rfl⟩

/-- RFC 9000 section 12.2: a built datagram can always leave the connection.
It is flushed as built, completed by a coalesced packet (RFC 9000 section
14.1), or, when an input taken between its packets left it with neither, not
sent (`Step.dropDatagram`). -/
theorem flush_enabled (r : Reachable s) (due : Due s .flush) : Enabled s .flush := by
  have open_ := reachable_open r due
  by_cases ok : FlushOk s
  · obtain ⟨bytes, out, t, h, _⟩ := flush_ok_step due ok
    exact ⟨_, _, _, h, .inl ⟨bytes, rfl⟩⟩
  · by_cases co : Coalescable s
    · obtain ⟨space, number, bytes, header, frames, out, t, h, done, rfl⟩ := coalescable_step co
      exact ⟨_, _, _, h, .inr (.inr ⟨space, number, bytes, header, frames, rfl, ok, done⟩)⟩
    · exact ⟨_, _, _, .dropDatagram open_ due ok co, .inr (.inl rfl)⟩

/-- RFC 9000 sections 12.2 and 14.1: no reachable state holds a built datagram
that no step sequence can flush or discard. At most two of the connection's
own steps, with no input and at one clock value, empty it: a flush, a
coalescing send and a flush, or a drop. `send_no_drop` says the drop is never
needed after the connection's own send. -/
theorem no_stuck_datagram (r : Reachable s) (built : s.datagram ≠ []) :
    (∃ bytes out t, Step s (.flush bytes) out t ∧ t.datagram = []) ∨
    (∃ space number bytes header frames out t bytes' out' u,
      Step s (.send space number bytes header frames) out t ∧
      Step t (.flush bytes') out' u ∧ u.datagram = []) ∨
    (∃ t, Step s .dropDatagram [] t ∧ t.datagram = []) := by
  have open_ := reachable_open r built
  by_cases ok : FlushOk s
  · exact .inl (flush_ok_step built ok)
  · by_cases co : Coalescable s
    · obtain ⟨space, number, bytes, header, frames, out, t, h, done, rfl⟩ := coalescable_step co
      have grown : (recordSend s space number bytes header frames).datagram ≠ [] := by
        obtain ⟨q, eq⟩ := record_send_datagram (s := s) (space := space) (number := number)
          (bytes := bytes) (header := header) (frames := frames)
        rw [eq]; simp
      obtain ⟨bytes', out', u, flush, empty⟩ := flush_ok_step grown done
      exact .inr (.inl ⟨space, number, bytes, header, frames, out, _, bytes', out', u, h, flush, empty⟩)
    · exact .inr (.inr ⟨_, .dropDatagram open_ built ok co, rfl⟩)

/-! ## Sends the RFC forbids: the escapes of `ack_enabled` and `probe_enabled`

Each theorem below names a state in which no event `.send` transmits a packet
of the space, so an ACK or probe owed there cannot be met (`Meets` asks for a
`.transmit` effect). Each cites the RFC rule that forbids the packet. They are
the escapes the duty lemmas carry; which of them the RFC resolves, and how, is
in the lane's HANDOFF.md (round 10). -/

/-- RFC 9000 section 12.3: "A QUIC endpoint MUST NOT reuse a packet number
within the same packet number space", and a number at 2^62-1 is never sent.
With the space's numbers spent, no `.send` of the space transmits. -/
theorem spent_no_transmit (spent : 2^62 - 1 ≤ s.next space)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send _ _ reserve =>
      cases reserve with
      | next above room _ => omega
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 12.3: "If the packet number for sending reaches 2^62-1,
the sender MUST close the connection without sending a CONNECTION_CLOSE frame
or any further packets". The RFC's own alternative: the send event closes the
connection silently. -/
theorem spent_closes (live : Live s.phase) (spent : 2^62 - 1 ≤ s.next space) :
    Step s (.send space number bytes header frames) [.silent .numbers, .streamClosed] (silence s) ∧
      ¬ Live (silence s).phase :=
  ⟨.exhaust live spent, by simp [silence, Live]⟩

/-- RFC 9000 section 17.1: "The sender MUST use a packet number size able to
represent more than twice as large a range as the difference between the
largest acknowledged packet number and the packet number being sent", and a
packet number takes at most 4 bytes (section 17.1). With 2^31 or more numbers
used since the largest acknowledged one, no `.send` of the space transmits. -/
theorem unencodable_no_transmit (acked : s.peerAcked space largest = true)
    (top : ∀ k, s.peerAcked space k = true → k ≤ largest)
    (gap : largest + 2^31 ≤ s.next space)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send _ _ reserve _ _ _ _ _ _ _ _ _ _ headerOk =>
      obtain ⟨bits, _, _, far⟩ := headerOk.2.2.2.2
      have wide := far largest acked top
      cases reserve with
      | next above _ _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
          rcases bits with b | b | b | b <;> rw [b] at wide <;> simp only [Nat.reducePow] at wide gap <;> omega
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 17.1: "Prior to receiving an acknowledgment for a packet
number space, the full packet number MUST be included", in at most 4 bytes.
With nothing acknowledged and 2^32 numbers used, no `.send` of the space
transmits. -/
theorem unacked_unencodable_no_transmit (none_ : ∀ k, s.peerAcked space k = false)
    (gap : 2^32 ≤ s.next space)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send _ _ reserve _ _ _ _ _ _ _ _ _ _ headerOk =>
      obtain ⟨bits, _, below, _⟩ := headerOk.2.2.2.2
      have small := below none_
      cases reserve with
      | next above _ _ =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
          rcases bits with b | b | b | b <;> rw [b] at small <;> simp only [Nat.reducePow] at small gap <;> omega
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9369 section 4.1: "The client learns the negotiated version by
observing the first long header Version field that differs from the original
version", or a CRYPTO frame from the server in the original version; RFC 9368
section 2.3: "the handshake completes in the Negotiated Version". Until the
version is known, no Handshake or 1-RTT packet is transmitted. -/
theorem version_unknown_no_transmit (unknown : s.versionKnown = false) (higher : space ≠ .initial)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send _ _ _ _ _ _ _ _ _ negotiated =>
      have := negotiated.1 higher
      simp [unknown] at this
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 14.3: an endpoint that "determines that the PMTU ...
cannot support the smallest allowed maximum datagram size of 1200 bytes ...
MUST immediately cease sending QUIC packets, except for those in PMTU probes or
those containing CONNECTION_CLOSE frames, on the affected path". A live
connection transmits nothing on such a path. -/
theorem too_small_no_transmit (live : Live s.phase) (small : s.pathTooSmall header.address = true)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send _ _ _ _ _ _ _ _ _ _ framesValid _ _ _ _ _ _ _ _ _ _ _ pathUsable =>
      obtain ⟨f, mem, close⟩ := pathUsable small
      have ok := framesValid f mem
      have retiring : Retiring s.phase := by
        cases f <;> simp only [CloseFrame] at close <;> simp only [SendFrame] at ok
        · exact ok.2.2.1
        · exact ok.2.2.1
      rcases live with p | p | p <;> simp [Retiring, p] at retiring
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 13.1: "A packet MUST NOT be acknowledged until ... all
frames contained in the packet have been processed. For STREAM frames, this
means the data has been enqueued". No ACK frame the connection may send covers a
packet that waits for the stream engine. -/
theorem pending_not_acknowledged (pending : (space, n) ∈ s.pendingStreamPackets)
    (ok : SendFrame s space address (.ack top delay first ranges ecn)) :
    ¬ Covers (AckIntervals top first ranges) n := by
  intro covers
  exact (ok.2.2.1.2 n covers).2 pending

/-- RFC 9000 sections 13.1 and 13.2.1: a packet waiting for the stream engine
can always be processed now (`Step.streamProcessed`). With `Urgent`, the clock
never moves while one waits. -/
theorem process_enabled (due : Due s (.process space number)) : Enabled s (.process space number) :=
  ⟨_, _, _, .streamProcessed due.1 due.2, ⟨.ok (), rfl⟩⟩

/-! ## The ACK duty can be met (RFC 9000 sections 13.1, 13.2.1, 13.2.3 and 19.3) -/

/-- A predicate with a witness below `b`, true only below `b`, has a largest
member. -/
theorem exists_top (P : Nat → Prop) (b : Nat) (some_ : ∃ n, n < b ∧ P n)
    (bound : ∀ n, P n → n < b) : ∃ top, P top ∧ ∀ n, P n → n ≤ top := by
  classical
  induction b with
  | zero => obtain ⟨n, lt, _⟩ := some_; omega
  | succ b ih =>
      by_cases at_ : P b
      · exact ⟨b, at_, fun n p => Nat.le_of_lt_succ (bound n p)⟩
      · apply ih
        · obtain ⟨n, lt, p⟩ := some_
          refine ⟨n, ?_, p⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact lt
          · exact absurd p at_
        · intro n p
          rcases Nat.lt_succ_iff_lt_or_eq.mp (bound n p) with lt | rfl
          · exact lt
          · exact absurd p at_

/-- RFC 9000 section 19.3.1: an ACK frame whose ranges cover exactly `number`
and `top` (and nothing between them unless they are adjacent). -/
theorem ack_ranges_exist {number top : Nat} (le : number ≤ top) (small : top < 2^62) :
    ∃ first ranges, first ≤ top ∧ AckTailValid (top - first) ranges ∧
      AckRanges (AckIntervals top first ranges) ∧ ranges.length < 2^62 ∧
      (∀ r ∈ ranges, r.gap < 2^62 ∧ r.len < 2^62) ∧
      (∀ n, Covers (AckIntervals top first ranges) n → n = top ∨ n = number) ∧
      Covers (AckIntervals top first ranges) number ∧ Covers (AckIntervals top first ranges) top := by
  rcases Nat.lt_or_ge (number + 1) top with far | near
  · refine ⟨0, [⟨top - number - 2, 0⟩], Nat.zero_le _, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [AckTailValid, and_true]; omega
    · simp only [AckIntervals, AckTail, AckRanges]; omega
    · intro r mem; simp at mem; subst mem; simp; omega
    · intro n ⟨lo, hi, mem, l, h⟩
      simp only [AckIntervals, AckTail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        at mem
      omega
    · exact ⟨number, number, by simp [AckIntervals, AckTail]; omega, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨top, top, by simp [AckIntervals], Nat.le_refl _, Nat.le_refl _⟩
  · refine ⟨top - number, [], Nat.sub_le _ _, trivial, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · simp only [AckIntervals, AckTail, AckRanges]; omega
    · intro n ⟨lo, hi, mem, l, h⟩
      simp only [AckIntervals, AckTail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        at mem
      omega
    · exact ⟨top - (top - number), top, by simp [AckIntervals], by omega, le⟩
    · exact ⟨top - (top - number), top, by simp [AckIntervals], by omega, Nat.le_refl _⟩

theorem live_not_retiring {p : State} (live : Live p) : ¬ Retiring p := by
  rcases live with h | h | h <;> subst h <;> simp [Retiring]

/-- The size this engine gives an ACK-only packet: the smallest packet the
header allows, or 1200 bytes for a client's Initial packet (RFC 9000 section
14.1: "Clients MUST ensure that UDP datagrams containing Initial packets have
UDP payloads of at least 1200 bytes"). -/
def AckBytes (s : Machine) (space : Space) (cid : List UInt8) : Nat :=
  if s.role = .client ∧ space = .initial then 1200 else MinPacketBytes space cid s.localId s.token

/-- RFC 9000 sections 9.3, 9.5 and 8.1: a connection ID the connection may use
toward its peer for a packet of `bytes` bytes: active, at most 20 bytes, not
used toward another address, and with room under the anti-amplification limit. -/
def AckPath (s : Machine) (cid : List UInt8) (bytes : Nat) : Prop :=
  UsableDestination s cid ∧ cid.length ≤ 20 ∧ IdOnPath s cid s.peerAddress ∧
  (s.role = .client → s.preferredTarget = some s.peerAddress →
    ∀ other, (cid, other) ∈ s.sentPaths → other = s.peerAddress) ∧
  (s.validated s.peerAddress = false →
    s.sentBytes s.peerAddress + bytes ≤ 3 * s.receivedBytes s.peerAddress)

set_option maxHeartbeats 1000000 in
/-- RFC 9000 sections 13.1, 13.2.1 and 13.2.3: an owed acknowledgment can be sent
now, as an ACK-only packet, unless the packet waits for the stream engine
(then processing it is enabled, `Duty.process`) or the space's numbers are
spent (then the send closes the connection silently, RFC 9000 section 12.3).
The remaining hypotheses are the peer's, the path's and TLS's (see the
handoff). -/
theorem ack_enabled (r : Reachable s) (due : Due s (.ack space number)) (empty : s.datagram = [])
    (keys : s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s)
    (cid : ∃ c, AckPath s c (AckBytes s space c))
    (path : s.pathTooSmall s.peerAddress = false)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true)
    (encodable : Encodable s space (s.next space))
    (started : s.role = .client → space = .initial → ∃ k record, s.sent .initial k = some record) :
    Enabled s (.ack space number) ∨ Enabled s (.process space number) ∨
    (2^62 - 1 ≤ s.next space ∧ ∃ n bytes header frames out t,
      Step s (.send space n bytes header frames) out t ∧ ¬ Live t.phase) := by
  classical
  obtain ⟨live, deadline, owed, -⟩ := due
  by_cases pending : (space, number) ∈ s.pendingStreamPackets
  · exact .inr (.inl (process_enabled ⟨live, pending⟩))
  by_cases spent : 2^62 - 1 ≤ s.next space
  · have sc := spent_closes (number := 0) (bytes := 0)
      (header := ⟨s.peerAddress, [], [], [], 8, 0, false, 1⟩) (frames := []) live spent
    exact .inr (.inr ⟨spent, _, _, _, _, _, _, sc.1, sc.2⟩)
  left
  have facts := reachable_ack_facts r
  have ids := reachable_local_id r
  have proc : Processed s space number :=
    ⟨reachable_owed_received r space number (by rw [owed]; simp), pending⟩
  have small : ∀ n, Processed s space n → n < 2^62 := fun n p => facts.received space n p.1
  obtain ⟨top, topProc, topMax⟩ := exists_top (Processed s space) (2^62)
    ⟨number, small number proc, proc⟩ small
  obtain ⟨first, ranges, firstLe, tailValid, rangesOk, lenSmall, rangeSmall, onlyTwo, coversNum,
    coversTop⟩ := ack_ranges_exist (topMax number proc) (small top topProc)
  obtain ⟨c, usable, cidLen, onPath, preferred, amp⟩ := cid
  obtain ⟨bits, truncated, enc⟩ := encodable_iff.mp encodable
  have fits : MinPacketBytes space c s.localId s.token ≤ 1200 := by
    cases role : s.role with
    | client =>
        have := (initial_token_fits_iff _ _).1 (token_fits r role)
        cases space <;> simp [MinPacketBytes] <;> omega
    | server =>
        have token := ids.2 role
        cases space <;> simp [MinPacketBytes, token] <;> omega
  have bytesLe : AckBytes s space c ≤ 1200 := by
    unfold AckBytes; split
    · exact Nat.le_refl _
    · exact fits
  have bytesGe : MinPacketBytes space c s.localId s.token ≤ AckBytes s space c := by
    unfold AckBytes; split
    · exact fits
    · exact Nat.le_refl _
  have positive : 0 < AckBytes s space c :=
    Nat.lt_of_lt_of_le (by unfold MinPacketBytes; omega) bytesGe
  have peerMax : AckBytes s space c ≤ (s.parameters.map (·.maxUdpPayload)).getD 65527 := by
    cases e : s.parameters with
    | none => simp; omega
    | some p => simp; exact Nat.le_trans bytesLe (facts.peerMax p e)
  let delay := min ((s.now - s.receivedAt space top) * 1000 / 2^s.config.ackDelayExponent) (2^62 - 1)
  let ack := Frame.ack top delay first ranges (some (s.ecnCounts space))
  let header : Header := ⟨s.peerAddress, c, s.localId, s.token, bits, truncated,
    decide (s.generation % 2 = 1), s.version⟩
  have covers : ack.ackCovers number = true := by
    obtain ⟨lo, hi, mem, l, h⟩ := coversNum
    simp only [Frame.ackCovers, Frame.ackRanges, ack, List.any_eq_true, decide_eq_true_eq]
    exact ⟨(lo, hi), mem, l, h⟩
  have notRetiring := live_not_retiring live
  have counts := ecn_counts_fit r space
  have sendFrame : SendFrame s space s.peerAddress ack := by
    refine ⟨by simp [FrameAllowed, ack], fun ret => absurd ret notRetiring, ⟨rangesOk, ?_⟩, ?_, ?_, ?_⟩
    · intro n cov
      rcases onlyTwo n cov with rfl | rfl
      · exact topProc
      · exact proc
    · intro t tProc tMax
      have := topMax t tProc
      have := tMax top topProc
      have : t = top := by omega
      subst this
      exact coversTop
    · intro lo largest rest e
      simp only [AckIntervals, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨-, rfl⟩, -⟩ := e
      rfl
    · split <;> simp
  have wellFormed : WellFormedFrame ack := by
    refine ⟨firstLe, tailValid, rangesOk, ?_, ?_, small top topProc, lenSmall, rangeSmall⟩
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
    · intro counts' e
      simp only [Option.some.injEq] at e
      subst e
      exact counts
  have appReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server := by
    intro app
    subst app
    exact .inl (facts.appOwed number deadline owed)
  have negotiated : (space ≠ .initial → s.versionKnown = true) ∧
      (s.role = .server → (∃ offset data, Frame.crypto offset data ∈ [ack]) → s.versionKnown = true) := by
    refine ⟨fun ne => ?_, fun _ ⟨_, _, mem⟩ => by simp [ack] at mem⟩
    cases role : s.role with
    | client => exact version role ne
    | server => exact server_keys_negotiated r role keys.1 ne
  have room : s.next space + 1 < 2^62 := by omega
  have flushOk : FlushOk (recordSend s space (s.next space) (AckBytes s space c) header [ack]) := by
    have dg : (recordSend s space (s.next space) (AckBytes s space c) header [ack]).datagram =
        [⟨space, AckBytes s space c, false, false, [], c, s.peerAddress⟩] := by
      by_cases cl : s.role = .client ∧ space = .handshake
      · simp [recordSend, cl, discard, empty, ack, Eliciting, header]
      · simp [recordSend, cl, empty, ack, Eliciting, header]
    have roleEq : (recordSend s space (s.next space) (AckBytes s space c) header [ack]).role = s.role := by
      by_cases cl : s.role = .client ∧ space = .handshake
      · simp [recordSend, cl, discard, sendFrameState, ack]
      · simp [recordSend, cl, sendFrameState, ack]
    have phase := record_send_phase (s := s) (space := space) (number := s.next space)
      (bytes := AckBytes s space c) (header := header) (frames := [ack])
    refine ⟨?_, ?_, ⟨s.peerAddress, ?_, ?_⟩, ?_, ?_⟩
    · rw [phase]; intro closed; rw [closed] at live; simp [Live] at live
    · rw [phase]; intro draining; rw [draining] at live; simp [Live] at live
    · rw [dg]; simp
    · rw [dg]; simp
    · rw [dg]; intro client ⟨q, mem, sp⟩
      simp only [List.mem_singleton] at mem
      subst mem
      have cl : s.role = .client := roleEq ▸ client
      simp only at sp
      simp [AckBytes, cl, sp]
    · rw [dg]; intro _ ⟨q, mem, _, el⟩
      simp only [List.mem_singleton] at mem
      subst mem
      simp at el
  refine ⟨_, _, _, Step.send (number := s.next space) (bytes := AckBytes s space c)
      (header := header) (frames := [ack]) (after := s.next space + 1)
      (sending := .inl live) (keys := keys.1)
      (reserve := .next (Nat.le_refl _) room (fun h => h)) (skip := Nat.le_succ _)
      (applicationReady := appReady) (fresh := keys.2.1) (usable := keys.2.2)
      (nonempty := by simp) (version := rfl) (negotiated := negotiated)
      (framesValid := fun f mem => by simp at mem; subst mem; exact sendFrame)
      (encoded := fun f mem => by simp at mem; subst mem; exact wellFormed)
      (oldLevel := fun f mem => by simp at mem; subst mem; intro _ _ _; trivial)
      (headerOk := ⟨usable, fun _ => rfl, fun _ => rfl, fun _ => rfl, enc⟩)
      (path := ⟨fun _ => rfl, .inl rfl, onPath⟩) (preferredId := preferred)
      (closingRate := fun ret => absurd ret notRetiring)
      (noAckLoop := fun _ _ => ⟨number, deadline, ack, owed, by simp, covers⟩)
      (ackOnly := fun _ _ => ⟨_, _, _, _, _, List.mem_singleton_self _⟩)
      (ackPiggyback := fun _ el => by simp [ack, Eliciting] at el)
      (closeContents := fun ret => absurd ret notRetiring)
      (closeLevel := fun ret => absurd ret notRetiring)
      (pathUsable := fun h => by rw [path] at h; cases h)
      (oneChallenge := by simp [ack])
      (challengeRate := fun ⟨_, mem⟩ => by simp [ack] at mem)
      (challengeRoom := fun ⟨_, mem⟩ => by simp [ack] at mem)
      (room := fun _ inF => by simp [InFlight, CountsInFlight, ack, Eliciting] at inF)
      (responseCount := fun _ => by simp [ack])
      (doneFirst := fun _ _ _ el => by simp [ack, Eliciting] at el)
      (firstCrypto := fun client init none _ => by
        obtain ⟨k, record, at_⟩ := started client init
        rw [none k] at at_; cases at_)
      (lastShort := by simp [empty]) (onePerLevel := by simp [empty]) (sameId := by simp [empty])
      (packetSize := ⟨positive, fun _ => Nat.le_trans bytesLe (by decide), bytesGe,
        by rw [empty]; simp; exact Nat.le_trans bytesLe (facts.mtu _),
        by rw [empty]; simp; exact peerMax⟩)
      (permit := ⟨amp, fun inF => by simp [InFlight, CountsInFlight, ack, Eliciting] at inF⟩)
      (padded := .inl flushOk), ?_⟩
  exact ⟨_, _, header, [ack], rfl, by simp, ack, List.mem_singleton_self _, covers⟩

/-! ## Conformance entry points -/

/-- RFC 9368 sections 2 to 4, 6 and 8; RFC 9369 section 4: complete
connection-attempt execution. Every attempt obeys the connection, send,
scheduler, boundary, recovery and TLS rules; every finite prefix of it meets
the urgency contract (`Urgent`) and the engine's data-duty choice (`Eager`). A
restart request cannot be dropped, and no extra attempt can appear without
one. The next attempt sends a new first flight; it cannot merely construct
fresh state and do nothing. TLS events in each attempt are produced by a fresh
TLS handshake on Restart; compatible conversion continues the existing TLS
transcript. This is the version-negotiating engine's conformance entry point,
in addition to the protocol spec's complete wire and authenticated parameter
relations. The negotiation, challenge and endpoint duties are still stated
over runs (`NegotiationDuty`, `ChallengeDuty`, `EndpointDuty`); they become
duties in the second wave. -/
structure VersionNegotiatedExecution where
  attempts : List Run
  nonempty : attempts ≠ []
  original : ∀ run, attempts[0]? = some run → (run.state 0).config.actedOnVn = none
  duties : ∀ run ∈ attempts, ∀ tr : Trace, tr.Within run →
    Urgent tr ∧ Eager tr ∧ ResponseCarried tr
  negotiation : ∀ run ∈ attempts, NegotiationDuty run
  challenges : ∀ run ∈ attempts, ChallengeDuty run
  endpoint : ∀ run ∈ attempts, EndpointDuty run
  boundary : ∀ run ∈ attempts, BoundaryContract run
  recovery : ∀ run ∈ attempts, ∃ estimates, RecoveryContract run estimates
  tls : ∀ run ∈ attempts, TlsContract run
  linked : ∀ i previous next, attempts[i]? = some previous → attempts[i + 1]? = some next →
    ∃ n version offered, Effect.restartVersion version offered ∈ previous.output n ∧
      Restart (previous.state n) (next.state 0) version offered
  restarted : ∀ i previous n version offered, attempts[i]? = some previous →
    Effect.restartVersion version offered ∈ previous.output n →
    ∃ next, attempts[i + 1]? = some next ∧
      Restart (previous.state n) (next.state 0) version offered ∧
      ∃ m bytes header frames,
        next.event m = .send .initial 0 bytes header frames ∧
        Effect.transmit .initial 0 bytes header frames ∈ next.output m

/-- RFC 9369 section 5: the conformance entry point for every connection of an
endpoint, with the endpoints that share its session tickets. Each connection
is a `VersionNegotiatedExecution`, and all their attempts together are a
`TicketExecution`. -/
structure EndpointExecution where
  connections : List VersionNegotiatedExecution
  tickets : TicketExecution (connections.flatMap (·.attempts))

#print axioms Trace.reachable
#print axioms step_now
#print axioms reachable_owed_received
#print axioms step_owed
#print axioms step_not_live
#print axioms ack_by_deadline
#print axioms probe_sent
#print axioms verdict_enabled
#print axioms flush_enabled
#print axioms step_closed_empty
#print axioms send_flushable
#print axioms send_no_drop
#print axioms no_stuck_datagram

end QuicConnSpec
#print axioms QuicConnSpec.spent_no_transmit
#print axioms QuicConnSpec.spent_closes
#print axioms QuicConnSpec.unencodable_no_transmit
#print axioms QuicConnSpec.unacked_unencodable_no_transmit
#print axioms QuicConnSpec.version_unknown_no_transmit
#print axioms QuicConnSpec.too_small_no_transmit
#print axioms QuicConnSpec.pending_not_acknowledged
#print axioms QuicConnSpec.process_enabled
#print axioms QuicConnSpec.ack_enabled
