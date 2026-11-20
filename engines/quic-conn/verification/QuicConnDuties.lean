import QuicConnMemory
import QuicConnTimer
import QuicConnTracked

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

/-- The connection's duties. -/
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
  /-- Engine choice (RFC 9000 sections 13.2.1 and 13.2.4): "a receiver could send a
  PING or other small ack-eliciting frame occasionally ... to elicit an ACK from the
  peer". Untimed: the engine fixes the instant, so it is under `Eager`. -/
  | elicit (space : Space)
  /-- RFC 9002 sections 6.2.1 and 6.2.4: an expired PTO is acted on. -/
  | pto (space : Space)
  /-- RFC 9002 sections 6.1 and 7.4: a packet that meets a loss threshold is
  declared lost. -/
  | loss (space : Space) (number : Nat)

/-- RFC 9000 sections 10.2, 12.2, 13.2.1; RFC 9001 sections 4.1.2, 4.1.3; RFC
9002 section 6.2.4: the duties whose instant the RFC fixes. The others (the
retransmission and queue duties) are timed by the engine (RFC 9002 section
7.7), see `Eager`. -/
def Duty.Timed : Duty → Prop
  | .crypto .. | .retire _ | .announce _ | .token _ | .stream _ | .elicit _ => False
  | _ => True

/-- RFC 9000 section 13.3: a CRYPTO byte carried by a packet that has no
verdict yet. -/
def InFlightByte (s : Machine) (space : Space) (offset : Nat) : Prop :=
  ∃ n record, s.sent space n = some record ∧ record.acknowledged = false ∧ record.lost = false ∧
    CarriesByte record.frames offset

/-- `g` numbers have been used since the largest acknowledged number of the
space, or since the start when none is acknowledged. A relation, as
`NumberEncoding` is: nothing is chosen. -/
def GapTo (s : Machine) (space : Space) (number g : Nat) : Prop :=
  ((∀ k, s.peerAcked space k = false) ∧ g = number) ∨
  ∃ largest, s.peerAcked space largest = true ∧
    (∀ k, s.peerAcked space k = true → k ≤ largest) ∧ g = number - largest

/-- An ack-eliciting packet above every acknowledged number has no verdict yet.
While one does, `Duty.elicit` is not due, which keeps RFC 9000 section 13.2.1:
"an endpoint MUST NOT send an ack-eliciting frame in all packets that would
otherwise be non-ack-eliciting". -/
def ElicitingAbove (s : Machine) (space : Space) : Prop :=
  ∃ n record, s.sent space n = some record ∧ record.acknowledged = false ∧
    record.lost = false ∧ record.frames.any Eliciting = true ∧
    ∀ k, s.peerAcked space k = true → k < n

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
  | .close space => s.phase = .closing ∧ s.closePending = true ∧ CloseOwed s space
  | .deliver space => Live s.phase ∧ space = s.tlsReadLevel ∧
      ∃ data target, data ≠ [] ∧ data.length ≤ s.readCredit space ∧ Deliver (s.crypto space) data target
  | .crypto space offset => Live s.phase ∧ offset < s.sendOffset space ∧
      s.sendAcked space offset = false ∧ s.discarded space = false ∧ ¬ InFlightByte s space offset
  | .retire sequence => Live s.phase ∧ s.retireQueue sequence = true
  | .announce sequence => Live s.phase ∧ s.localQueue sequence = true
  | .token token => Live s.phase ∧ token ∈ s.tokenQueue
  | .stream frame => Live s.phase ∧ frame ∈ s.streamQueue
  | .process space number => Live s.phase ∧ (space, number) ∈ s.pendingStreamPackets
  | .elicit space => Live s.phase ∧ s.writeKeys space = true ∧ s.discarded space = false ∧
      (∃ g, GapTo s space (s.next space) g ∧ s.config.elicitGap ≤ g) ∧ ¬ ElicitingAbove s space ∧
      -- RFC 9001 section 4.9: "Only ACK frames and retransmissions of data in CRYPTO
      -- frames are sent at a previous encryption level" (a PING only as a probe).
      (∀ higher, space.rank < higher.rank → s.writeKeys higher = false) ∧
      -- `Step.send`'s `applicationReady`: a client sends no 1-RTT packet while handshaking.
      (space = .application → s.phase ≠ .handshaking ∨ s.role = .server)
  | .pto space => PtoDue s space
  | .loss space number => Live s.phase ∧
      ∃ record, s.sent space number = some record ∧ LossAllowed s space number record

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
  | .elicit space, e, out => Sends space (fun fr _ => fr.any Eliciting = true) e out
  -- RFC 9002 section 6.2.4: the probe is owed, or with no row free a packet is
  -- declared lost (`PtoLoss`). Where `PtoDue` holds no threshold loss is a step
  -- (`loss_excludes_pto`), so any `.lost` here is the PTO's.
  | .pto space, e, _ => e = .probe space ∨ ∃ sp number, e = .lost sp number
  | .loss space number, e, _ => e = .lost space number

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

/-! ## Facts a probe needs (RFC 9001 section 4.1.2; RFC 9002 section 6.2.1) -/

/-- A phase past the handshake for sending purposes: confirmed, or no longer
live (a closing connection sends only CONNECTION_CLOSE, RFC 9000 section 10.2). -/
def ConfirmedOrDone (p : State) : Prop := p = .confirmed ∨ ¬ Live p

/-- RFC 9001 section 4.1.2: "the server MUST send a HANDSHAKE_DONE frame as
soon as the handshake is complete"; RFC 9000 section 19.20: "A HANDSHAKE_DONE
frame can only be sent by the server". The sender of HANDSHAKE_DONE is a
confirmed server. -/
def DoneServer (s : Machine) : Prop := s.role = .server ∧ ConfirmedOrDone s.phase

/-- HANDSHAKE_DONE is pending, or rides in a packet of the sent table, whose
loss queues it again (RFC 9000 section 13.3: it "MUST be retransmitted until it
is acknowledged"). -/
def DoneOwner (s : Machine) : Prop :=
  s.donePending = true ∨
    ∃ sp n record, s.sent sp n = some record ∧ Frame.handshakeDone ∈ record.frames

/-- Facts of every reachable state that a probe reads. -/
structure ProbeFacts (s : Machine) : Prop where
  /-- RFC 9002 section 6.2.1: "An endpoint MUST NOT set its PTO timer for the
  Application Data packet number space until the handshake is confirmed"
  (`Step.probe`'s `confirmation`): an application probe is owed only after the
  handshake. -/
  appProbe : s.probeOwed = some .application → ConfirmedOrDone s.phase
  /-- The sent-record invariant: only a confirmed server's packets carry
  HANDSHAKE_DONE, and only a confirmed server has it pending. -/
  done : DoneOwner s → DoneServer s

/-- A transition that keeps the role, never leaves a confirmed or ended phase
for the handshake, owes no new probe and adds no HANDSHAKE_DONE. -/
private def ProbeMono (s t : Machine) : Prop :=
  t.role = s.role ∧ (ConfirmedOrDone s.phase → ConfirmedOrDone t.phase) ∧
  (∀ sp, t.probeOwed = some sp → s.probeOwed = some sp) ∧
  (DoneOwner t → DoneOwner s)

private theorem ProbeMono.refl (s : Machine) : ProbeMono s s := ⟨rfl, id, fun _ => id, id⟩

private theorem ProbeMono.trans {a b c : Machine} (h : ProbeMono b c) (g : ProbeMono a b) :
    ProbeMono a c :=
  ⟨h.1.trans g.1, fun x => h.2.1 (g.2.1 x), fun sp o => g.2.2.1 sp (h.2.2.1 sp o),
    fun o => g.2.2.2 (h.2.2.2 o)⟩

private theorem ProbeMono.facts {s t : Machine} (k : ProbeMono s t) (f : ProbeFacts s) :
    ProbeFacts t :=
  ⟨fun o => k.2.1 (f.appProbe (k.2.2.1 _ o)),
    fun o => ⟨k.1.trans (f.done (k.2.2.2 o)).1, k.2.1 (f.done (k.2.2.2 o)).2⟩⟩

private theorem ended_confirmed_or_done {p : State} (dead : ¬ Live p) : ConfirmedOrDone p := .inr dead

private theorem discard_probe_mono (s : Machine) (sp : Space) : ProbeMono s (discard s sp) := by
  refine ⟨rfl, id, fun _ o => ?_, fun o => ?_⟩
  · simp only [discard] at o
    split at o
    · cases o
    · exact o
  · rcases o with p | ⟨sp', n, r, e, m⟩
    · exact .inl p
    · right
      by_cases same : sp' = sp
      · subst same; simp [discard] at e
      · exact ⟨sp', n, r, by simpa [discard, setAt_other _ _ _ _ same] using e, m⟩

private theorem frame_probe_mono {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : ProbeMono s t := by
  obtain ⟨role, phase, -⟩ := frame_step_core step
  have ph : ConfirmedOrDone s.phase → ConfirmedOrDone t.phase := by
    intro c
    rcases phase with same | conf | dr
    · rw [same]; exact c
    · exact .inl conf
    · right; rw [dr]; simp [Live]
  have rest : (∀ sp, t.probeOwed = some sp → s.probeOwed = some sp) ∧
      (DoneOwner t → DoneOwner s) := by
    cases step
    all_goals first
      | exact ⟨fun _ => id, id⟩
      | exact ⟨(discard_probe_mono _ _).2.2.1, (discard_probe_mono _ _).2.2.2⟩
  exact ⟨role, ph, rest⟩

private theorem frames_probe_mono {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) : ProbeMono s t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact ProbeMono.refl _
  | stop => cases result; exact ProbeMono.refl _
  | cons _ step _ ih =>
    cases result
    exact (ih rfl).trans (frame_probe_mono step)
  | later => cases result
  | fail => cases result

private theorem acknowledge_probe_mono (s : Machine) (space : Space) (frames : List Frame) :
    ProbeMono s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ProbeMono.refl _
  | cons f frames ih =>
    refine (ih (acknowledgeFrame s space f)).trans ?_
    cases f
    case handshakeDone =>
      exact ⟨rfl, id, fun _ => id, fun o => o.elim (fun p => by simp [acknowledgeFrame] at p) .inr⟩
    all_goals exact ⟨rfl, id, fun _ => id, id⟩

private theorem send_frames_probe_mono (address : Address) (s : Machine) (frames : List Frame) :
    ProbeMono s (frames.foldl (sendFrameState address) s) := by
  induction frames generalizing s with
  | nil => exact ProbeMono.refl _
  | cons f frames ih =>
    refine (ih (sendFrameState address s f)).trans ⟨?_, ?_, ?_, fun o => ?_⟩
    · cases f <;> rfl
    · cases f <;> exact id
    · cases f <;> exact fun _ => id
    · rcases o with p | q
      · cases f
        case handshakeDone => simp [sendFrameState] at p
        all_goals exact .inl p
      · cases f <;> exact .inr q

/-- `lose` keeps the fields a probe reads, and sets HANDSHAKE_DONE pending only
when the lost packet carried it (RFC 9000 section 13.3). -/
private theorem lose_probe (x : Machine) (record : Sent) :
    (lose x record).role = x.role ∧ (lose x record).phase = x.phase ∧
      (lose x record).probeOwed = x.probeOwed ∧ (lose x record).sent = x.sent ∧
      ((lose x record).donePending = true →
        x.donePending = true ∨ Frame.handshakeDone ∈ record.frames) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing x with
  | nil => exact ⟨rfl, rfl, rfl, rfl, fun d => .inl d⟩
  | cons f frames ih =>
    obtain ⟨r, ph, po, se, dp⟩ := ih (loseFrame x f)
    refine ⟨r.trans (by cases f <;> rfl), ph.trans (by cases f <;> rfl),
      po.trans (by cases f <;> rfl), se.trans (by cases f <;> rfl), fun d => ?_⟩
    rcases dp d with d' | m
    · cases f
      case handshakeDone => exact .inr (by simp)
      all_goals exact .inl d'
    · exact .inr (List.mem_cons_of_mem _ m)

/-- `recordSend` keeps the fields a probe reads, and adds HANDSHAKE_DONE to the
sent table only from the packet's own frames. -/
private theorem record_send_probe (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    (recordSend s space number bytes header frames).role = s.role ∧
    (recordSend s space number bytes header frames).phase = s.phase ∧
    (∀ sp, (recordSend s space number bytes header frames).probeOwed = some sp →
      s.probeOwed = some sp) ∧
    (DoneOwner (recordSend s space number bytes header frames) →
      DoneOwner s ∨ Frame.handshakeDone ∈ frames) := by
  have base := send_frames_probe_mono header.address s frames
  have core := record_send_core (s := s) (space := space) (number := number) (bytes := bytes)
    (header := header) (frames := frames)
  have discardKeep : ∀ u : Machine, (DoneOwner u → DoneOwner s ∨ Frame.handshakeDone ∈ frames) →
      (∀ sp, u.probeOwed = some sp → s.probeOwed = some sp) →
      (∀ sp, (discard u .initial).probeOwed = some sp → s.probeOwed = some sp) ∧
      (DoneOwner (discard u .initial) → DoneOwner s ∨ Frame.handshakeDone ∈ frames) :=
    fun u d p => ⟨fun sp o => p sp ((discard_probe_mono u .initial).2.2.1 sp o),
      fun o => d ((discard_probe_mono u .initial).2.2.2 o)⟩
  refine ⟨?_, core.1, ?_⟩
  · have := base.1
    simp only [recordSend]
    split <;> exact this
  simp only [recordSend] at core ⊢
  split
  · apply discardKeep
    · intro o
      rcases o with p | ⟨sp, n, r, e, m⟩
      · exact .inl (base.2.2.2 (.inl p))
      · simp only at e
        split at e
        · by_cases hs : sp = space
          · subst hs
            simp only [setAt_same] at e
            by_cases hn : n = number
            · subst hn
              simp only [setAt_same, Option.some.injEq] at e
              subst e
              exact .inr m
            · rw [setAt_other _ _ _ _ hn] at e
              exact .inl (.inr ⟨_, _, _, e, m⟩)
          · rw [setAt_other _ _ _ _ hs] at e
            exact .inl (.inr ⟨_, _, _, e, m⟩)
        · exact .inl (.inr ⟨_, _, _, e, m⟩)
    · intro _ o
      simp only at o
      split at o
      · cases o
      · exact o
  · refine ⟨fun _ o => ?_, fun o => ?_⟩
    · simp only at o
      split at o
      · cases o
      · exact o
    · rcases o with p | ⟨sp, n, r, e, m⟩
      · exact .inl (base.2.2.2 (.inl p))
      · simp only at e
        split at e
        · by_cases hs : sp = space
          · subst hs
            simp only [setAt_same] at e
            by_cases hn : n = number
            · subst hn
              simp only [setAt_same, Option.some.injEq] at e
              subst e
              exact .inr m
            · rw [setAt_other _ _ _ _ hn] at e
              exact .inl (.inr ⟨_, _, _, e, m⟩)
          · rw [setAt_other _ _ _ _ hs] at e
            exact .inl (.inr ⟨_, _, _, e, m⟩)
        · exact .inl (.inr ⟨_, _, _, e, m⟩)

/-- A table where one row was rewritten with the same frames holds HANDSHAKE_DONE
only where the old one did, or where the step set it pending again. -/
private theorem owner_update {s : Machine} {space : Space} {number : Nat} {record : Sent}
    (sent : s.sent space number = some record) (record' : Sent) (frames : record'.frames = record.frames)
    {t : Machine} (pending : t.donePending = true → s.donePending = true ∨ Frame.handshakeDone ∈ record.frames)
    (table : t.sent = setAt s.sent space (setAt (s.sent space) number (some record'))) :
    DoneOwner t → DoneOwner s := by
  rintro (p | ⟨sp, n, r, e, m⟩)
  · rcases pending p with d | m
    · exact .inl d
    · exact .inr ⟨_, _, _, sent, m⟩
  · right
    rw [table] at e
    by_cases hs : sp = space
    · subst hs
      simp only [setAt_same] at e
      by_cases hn : n = number
      · subst hn
        simp only [setAt_same, Option.some.injEq] at e
        subst e
        exact ⟨_, _, _, sent, frames ▸ m⟩
      · rw [setAt_other _ _ _ _ hn] at e
        exact ⟨_, _, _, e, m⟩
    · rw [setAt_other _ _ _ _ hs] at e
      exact ⟨_, _, _, e, m⟩

private theorem apply_generation_probe_mono (s : Machine) (p : Packet) :
    ProbeMono s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact ProbeMono.refl _
  · split <;> exact ⟨rfl, id, fun _ => id, id⟩

private theorem receive_probe_mono (s target : Machine) (p : Packet) (v m : Bool) (c : Prop)
    [Decidable c] :
    ProbeMono target (creditNew s p (observePath
      (if c then discard (recordReceive target p v) .initial else recordReceive target p v) p m)) := by
  split
  · exact ProbeMono.trans (b := discard (recordReceive target p v) .initial) ⟨rfl, id, fun _ => id, id⟩
      ((discard_probe_mono (recordReceive target p v) .initial).trans ⟨rfl, id, fun _ => id, id⟩)
  · exact ⟨rfl, id, fun _ => id, id⟩

set_option linter.unusedSimpArgs false in
/-- Every step keeps `ProbeFacts`. -/
theorem step_probe_facts {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (f : ProbeFacts s) : ProbeFacts t := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have k := (frames_probe_mono frames).trans (apply_generation_probe_mono s _)
    exact ProbeMono.facts (ProbeMono.trans (receive_probe_mono _ _ _ _ _ _) k) f
  case send =>
    rename_i _ _ _ _ _ _ ok _
    have framesValid := ok.framesValid
    obtain ⟨role, phase, probe, owner⟩ := record_send_probe s _ _ _ _ _
    refine ⟨fun o => by rw [phase]; exact f.appProbe (probe _ o), fun o => ?_⟩
    rcases owner o with old | carried
    · exact ⟨role.trans (f.done old).1, by rw [phase]; exact (f.done old).2⟩
    · obtain ⟨server, confirmed, -⟩ := (framesValid _ carried).2.2
      exact ⟨role.trans server, by rw [phase]; exact .inl confirmed⟩
  case acked =>
    exact ProbeMono.facts (s := s) ((acknowledge_probe_mono _ _ _).trans
      ⟨rfl, id, fun _ => id, owner_update (by assumption) _ (by rfl) (fun d => .inl d) rfl⟩) f
  case lost =>
    obtain ⟨role, phase, probe, table, done⟩ := lose_probe _ _
    exact ProbeMono.facts (s := s) ⟨role, fun c => by rw [phase]; exact c,
      fun _ o => by rw [probe] at o; exact o,
      owner_update (by assumption) _ (by rfl) done table⟩ f
  case probe =>
    have expired := ‹PtoDue s _›
    refine ⟨fun o => ?_, f.done⟩
    simp only [Option.some.injEq] at o
    obtain ⟨d, at_, -⟩ := expired
    have confirmed := pto_at_application (o ▸ at_)
    exact .inl confirmed
  case completeServer =>
    exact ⟨fun _ => .inl rfl, fun _ => ⟨‹s.role = .server›, .inl rfl⟩⟩
  case completeClient =>
    have hs := ‹s.phase = State.handshaking›
    exact ProbeMono.facts (s := s)
      ⟨rfl, fun c => absurd c (by rw [hs]; simp [ConfirmedOrDone, Live]), fun _ => id, id⟩ f
  case retry =>
    refine ProbeMono.facts (s := s) ⟨rfl, id, fun _ o => by simp at o, fun o => ?_⟩ f
    rcases o with p | ⟨sp, n, r, e, m⟩
    · exact .inl p
    · right
      by_cases hs : sp = .initial
      · subst hs; simp at e
      · exact ⟨sp, n, r, by simpa [setAt_other _ _ _ _ hs] using e, m⟩
  all_goals refine ProbeMono.facts (s := s) ?_ f
  all_goals first
    | exact ⟨rfl, id, fun _ => id, id⟩
    | exact ⟨rfl, fun _ => .inr (by simp [Live, closing, draining, silence]), fun _ => id, id⟩
    | exact (discard_probe_mono _ _).trans ⟨rfl, id, fun _ => id, id⟩
    | exact (discard_probe_mono _ _).trans
        ⟨rfl, fun _ => .inr (by simp [Live, closing, draining, silence]), fun _ => id, id⟩
    | exact (discard_probe_mono _ _).trans ⟨rfl, fun _ => .inl rfl, fun _ => id, id⟩

/-- `ProbeFacts` holds in every reachable state. -/
theorem reachable_probe_facts (r : Reachable s) : ProbeFacts s := by
  induction r with
  | start =>
      refine ⟨fun o => by simp [initial] at o, fun o => ?_⟩
      rcases o with p | ⟨_, _, _, e, _⟩
      · simp [initial] at p
      · simp [initial] at e
  | step _ h ih => exact step_probe_facts h ih

theorem acknowledge_probe_owed (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).probeOwed = s.probeOwed := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    rw [List.foldl_cons, ih]
    cases f <;> rfl

/-- RFC 9002 section 6.2.4: a probe becomes owed only at `Step.probe`. Every
other step keeps the owed probe or clears it. -/
theorem step_probe_owed {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (sp : Space) (o : t.probeOwed = some sp) :
    s.probeOwed = some sp ∨ ∃ space, ev = .probe space := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have k := (frames_probe_mono frames).trans (apply_generation_probe_mono s _)
    exact .inl ((ProbeMono.trans (receive_probe_mono _ _ _ _ _ _) k).2.2.1 sp o)
  case send => exact .inl ((record_send_probe s _ _ _ _ _).2.2.1 sp o)
  case acked => exact .inl (by rw [acknowledge_probe_owed] at o; exact o)
  case lost => exact .inl (by rw [(lose_probe _ _).2.2.1] at o; exact o)
  case probe => exact .inr ⟨_, rfl⟩
  case retry => cases o
  all_goals first
    | exact .inl o
    | exact .inl ((discard_probe_mono _ _).2.2.1 sp o)
    | (simp [silence, closing, draining] at o)
    | (left; simp_all [silence, closing, draining, discard]; done)

/-- RFC 9002 section 6.2.4 and `Step.send`'s `room`: while a PTO probe is owed
on a live connection, a row is free for it. `Step.probe` asks for that row; a
send that leaves the probe owed keeps a second row free, so it leaves one. -/
def ProbeRoom (s : Machine) : Prop :=
  ∀ sp, s.probeOwed = some sp → Live s.phase → AtMost (SentHeld s) (s.config.sentLimit - 1)

/-- `recordSend` of an ack-eliciting packet in the space whose probe is owed
clears the owed probe. -/
theorem record_send_clears_probe (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) (el : frames.any Eliciting = true)
    (owed : s.probeOwed = some space) :
    (recordSend s space number bytes header frames).probeOwed = none := by
  simp only [recordSend]
  split <;> simp [discard, owed, el]

theorem step_probe_room (r : Reachable s) (h : Step s ev out t) (inv : ProbeRoom s) :
    ProbeRoom t := by
  intro sp owed live
  have config := step_config h
  have two : 2 ≤ s.config.sentLimit :=
    (reachable_bounded r).receive.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have liveS : Live s.phase := Classical.byContradiction fun dead => step_not_live h dead live
  rw [config]
  by_cases fresh : ∃ (k : Space × Nat) (rec : Sent), t.sent k.1 k.2 = some rec ∧
      rec.acknowledged = false ∧ rec.lost = false ∧ s.sent k.1 k.2 ≠ some rec
  · -- The step sends a tracked packet: `room` applies.
    obtain ⟨k, rec, at_, unacked, unlost, notOld⟩ := fresh
    obtain ⟨bytes, header, frames, rfl, tracked, recFrames⟩ :=
      (step_held h at_ unacked unlost).resolve_left notOld
    have both := tracked
    simp only [Tracked, Bool.and_eq_true, decide_eq_true_eq] at both
    have room : AtMost (SentHeld s)
        (s.config.sentLimit -
          (if frames.any Eliciting = true ∧ s.probeOwed = some k.1 then 1 else 2)) := by
      match h with
      | .send ok _ => exact ok.room both.1 both.2
      | .exhaust .. => exact absurd at_ notOld
      | .keysExhausted .. => exact absurd at_ notOld
    by_cases probe : frames.any Eliciting = true ∧ s.probeOwed = some k.1
    · -- The probe itself: the owed probe is cleared.
      exfalso
      match h with
      | .send .. =>
        rw [record_send_clears_probe _ _ _ _ _ _ probe.1 probe.2] at owed
        cases owed
      | .exhaust .. => exact absurd at_ notOld
      | .keysExhausted .. => exact absurd at_ notOld
    · simp only [probe, ↓reduceIte] at room
      have more := AtMost.insert (x := k) (Q := SentHeld t) (fun x ⟨rx, atx, ax, lx⟩ => by
        rcases step_held h atx ax lx with old | ⟨_, _, _, e, _, _⟩
        · exact .inl ⟨rx, old, ax, lx⟩
        · simp only [Event.send.injEq] at e
          exact .inr (Prod.ext e.1.symm e.2.1.symm)) room
      exact AtMost.le (by omega) more
  · -- No new outstanding row: every outstanding row was there before, unchanged.
    have back : ∀ (x : Space × Nat) (rx : Sent), t.sent x.1 x.2 = some rx →
        rx.acknowledged = false → rx.lost = false → s.sent x.1 x.2 = some rx :=
      fun x rx atx ax lx => Classical.byContradiction fun notOld => fresh ⟨x, rx, atx, ax, lx, notOld⟩
    have before : AtMost (SentHeld s) (s.config.sentLimit - 1) := by
      rcases step_probe_owed h sp owed with o | ⟨space, rfl⟩
      · exact inv sp o liveS
      · match h with
        | .probe (room := room) .. => exact room
    exact AtMost.mono (fun x ⟨rx, atx, ax, lx⟩ => ⟨rx, back x rx atx ax lx, ax, lx⟩) before

/-- RFC 9002 section 6.2.4: in every reachable state, while a probe is owed on a
live connection, a row is free for it. -/
theorem reachable_probe_room_inv (r : Reachable s) : ProbeRoom s := by
  induction r with
  | start => intro sp o; simp [initial] at o
  | step reach step ih => exact step_probe_room reach step ih

theorem reachable_probe_room (r : Reachable s) (live : Live s.phase) (owed : s.probeOwed = some sp) :
    AtMost (SentHeld s) (s.config.sentLimit - 1) :=
  reachable_probe_room_inv r sp owed live

/-! ## Keys behind the PTO timer (RFC 9001 section 4.9; RFC 9002 section 6.2) -/

/-- A space with a row holds its write keys. Rows are written only by a send,
which needs the keys; the keys go only with the space's rows (`discard`, RFC
9002 section 6.4) or when the connection ends silently (`silence`, which ends
in `closed`). -/
def RowsKeyed (s : Machine) : Prop :=
  ∀ sp n r, s.sent sp n = some r → s.writeKeys sp = true

/-- RFC 9001 section 4.9.1: a live client holds Initial or Handshake write keys
until the handshake is confirmed. It discards Initial keys when it first sends
a Handshake packet, and Handshake keys when the handshake is confirmed. -/
def ClientKeyed (s : Machine) : Prop :=
  s.role = .client → Live s.phase →
    s.writeKeys .initial = true ∨ s.writeKeys .handshake = true ∨ s.phase = .confirmed

/-- The two key facts, while the connection is not closed. -/
def KeyFacts (s : Machine) : Prop :=
  s.phase = .closed ∨ (RowsKeyed s ∧ ClientKeyed s)

theorem RowsKeyed.discard {s : Machine} (k : RowsKeyed s) (space : Space) :
    RowsKeyed (QuicConnSpec.discard s space) := by
  intro sp n r e
  by_cases same : sp = space
  · subst same; simp [QuicConnSpec.discard] at e
  · simp only [QuicConnSpec.discard, setAt_other _ _ _ _ same] at e ⊢
    exact k _ _ _ e

/-- A table whose rows all sit where rows sat before, with the same keys. -/
theorem RowsKeyed.of_rows {s t : Machine} (k : RowsKeyed s)
    (rows : ∀ sp n r, t.sent sp n = some r → ∃ r', s.sent sp n = some r')
    (keys : t.writeKeys = s.writeKeys) : RowsKeyed t := by
  intro sp n r e
  obtain ⟨r', e'⟩ := rows sp n r e
  rw [keys]
  exact k _ _ _ e'

theorem rows_update {s : Machine} {space : Space} {number : Nat} {record record' : Sent}
    (at_ : s.sent space number = some record) :
    ∀ sp n r, setAt s.sent space (setAt (s.sent space) number (some record')) sp n = some r →
      ∃ r', s.sent sp n = some r' := by
  intro sp n r e
  by_cases hs : sp = space
  · subst hs
    simp only [setAt_same] at e
    by_cases hn : n = number
    · subst hn; exact ⟨_, at_⟩
    · rw [setAt_other _ _ _ _ hn] at e; exact ⟨_, e⟩
  · rw [setAt_other _ _ _ _ hs] at e; exact ⟨_, e⟩

theorem frame_rows_keyed {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) (k : RowsKeyed s) : RowsKeyed t := by
  cases step
  all_goals first
    | exact k
    | exact k.discard _
    | exact (show RowsKeyed _ from k).discard _

theorem frames_rows_keyed {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) (k : RowsKeyed s) :
    RowsKeyed t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact k
  | stop => cases result; exact k
  | cons _ step _ ih =>
    cases result
    exact ih (frame_rows_keyed step k) rfl
  | later => cases result
  | fail => cases result

theorem frame_client_keyed {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) (k : ClientKeyed s) : ClientKeyed t := by
  obtain ⟨role, phase, -⟩ := frame_step_core step
  intro client live
  have keysOr : t.writeKeys = s.writeKeys ∨ t.phase = .confirmed := by
    cases step
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
  rcases keysOr with keys | confirmed
  · rw [keys]
    rcases phase with same | confirmed | draining
    · rw [same] at live ⊢
      exact k (role ▸ client) live
    · exact .inr (.inr confirmed)
    · rw [draining] at live; simp [Live] at live
  · exact .inr (.inr confirmed)

theorem frames_client_keyed {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) (k : ClientKeyed s) :
    ClientKeyed t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact k
  | stop => cases result; exact k
  | cons _ step _ ih =>
    cases result
    exact ih (frame_client_keyed step k) rfl
  | later => cases result
  | fail => cases result

/-- A step that adds no row, never takes a key, keeps the role and leaves the
phase as it was, confirmed, or no longer live. -/
theorem keyed_of_mono {s t : Machine} (rk : RowsKeyed s) (ck : ClientKeyed s)
    (rows : ∀ sp n r, t.sent sp n = some r → ∃ r', s.sent sp n = some r')
    (keys : ∀ sp, s.writeKeys sp = true → t.writeKeys sp = true) (role : t.role = s.role)
    (phase : t.phase = s.phase ∨ t.phase = .confirmed ∨ ¬ Live t.phase) :
    RowsKeyed t ∧ ClientKeyed t := by
  refine ⟨fun sp n r e => ?_, fun client live => ?_⟩
  · obtain ⟨r', e'⟩ := rows sp n r e
    exact keys _ (rk _ _ _ e')
  · rcases phase with same | confirmed | dead
    · rw [same] at live ⊢
      rcases ck (role ▸ client) live with i | hs | c
      · exact .inl (keys _ i)
      · exact .inr (.inl (keys _ hs))
      · exact .inr (.inr c)
    · exact .inr (.inr confirmed)
    · exact absurd live dead

theorem send_frames_keys (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).writeKeys = s.writeKeys := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih => exact (ih (sendFrameState address s f)).trans (by cases f <;> rfl)

theorem acknowledge_keys (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).writeKeys = s.writeKeys := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih => exact (ih (acknowledgeFrame s space f)).trans (by cases f <;> rfl)

theorem lose_keys (x : Machine) (record : Sent) : (lose x record).writeKeys = x.writeKeys := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing x with
  | nil => rfl
  | cons f frames ih => exact (ih (loseFrame x f)).trans (by cases f <;> rfl)

/-- `recordSend` keeps every write key except the Initial one, which a client's
first Handshake packet discards (RFC 9001 section 4.9.1). -/
theorem record_send_keys (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) (sp : Space)
    (kept : sp ≠ .initial ∨ ¬ (s.role = .client ∧ space = .handshake)) :
    (recordSend s space number bytes header frames).writeKeys sp = s.writeKeys sp := by
  simp only [recordSend]
  split
  · rename_i cl
    rcases kept with ne | ne
    · simp only [QuicConnSpec.discard, setAt_other _ _ _ _ ne]
      rw [send_frames_keys]
    · exact absurd cl ne
  · simp only
    rw [send_frames_keys]

theorem setAt_true_mono {f : Space → Bool} {space sp : Space} (h : f sp = true) :
    setAt f space true sp = true := by
  by_cases e : sp = space
  · subst e; simp [setAt_same]
  · rw [setAt_other _ _ _ _ e]; exact h

/-- RFC 9001 section 4.9.1: a send keeps both key facts. The new row is in a
space with write keys (`Step.send`'s `keys`); a client's first Handshake packet
drops the Initial rows with the Initial keys and holds Handshake keys. -/
theorem record_send_keyed {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (rk : RowsKeyed s) (ck : ClientKeyed s) (keys : s.writeKeys space = true) :
    RowsKeyed (recordSend s space number bytes header frames) ∧
      ClientKeyed (recordSend s space number bytes header frames) := by
    have role := (record_send_probe s space number bytes header frames).1
    have phase := (record_send_core (s := s) (space := space) (number := number) (bytes := bytes)
      (header := header) (frames := frames)).1
    refine ⟨fun sp n rec e => ?_, fun client live => ?_⟩
    · by_cases dropped : sp = .initial ∧ (s.role = .client ∧ space = .handshake)
      · obtain ⟨rfl, cl⟩ := dropped
        simp [recordSend, cl, QuicConnSpec.discard] at e
      have kept : sp ≠ .initial ∨ ¬ (s.role = .client ∧ space = .handshake) := by
        by_cases i : sp = .initial
        · exact .inr fun cl => dropped ⟨i, cl⟩
        · exact .inl i
      rw [record_send_keys _ _ _ _ _ _ _ kept]
      rcases Liveness.record_send_sent s space number bytes header frames sp n with same | gone | ⟨rfl, rfl⟩
      · rw [same] at e; exact rk _ _ _ e
      · rw [gone] at e; cases e
      · exact keys
    · rw [phase] at live ⊢
      by_cases cl : s.role = .client ∧ space = .handshake
      · right; left
        rw [record_send_keys _ _ _ _ _ _ _ (.inl (by decide))]
        exact cl.2 ▸ keys
      · rcases ck (role ▸ client) live with i | hs | c
        · exact .inl (by rw [record_send_keys _ _ _ _ _ _ _ (.inr cl)]; exact i)
        · exact .inr (.inl (by rw [record_send_keys _ _ _ _ _ _ _ (.inr cl)]; exact hs))
        · exact .inr (.inr c)

theorem step_key_facts {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (inv : KeyFacts s) : KeyFacts t := by
  rcases inv with closed | ⟨rk, ck⟩
  · exact absurd h (fun h => closed_no_step h closed)
  by_cases closedT : t.phase = .closed
  · exact .inl closedT
  right
  cases h
  case send =>
    rename_i _ _ _ _ _ _ ok _
    exact record_send_keyed rk ck ok.keys
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have rkT := frames_rows_keyed frames (by unfold applyGeneration; split <;> (try split) <;> exact rk)
    have ckT := frames_client_keyed frames (by unfold applyGeneration; split <;> (try split) <;> exact ck)
    refine ⟨?_, ?_⟩
    · split
      · exact RowsKeyed.discard rkT _
      · exact rkT
    · split
      · rename_i server
        intro client
        have roleT := ((frames_probe_mono frames).trans (apply_generation_probe_mono s _)).1
        have clientS : s.role = .client := by rw [← roleT]; exact client
        rw [clientS] at server
        cases server.1
      · exact ckT
  case acked =>
    refine keyed_of_mono rk ck (fun sp n r e => ?_) (fun sp k => ?_) ?_ ?_
    · rw [Liveness.acknowledge_sent] at e
      exact rows_update ‹_› sp n r e
    · rw [acknowledge_keys]; exact k
    · exact (acknowledge_probe_mono _ _ _).1
    · exact .inl (acknowledge_core _ _ _).1
  case lost =>
    refine keyed_of_mono rk ck (fun sp n r e => ?_) (fun sp k => ?_) (lose_probe _ _).1
      (.inl (lose_probe _ _).2.1)
    · rw [(lose_probe _ _).2.2.2.1] at e
      exact rows_update ‹_› sp n r e
    · rw [lose_keys]; exact k
  case writeSecret =>
    exact keyed_of_mono rk ck (fun _ _ _ e => ⟨_, e⟩) (fun _ k => setAt_true_mono k) rfl (.inl rfl)
  case retry =>
    refine keyed_of_mono rk ck (fun sp n r e => ?_) (fun _ k => setAt_true_mono k) rfl (.inl rfl)
    by_cases i : sp = .initial
    · subst i; simp at e
    · simp only [setAt_other _ _ _ _ i] at e; exact ⟨_, e⟩
  case completeClient =>
    -- RFC 9001 section 4.1.1: the client completes holding Handshake keys.
    exact ⟨rk, fun _ _ => .inr (.inl ‹s.writeKeys .handshake = true ∧ _›.1)⟩
  all_goals first
    | exact keyed_of_mono rk ck (fun _ _ _ e => ⟨_, e⟩) (fun _ k => k) rfl (.inl rfl)
    | (exfalso; apply closedT; simp [silence]; done)
    | exact keyed_of_mono rk ck (fun _ _ _ e => ⟨_, e⟩) (fun _ k => k) rfl
        (.inr (.inr (by simp [Live, closing, draining]; done)))
    | exact ⟨rk.discard _, fun _ _ => .inr (.inr rfl)⟩


/-- `KeyFacts` holds in every reachable state. -/
theorem reachable_key_facts (r : Reachable s) : KeyFacts s := by
  induction r with
  | start =>
      refine .inr ⟨fun sp n r e => by simp [initial] at e, fun _ _ => .inl ?_⟩
      simp [initial]
  | step _ h ih => exact step_key_facts h ih

/-- RFC 9002 section 6.2.1 and Appendix A.8: the space of a PTO time has write
keys, so the probe can be sent in it. A space with an ack-eliciting packet in
flight holds its keys (`RowsKeyed`); the anti-deadlock PTO is in the Handshake
space when its keys are there and in the Initial space otherwise, where a client
that is not confirmed holds keys (`ClientKeyed`). -/
theorem pto_at_keys (r : Reachable s) (at_ : PtoAt s space d) : s.writeKeys space = true := by
  obtain ⟨live, -, -, timer⟩ := at_
  have notClosed : s.phase ≠ .closed := fun c => by rw [c] at live; simp [Live] at live
  obtain ⟨rk, ck⟩ := (reachable_key_facts r).resolve_left notClosed
  rcases timer with ⟨⟨-, ⟨n, rec, e, -⟩, -⟩, -⟩ | ⟨notValidated, -, rfl, -⟩
  · exact rk _ _ _ e
  · have client : s.role = .client := by
      cases role : s.role with
      | client => rfl
      | server => exact absurd (.inl role) notValidated
    have notConfirmed : s.phase ≠ .confirmed := fun c => notValidated (.inr (.inl c))
    by_cases hk : s.writeKeys .handshake = true
    · simp [hk]
    · simp only [hk]
      rcases ck client live with i | hs | c
      · exact i
      · exact absurd hs hk
      · exact absurd c notConfirmed

/-! ## Written CRYPTO bytes are held (RFC 9000 sections 7 and 13.3) -/

/-- Every CRYPTO byte TLS has written is held for (re)transmission at its offset. -/
def SendWritten (s : Machine) : Prop :=
  ∀ space n, n < s.sendOffset space → ∃ b, s.sendData space n = some b

private def SendKept (s t : Machine) : Prop := t.sendOffset = s.sendOffset ∧ t.sendData = s.sendData

private theorem SendKept.trans {a b c : Machine} (h : SendKept b c) (g : SendKept a b) : SendKept a c :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

private theorem SendKept.written {s t : Machine} (k : SendKept s t) (w : SendWritten s) : SendWritten t := by
  intro space n below
  rw [k.1] at below
  rw [k.2]
  exact w space n below

private theorem frames_send_kept {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) : SendKept s t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact ⟨rfl, rfl⟩
  | stop => cases result; exact ⟨rfl, rfl⟩
  | cons _ step _ ih =>
    cases result
    refine (ih rfl).trans ?_
    cases step <;> exact ⟨rfl, rfl⟩
  | later => cases result
  | fail => cases result

private theorem acknowledge_send_kept (s : Machine) (space : Space) (frames : List Frame) :
    SendKept s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    refine (ih (acknowledgeFrame s space f)).trans ?_
    cases f <;> exact ⟨rfl, rfl⟩

private theorem lose_send_kept (s : Machine) (record : Sent) : SendKept s (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    refine (ih (loseFrame s f)).trans ?_
    cases f <;> exact ⟨rfl, rfl⟩

private theorem record_send_send_kept (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    SendKept s (recordSend s space number bytes header frames) := by
  have base : ∀ (address : Address) (s : Machine),
      SendKept s (frames.foldl (sendFrameState address) s) := by
    intro address
    induction frames with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons f frames ih =>
      intro s
      refine (ih (sendFrameState address s f)).trans ?_
      cases f <;> exact ⟨rfl, rfl⟩
  simp only [recordSend]
  split
  · exact base _ _
  · exact base _ _

private theorem apply_generation_send_kept (s : Machine) (p : Packet) :
    SendKept s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem receive_send_kept (s target : Machine) (p : Packet) (v m : Bool) (c : Prop)
    [Decidable c] :
    SendKept target (creditNew s p (observePath
      (if c then discard (recordReceive target p v) .initial else recordReceive target p v) p m)) := by
  split <;> exact ⟨rfl, rfl⟩

private theorem write_written (s : Machine) (space : Space) (data : List UInt8) (w : SendWritten s) :
    SendWritten { s with
      sendOffset := setAt s.sendOffset space (s.sendOffset space + data.length),
      sendData := setAt s.sendData space (fun n =>
        if s.sendOffset space ≤ n then data[n - s.sendOffset space]? else s.sendData space n) } := by
  intro sp n below
  by_cases same : sp = space
  · subst same
    simp only [setAt_same] at below ⊢
    by_cases old : n < s.sendOffset sp
    · simp only [show ¬ s.sendOffset sp ≤ n from by omega, ↓reduceIte]
      exact w sp n old
    · simp only [show s.sendOffset sp ≤ n from by omega, ↓reduceIte]
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  · simp only [setAt_other _ _ _ _ same] at below ⊢
    exact w sp n below

/-- Every step keeps `SendWritten`: `Step.write` fills every offset it passes,
and no other step touches the bytes or the offset. -/
theorem step_send_written {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (w : SendWritten s) : SendWritten t := by
  cases h
  case write => exact write_written _ _ _ w
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    exact SendKept.written ((receive_send_kept _ _ _ _ _ _).trans
      ((frames_send_kept frames).trans (apply_generation_send_kept s _))) w
  case send => exact SendKept.written (record_send_send_kept _ _ _ _ _ _) w
  case acked => exact SendKept.written (acknowledge_send_kept _ _ _) w
  case lost => exact SendKept.written (lose_send_kept _ _) w
  all_goals exact SendKept.written ⟨rfl, rfl⟩ w

theorem reachable_send_written (r : Reachable s) : SendWritten s := by
  induction r with
  | start => intro _ _ below; simp [initial] at below
  | step _ h ih => exact step_send_written h ih

/-- RFC 9000 section 13.3: CRYPTO bytes below the written offset are held. -/
theorem send_data_written (r : Reachable s) (below : n < s.sendOffset space) :
    ∃ b, s.sendData space n = some b :=
  reachable_send_written r space n below

/-- RFC 9000 sections 17.2.2 and 17.2.5.3: the first Initial packet of a client,
or its first since a Retry. It "always includes a CRYPTO frame" that "begins at
an offset of 0". -/
def FirstOwed (s : Machine) (space : Space) : Prop :=
  s.role = .client ∧ space = .initial ∧ ∀ k, s.sent .initial k = none

/-- TLS has written the start of the ClientHello (`Step.write` at the Initial
level). -/
def HelloWritten (s : Machine) : Prop := 0 < s.sendOffset .initial

/-- RFC 9000 sections 7 and 17.2.2: a written ClientHello gives a legal CRYPTO
frame at offset 0. -/
theorem hello_ready (r : Reachable s) (live : Live s.phase) (written : HelloWritten s) (address : Address) :
    ∃ b, SendFrame s .initial address (.crypto 0 [b]) ∧ WellFormedFrame (.crypto 0 [b]) := by
  obtain ⟨b, at0⟩ := send_data_written r written
  refine ⟨b, ⟨trivial, fun ret => ?_, by simp, fun i c e => ?_⟩, by simp [WellFormedFrame]⟩
  · exact absurd live (retiring_not_live ret)
  · rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      simpa using at0
    · simp at e

/-! ## A client's first Initial (RFC 9000 sections 17.2.2 and 17.2.5.3) -/

/-- RFC 9000 section 17.2.2: "The first packet sent by a client always includes
a CRYPTO frame", so it is ack-eliciting and takes a row: after the client's
first Initial, its next Initial is no longer its first, unless the send closed
the connection silently (RFC 9000 section 12.3, RFC 9001 section 6.6). -/
theorem first_send_starts (step : Step s (.send .initial n bytes h frames) out t)
    (first : FirstOwed s .initial) (live : Live s.phase) :
    ¬ FirstOwed t .initial ∨ ¬ Live t.phase := by
  cases step
  case send =>
    rename_i _ ok _
    have fc := ok.firstCrypto
    obtain ⟨data, mem, -⟩ := fc first.1 rfl first.2.2 live
    have counts : CountsInFlight frames = true :=
      List.any_eq_true.mpr ⟨_, mem, by simp [Eliciting]⟩
    have tracked : Tracked s frames = true := by simp [Tracked, live, counts]
    left
    rintro ⟨-, -, none_⟩
    have at_ := none_ n
    simp [recordSend, tracked] at at_
  case exhaust => right; simp [silence, Live]
  case keysExhausted => right; simp [silence, Live]

/-- The facts about a client's sent table that `first_rows_empty` needs: a
Handshake row means the Initial space is discarded (RFC 9001 section 4.9.1: "a
client MUST discard Initial keys when it first sends a Handshake packet"), and
a 1-RTT row means the handshake phase is over (`Step.send`'s
`applicationReady`). -/
def ClientRows (s : Machine) : Prop :=
  s.role = .client →
    (∀ k r, s.sent .handshake k = some r → s.discarded .initial = true) ∧
    (∀ k r, s.sent .application k = some r → s.phase ≠ .handshaking)

/-- A transition that keeps the role, never undiscards the Initial space,
never returns to the handshake phase and adds no Handshake or 1-RTT row. -/
private def RowMono (s t : Machine) : Prop :=
  t.role = s.role ∧ (s.discarded .initial = true → t.discarded .initial = true) ∧
  (s.phase ≠ .handshaking → t.phase ≠ .handshaking) ∧
  ∀ sp k r, sp ≠ .initial → t.sent sp k = some r → ∃ r', s.sent sp k = some r'

private theorem RowMono.refl (s : Machine) : RowMono s s := ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩

private theorem RowMono.trans {a b c : Machine} (h : RowMono b c) (g : RowMono a b) : RowMono a c :=
  ⟨h.1.trans g.1, fun d => h.2.1 (g.2.1 d), fun p => h.2.2.1 (g.2.2.1 p),
    fun sp k r ne e => by
      obtain ⟨r', e'⟩ := h.2.2.2 sp k r ne e
      exact g.2.2.2 sp k r' ne e'⟩

private theorem RowMono.rows {s t : Machine} (k : RowMono s t) (inv : ClientRows s) : ClientRows t := by
  intro client
  have c : s.role = .client := k.1 ▸ client
  refine ⟨fun n r e => ?_, fun n r e => ?_⟩
  · obtain ⟨r', e'⟩ := k.2.2.2 .handshake n r (by decide) e
    exact k.2.1 ((inv c).1 n r' e')
  · obtain ⟨r', e'⟩ := k.2.2.2 .application n r (by decide) e
    exact k.2.2.1 ((inv c).2 n r' e')

private theorem discard_row_mono (s : Machine) (space : Space) : RowMono s (discard s space) := by
  refine ⟨rfl, fun d => ?_, id, fun sp k r _ e => ?_⟩
  · by_cases same : space = .initial
    · subst same; simp [discard]
    · simpa [discard, setAt_other _ _ _ _ (Ne.symm same)] using d
  · by_cases same : sp = space
    · subst same; simp [discard] at e
    · exact ⟨r, by simpa [discard, setAt_other _ _ _ _ same] using e⟩

private theorem frame_row_mono {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : RowMono s t := by
  obtain ⟨role, phase, -⟩ := frame_step_core step
  have ph : s.phase ≠ .handshaking → t.phase ≠ .handshaking := by
    intro c
    rcases phase with same | conf | dr
    · rw [same]; exact c
    · rw [conf]; simp
    · rw [dr]; simp
  have rest : (s.discarded .initial = true → t.discarded .initial = true) ∧
      ∀ sp k r, sp ≠ .initial → t.sent sp k = some r → ∃ r', s.sent sp k = some r' := by
    cases step
    all_goals first
      | exact ⟨id, fun _ _ r _ e => ⟨r, e⟩⟩
      | exact ⟨(discard_row_mono _ _).2.1, (discard_row_mono _ _).2.2.2⟩
  exact ⟨role, rest.1, ph, rest.2⟩

private theorem frames_row_mono {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) : RowMono s t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact RowMono.refl _
  | stop => cases result; exact RowMono.refl _
  | cons _ step _ ih =>
    cases result
    exact (ih rfl).trans (frame_row_mono step)
  | later => cases result
  | fail => cases result

private theorem acknowledge_row_mono (s : Machine) (space : Space) (frames : List Frame) :
    RowMono s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact RowMono.refl _
  | cons f frames ih =>
    refine (ih (acknowledgeFrame s space f)).trans ?_
    cases f <;> exact RowMono.refl _

private theorem lose_row_mono (s : Machine) (record : Sent) : RowMono s (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact RowMono.refl _
  | cons f frames ih =>
    refine (ih (loseFrame s f)).trans ?_
    cases f <;> exact RowMono.refl _

private theorem receive_row_mono (s target : Machine) (p : Packet) (v m : Bool) (c : Prop)
    [Decidable c] :
    RowMono target (creditNew s p (observePath
      (if c then discard (recordReceive target p v) .initial else recordReceive target p v) p m)) := by
  split
  · exact RowMono.trans (b := discard (recordReceive target p v) .initial)
      ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩
      ((discard_row_mono (recordReceive target p v) .initial).trans
        ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩)
  · exact ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩

private theorem update_row_mono {s t : Machine} {space : Space} {number : Nat} {record record' : Sent}
    (sent : s.sent space number = some record)
    (table : t.sent = setAt s.sent space (setAt (s.sent space) number (some record'))) :
    ∀ sp k r, sp ≠ .initial → t.sent sp k = some r → ∃ r', s.sent sp k = some r' := by
  intro sp k r _ e
  rw [table] at e
  by_cases hs : sp = space
  · subst hs
    simp only [setAt_same] at e
    by_cases hn : k = number
    · subst hn; exact ⟨_, sent⟩
    · rw [setAt_other _ _ _ _ hn] at e; exact ⟨r, e⟩
  · rw [setAt_other _ _ _ _ hs] at e; exact ⟨r, e⟩

private theorem apply_generation_row_mono (s : Machine) (p : Packet) :
    RowMono s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact RowMono.refl _
  · split <;> exact ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩

/-- `recordSend` adds a row only in its own space, and a client's Handshake
packet discards the Initial space (RFC 9001 section 4.9.1). -/
private theorem record_send_rows (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    (recordSend s space number bytes header frames).role = s.role ∧
    (s.discarded .initial = true → (recordSend s space number bytes header frames).discarded .initial = true) ∧
    (s.role = .client → space = .handshake →
      (recordSend s space number bytes header frames).discarded .initial = true) ∧
    ∀ sp k r, sp ≠ .initial → (recordSend s space number bytes header frames).sent sp k = some r →
      (∃ r', s.sent sp k = some r') ∨ sp = space := by
  have base : ∀ (address : Address) (s : Machine),
      RowMono s (frames.foldl (sendFrameState address) s) := by
    intro address
    induction frames with
    | nil => intro s; exact RowMono.refl _
    | cons f frames ih =>
      intro s
      refine (ih (sendFrameState address s f)).trans ?_
      cases f <;> exact ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩
  have b := base header.address s
  have table : ∀ sp k r, sp ≠ space →
      (if Tracked s frames then setAt s.sent space (setAt (s.sent space) number
        (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
        else s.sent) sp k = some r → ∃ r', s.sent sp k = some r' := by
    intro sp k r ne e
    split at e
    · rw [setAt_other _ _ _ _ ne] at e; exact ⟨r, e⟩
    · exact ⟨r, e⟩
  simp only [recordSend]
  split
  · next cl =>
    refine ⟨b.1, fun _ => by simp [discard], fun _ _ => by simp [discard], fun sp k r ne e => ?_⟩
    by_cases hs : sp = space
    · exact .inr hs
    · left
      simp only [discard, setAt_other _ _ _ _ ne] at e
      exact table sp k r hs e
  · next cl =>
    refine ⟨b.1, b.2.1, fun c h => absurd ⟨c, h⟩ cl, fun sp k r _ e => ?_⟩
    by_cases hs : sp = space
    · exact .inr hs
    · exact .inl (table sp k r hs e)

set_option linter.unusedSimpArgs false in
/-- Every step keeps `ClientRows`. -/
theorem step_client_rows {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (inv : ClientRows s) : ClientRows t := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    exact RowMono.rows (RowMono.trans (receive_row_mono _ _ _ _ _ _)
      ((frames_row_mono frames).trans (apply_generation_row_mono s _))) inv
  case send =>
    rename_i _ _ _ _ _ _ ok _
    have appReady := ok.applicationReady
    obtain ⟨role, disc, hsDisc, rows⟩ := record_send_rows s _ _ _ _ _
    intro client
    have c : s.role = .client := role ▸ client
    refine ⟨fun n r e => ?_, fun n r e => ?_⟩
    · rcases rows .handshake n r (by decide) e with ⟨r', e'⟩ | same
      · exact disc ((inv c).1 n r' e')
      · exact hsDisc c same.symm
    · rw [record_send_phase]
      rcases rows .application n r (by decide) e with ⟨r', e'⟩ | same
      · exact (inv c).2 n r' e'
      · rcases appReady same.symm with p | srv
        · exact p
        · rw [c] at srv; cases srv
  case acked =>
    exact RowMono.rows (s := s) ((acknowledge_row_mono _ _ _).trans
      ⟨rfl, id, id, update_row_mono (by assumption) rfl⟩) inv
  case lost =>
    exact RowMono.rows (s := s) ((lose_row_mono _ _).trans
      ⟨rfl, id, id, update_row_mono (by assumption) rfl⟩) inv
  case retry =>
    exact RowMono.rows (s := s) ⟨rfl, id, id, fun sp k r ne e => ⟨r, by
      simpa [setAt_other _ _ _ _ ne] using e⟩⟩ inv
  all_goals refine RowMono.rows (s := s) ?_ inv
  all_goals first
    | exact ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩
    | exact ⟨rfl, id, fun _ => by simp [closing, draining, silence], fun _ _ r _ e => ⟨r, e⟩⟩
    | exact (discard_row_mono _ _).trans ⟨rfl, id, id, fun _ _ r _ e => ⟨r, e⟩⟩
    | exact (discard_row_mono _ _).trans
        ⟨rfl, id, fun _ => by simp [closing, draining, silence], fun _ _ r _ e => ⟨r, e⟩⟩

theorem reachable_client_rows (r : Reachable s) : ClientRows s := by
  induction r with
  | start => intro _; exact ⟨fun _ _ e => by simp [initial] at e, fun _ _ e => by simp [initial] at e⟩
  | step _ h ih => exact step_client_rows h ih

/-- A handshaking client whose next Initial is its first, and which keeps its
Initial keys, holds no row: its Initial table is empty, a Handshake row would
have discarded the Initial space (RFC 9001 section 4.9.1), and it sends no
1-RTT packet before the handshake completes (`applicationReady`). -/
theorem first_rows_empty (r : Reachable s) (first : FirstOwed s .initial)
    (kept : s.discarded .initial = false) (phase : s.phase = .handshaking) :
    ∀ k, ¬ SentHeld s k := by
  rintro ⟨sp, n⟩ ⟨rec, e, -, -⟩
  have rows := reachable_client_rows r first.1
  cases sp
  · rw [first.2.2 n] at e; cases e
  · rw [rows.1 n rec e] at kept; cases kept
  · exact rows.2 n rec e phase

/-- The row half of `FirstRoom` while handshaking. -/
theorem first_room_rows (r : Reachable s) (first : FirstOwed s .initial)
    (kept : s.discarded .initial = false) (phase : s.phase = .handshaking) :
    AtMost (SentHeld s) (s.config.sentLimit - 1) := by
  intro items _ all
  cases items with
  | nil => simp
  | cons x _ => exact absurd (all x (by simp)) (first_rows_empty r first kept phase x)

/-! ## The window floor (RFC 9002 sections 7.2 and 14; RFC 9000 section 14) -/

/-- RFC 9000 section 14 and RFC 9002 section 7.2: the datagram size is at least
1200 bytes and the window at least two of them, with the path and peer bounds
the datagram size is taken from. -/
structure WindowFacts (s : Machine) : Prop where
  datagram : 1200 ≤ s.maxDatagram
  window : 2400 ≤ s.window
  mtu : ∀ a, 1200 ≤ s.pathMtu a
  peerMax : ∀ p, s.parameters = some p → 1200 ≤ p.maxUdpPayload

theorem WindowFacts.limit {s : Machine} (w : WindowFacts s) (a : Address) :
    1200 ≤ DatagramLimit s a := by
  unfold DatagramLimit
  cases e : s.parameters with
  | none => simp only [Option.map_none, Option.getD_none]; exact Nat.le_min.mpr ⟨w.mtu a, by decide⟩
  | some p => simp only [Option.map_some, Option.getD_some]; exact Nat.le_min.mpr ⟨w.mtu a, w.peerMax p e⟩

theorem initial_window_ge (m : Nat) (h : 1200 ≤ m) : 2400 ≤ InitialWindow m := by
  have := initial_window_floor m
  omega

/-- RFC 9000 section 9.4: a validated path takes the path's datagram limit,
and a reset the initial window for it. -/
theorem validate_window {s : Machine} {address : Address} {data : List UInt8} {reset : Bool}
    (w : WindowFacts s) : WindowFacts (validatePath s address data reset) := by
  refine ⟨?_, ?_, w.mtu, w.peerMax⟩
  · unfold validatePath; dsimp only
    split
    · exact w.limit _
    · exact w.datagram
  · unfold validatePath; dsimp only
    split
    · exact initial_window_ge _ (w.limit _)
    · exact w.window

/-- The same on a migration seen in a received packet. -/
theorem observe_window {s : Machine} {p : Packet} {migrate : Bool} (w : WindowFacts s) :
    WindowFacts (observePath s p migrate) := by
  refine ⟨?_, ?_, w.mtu, w.peerMax⟩
  · unfold observePath; dsimp only
    split
    · exact w.limit _
    · exact w.datagram
  · unfold observePath; dsimp only
    split
    · exact initial_window_ge _ (w.limit _)
    · exact w.window

/-- RFC 9000 section 14.2 and 18.2: a path size of at least 1200 bytes, capped
by the peer's maximum UDP payload size, is at least 1200 bytes. -/
theorem payload_limit {s : Machine} {payload : Nat} (w : WindowFacts s) (h : 1200 ≤ payload) :
    1200 ≤ min payload ((s.parameters.map (·.maxUdpPayload)).getD 65527) := by
  cases e : s.parameters with
  | none => simp only [Option.map_none, Option.getD_none]; exact Nat.le_min.mpr ⟨h, by decide⟩
  | some p => simp only [Option.map_some, Option.getD_some]; exact Nat.le_min.mpr ⟨h, w.peerMax p e⟩

theorem send_frames_window (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).maxDatagram = s.maxDatagram ∧
      (frames.foldl (sendFrameState address) s).window = s.window := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    obtain ⟨d, w⟩ := ih (sendFrameState address s f)
    exact ⟨d.trans (by cases f <;> rfl), w.trans (by cases f <;> rfl)⟩

theorem record_send_window (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    (recordSend s space number bytes header frames).maxDatagram = s.maxDatagram ∧
      (recordSend s space number bytes header frames).window = s.window := by
  simp only [recordSend]
  split <;> exact send_frames_window _ _ _

theorem acknowledge_window (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).maxDatagram = s.maxDatagram ∧
      (acknowledge s space frames).window = s.window := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    obtain ⟨d, w⟩ := ih (acknowledgeFrame s space f)
    exact ⟨d.trans (by cases f <;> rfl), w.trans (by cases f <;> rfl)⟩

theorem lose_window (x : Machine) (record : Sent) :
    (lose x record).maxDatagram = x.maxDatagram ∧ (lose x record).window = x.window := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    obtain ⟨d, w⟩ := ih (loseFrame x f)
    exact ⟨d.trans (by cases f <;> rfl), w.trans (by cases f <;> rfl)⟩

/-- The tail of `Step.receive`: recording, the server's Initial discard, the
path observation and the credit keep the window facts. -/
theorem receive_window {x s : Machine} {p : Packet} {v m : Bool} {c : Prop} [Decidable c]
    (w : WindowFacts x) :
    WindowFacts (creditNew s p (observePath
      (if c then discard (recordReceive x p v) .initial else recordReceive x p v) p m)) := by
  have wx : WindowFacts (if c then discard (recordReceive x p v) .initial else recordReceive x p v) := by
    split <;> exact ⟨w.datagram, w.window, w.mtu, w.peerMax⟩
  have wO := observe_window (p := p) (migrate := m) wx
  exact ⟨wO.datagram, wO.window, wO.mtu, wO.peerMax⟩

theorem frame_window {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) (w : WindowFacts s) : WindowFacts t := by
  cases step
  all_goals first
    | exact ⟨w.datagram, w.window, w.mtu, w.peerMax⟩
    | exact validate_window w

theorem frames_window {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) (w : WindowFacts s) :
    WindowFacts t := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact w
  | stop => cases result; exact w
  | cons _ step _ ih =>
    cases result
    exact ih (frame_window step w) rfl
  | later => cases result
  | fail => cases result

theorem step_window {s t : Machine} {ev : Event} {out : List Effect}
    (r : Reachable s) (h : Step s ev out t) (w : WindowFacts s) : WindowFacts t := by
  have facts := reachable_ack_facts (r.step h)
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have wT := frames_window frames
      (by unfold applyGeneration; split <;> (try split) <;> exact ⟨w.datagram, w.window, w.mtu, w.peerMax⟩)
    exact receive_window wT
  case parameters p _ _ _ _ _ =>
    refine ⟨Nat.le_min.mpr ⟨facts.mtu _, facts.peerMax p rfl⟩, w.window, facts.mtu, facts.peerMax⟩
  case routeMtu =>
    refine ⟨?_, ?_, facts.mtu, facts.peerMax⟩
    · dsimp only
      split
      · exact payload_limit w ‹1200 ≤ _ ∧ _ ≤ 65527›.1
      · exact w.datagram
    · dsimp only
      split
      · exact Nat.le_trans w.window (Nat.le_max_left _ _)
      · exact w.window
  case mtu =>
    refine ⟨?_, w.window, facts.mtu, facts.peerMax⟩
    dsimp only
    split
    · exact payload_limit w ‹1200 ≤ _›
    · exact w.datagram
  case send =>
    refine ⟨?_, ?_, facts.mtu, facts.peerMax⟩
    · rw [(record_send_window _ _ _ _ _ _).1]; exact w.datagram
    · rw [(record_send_window _ _ _ _ _ _).2]; exact w.window
  case acked =>
    refine ⟨?_, ?_, facts.mtu, facts.peerMax⟩
    · rw [(acknowledge_window _ _ _).1]; exact w.datagram
    · rw [(acknowledge_window _ _ _).2]; exact w.window
  case lost =>
    refine ⟨?_, ?_, facts.mtu, facts.peerMax⟩
    · rw [(lose_window _ _).1]; exact w.datagram
    · rw [(lose_window _ _).2]; exact w.window
  case retry =>
    refine ⟨w.datagram, ?_, w.mtu, w.peerMax⟩
    have := initial_window_floor s.maxDatagram
    have := w.datagram
    simp only
    omega
  case recovery =>
    refine ⟨w.datagram, ?_, w.mtu, w.peerMax⟩
    have := ‹2 * s.maxDatagram ≤ _›
    have := w.datagram
    simp only
    omega
  all_goals first
    | exact ⟨w.datagram, w.window, facts.mtu, facts.peerMax⟩
    | exact validate_window w
    | (refine ⟨?_, ?_, facts.mtu, facts.peerMax⟩ <;> dsimp only <;> split <;>
        first | exact w.datagram | exact w.window | omega)


/-- `WindowFacts` holds in every reachable state. -/
theorem reachable_window_facts (r : Reachable s) : WindowFacts s := by
  induction r with
  | start =>
      refine ⟨by simp [initial], by simp [initial, InitialWindow], fun a => by simp [initial],
        fun p e => by simp [initial] at e⟩
  | step reach h ih => exact step_window reach h ih

/-- RFC 9002 section 7.2: in every reachable state the datagram size is at
least 1200 bytes and the window at least two datagrams. -/
theorem reachable_window (r : Reachable s) : 1200 ≤ s.maxDatagram ∧ 2400 ≤ s.window :=
  ⟨(reachable_window_facts r).datagram, (reachable_window_facts r).window⟩

theorem table_flight_settled {table : Nat → Option Sent} {e : Nat} (b : Nat)
    (h : ∀ n r, table n = some r → r.acknowledged = true ∨ r.lost = true) :
    tableFlight table e b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [table_flight_succ, ih]
      cases row : table b with
      | none => rfl
      | some r =>
        rcases h b r row with a | l <;> simp_all [rowFlight, OutstandingBytes]

/-- RFC 9002 sections 2 and 7: with no outstanding row, nothing is in flight. -/
theorem flight_zero (r : Reachable s) (none_ : ∀ k, ¬ SentHeld s k) : s.inFlight = 0 := by
  have settled : ∀ sp n rec, s.sent sp n = some rec → rec.acknowledged = true ∨ rec.lost = true := by
    intro sp n rec e
    cases a : rec.acknowledged <;> cases l : rec.lost
    · exact absurd ⟨rec, e, a, l⟩ (none_ (sp, n))
    all_goals simp
  rw [in_flight_rows r]
  simp only [FlightBytes, space_flight_table, table_flight_settled _ (settled _)]

/-- RFC 9002 sections 7.2 and 14.1: while the client's next Initial is its first
and its Initial space is kept, nothing is in flight and the window holds the
1200-byte packet. -/
theorem first_room_window (r : Reachable s) (first : FirstOwed s .initial)
    (kept : s.discarded .initial = false) (phase : s.phase = .handshaking) :
    s.inFlight + 1200 ≤ s.window := by
  rw [flight_zero r (first_rows_empty r first kept phase)]
  have := (reachable_window r).2
  omega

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
  obtain ⟨sending, single, ⟨address, to, pathFrames⟩, clientInitial, serverInitial, closeLevels⟩ := ok
  exact ⟨_, _, _,
    .flush sending built single rfl to clientInitial serverInitial pathFrames closeLevels, rfl⟩

/-- RFC 9000 sections 12.2 and 14.1: a coalescable datagram is completed by a
send after which it meets `FlushOk`. -/
theorem coalescable_step (co : Coalescable s) :
    ∃ space number bytes header frames out t,
      Step s (.send space number bytes header frames) out t ∧ FlushOk t ∧
        t = recordSend s space number bytes header frames := by
  obtain ⟨space, number, after, bytes, header, frames, ok, done⟩ := co
  exact ⟨space, number, bytes, header, frames, _, _,
    .send ok (.inl done), done, rfl⟩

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
  | send ok _ =>
      cases ok.reserve with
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
  | send ok _ =>
      obtain ⟨bits, _, _, far⟩ := ok.headerOk.2.2.2.2
      have wide := far largest acked top
      cases ok.reserve with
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
  | send ok _ =>
      obtain ⟨bits, _, below, _⟩ := ok.headerOk.2.2.2.2
      have small := below none_
      cases ok.reserve with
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
  | send ok _ =>
      have := ok.negotiated.1 higher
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
  | send ok _ =>
      obtain ⟨f, mem, close⟩ := ok.pathUsable small
      have ok := ok.framesValid f mem
      have retiring : Retiring s.phase := by
        cases f <;> simp only [CloseFrame] at close <;> simp only [SendFrame] at ok
        · exact ok.2.2.1
        · exact ok.2.2.1
      rcases live with p | p | p <;> simp [Retiring, p] at retiring
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- Engine choice (RFC 9000 sections 12.3 and 21.4; Fable decision 1, part B):
a send that skips more than one packet number transmits nothing. -/
theorem skip_far_no_transmit (far : s.next space + 1 < number)
    (h : Step s (.send space number bytes header frames) out t) :
    Effect.transmit space number bytes header frames ∉ out := by
  intro tx
  cases h with
  | send ok _ => have := ok.skip; omega
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 sections 17.2.2 and 17.2.5.3: while a live client's next Initial
is its first, every Initial packet it transmits carries CRYPTO data at offset
0. So no ACK-only Initial packet goes out in that state. -/
theorem first_needs_crypto (first : FirstOwed s .initial) (live : Live s.phase)
    (h : Step s (.send .initial number bytes header frames) out t)
    (tx : Effect.transmit .initial number bytes header frames ∈ out) :
    ∃ data, Frame.crypto 0 data ∈ frames ∧ data ≠ [] := by
  cases h with
  | send ok _ =>
      exact ok.firstCrypto first.1 rfl first.2.2 live
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- RFC 9000 section 17.2.2: before TLS has written any ClientHello byte, a
live client whose next Initial is its first transmits no Initial packet: the
packet needs a CRYPTO frame at offset 0 and there is no byte to put in it. -/
theorem no_hello_no_initial (first : FirstOwed s .initial) (live : Live s.phase)
    (unwritten : ∀ n, s.sendData .initial n = none)
    (h : Step s (.send .initial number bytes header frames) out t) :
    Effect.transmit .initial number bytes header frames ∉ out := by
  intro tx
  obtain ⟨data, mem, nonempty⟩ := first_needs_crypto first live h tx
  cases h with
  | send ok _ =>
      obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have := (ok.framesValid _ mem).2.2.2 0 b (by simp)
      rw [unwritten] at this
      cases this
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

/-- RFC 9000 section 19.3.1: the First ACK Range and the further ranges of the
ACK frame the duty lemmas send for `number` and `top` (`number ≤ top`): it
covers the two and nothing else, unless they are adjacent. -/
def ackShape (number top : Nat) : Nat × List AckRange :=
  if number + 1 < top then (0, [⟨top - number - 2, 0⟩]) else (top - number, [])

/-- RFC 9000 section 19.3.1: `ackShape` is a valid ACK whose ranges cover
exactly `number` and `top`, with at most one gap. -/
theorem ack_ranges_exist {number top : Nat} (le : number ≤ top) (small : top < 2^62) :
    (ackShape number top).1 ≤ top ∧
      AckTailValid (top - (ackShape number top).1) (ackShape number top).2 ∧
      AckRanges (AckIntervals top (ackShape number top).1 (ackShape number top).2) ∧
      (ackShape number top).2.length ≤ 1 ∧
      (∀ r ∈ (ackShape number top).2, r.gap < 2^62 ∧ r.len < 2^62) ∧
      (∀ n, Covers (AckIntervals top (ackShape number top).1 (ackShape number top).2) n →
        n = top ∨ n = number) ∧
      Covers (AckIntervals top (ackShape number top).1 (ackShape number top).2) number ∧
      Covers (AckIntervals top (ackShape number top).1 (ackShape number top).2) top := by
  unfold ackShape
  split
  · rename_i far
    refine ⟨Nat.zero_le _, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · simp only [AckTailValid, and_true]; omega
    · simp only [AckIntervals, AckTail, AckRanges]; omega
    · intro r mem; simp at mem; subst mem; simp; omega
    · intro n ⟨lo, hi, mem, l, h⟩
      simp only [AckIntervals, AckTail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        at mem
      omega
    · exact ⟨number, number, by simp [AckIntervals, AckTail]; omega, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨top, top, by simp [AckIntervals], Nat.le_refl _, Nat.le_refl _⟩
  · rename_i near
    refine ⟨Nat.sub_le _ _, trivial, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · simp only [AckIntervals, AckTail, AckRanges]; omega
    · intro n ⟨lo, hi, mem, l, h⟩
      simp only [AckIntervals, AckTail, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
        at mem
      omega
    · exact ⟨top - (top - number), top, by simp [AckIntervals], by omega, le⟩
    · exact ⟨top - (top - number), top, by simp [AckIntervals], by omega, Nat.le_refl _⟩

theorem live_not_retiring {p : State} (live : Live p) : ¬ Retiring p := by
  rcases live with h | h | h <;> subst h <;> simp [Retiring]

/-! ## The packets the duty lemmas send, and their exact sizes (S5)

Each duty lemma sends one packet whose frames are a function of the state, and
`Step.send` charges it exactly its encoding (`PacketBytes`, QuicConnProtocol
`send_image`). So the room each lemma asks of the amplification limit is the
size of that packet, not a bound on it. -/

/-- RFC 9000 sections 13.2.3 and 13.2.5: the ACK Delay of an ACK whose largest
number is `top` (`AckDelay`: the measured delay, capped at the field). -/
def ackDelayOf (s : Machine) (space : Space) (top : Nat) : Nat :=
  min ((s.now - s.receivedAt space top) * 1000 / 2^s.config.ackDelayExponent) (2^62 - 1)

/-- The ACK frame the duty lemmas send: it covers `number` and `top`, and
carries the ECN counts (RFC 9000 sections 13.4.1, 19.3 and 19.3.2). -/
def ackFor (s : Machine) (space : Space) (number top : Nat) : Frame :=
  .ack top (ackDelayOf s space top) (ackShape number top).1 (ackShape number top).2
    (some (s.ecnCounts space))

/-- RFC 9000 section 13.2.3: the largest processed packet of the space. -/
def AckTop (s : Machine) (space : Space) (top : Nat) : Prop :=
  Processed s space top ∧ ∀ n, Processed s space n → n ≤ top

theorem ack_top_unique (a : AckTop s space x) (b : AckTop s space y) : x = y := by
  have := a.2 y b.1
  have := b.2 x a.1
  omega

theorem ack_top_exists (r : Reachable s) (p : Processed s space n) : ∃ top, AckTop s space top := by
  have facts := reachable_ack_facts r
  exact exists_top (Processed s space) (2^62) ⟨n, facts.received space n p.1, p⟩
    (fun m q => facts.received space m q.1)

theorem varint_bytes_one : VarintBytes 1 = 1 ∧ VarintBytes 0 = 1 := by decide

theorem crypto_one_bytes (b : UInt8) : FrameBytes (.crypto 0 [b]) = 4 := by
  simp [FrameBytes, VarintBytes]

/-- RFC 9000 sections 13.1, 13.2.3 and 19.3: the duty ACK frame for a processed
`number` is one the connection may send, covers `number`, and takes at most 66
bytes (a gap and three ECN counts, every integer at most eight bytes). -/
theorem ack_for_ok (r : Reachable s) (live : Live s.phase) (isTop : AckTop s space top)
    (proc : Processed s space number) (address : Address) :
    SendFrame s space address (ackFor s space number top) ∧
      WellFormedFrame (ackFor s space number top) ∧
      (ackFor s space number top).ackCovers number = true ∧
      FrameBytes (ackFor s space number top) ≤ 66 := by
  classical
  have facts := reachable_ack_facts r
  have small : ∀ n, Processed s space n → n < 2^62 := fun n p => facts.received space n p.1
  obtain ⟨topProc, topMax⟩ := isTop
  obtain ⟨firstLe, tailValid, rangesOk, lenOne, rangeSmall, onlyTwo, coversNum, coversTop⟩ :=
    ack_ranges_exist (topMax number proc) (small top topProc)
  have counts := ecn_counts_fit r space
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [ackFor, FrameAllowed], fun ret => absurd ret (live_not_retiring live), ?_⟩
    simp only [ackFor]
    refine ⟨⟨rangesOk, ?_⟩, ?_, ?_, ?_⟩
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
  · refine ⟨firstLe, tailValid, rangesOk, ?_, ?_, small top topProc, by omega, rangeSmall⟩
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
    · intro counts' e
      simp only [Option.some.injEq] at e
      subst e
      exact counts
  · obtain ⟨lo, hi, mem, l, h⟩ := coversNum
    simp only [ackFor, Frame.ackCovers, Frame.ackRanges, List.any_eq_true, decide_eq_true_eq]
    exact ⟨(lo, hi), mem, l, h⟩
  · have b1 := varint_bytes_le top
    have b2 := varint_bytes_le (ackDelayOf s space top)
    have b3 := varint_bytes_le (ackShape number top).1
    have b4 := varint_bytes_le (s.ecnCounts space).ect0
    have b5 := varint_bytes_le (s.ecnCounts space).ect1
    have b6 := varint_bytes_le (s.ecnCounts space).ce
    have tail : ((ackShape number top).2.map (fun r => VarintBytes r.gap + VarintBytes r.len)).sum ≤ 16 ∧
        VarintBytes (ackShape number top).2.length = 1 := by
      unfold ackShape
      split
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          List.length_nil]
        have := varint_bytes_le (top - number - 2)
        have := varint_bytes_le 0
        exact ⟨by omega, by simp [VarintBytes]⟩
      · exact ⟨by simp, by simp [VarintBytes]⟩
    simp only [ackFor, FrameBytes]
    omega

/-- The header the duty lemmas send with: the peer address, connection ID `c`,
and a four-byte packet number (RFC 9000 section 17.1 allows it whenever any
length does, `number_encoding_four`). -/
def dutyHeader (s : Machine) (space : Space) (c : List UInt8) : Header :=
  ⟨s.peerAddress, c, s.localId, s.token, 32, s.next space % 2^32, decide (s.generation % 2 = 1),
    s.version⟩

/-- RFC 9000 sections 12.4 and 17; RFC 9001 section 5.3: the bytes `Step.send`
charges a duty packet of these frames (`PacketBytes`). -/
def DutyBytes (s : Machine) (space : Space) (c : List UInt8) (frames : List Frame) : Nat :=
  PacketBytes space c s.localId s.token 4 (FramesBytes frames)

/-- RFC 9000 section 17.1: a four-byte packet number encodes every number some
length does. -/
theorem number_encoding_four (e : Encodable s space n) : NumberEncoding s space n 32 (n % 2^32) := by
  refine ⟨by simp, rfl, e.1, fun largest acked top => ?_⟩
  have := e.2 largest acked top
  omega

/-- RFC 9000 sections 8.1.2 and 14.1, `InitialTokenFits`: what the Initial
header leaves of 1200 bytes, for either role. -/
theorem initial_fit (r : Reachable s) :
    119 + s.localId.length + VarintBytes s.token.length + s.token.length ≤ 1200 := by
  cases role : s.role with
  | client => exact (initial_token_fits_iff _ _).1 (token_fits r role)
  | server =>
    have ids := reachable_local_id r
    rw [ids.2 role]
    simp [VarintBytes]
    omega

/-- The PADDING frames that bring an Initial packet of these frames to 1200
bytes (RFC 9000 section 14.1: "adding PADDING frames as necessary"). -/
def padCount (s : Machine) (c : List UInt8) (frames : List Frame) : Nat :=
  1178 - (7 + c.length + s.localId.length + VarintBytes s.token.length + s.token.length) -
    FramesBytes frames

theorem varint_bytes_two (low : 64 ≤ x) (high : x < 16384) : VarintBytes x = 2 := by
  have a : ¬ x < 2^6 := by omega
  have b : x < 2^14 := by omega
  simp [VarintBytes, a, b]

theorem varint_bytes_le_two (high : x < 16384) : VarintBytes x ≤ 2 := by
  by_cases a : x < 2^6
  · simp [VarintBytes, a]
  · have b : x < 2^14 := by omega
    simp [VarintBytes, a, b]

/-- RFC 9000 section 14.1: a duty Initial packet of at most 70 bytes of frames
(`InitialDutyFrames`), padded, is exactly 1200 bytes. -/
theorem pad_initial (fit : 119 + s.localId.length + VarintBytes s.token.length + s.token.length ≤ 1200)
    (cidLen : c.length ≤ 20) (small : FramesBytes frames ≤ 70) :
    DutyBytes s .initial c (frames ++ List.replicate (padCount s c frames) .padding) = 1200 := by
  simp only [DutyBytes, padCount, PacketBytes, TagBytes, frames_bytes_append, frames_bytes_padding]
  generalize VarintBytes s.token.length = vt at fit ⊢
  rw [varint_bytes_two] <;> omega

/-- A duty packet of at most 70 bytes of frames fits in 1200 bytes. -/
theorem duty_le (fit : 119 + s.localId.length + VarintBytes s.token.length + s.token.length ≤ 1200)
    (cidLen : c.length ≤ 20) (small : FramesBytes frames ≤ 70) :
    DutyBytes s space c frames ≤ 1200 := by
  have b := varint_bytes_le_two (x := 4 + FramesBytes frames + 16) (by omega)
  cases space <;> simp only [DutyBytes, PacketBytes, TagBytes] <;> omega

/-- RFC 9000 sections 9.3, 9.5 and 8.1: a connection ID the connection may use
toward its peer for a packet of `bytes` bytes: active (so at most 20 bytes, `usable_short`), not
used toward another address, and with room under the anti-amplification limit. -/
def AckPath (s : Machine) (cid : List UInt8) (bytes : Nat) : Prop :=
  UsableDestination s cid ∧ IdOnPath s cid s.peerAddress ∧
  (s.role = .client → s.preferredTarget = some s.peerAddress →
    ∀ other, (cid, other) ∈ s.sentPaths → other = s.peerAddress) ∧
  (s.validated s.peerAddress = false →
    s.sentBytes s.peerAddress + bytes ≤ 3 * s.receivedBytes s.peerAddress)

/-- The frames a packet built by the duty lemmas carries: PING,
HANDSHAKE_DONE, CRYPTO, ACK and PADDING. -/
def ElicitShape (f : Frame) : Prop :=
  f = .ping ∨ f = .handshakeDone ∨ (∃ o d, f = .crypto o d) ∨ (∃ a b c d e, f = .ack a b c d e) ∨
    f = .padding

/-- Such a packet carries no path validation frame (RFC 9000 sections 8.2.1 and
8.2.2). -/
theorem shape_facts {frames : List Frame} (h : ∀ f ∈ frames, ElicitShape f) :
    (∀ data, frames.filter (· == .pathResponse data) = []) ∧
    (∀ data, Frame.pathChallenge data ∉ frames) := by
  induction frames with
  | nil => simp
  | cons f fs ih =>
    have rest := ih (fun g m => h g (List.mem_cons_of_mem _ m))
    rcases h f (by simp) with rfl | rfl | ⟨o, d, rfl⟩ | ⟨a, b, c, d, e, rfl⟩ | rfl <;> simp_all

theorem padding_ok (s : Machine) (space : Space) (address : Address) :
    SendFrame s space address .padding ∧ WellFormedFrame .padding ∧
      OldLevelFrame s space .padding ∧ ElicitShape .padding :=
  ⟨⟨trivial, fun _ => .inl rfl, trivial⟩, trivial, fun _ _ _ => trivial, .inr (.inr (.inr (.inr rfl)))⟩

theorem padding_list_ok (s : Machine) (space : Space) (address : Address) (k : Nat) :
    ∀ f ∈ List.replicate k Frame.padding, SendFrame s space address f ∧ WellFormedFrame f ∧
      OldLevelFrame s space f ∧ ElicitShape f := by
  intro f m
  rw [(List.mem_replicate.mp m).2]
  exact padding_ok s space address

theorem padding_not_eliciting (k : Nat) : (List.replicate k Frame.padding).any Eliciting = false := by
  simp [Eliciting]

theorem cover_is_ack {f : Frame} (h : f.ackCovers n = true) : ∃ a b c d e, f = .ack a b c d e := by
  cases f <;> simp [Frame.ackCovers, Frame.ackRanges] at h ⊢

/-- `Step.send`'s `oneAck` for a list made of at most one ACK frame and frames
that are not ACK frames. -/
theorem one_ack_append {a b : List Frame} (ha : (a.filter Frame.isAck).length ≤ 1)
    (hb : ∀ f ∈ b, f.isAck = false) : ((a ++ b).filter Frame.isAck).length ≤ 1 := by
  have none_ : b.filter Frame.isAck = [] := List.filter_eq_nil_iff.mpr (fun f m => by rw [hb f m]; decide)
  rw [List.filter_append, none_, List.append_nil]
  exact ha

set_option maxHeartbeats 2000000 in
/-- RFC 9000 sections 12.2, 13.2.1, 14.1 and 17.2; RFC 9002 sections 2 and 7: a
duty packet of `frames` can be sent now, charged exactly `DutyBytes`. Each
premise of `Step.send` is discharged from the hypotheses: the frames are legal
here, the packet fits the path, the window (or a probe or recovery packet)
admits it when it is in flight, the amplification limit admits its exact size,
and a row of the sent table is free when it is in flight. -/
theorem duty_send (r : Reachable s) (live : Live s.phase) (empty : s.datagram = [])
    (keys : s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s)
    (cidPath : AckPath s c (DutyBytes s space c frames))
    (path : s.pathTooSmall s.peerAddress = false)
    (negotiated : (space ≠ .initial → s.versionKnown = true) ∧
      (s.role = .server → (∃ offset data, Frame.crypto offset data ∈ frames) → s.versionKnown = true))
    (encodable : Encodable s space (s.next space))
    (room : s.next space + 1 < 2^62)
    (sizeMax : DutyBytes s space c frames ≤ 1200)
    (initialSize : space = .initial → (s.role = .client ∨ frames.any Eliciting = true) →
      1200 ≤ DutyBytes s space c frames)
    (window : InFlight frames → s.inFlight + DutyBytes s space c frames ≤ s.window ∨
      (frames.any Eliciting = true ∧ 0 < s.probeBudget) ∨ s.recoveryCredit = true)
    (row : InFlight frames →
      AtMost (SentHeld s) (s.config.sentLimit -
        (if frames.any Eliciting = true ∧ s.probeOwed = some space then 1 else 2)))
    (burst : InFlight frames → ¬ (frames.any Eliciting = true ∧ 0 < s.probeBudget) →
      s.burst + DutyBytes s space c frames ≤ BurstLimit s)
    (appReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server)
    (framesOk : ∀ f ∈ frames, SendFrame s space s.peerAddress f ∧ WellFormedFrame f ∧
      OldLevelFrame s space f ∧ ElicitShape f)
    (nonempty : frames ≠ [])
    (acked : frames.any Eliciting = false → ∃ owed deadline frame,
      s.ackOwed space owed = some deadline ∧ frame ∈ frames ∧ frame.ackCovers owed = true)
    (piggy : frames.any Eliciting = true → (∃ owed deadline, s.ackOwed space owed = some deadline ∧
        (space, owed) ∉ s.pendingStreamPackets) →
      ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ frames)
    (done : frames.any Eliciting = true → s.donePending = true → space = .application →
      Frame.handshakeDone ∈ frames)
    (firstCrypto : s.role = .client → space = .initial → (∀ k, s.sent .initial k = none) →
      ∃ data, Frame.crypto 0 data ∈ frames ∧ data ≠ [])
    (oneAck : (frames.filter Frame.isAck).length ≤ 1) :
    ∃ out t, Step s (.send space (s.next space) (DutyBytes s space c frames) (dutyHeader s space c)
        frames) out t ∧
      Effect.transmit space (s.next space) (DutyBytes s space c frames) (dutyHeader s space c)
        frames ∈ out := by
  classical
  have facts := reachable_ack_facts r
  obtain ⟨usable, onPath, preferred, amp⟩ := cidPath
  have shape := shape_facts (fun f m => (framesOk f m).2.2.2)
  have notRetiring := live_not_retiring live
  have positive : 0 < DutyBytes s space c frames := by
    cases space <;> simp only [DutyBytes, PacketBytes] <;> omega
  have peerMax : DutyBytes s space c frames ≤ (s.parameters.map (·.maxUdpPayload)).getD 65527 := by
    cases e : s.parameters with
    | none => simp; omega
    | some p => simp; exact Nat.le_trans sizeMax (facts.peerMax p e)
  let bytes := DutyBytes s space c frames
  let header := dutyHeader s space c
  have dg : (recordSend s space (s.next space) bytes header frames).datagram =
      [⟨space, s.next space, bytes, frames.any Eliciting, false, [], c, s.peerAddress⟩] := by
    by_cases cl : s.role = .client ∧ space = .handshake
    · simp [recordSend, cl, discard, empty, header, dutyHeader]
      refine ⟨fun x m => ?_, fun x m => ?_⟩ <;>
        rcases (framesOk x m).2.2.2 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl <;> rfl
    · simp [recordSend, cl, empty, header, dutyHeader]
      refine ⟨fun x m => ?_, fun x m => ?_⟩ <;>
        rcases (framesOk x m).2.2.2 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl <;> rfl
  have flushOk : FlushOk (recordSend s space (s.next space) bytes header frames) := by
    have roleEq : (recordSend s space (s.next space) bytes header frames).role = s.role :=
      (record_send_probe s space (s.next space) bytes header frames).1
    have phase := record_send_phase (s := s) (space := space) (number := s.next space)
      (bytes := bytes) (header := header) (frames := frames)
    refine ⟨?_, ?_, ⟨s.peerAddress, ?_, ?_⟩, ?_, ?_⟩
    · rw [phase]; intro closed; rw [closed] at live; simp [Live] at live
    · rw [phase]; intro draining; rw [draining] at live; simp [Live] at live
    · rw [dg]; simp
    · rw [dg]; simp
    · rw [dg]; intro client ⟨q, mem, sp⟩
      simp only [List.mem_singleton] at mem
      subst mem
      exact initialSize sp (.inl (roleEq ▸ client))
    · rw [dg]; intro _ ⟨q, mem, sp, el⟩
      simp only [List.mem_singleton] at mem
      subst mem
      exact initialSize sp (.inr el)
  refine ⟨_, _, Step.send (number := s.next space) (bytes := bytes)
      (header := header) (frames := frames) (after := s.next space + 1)
    { sending := .inl live, keys := keys.1,
      reserve := .next (Nat.le_refl _) room (fun h => h), skip := Nat.le_succ _,
      applicationReady := appReady, fresh := keys.2.1, usable := keys.2.2,
      nonempty := nonempty,
      version := rfl, negotiated := negotiated,
      framesValid := fun f m => (framesOk f m).1,
      encoded := fun f m => (framesOk f m).2.1,
      oldLevel := fun f m => (framesOk f m).2.2.1,
      headerOk := ⟨usable, fun _ => rfl, fun _ => rfl, fun _ => rfl, number_encoding_four encodable⟩,
      path := ⟨fun _ => rfl, .inl rfl, onPath⟩, preferredId := preferred,
      closingRate := fun ret => absurd ret notRetiring,
      noAckLoop := fun _ ne => acked ne,
      ackOnly := fun _ ne => by
        obtain ⟨_, _, frame, _, mem, cov⟩ := acked ne
        obtain ⟨a, b, c', d, e, rfl⟩ := cover_is_ack cov
        exact ⟨a, b, c', d, e, mem⟩,
      ackPiggyback := fun _ el owed => piggy el owed, oneAck := oneAck,
      closeContents := fun ret => absurd ret notRetiring,
      closeLevel := fun ret => absurd ret notRetiring,
      pathUsable := fun h => by simp [header, dutyHeader, path] at h,
      oneChallenge := by
        rw [List.filter_eq_nil_iff.mpr (fun x m => by
          rcases (framesOk x m).2.2.2 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl <;>
            simp)]
        simp,
      challengeRate := fun ⟨d, mem⟩ => absurd mem (shape.2 d),
      challengeRoom := fun ⟨d, mem⟩ => absurd mem (shape.2 d),
      room := fun _ inF => row inF,
      responseCount := fun d => by rw [shape.1 d]; simp,
      doneFirst := fun p sp _ el => done el p sp,
      firstCrypto := fun cl ini none _ => firstCrypto cl ini none,
      lastShort := by simp [empty], onePerLevel := by simp [empty], sameId := by simp [empty],
      packetSize := ⟨positive, fun _ => Nat.le_trans sizeMax (by decide),
        ⟨by simp [bytes, DutyBytes, header, dutyHeader], by simp [SampleRoom, header, dutyHeader]⟩,
        by rw [empty]; simp; exact Nat.le_trans sizeMax (facts.mtu _),
        by rw [empty]; simp; exact peerMax⟩,
      permit := ⟨amp, window⟩,
      paced := fun _ inF notProbe => burst inF notProbe }
      (padded := .inl flushOk), by simp [bytes, header]⟩

/-- Two free rows give `Step.send`'s `room` for any packet. -/
theorem row_of_two {s : Machine} {c : Prop} [Decidable c]
    (h : AtMost (SentHeld s) (s.config.sentLimit - 2)) :
    AtMost (SentHeld s) (s.config.sentLimit - (if c then 1 else 2)) :=
  h.le (by split <;> omega)

/-- Room under the burst limit for 1200 bytes gives `Step.send`'s `paced` for a
packet of at most 1200 bytes. -/
theorem paced_of_room {s : Machine} {bytes : Nat} {c : Prop} (le : bytes ≤ 1200)
    (h : s.burst + 1200 ≤ BurstLimit s) : ¬ c → s.burst + bytes ≤ BurstLimit s :=
  fun _ => by omega

/-- An ack-eliciting packet goes as a probe datagram (RFC 9002 section 7.5:
"Probe packets MUST NOT be blocked by the congestion controller") or within
the burst limit. -/
theorem paced_of_probe {s : Machine} {bytes : Nat} {frames : List Frame}
    (el : frames.any Eliciting = true) (le : bytes ≤ 1200)
    (h : 0 < s.probeBudget ∨ s.burst + 1200 ≤ BurstLimit s) :
    ¬ (frames.any Eliciting = true ∧ 0 < s.probeBudget) → s.burst + bytes ≤ BurstLimit s :=
  fun notProbe => by
    rcases h with p | b
    · exact absurd ⟨el, p⟩ notProbe
    · omega

/-- RFC 9000 sections 17.2.2 and 17.2.5.3: the client's next Initial packet is
its first, or its first since a Retry; RFC 9002 sections 2 and 7: an
ack-eliciting packet of 1200 bytes is admitted now (the window, a PTO probe or
the recovery packet lets it out, `SendPermit`), a row is free beside the one
kept for a PTO probe (`Step.send`'s `room`, RFC 9002 section 6.2.4), and the
burst limit has room for it (`Step.send`'s `paced`, RFC 9002 section 7.7). -/
def FirstRoom (s : Machine) : Prop :=
  (s.inFlight + 1200 ≤ s.window ∨ 0 < s.probeBudget ∨ s.recoveryCredit = true) ∧
  AtMost (SentHeld s) (s.config.sentLimit - 2) ∧ s.burst + 1200 ≤ BurstLimit s

/-- `FirstRoom` from the reachable facts: only the burst room is a hypothesis. -/
theorem first_room_of (r : Reachable s) (first : FirstOwed s .initial)
    (kept : s.discarded .initial = false) (phase : s.phase = .handshaking)
    (burst : s.burst + 1200 ≤ BurstLimit s) : FirstRoom s :=
  ⟨.inl (first_room_window r first kept phase),
    by
      intro items _ all
      cases items with
      | nil => simp
      | cons x _ => exact absurd (all x (by simp)) (first_rows_empty r first kept phase x),
    burst⟩


/-- RFC 9000 sections 8.1 and 14.1: the bytes of the packet `ack_enabled` sends
for `number` when the largest processed packet is `top`: 1200 for a client's
Initial packet (padded, RFC 9000 section 14.1), otherwise the ACK-only packet
of `ackFor` exactly. -/
def AckBytes (s : Machine) (space : Space) (c : List UInt8) (number top : Nat) : Nat :=
  if s.role = .client ∧ space = .initial then 1200 else DutyBytes s space c [ackFor s space number top]

theorem negotiated_of (r : Reachable s) (keys : s.writeKeys space = true)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true) :
    space ≠ .initial → s.versionKnown = true := fun ne => by
  cases role : s.role with
  | client => exact version role ne
  | server => exact server_keys_negotiated r role keys ne

set_option maxHeartbeats 1000000 in
/-- RFC 9000 sections 13.1, 13.2.1 and 13.2.3: an owed acknowledgment can be sent
now, unless the packet waits for the stream engine (then processing it is
enabled, `Duty.process`) or the space's numbers are spent (then the send closes
the connection silently, RFC 9000 section 12.3). The ACK covers the owed and the
largest processed packet (`ackFor`). It goes as an ACK-only packet; in a
client's Initial packet with PADDING to 1200 bytes (RFC 9000 section 14.1), which
puts it in flight (RFC 9002 section 2), so it needs the window, a row beside
the one kept for a PTO probe (`Step.send`'s `room`, RFC 9002 section 6.2.4) and
room under the burst limit (`paced`, RFC 9002 section 7.7) (`initialRoom`).
With no higher write key it also carries a PING; with one, RFC 9001 section 4.9
allows only ACK and PADDING there. And when the client's next Initial is its first (RFC 9000
sections 17.2.2 and 17.2.5.3), with the start of the ClientHello. The
amplification room asked (`cid`) is the exact size of that packet (`AckBytes`).
The remaining hypotheses are the peer's, the path's, recovery's and TLS's (see
the handoff). -/
theorem ack_enabled (r : Reachable s) (due : Due s (.ack space number)) (empty : s.datagram = [])
    (keys : s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s)
    (cid : ∃ c, ∀ top, AckTop s space top → AckPath s c (AckBytes s space c number top))
    (path : s.pathTooSmall s.peerAddress = false)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true)
    (encodable : Encodable s space (s.next space))
    (first : FirstOwed s space → HelloWritten s ∧ FirstRoom s)
    (initialRoom : s.role = .client → space = .initial → ¬ FirstOwed s space →
      (s.inFlight + 1200 ≤ s.window ∨ s.recoveryCredit = true) ∧
      AtMost (SentHeld s) (s.config.sentLimit - 2) ∧ s.burst + 1200 ≤ BurstLimit s) :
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
  have proc : Processed s space number :=
    ⟨reachable_owed_received r space number (by rw [owed]; simp), pending⟩
  obtain ⟨top, isTop⟩ := ack_top_exists r proc
  obtain ⟨ackOk, ackWf, covers, ackSize⟩ := ack_for_ok r live isTop proc s.peerAddress
  obtain ⟨c, cidAll⟩ := cid
  have cidPath := cidAll top isTop
  have cidLen := usable_short r cidPath.1
  have fit := initial_fit r
  have ver := negotiated_of r keys.1 version
  have appReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server := by
    intro app
    subst app
    exact .inl (facts.appOwed number deadline owed)
  have room : s.next space + 1 < 2^62 := by omega
  have ackShape' : ElicitShape (ackFor s space number top) := .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))
  have ackFull : SendFrame s space s.peerAddress (ackFor s space number top) ∧
      WellFormedFrame (ackFor s space number top) ∧
      OldLevelFrame s space (ackFor s space number top) ∧ ElicitShape (ackFor s space number top) :=
    ⟨ackOk, ackWf, fun _ _ _ => trivial, ackShape'⟩
  have meets : ∀ frames, ackFor s space number top ∈ frames → ∀ bytes header out t,
      Step s (.send space (s.next space) bytes header frames) out t →
      Effect.transmit space (s.next space) bytes header frames ∈ out →
      Enabled s (.ack space number) := fun frames mem bytes header out t step tx =>
    ⟨_, _, _, step, _, _, header, frames, rfl, tx, _, mem, covers⟩
  by_cases fo : FirstOwed s space
  · -- The client's first Initial: the ACK rides with the start of the ClientHello.
    obtain ⟨client, ini, none_⟩ := fo
    subst ini
    obtain ⟨written, window, row, burst⟩ := first ⟨client, rfl, none_⟩
    obtain ⟨b, helloOk, helloWf⟩ := hello_ready r live written s.peerAddress
    have baseSmall : FramesBytes [ackFor s .initial number top, .crypto 0 [b]] ≤ 70 := by
      simp only [FramesBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [crypto_one_bytes]
      omega
    have size := pad_initial fit cidLen baseSmall
    generalize hfr : [ackFor s .initial number top, .crypto 0 [b]] ++
      List.replicate (padCount s c [ackFor s .initial number top, .crypto 0 [b]]) Frame.padding =
        frames at size
    have bytes : AckBytes s .initial c number top = 1200 := by simp [AckBytes, client]
    rw [bytes, ← size] at cidPath
    have el : frames.any Eliciting = true := by rw [← hfr]; simp [Eliciting]
    have ackIn : ackFor s .initial number top ∈ frames := by rw [← hfr]; simp
    obtain ⟨out, t, step, tx⟩ := duty_send (frames := frames) r live empty
      keys cidPath path
      ⟨fun ne => absurd rfl ne, fun server => by rw [client] at server; cases server⟩
      encodable room (Nat.le_of_eq size) (fun _ _ => Nat.le_of_eq size.symm)
      (fun _ => by rw [size, el]; exact window.imp_right (Or.imp_left fun p => ⟨rfl, p⟩))
      (fun _ => row_of_two row) (fun _ => paced_of_room (Nat.le_of_eq size) burst)
      (fun h => by cases h)
      (fun f m => by
        rw [← hfr] at m
        rcases List.mem_append.mp m with m | m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl
          · exact ackFull
          · exact ⟨helloOk, helloWf, fun _ _ _ => trivial, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
        · exact padding_list_ok s .initial s.peerAddress _ f m)
      (by rw [← hfr]; simp)
      (fun e => by rw [el] at e; cases e)
      (fun _ _ => ⟨_, _, _, _, _, ackIn⟩)
      (fun _ _ app => by cases app)
      (fun _ _ _ => ⟨[b], by rw [← hfr]; simp, by simp⟩)
      (by rw [← hfr]; exact one_ack_append (by simp [Frame.isAck, ackFor, List.filter_cons]) (by simp [Frame.isAck]))
    exact meets _ ackIn _ _ _ _ step tx
  by_cases ci : s.role = .client ∧ space = .initial
  · -- A client's later Initial ACK: PADDING to 1200 bytes, so in flight.
    obtain ⟨client, ini⟩ := ci
    subst ini
    obtain ⟨window, row, burst⟩ := initialRoom client rfl fo
    by_cases higher : s.writeKeys .handshake = true ∨ s.writeKeys .application = true
    case neg =>
      -- No higher write key: Initial is not a previous level (RFC 9001 section
      -- 4.9), so the packet also carries a PING.
      have pingOk : SendFrame s .initial s.peerAddress .ping ∧ WellFormedFrame .ping ∧
          OldLevelFrame s .initial .ping ∧ ElicitShape .ping := by
        refine ⟨⟨trivial, fun ret => absurd ret (live_not_retiring live), trivial⟩, trivial,
          fun h rank hk => ?_, .inl rfl⟩
        cases h with
        | initial => exact absurd rank (Nat.lt_irrefl _)
        | handshake => exact absurd (.inl hk) higher
        | application => exact absurd (.inr hk) higher
      have baseSmall : FramesBytes [ackFor s .initial number top, .ping] ≤ 70 := by
        simp only [FramesBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show FrameBytes Frame.ping = 1 from rfl]
        omega
      have size := pad_initial fit cidLen baseSmall
      generalize hfr : [ackFor s .initial number top, .ping] ++
        List.replicate (padCount s c [ackFor s .initial number top, .ping]) Frame.padding =
          frames at size
      have bytes : AckBytes s .initial c number top = 1200 := by simp [AckBytes, client]
      rw [bytes, ← size] at cidPath
      have el : frames.any Eliciting = true := by rw [← hfr]; simp [Eliciting]
      have ackIn : ackFor s .initial number top ∈ frames := by rw [← hfr]; simp
      obtain ⟨out, t, step, tx⟩ := duty_send (frames := frames) r live empty
        keys cidPath path
        ⟨fun ne => absurd rfl ne, fun server => by rw [client] at server; cases server⟩
        encodable room (Nat.le_of_eq size) (fun _ _ => Nat.le_of_eq size.symm)
        (fun _ => by rw [size]; rcases window with w | w; exact .inl w; exact .inr (.inr w))
        (fun _ => row_of_two row) (fun _ => paced_of_room (Nat.le_of_eq size) burst)
        (fun h => by cases h)
        (fun f m => by
          rw [← hfr] at m
          rcases List.mem_append.mp m with m | m
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with rfl | rfl
            · exact ackFull
            · exact pingOk
          · exact padding_list_ok s .initial s.peerAddress _ f m)
        (by rw [← hfr]; simp)
        (fun e => by rw [el] at e; cases e)
        (fun _ _ => ⟨_, _, _, _, _, ackIn⟩)
        (fun _ _ app => by cases app)
        (fun _ _ none => absurd ⟨client, rfl, none⟩ fo)
        (by rw [← hfr]; exact one_ack_append (by simp [Frame.isAck, ackFor, List.filter_cons]) (by simp [Frame.isAck]))
      exact meets _ ackIn _ _ _ _ step tx
    -- A higher write key is installed: only ACK and PADDING (RFC 9001 section
    -- 4.9), in flight but not ack-eliciting.
    have baseSmall : FramesBytes [ackFor s .initial number top] ≤ 70 := by
      simp only [FramesBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have size := pad_initial fit cidLen baseSmall
    generalize hfr : [ackFor s .initial number top] ++
      List.replicate (padCount s c [ackFor s .initial number top]) Frame.padding = frames at size
    have bytes : AckBytes s .initial c number top = 1200 := by simp [AckBytes, client]
    rw [bytes, ← size] at cidPath
    have notEl : frames.any Eliciting = false := by rw [← hfr]; simp [Eliciting, ackFor]
    have ackIn : ackFor s .initial number top ∈ frames := by rw [← hfr]; simp
    obtain ⟨out, t, step, tx⟩ := duty_send (frames := frames) r live empty
      keys cidPath path
      ⟨fun ne => absurd rfl ne, fun server => by rw [client] at server; cases server⟩
      encodable room (Nat.le_of_eq size) (fun _ _ => Nat.le_of_eq size.symm)
      (fun _ => by rw [size]; rcases window with w | w; exact .inl w; exact .inr (.inr w))
      (fun _ => row_of_two row) (fun _ => paced_of_room (Nat.le_of_eq size) burst)
      (fun h => by cases h)
      (fun f m => by
        rw [← hfr] at m
        rcases List.mem_append.mp m with m | m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          subst m
          exact ackFull
        · exact padding_list_ok s .initial s.peerAddress _ f m)
      (by rw [← hfr]; simp)
      (fun _ => ⟨number, deadline, _, owed, ackIn, covers⟩)
      (fun e => by rw [notEl] at e; cases e)
      (fun e => by rw [notEl] at e; cases e)
      (fun _ _ none => absurd ⟨client, rfl, none⟩ fo)
      (by rw [← hfr]; exact one_ack_append (by simp [Frame.isAck, ackFor, List.filter_cons]) (by simp [Frame.isAck]))
    exact meets _ ackIn _ _ _ _ step tx
  · -- Otherwise an ACK-only packet: not in flight, no row (RFC 9002 section 7).
    let base : List Frame := [ackFor s space number top]
    have notEl : base.any Eliciting = false := by simp [base, Eliciting, ackFor]
    have notIn : ¬ InFlight base := by simp [base, InFlight, CountsInFlight, Eliciting, ackFor]
    have bytes : AckBytes s space c number top = DutyBytes s space c base := by
      simp [AckBytes, ci, base]
    rw [bytes] at cidPath
    obtain ⟨out, t, step, tx⟩ := duty_send (frames := base) r live empty keys cidPath path
      ⟨ver, fun _ ⟨_, _, m⟩ => by simp [base, ackFor] at m⟩
      encodable room (duty_le fit cidLen (by simp only [base, FramesBytes, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega))
      (fun ini h => by
        rcases h with cl | el
        · exact absurd ⟨cl, ini⟩ ci
        · rw [notEl] at el; cases el)
      (fun inF => absurd inF notIn) (fun inF => absurd inF notIn) (fun inF => absurd inF notIn)
      appReady
      (fun f m => by simp only [base, List.mem_singleton] at m; subst m; exact ackFull)
      (by simp [base])
      (fun _ => ⟨number, deadline, _, owed, List.mem_singleton_self _, covers⟩)
      (fun el => by rw [notEl] at el; cases el)
      (fun el => by rw [notEl] at el; cases el)
      (fun client ini none => absurd ⟨client, ini, none⟩ fo)
      (by simp [base, Frame.isAck, ackFor, List.filter_cons])
    exact meets _ (List.mem_singleton_self _) _ _ _ _ step tx

/-- RFC 9001 section 4.1.2: HANDSHAKE_DONE while it is pending, in a 1-RTT
packet. -/
def dones (s : Machine) (space : Space) : List Frame :=
  if s.donePending = true ∧ space = .application then [.handshakeDone] else []

theorem dones_not_ack : ∀ f ∈ dones s space ++ [.ping], f.isAck = false := by
  unfold dones; split <;> simp [Frame.isAck]

/-- RFC 9000 section 13.2.1: the ACK frame a probe carries: none when no
processed packet is owed an acknowledgment, otherwise the ACK of the largest
processed packet (`ackFor`; `AckCurrent`). -/
def ProbeAcks (s : Machine) (space : Space) (acks : List Frame) : Prop :=
  ((∀ owed deadline, s.ackOwed space owed = some deadline → (space, owed) ∈ s.pendingStreamPackets) ∧
      acks = []) ∨
    ((∃ owed deadline, s.ackOwed space owed = some deadline ∧
        (space, owed) ∉ s.pendingStreamPackets) ∧
      ∃ top, AckTop s space top ∧ acks = [ackFor s space top top])

/-- RFC 9000 sections 8.1 and 14.1: the bytes of the probe `ping_send` sends with
these ACK frames: 1200 in the Initial space (padded: a client's Initial
datagrams and a server's ack-eliciting Initial datagrams reach 1200 bytes),
otherwise exactly the packet of the ACK, HANDSHAKE_DONE while pending, and a
PING. -/
def ProbeBytes (s : Machine) (space : Space) (c : List UInt8) (acks : List Frame) : Nat :=
  if space = .initial then 1200 else DutyBytes s space c (acks ++ (dones s space ++ [.ping]))

set_option maxHeartbeats 1000000 in
/-- RFC 9002 sections 6.2.4 and 7; RFC 9000 sections 13.2.1 and 17.2.2; RFC 9001
section 4.1.2: an ack-eliciting packet can be sent now in a space where PING is
allowed. It is a PING, with the owed ACK frame (RFC 9000 section 13.2.1) and
HANDSHAKE_DONE while it is pending (RFC 9001 section 4.1.2), or, as the
client's first Initial, the start of the ClientHello (RFC 9000 section
17.2.2); in the Initial space it is padded to 1200 bytes. The amplification
room asked (`cid`) is that packet's exact size (`ProbeBytes`). It needs the
window or a probe datagram (`SendPermit`), a row (one when the probe of the
space is owed, else two, `Step.send`'s `room`, RFC 9002 section 6.2.4), and
room under the burst limit unless it goes as a probe datagram (`paced`, RFC
9002 sections 7.5 and 7.7). -/
theorem ping_send (r : Reachable s) (live : Live s.phase) (empty : s.datagram = [])
    (keys : s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s)
    (window : s.inFlight + 1200 ≤ s.window ∨ 0 < s.probeBudget)
    (row : AtMost (SentHeld s) (s.config.sentLimit - (if s.probeOwed = some space then 1 else 2)))
    (burst : 0 < s.probeBudget ∨ s.burst + 1200 ≤ BurstLimit s)
    (cid : ∃ c, ∀ acks, ProbeAcks s space acks → AckPath s c (ProbeBytes s space c acks))
    (path : s.pathTooSmall s.peerAddress = false)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true)
    (encodable : Encodable s space (s.next space))
    (first : FirstOwed s space → HelloWritten s)
    (room : s.next space + 1 < 2^62)
    (appReady : space = .application → s.phase ≠ .handshaking ∨ s.role = .server)
    (pingLevel : OldLevelFrame s space .ping) :
    ∃ number bytes header frames out t, Step s (.send space number bytes header frames) out t ∧
      Effect.transmit space number bytes header frames ∈ out ∧ frames.any Eliciting = true := by
  classical
  have probeFacts := reachable_probe_facts r
  obtain ⟨keys, fresh, usableKeys⟩ := keys
  obtain ⟨c, cidAll⟩ := cid
  have fit := initial_fit r
  have pingOk : SendFrame s space s.peerAddress .ping ∧ WellFormedFrame .ping ∧
      OldLevelFrame s space .ping ∧ ElicitShape .ping :=
    ⟨⟨trivial, fun ret => absurd ret (live_not_retiring live), trivial⟩, trivial, pingLevel, .inl rfl⟩
  -- The ACK frame, if a processed packet is owed one (RFC 9000 section 13.2.1).
  obtain ⟨acks, acksProbe, acksOk, acksSmall, acksPiggy⟩ : ∃ acks : List Frame, ProbeAcks s space acks ∧
      (∀ f ∈ acks, SendFrame s space s.peerAddress f ∧ WellFormedFrame f ∧
        OldLevelFrame s space f ∧ ElicitShape f) ∧
      FramesBytes acks ≤ 66 ∧
      ((∃ owed deadline, s.ackOwed space owed = some deadline ∧
        (space, owed) ∉ s.pendingStreamPackets) →
        ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ acks) := by
    by_cases some_ : ∃ owed deadline, s.ackOwed space owed = some deadline ∧
        (space, owed) ∉ s.pendingStreamPackets
    · obtain ⟨owed, deadline, at_, notPending⟩ := some_
      have proc : Processed s space owed :=
        ⟨reachable_owed_received r space owed (by rw [at_]; simp), notPending⟩
      obtain ⟨top, isTop⟩ := ack_top_exists r proc
      obtain ⟨ok, wf, -, size⟩ := ack_for_ok r live isTop isTop.1 s.peerAddress
      refine ⟨[ackFor s space top top], .inr ⟨⟨owed, deadline, at_, notPending⟩, top, isTop, rfl⟩,
        fun f m => ?_, ?_, fun _ => ⟨_, _, _, _, _, List.mem_singleton_self _⟩⟩
      · simp only [List.mem_singleton] at m
        subst m
        exact ⟨ok, wf, fun _ _ _ => trivial, .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))⟩
      · simpa [FramesBytes] using size
    · refine ⟨[], .inl ⟨fun owed deadline at_ => ?_, rfl⟩, by simp, by simp [FramesBytes],
        fun h => absurd h some_⟩
      exact Classical.byContradiction fun notPending => some_ ⟨owed, deadline, at_, notPending⟩
  have cidPath := cidAll acks acksProbe
  have cidLen := usable_short r cidPath.1
  have ver := negotiated_of r keys version
  have window' : ∀ bytes, bytes ≤ 1200 → s.inFlight + bytes ≤ s.window ∨
      (true = true ∧ 0 < s.probeBudget) ∨ s.recoveryCredit = true := fun bytes le => by
    rcases window with w | p
    · exact .inl (by omega)
    · exact .inr (.inl ⟨rfl, p⟩)
  have acksOne : (acks.filter Frame.isAck).length ≤ 1 := by
    rcases acksProbe with ⟨_, rfl⟩ | ⟨_, top, _, rfl⟩
    · simp
    · simp [Frame.isAck, ackFor, List.filter_cons]
  have acksNoCrypto : ∀ f ∈ acks, ∀ o d, f ≠ .crypto o d := by
    intro f m o d e
    subst e
    rcases acksProbe with ⟨_, rfl⟩ | ⟨_, top, _, rfl⟩ <;> simp [ackFor] at m
  by_cases fo : FirstOwed s space
  · -- The client's first Initial: the probe is the start of the ClientHello.
    obtain ⟨client, ini, none_⟩ := fo
    subst ini
    obtain ⟨b, helloOk, helloWf⟩ := hello_ready r live (first ⟨client, rfl, none_⟩) s.peerAddress
    let base : List Frame := acks ++ [.crypto 0 [b]]
    have baseSmall : FramesBytes base ≤ 70 := by
      have cb : FramesBytes [Frame.crypto 0 [b]] = 4 := by simp [FramesBytes, crypto_one_bytes]
      simp only [base, frames_bytes_append, cb]
      omega
    have size := pad_initial (frames := base) fit cidLen baseSmall
    have helloIn : Frame.crypto 0 [b] ∈ base := by simp [base]
    have elBase : base.any Eliciting = true := by simp [base, Eliciting]
    have piggyBase : (∃ owed deadline, s.ackOwed .initial owed = some deadline ∧
        (Space.initial, owed) ∉ s.pendingStreamPackets) →
        ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ base := by
      intro h
      obtain ⟨a, b, c, d, e, m⟩ := acksPiggy h
      exact ⟨a, b, c, d, e, List.mem_append_left _ m⟩
    have baseOk : ∀ f ∈ base, SendFrame s .initial s.peerAddress f ∧ WellFormedFrame f ∧
        OldLevelFrame s .initial f ∧ ElicitShape f := by
      intro f m
      rcases List.mem_append.mp m with m | m
      · exact acksOk f m
      · simp only [List.mem_singleton] at m
        subst m
        exact ⟨helloOk, helloWf, fun _ _ _ => trivial, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
    generalize hfr : base ++ List.replicate (padCount s c base) Frame.padding = frames at size
    have path' := cidPath
    simp only [ProbeBytes, ↓reduceIte] at path'
    rw [← size] at path'
    have el : frames.any Eliciting = true := by rw [← hfr]; simp [elBase]
    obtain ⟨out, t, step, tx⟩ := duty_send (frames := frames) r live empty
      ⟨keys, fresh, usableKeys⟩ path' path
      ⟨fun ne => absurd rfl ne, fun server => by rw [client] at server; cases server⟩
      encodable room (Nat.le_of_eq size) (fun _ _ => Nat.le_of_eq size.symm)
      (fun _ => by rw [size, el]; exact window' 1200 (Nat.le_refl _))
      (fun _ => by rw [el]; simpa using row) (fun _ => paced_of_probe el (Nat.le_of_eq size) burst)
      (fun h => by cases h)
      (fun f m => by
        rw [← hfr] at m
        rcases List.mem_append.mp m with m | m
        · exact baseOk f m
        · exact padding_list_ok s .initial s.peerAddress _ f m)
      (by rw [← hfr]; simp [base])
      (fun e => by rw [el] at e; cases e)
      (fun _ h => by
        obtain ⟨a, b, c, d, e, m⟩ := piggyBase h
        exact ⟨a, b, c, d, e, by rw [← hfr]; exact List.mem_append_left _ m⟩)
      (fun _ _ app => by cases app)
      (fun _ _ _ => ⟨[b], by rw [← hfr]; exact List.mem_append_left _ helloIn, by simp⟩)
      (by rw [← hfr]; exact one_ack_append (one_ack_append acksOne (by simp [Frame.isAck])) (by simp [Frame.isAck]))
    exact ⟨_, _, _, _, _, _, step, tx, el⟩
  · -- PING, after the ACK and a pending HANDSHAKE_DONE.
    have donesOk : ∀ f ∈ dones s space, SendFrame s space s.peerAddress f ∧ WellFormedFrame f ∧
        OldLevelFrame s space f ∧ ElicitShape f := by
      intro f m
      by_cases d : s.donePending = true ∧ space = .application
      · simp only [dones, d, and_self, ↓reduceIte, List.mem_singleton] at m
        subst m
        obtain ⟨pendingDone, app⟩ := d
        subst app
        obtain ⟨server, phase⟩ := probeFacts.done (.inl pendingDone)
        have confirmed : s.phase = .confirmed := by
          rcases phase with c | dead
          · exact c
          · exact absurd live dead
        refine ⟨⟨⟨rfl, server⟩, fun ret => absurd ret (live_not_retiring live),
          server, confirmed, pendingDone⟩, trivial, fun higher rank _ => ?_, .inr (.inl rfl)⟩
        cases higher <;> simp [Space.rank] at rank
      · simp [dones, d] at m
    have donesSmall : FramesBytes (dones s space) ≤ 1 := by
      unfold dones; split <;> simp [FramesBytes, FrameBytes]
    let base : List Frame := acks ++ (dones s space ++ [.ping])
    have baseSmall : FramesBytes base ≤ 70 := by
      have pb : FramesBytes [Frame.ping] = 1 := by simp [FramesBytes, FrameBytes]
      simp only [base, frames_bytes_append, pb]
      omega
    have baseOk : ∀ f ∈ base, SendFrame s space s.peerAddress f ∧ WellFormedFrame f ∧
        OldLevelFrame s space f ∧ ElicitShape f := by
      intro f m
      rcases List.mem_append.mp m with m | m
      · exact acksOk f m
      · rcases List.mem_append.mp m with m | m
        · exact donesOk f m
        · simp only [List.mem_singleton] at m
          subst m
          exact pingOk
    have baseNeg : s.role = .server → (∃ offset data, Frame.crypto offset data ∈ base) →
        s.versionKnown = true := by
      intro _ ⟨o, d, m⟩
      rcases List.mem_append.mp m with m | m
      · exact absurd rfl (acksNoCrypto _ m o d)
      · rcases List.mem_append.mp m with m | m
        · exfalso
          by_cases dd : s.donePending = true ∧ space = .application <;> simp [dones, dd] at m
        · simp at m
    have basePiggy : base.any Eliciting = true → (∃ owed deadline, s.ackOwed space owed = some deadline ∧
        (space, owed) ∉ s.pendingStreamPackets) →
        ∃ largest delay first ranges ecn, Frame.ack largest delay first ranges ecn ∈ base := by
      intro _ h
      obtain ⟨a, b, c, d, e, m⟩ := acksPiggy h
      exact ⟨a, b, c, d, e, List.mem_append_left _ m⟩
    have baseDone : base.any Eliciting = true → s.donePending = true → space = .application →
        Frame.handshakeDone ∈ base := by
      intro _ p app
      have d : s.donePending = true ∧ space = .application := ⟨p, app⟩
      exact List.mem_append_right _ (List.mem_append_left _ (by simp [dones, d]))
    have baseEl : base.any Eliciting = true := by simp [base, Eliciting]
    by_cases ini : space = .initial
    · subst ini
      have size := pad_initial (frames := base) fit cidLen baseSmall
      generalize hfr : base ++ List.replicate (padCount s c base) Frame.padding = frames at size
      have path' := cidPath
      simp only [ProbeBytes, ↓reduceIte] at path'
      rw [← size] at path'
      have el : frames.any Eliciting = true := by rw [← hfr]; simp [baseEl]
      obtain ⟨out, t, step, tx⟩ := duty_send (frames := frames) r live empty
        ⟨keys, fresh, usableKeys⟩ path' path
        ⟨fun ne => absurd rfl ne, fun server ⟨o, d, m⟩ => by
          rw [← hfr] at m
          rcases List.mem_append.mp m with m | m
          · exact baseNeg server ⟨o, d, m⟩
          · simp at m⟩
        encodable room (Nat.le_of_eq size) (fun _ _ => Nat.le_of_eq size.symm)
        (fun _ => by rw [size, el]; exact window' 1200 (Nat.le_refl _))
        (fun _ => by rw [el]; simpa using row) (fun _ => paced_of_probe el (Nat.le_of_eq size) burst)
        (fun h => by cases h)
        (fun f m => by
          rw [← hfr] at m
          rcases List.mem_append.mp m with m | m
          · exact baseOk f m
          · exact padding_list_ok s .initial s.peerAddress _ f m)
        (by rw [← hfr]; simp [base])
        (fun e => by rw [el] at e; cases e)
        (fun _ h => by
          obtain ⟨a, b, c, d, e, m⟩ := basePiggy baseEl h
          exact ⟨a, b, c, d, e, by rw [← hfr]; exact List.mem_append_left _ m⟩)
        (fun _ _ app => by cases app)
        (fun client _ none_ => absurd ⟨client, rfl, none_⟩ fo)
        (by rw [← hfr]; exact one_ack_append (one_ack_append acksOne dones_not_ack) (by simp [Frame.isAck]))
      exact ⟨_, _, _, _, _, _, step, tx, el⟩
    · have path' := cidPath
      simp only [ProbeBytes, ini, ↓reduceIte] at path'
      obtain ⟨out, t, step, tx⟩ := duty_send (frames := base) r live empty
        ⟨keys, fresh, usableKeys⟩ path' path ⟨ver, baseNeg⟩
        encodable room (duty_le fit cidLen baseSmall) (fun e => absurd e ini)
        (fun _ => by rw [baseEl]; exact window' _ (duty_le fit cidLen baseSmall))
        (fun _ => by rw [baseEl]; simpa using row)
        (fun _ => paced_of_probe baseEl (duty_le fit cidLen baseSmall) burst)
        appReady baseOk (by simp [base])
        (fun e => by rw [baseEl] at e; cases e)
        basePiggy baseDone
        (fun _ e => absurd e ini) (one_ack_append acksOne dones_not_ack)
      exact ⟨_, _, _, _, _, _, step, tx, baseEl⟩

/-- RFC 9002 section 6.2.4: "When a PTO timer expires, a sender MUST send at
least one ack-eliciting packet in the packet number space as a probe." An owed
probe can be sent now (`ping_send`), unless the space's numbers are spent
(then the send closes the connection silently, RFC 9000 section 12.3). Its row
is free in every reachable state (`reachable_probe_room`). It goes as a probe
datagram (RFC 9002 section 7.5) while one is left; once both are spent on
other packets, it needs the window and the burst limit like any packet. -/
theorem probe_enabled (r : Reachable s) (due : Due s (.probe space)) (empty : s.datagram = [])
    (keys : s.writeKeys space = true ∧ ¬ KeysSpent s space ∧ ¬ Unusable s)
    (window : 0 < s.probeBudget ∨ s.inFlight + 1200 ≤ s.window ∧ s.burst + 1200 ≤ BurstLimit s)
    (cid : ∃ c, ∀ acks, ProbeAcks s space acks → AckPath s c (ProbeBytes s space c acks))
    (path : s.pathTooSmall s.peerAddress = false)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true)
    (encodable : Encodable s space (s.next space))
    (first : FirstOwed s space → HelloWritten s) :
    Enabled s (.probe space) ∨
    (2^62 - 1 ≤ s.next space ∧ ∃ n bytes header frames out t,
      Step s (.send space n bytes header frames) out t ∧ ¬ Live t.phase) := by
  obtain ⟨live, owedProbe⟩ := due
  by_cases spent : 2^62 - 1 ≤ s.next space
  · have sc := spent_closes (number := 0) (bytes := 0)
      (header := ⟨s.peerAddress, [], [], [], 8, 0, false, 1⟩) (frames := []) live spent
    exact .inr ⟨spent, _, _, _, _, _, _, sc.1, sc.2⟩
  left
  have confirmedApp : space = .application → s.phase = .confirmed := fun app => by
    subst app
    rcases (reachable_probe_facts r).appProbe owedProbe with c | dead
    · exact c
    · exact absurd live dead
  have row := reachable_probe_room r live owedProbe
  obtain ⟨number, bytes, header, frames, out, t, step, tx, el⟩ :=
    ping_send r live empty keys (window.elim .inr (fun w => .inl w.1))
      (by simpa [owedProbe] using row) (window.elim .inl (fun w => .inr w.2))
      cid path version encodable first (by omega)
      (fun app => .inl (by rw [confirmedApp app]; simp)) (fun _ _ _ => owedProbe)
  exact ⟨_, _, _, step, number, bytes, header, frames, rfl, tx, el⟩

/-- Engine choice (RFC 9000 sections 13.2.1 and 13.2.4; Fable decision 1, part
C): once `elicitGap` numbers have been used since the largest acknowledged one
and no ack-eliciting packet above it awaits a verdict, an ack-eliciting packet
can be sent now (`ping_send`), unless the space's numbers are spent (then the
send closes the connection silently, RFC 9000 section 12.3). -/
theorem elicit_enabled (r : Reachable s) (due : Due s (.elicit space)) (empty : s.datagram = [])
    (can : Sendable s space)
    (cid : ∃ c, ∀ acks, ProbeAcks s space acks → AckPath s c (ProbeBytes s space c acks))
    (path : s.pathTooSmall s.peerAddress = false)
    (version : s.role = .client → space ≠ .initial → s.versionKnown = true)
    (encodable : Encodable s space (s.next space))
    (first : FirstOwed s space → HelloWritten s) :
    Enabled s (.elicit space) ∨
    (2^62 - 1 ≤ s.next space ∧ ∃ n bytes header frames out t,
      Step s (.send space n bytes header frames) out t ∧ ¬ Live t.phase) := by
  obtain ⟨live, -, -, -, -, noHigher, appReady⟩ := due
  by_cases spent : 2^62 - 1 ≤ s.next space
  · have sc := spent_closes (number := 0) (bytes := 0)
      (header := ⟨s.peerAddress, [], [], [], 8, 0, false, 1⟩) (frames := []) live spent
    exact .inr ⟨spent, _, _, _, _, _, _, sc.1, sc.2⟩
  left
  obtain ⟨-, keys, fresh, usable, -, window, -, row, burst⟩ := can
  obtain ⟨number, bytes, header, frames, out, t, step, tx, el⟩ :=
    ping_send r live empty ⟨keys, fresh, usable⟩ window (row_of_two row) (.inr burst)
      cid path version encodable first (by omega) appReady
      (fun higher rank keys => by rw [noHigher higher rank] at keys; cases keys)
  exact ⟨_, _, _, step, number, bytes, header, frames, rfl, tx, el⟩

/-- RFC 9002 sections 6.1 and 7.4: a packet that meets a loss threshold can be
declared lost now. -/
theorem loss_enabled (due : Due s (.loss space number)) : Enabled s (.loss space number) := by
  obtain ⟨live, record, sent, allowed⟩ := due
  exact ⟨_, _, _, .lost live sent allowed.1 allowed.2.1 (.inl ⟨allowed, rfl⟩), rfl⟩

/-- A table that is not at most `n - 1` full holds a row. -/
theorem held_of_full {s : Machine} {n : Nat} (full : ¬ AtMost (SentHeld s) (n - 1)) :
    ∃ k, SentHeld s k :=
  Classical.byContradiction fun none_ =>
    full (AtMost.le (Nat.zero_le _) (AtMost.none fun k held => none_ ⟨k, held⟩))

/-- RFC 9002 section 6.2.4: an expired PTO can be acted on, by a probe or, with
the table full, by a loss. The one state with neither is a full table whose
held rows the peer has all acknowledged, and there a verdict is due and enabled
(`verdict_enabled`), so `Urgent` forbids a clock step. No hypothesis is the
engine's: the keys come from `pto_at_keys`. -/
theorem pto_enabled (r : Reachable s) (due : Due s (.pto space)) :
    Enabled s (.pto space) ∨ ∃ sp n, Due s (.verdict sp n) := by
  classical
  have expired : PtoDue s space := due
  obtain ⟨d, at_, -, -⟩ := id expired
  have live : Live s.phase := at_.1
  have keys := pto_at_keys r at_
  by_cases room : AtMost (SentHeld s) (s.config.sentLimit - 1)
  · exact .inl ⟨_, _, _, .probe live keys expired room, .inl rfl⟩
  obtain ⟨⟨sp, n⟩, rec, e, unacked, unlost⟩ := held_of_full room
  cases acked : s.peerAcked sp n with
  | true => exact .inr ⟨sp, n, live, rec, e, acked, unacked⟩
  | false =>
    have loss : PtoLoss s sp n rec :=
      ⟨unacked, unlost, sent_in_flight r e, acked, ⟨space, expired⟩, room⟩
    exact .inl ⟨_, _, _, .lost live e unacked unlost (.inr ⟨loss, rfl⟩), .inr ⟨sp, n, rfl⟩⟩


/-! ## Largest Acknowledged never goes down (RFC 9000 section 13.2.3) -/

/-- A transition after which every processed packet is still processed. -/
private def ProcKept (s t : Machine) : Prop := ∀ sp n, Processed s sp n → Processed t sp n

private theorem ProcKept.trans {a b c : Machine} (h : ProcKept b c) (g : ProcKept a b) : ProcKept a c :=
  fun sp n p => h sp n (g sp n p)

private theorem acknowledge_proc_kept (s : Machine) (space : Space) (frames : List Frame) :
    ProcKept s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact fun _ _ h => h
  | cons f frames ih =>
    refine (ih (acknowledgeFrame s space f)).trans ?_
    cases f <;> exact fun _ _ h => h

private theorem lose_proc_kept (s : Machine) (record : Sent) : ProcKept s (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact fun _ _ h => h
  | cons f frames ih =>
    refine (ih (loseFrame s f)).trans ?_
    cases f <;> exact fun _ _ h => h

private theorem record_send_proc_kept (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    ProcKept s (recordSend s space number bytes header frames) := by
  have base : ∀ (address : Address) (s : Machine),
      ProcKept s (frames.foldl (sendFrameState address) s) := by
    intro address
    induction frames with
    | nil => intro s; exact fun _ _ h => h
    | cons f frames ih =>
      intro s
      refine (ih (sendFrameState address s f)).trans ?_
      cases f <;> exact fun _ _ h => h
  simp only [recordSend]
  split
  · exact base _ _
  · exact base _ _

private theorem frame_proc_kept {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) : ProcKept s t ∧ t.received = s.received := by
  cases step <;> exact ⟨fun _ _ h => h, rfl⟩

private theorem apply_generation_proc_kept (s : Machine) (q : Packet) :
    ProcKept s (applyGeneration s q) ∧ (applyGeneration s q).received = s.received := by
  unfold applyGeneration
  split
  · exact ⟨fun _ _ h => h, rfl⟩
  · split <;> exact ⟨fun _ _ h => h, rfl⟩

private theorem frames_proc_kept {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (steps : Frames s p frames (.ok out t)) :
    ProcKept s t ∧ t.received = s.received := by
  generalize result : Outcome.ok out t = outcome at steps
  induction steps generalizing out t with
  | nil => cases result; exact ⟨fun _ _ h => h, rfl⟩
  | stop => cases result; exact ⟨fun _ _ h => h, rfl⟩
  | cons _ step _ ih =>
    cases result
    have first := frame_proc_kept step
    exact ⟨(ih rfl).1.trans first.1, (ih rfl).2.trans first.2⟩
  | later => cases result
  | fail => cases result

/-- RFC 9000 section 13.1: receiving a packet never makes an earlier processed
packet wait again: only the new number can join the stream engine's queue. -/
private theorem record_receive_proc_kept (x : Machine) (p : Packet) (v : Bool)
    (fresh : x.received p.space p.number = false) : ProcKept x (recordReceive x p v) := by
  intro sp n ⟨received, notPending⟩
  refine ⟨record_receive_received x p v sp n received, fun mem => ?_⟩
  simp only [recordReceive] at mem
  split at mem
  · rcases List.mem_cons.mp mem with e | mem
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [fresh] at received
      cases received
    · exact notPending mem
  · exact notPending mem

private theorem receive_proc_kept (s target : Machine) (p : Packet) (v m : Bool) (c : Prop)
    [Decidable c] (fresh : target.received p.space p.number = false) :
    ProcKept target (creditNew s p (observePath
      (if c then discard (recordReceive target p v) .initial else recordReceive target p v) p m)) := by
  have rr := record_receive_proc_kept target p v fresh
  split
  · exact fun sp n h => rr sp n h
  · exact fun sp n h => rr sp n h

/-- RFC 9000 sections 13.1 and 13.2.3: a processed packet stays processed. The
received numbers only grow (`forget` raises a floor and keeps them, as section
13.2.3 asks: receivers "MUST retain the largest packet number that has been
successfully processed"), and only a fresh number joins the stream engine's
queue. -/
theorem step_processed (h : Step s e out t) (p : Processed s sp n) : Processed t sp n := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    have fresh := ‹Fresh s _›
    have kept := frames_proc_kept frames
    refine receive_proc_kept _ _ _ _ _ _ ?_ sp n (kept.1 sp n ((apply_generation_proc_kept s _).1 sp n p))
    rw [kept.2]
    unfold applyGeneration
    split
    · exact fresh.2
    · split <;> exact fresh.2
  case send => exact record_send_proc_kept _ _ _ _ _ _ sp n p
  case acked => exact acknowledge_proc_kept _ _ _ sp n p
  case lost => exact lose_proc_kept _ _ sp n p
  case streamProcessed =>
    exact ⟨p.1, fun mem => p.2 (List.mem_of_mem_erase mem)⟩
  all_goals exact p

/-- Every frame of a transmitted packet meets `SendFrame` in the state it was
sent from. -/
theorem sent_frame_valid (h : Step s (.send space number bytes header frames) out t)
    (tx : Effect.transmit space number bytes header frames ∈ out) (m : f ∈ frames) :
    SendFrame s space header.address f := by
  cases h with
  | send ok _ => exact ok.framesValid f m
  | exhaust => simp at tx
  | keysExhausted => simp at tx

/-- The ranges of a well-formed ACK frame lie at or below its first range's top. -/
theorem covers_le_top {lo hi : Nat} {rest : List (Nat × Nat)} (ok : AckRanges ((lo, hi) :: rest))
    (cov : Covers ((lo, hi) :: rest) n) : n ≤ hi := by
  induction rest generalizing lo hi with
  | nil =>
      obtain ⟨a, b, mem, _, le⟩ := cov
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      exact le
  | cons r rest ih =>
      obtain ⟨nextLo, nextHi⟩ := r
      obtain ⟨loHi, -, gap, okRest⟩ := ok
      obtain ⟨a, b, mem, l, le⟩ := cov
      rcases List.mem_cons.mp mem with e | mem
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact le
      · have := ih okRest ⟨a, b, mem, l, le⟩
        omega

/-- RFC 9000 section 13.2.3: "including a lower value than what was included in
a previous ACK frame could cause ECN to be unnecessarily disabled". Under
`AckCurrent`, the Largest Acknowledged of the connection's ACK frames in a
space never goes down from one sent packet to a later one. -/
theorem ack_largest_monotone (tr : Trace) {i j : Nat} (order : i ≤ j) (j_lt : j < tr.steps)
    {space : Space} {ni nj bi bj : Nat} {hi hj : Header} {fi fj : List Frame}
    (ei : tr.event i = .send space ni bi hi fi) (txi : Effect.transmit space ni bi hi fi ∈ tr.output i)
    (ej : tr.event j = .send space nj bj hj fj) (txj : Effect.transmit space nj bj hj fj ∈ tr.output j)
    {L1 d1 f1 L2 d2 f2 : Nat} {r1 r2 : List AckRange} {e1 e2 : Option EcnCounts}
    (ack1 : Frame.ack L1 d1 f1 r1 e1 ∈ fi) (ack2 : Frame.ack L2 d2 f2 r2 e2 ∈ fj) :
    L1 ≤ L2 := by
  classical
  have stepI := tr.step (Nat.lt_of_le_of_lt order j_lt)
  have stepJ := tr.step j_lt
  rw [ei] at stepI
  rw [ej] at stepJ
  have okI := sent_frame_valid stepI txi ack1
  have okJ := sent_frame_valid stepJ txj ack2
  obtain ⟨-, -, ⟨-, truthI⟩, -, -, -⟩ := okI
  obtain ⟨-, -, ⟨rangesJ, -⟩, currentJ, -, -⟩ := okJ
  have procI : Processed (tr.state i) space L1 :=
    truthI L1 ⟨L1 - f1, L1, by simp [AckIntervals], Nat.sub_le _ _, Nat.le_refl _⟩
  have persist : ∀ m, i + m ≤ tr.steps → Processed (tr.state (i + m)) space L1 := by
    intro m
    induction m with
    | zero => intro _; exact procI
    | succ m ih =>
        intro le
        exact step_processed (tr.step (show i + m < tr.steps by omega)) (ih (by omega))
  have procJ : Processed (tr.state j) space L1 := by
    have := persist (j - i) (by omega)
    rwa [Nat.add_sub_cancel' order] at this
  have facts := reachable_ack_facts (tr.reachable (Nat.le_of_lt j_lt))
  have small : ∀ n, Processed (tr.state j) space n → n < 2^62 :=
    fun n p => facts.received space n p.1
  obtain ⟨top, topProc, topMax⟩ := exists_top (Processed (tr.state j) space) (2^62)
    ⟨L1, small L1 procJ, procJ⟩ small
  have covers := currentJ top topProc topMax
  simp only [AckIntervals] at rangesJ covers
  have := covers_le_top rangesJ covers
  have := topMax L1 procJ
  omega

/-! ## The congestion controller (RFC 9002 section 7.6.2) -/

/-- RFC 9002 section 7.6.2: at state `n` the lost packets show persistent
congestion, against the connection's own RTT estimate. "The persistent
congestion period SHOULD NOT start until there is at least one RTT sample"
(adopted): step `sample`, before `n`, takes the estimator's first sample (it
moves from no sample to a sample, which only an ACK frame's `RttUpdate` does),
and no estimator reset (RFC 9000 section 9.4, a Retry) comes between it and
`n`. Everything read is in the trace's prefix through state `n`
(`congestion_shown_prefix`). -/
def CongestionShown (tr : Trace) (n : Nat) : Prop :=
  ∃ sample start finish, sample < n ∧ (tr.state sample).rtt.sampled = false ∧
    (∀ i, sample < i → i ≤ n → (tr.state i).rtt.sampled = true) ∧
    PersistentCongestion (tr.state n) (tr.state n).rtt (tr.state sample).now
      (peerMaxAckDelay (tr.state n)) start finish

/-- `CongestionShown` reads only the trace's states through `n`: two traces
that agree there give the same judgment. -/
theorem congestion_shown_prefix (tr tr' : Trace) (n : Nat)
    (agree : ∀ i, i ≤ n → tr.state i = tr'.state i) :
    CongestionShown tr n ↔ CongestionShown tr' n := by
  constructor
  · rintro ⟨sample, start, finish, lt, before, after, pc⟩
    refine ⟨sample, start, finish, lt, ?_, fun i si i_le => ?_, ?_⟩
    · rw [← agree sample (by omega)]; exact before
    · rw [← agree i i_le]; exact after i si i_le
    · rw [← agree sample (by omega), ← agree n (Nat.le_refl _)]; exact pc
  · rintro ⟨sample, start, finish, lt, before, after, pc⟩
    refine ⟨sample, start, finish, lt, ?_, fun i si i_le => ?_, ?_⟩
    · rw [agree sample (by omega)]; exact before
    · rw [agree i i_le]; exact after i si i_le
    · rw [agree sample (by omega), agree n (Nat.le_refl _)]; exact pc

/-- RFC 9002 section 7.6.2: persistent congestion shows only after a real
first sample, taken at a step of the prefix before both lost packets were
sent. -/
theorem congestion_shown_sample {tr : Trace} {n : Nat} (shown : CongestionShown tr n) :
    ∃ sample start, sample < n ∧ (tr.state sample).rtt.sampled = false ∧
      (tr.state (sample + 1)).rtt.sampled = true ∧ (tr.state sample).now < start ∧
      ∃ space number record, (tr.state n).sent space number = some record ∧
        record.time = start ∧ record.lost = true := by
  obtain ⟨sample, start, finish, lt, before, after, pc⟩ := shown
  obtain ⟨early, -, -, ⟨space, number, record, row, time, lost, -⟩, -⟩ := pc
  exact ⟨sample, start, lt, before, after (sample + 1) (by omega) (by omega), early,
    space, number, record, row, time, lost⟩

#print axioms congestion_shown_prefix
#print axioms congestion_shown_sample
#print axioms discard_again_recovery
#print axioms send_keeps_backoff

/-! ### The controller of RFC 9002 section 7.3

RFC 9002 section 7: "This document specifies a sender-side congestion
controller for QUIC similar to TCP NewReno"; "If a sender uses a different
controller than that specified in this document, the chosen controller MUST
conform to the congestion control guidelines specified in Section 3.1 of
[RFC8085]." Engine choice, which section 7 permits: the recovery neighbor
runs the controller the document specifies, and reduces its window at once
on entering a recovery period (section 7.3.2: "Implementations MAY reduce
the congestion window immediately upon entering a recovery period"). The
other controllers section 7 allows are held to RFC 8085, which no relation
here can check, so this engine does not take them.

The controller is told of a packet by `Step.acked` and `Step.lost`, which
emit `.feedback` for packets of the current path epoch only (RFC 9000
section 9.4). Its window reaches the connection in `Step.recovery`. What it
keeps between reports, the start of the recovery period and the slow start
threshold, is read off the trace by `Controller`. This engine sends no ECT
packets (QuicConnEngineSpec header), so no path is validated for ECN and a
peer's ECN-CE count is not a congestion signal (RFC 9002 section 7.1: "If a
path has been validated to support Explicit Congestion Notification (ECN)
..., QUIC treats a Congestion Experienced (CE) codepoint in the IP header as
a signal of congestion"). -/

/-- RFC 9002 section 7.3 and Appendix B.2: what the controller keeps besides
its window. `start`: when the current recovery period began
(congestion_recovery_start_time; none before the first one and after a
reset). `threshold`: the slow start threshold (ssthresh; none is the
"infinite value" it is initialized to, section 7.3.1). -/
structure ControllerState where
  start : Option Nat
  threshold : Option Nat

/-- RFC 9002 section 7.3.2 and Appendix B.6: step `n` reports the loss of a
packet of the current path epoch that was sent after the recovery period
began: a new congestion event. "A sender that is already in a recovery period
stays in it and does not reenter it" (InCongestionRecovery: sent_time <=
congestion_recovery_start_time). -/
def CongestionEvent (tr : Trace) (n : Nat) (start : Option Nat) : Prop :=
  ∃ space number record, tr.event n = .lost space number ∧
    (tr.state n).sent space number = some record ∧
    record.epoch = (tr.state n).pathEpoch ∧ ∀ began, start = some began → began < record.time

/-- RFC 9002 sections 7.3.1, 7.3.2 and 7.6.2, Appendix B.3, B.6 and B.8; RFC
9000 section 9.4: the controller's recovery start and threshold before step
`n`.
* `zero`: "the slow start threshold is initialized to an infinite value", and
  there is no recovery period.
* `reset`: a path reset or a Retry (`Effect.recoveryReset`) starts the
  controller again.
* `event`: a new congestion event begins a recovery period now, and "a sender
  MUST set the slow start threshold to half the value of the congestion
  window when loss is detected". When the same loss declares persistent
  congestion, the recovery period is over at once (Appendix B.8:
  congestion_recovery_start_time = 0) and the threshold stays.
* `collapse`: a loss inside the recovery period that declares persistent
  congestion ends the period.
* `keep`: every other step. -/
inductive Controller (tr : Trace) : Nat → ControllerState → Prop
  | zero : Controller tr 0 ⟨none, none⟩
  | reset {n c} : Controller tr n c → Effect.recoveryReset ∈ tr.output n →
      Controller tr (n + 1) ⟨none, none⟩
  | event {n c} : Controller tr n c → Effect.recoveryReset ∉ tr.output n →
      CongestionEvent tr n c.start →
      ¬ (¬ CongestionShown tr n ∧ CongestionShown tr (n + 1)) →
      Controller tr (n + 1) ⟨some (tr.state n).now, some ((tr.state n).window / 2)⟩
  | eventCollapse {n c} : Controller tr n c → Effect.recoveryReset ∉ tr.output n →
      CongestionEvent tr n c.start →
      ¬ CongestionShown tr n → CongestionShown tr (n + 1) →
      Controller tr (n + 1) ⟨none, some ((tr.state n).window / 2)⟩
  | collapse {n c} : Controller tr n c → Effect.recoveryReset ∉ tr.output n →
      ¬ CongestionEvent tr n c.start →
      ¬ CongestionShown tr n → CongestionShown tr (n + 1) →
      Controller tr (n + 1) ⟨none, c.threshold⟩
  | keep {n c} : Controller tr n c → Effect.recoveryReset ∉ tr.output n →
      ¬ CongestionEvent tr n c.start →
      ¬ (¬ CongestionShown tr n ∧ CongestionShown tr (n + 1)) →
      Controller tr (n + 1) c

/-- RFC 9002 sections 7.3.1 and 7.3.3, Appendix B.5: the bytes step `n`
acknowledges to the controller: those of a packet of the current path epoch
that counted in flight and was sent after the recovery period began. A packet
sent before that gives no growth (InCongestionRecovery), and "A recovery
period ends and the sender enters congestion avoidance when a packet sent
during the recovery period is acknowledged". -/
def creditAt (tr : Trace) (n : Nat) (start : Option Nat) : Nat :=
  match tr.event n with
  | .acked space number =>
      match (tr.state n).sent space number with
      | some record =>
          if record.epoch = (tr.state n).pathEpoch ∧ CountsInFlight record.frames = true ∧
              start.all (fun began => decide (began < record.time)) = true
          then record.bytes else 0
      | none => 0
  | _ => 0

/-- `Credited tr first last total`: the bytes acknowledged to the controller
in steps `first` up to, not including, `last` (`creditAt`, each step against
the recovery period it falls in). -/
inductive Credited (tr : Trace) (first : Nat) : Nat → Nat → Prop
  | empty : Credited tr first first 0
  | step {last total c} : Credited tr first last total → Controller tr last c →
      Credited tr first (last + 1) (total + creditAt tr last c.start)

/-- RFC 9002 sections 7.3.1 and 7.3.3: the most the window may grow for
`acked` newly acknowledged bytes. In slow start (below the threshold) "the
congestion window increases by the number of bytes acknowledged". In
congestion avoidance the sender "MUST limit the increase to the congestion
window to at most one maximum datagram size for each congestion window that
is acknowledged" (Appendix B.5: max_datagram_size * acked_bytes /
congestion_window). -/
def GrowthLimit (window maxDatagram acked : Nat) : Option Nat → Nat
  | none => acked
  | some threshold => if window < threshold then acked else maxDatagram * acked / window

/-- RFC 9002 section 7.3.3: a full window acknowledged in congestion
avoidance grows the window by one maximum datagram; in slow start it doubles
it. -/
example : GrowthLimit 12000 1200 12000 (some 6000) = 1200 ∧
    GrowthLimit 12000 1200 12000 none = 12000 ∧
    GrowthLimit 12000 1200 12000 (some 24000) = 12000 := by decide

/-- RFC 9000 section 13.3: "Upon detecting losses, a sender MUST take
appropriate congestion control action." RFC 9002 section 7 and 7.3: the
recovery neighbor's obligations, on the windows it reports.
* `loss` (7.3.1, 7.3.2): "The sender MUST exit slow start and enter a
  recovery period when a packet is lost"; "On entering a recovery period, a
  sender MUST set the slow start threshold to half the value of the
  congestion window when loss is detected. The congestion window MUST be set
  to the reduced value of the slow start threshold before exiting the
  recovery period." The first window reported after a new congestion event
  is at most half the window the loss was detected at, or the minimum of two
  maximum datagrams (section 7.2).
* `entering` (7): a packet may exceed the window "when entering recovery";
  the report says so (`Step.recovery`, `Machine.recoveryCredit`) only when a
  new congestion event came since the last report.
* `growth` (7.3.1, 7.3.3): a report grows the window by no more than
  `GrowthLimit` allows for the bytes acknowledged since the last report.
* `persistent` (7.6.2): "When persistent congestion is declared, the
  sender's congestion window MUST be reduced to the minimum congestion window
  (kMinimumWindow)". Persistent congestion is declared on the loss
  notification that first makes it show, and the first window reported after
  it is the minimum, two maximum datagrams (section 7.2). -/
structure CongestionContract (tr : Trace) : Prop where
  loss : ∀ n m c window entering, n < m → m < tr.steps →
    Controller tr n c → CongestionEvent tr n c.start →
    (∀ k, n < k → k < m → ∀ w e, tr.event k ≠ .recovery w e) →
    tr.event m = .recovery window entering →
    window ≤ max ((tr.state n).window / 2) (2 * (tr.state m).maxDatagram)
  entering : ∀ m window, m < tr.steps → tr.event m = .recovery window true →
    ∃ n c, n < m ∧ Controller tr n c ∧ CongestionEvent tr n c.start ∧
      ∀ k, n < k → k < m → ∀ w e, tr.event k ≠ .recovery w e
  growth : ∀ n m c acked window entering, n ≤ m → m < tr.steps →
    (n = 0 ∨ ∃ w e, tr.event (n - 1) = .recovery w e) →
    (∀ k, n ≤ k → k < m → ∀ w e, tr.event k ≠ .recovery w e) →
    Controller tr n c → Credited tr n m acked →
    tr.event m = .recovery window entering →
    window ≤ (tr.state m).window +
      GrowthLimit (tr.state m).window (tr.state m).maxDatagram acked c.threshold
  persistent : ∀ n m window entering, n < m → m < tr.steps →
    (∃ space number, tr.event n = .lost space number) →
    ¬ CongestionShown tr n → CongestionShown tr (n + 1) →
    (∀ k, n < k → k < m → ∀ w e, tr.event k ≠ .recovery w e) →
    tr.event m = .recovery window entering →
    PersistentWindow (tr.state m).maxDatagram window

/-- RFC 9002 sections 7.3.1 and 7.3.2: the first window reported after a
loss outside a recovery period is below the window the loss was detected at,
whenever that window was above the minimum: the sender has left slow start
and reduced its rate. -/
theorem loss_reduces_window {tr : Trace} (contract : CongestionContract tr)
    {n m window : Nat} {entering : Bool} {c : ControllerState}
    (before : n < m) (inside : m < tr.steps)
    (controller : Controller tr n c) (event : CongestionEvent tr n c.start)
    (first : ∀ k, n < k → k < m → ∀ w e, tr.event k ≠ .recovery w e)
    (report : tr.event m = .recovery window entering)
    (above : 2 * (tr.state m).maxDatagram < (tr.state n).window) :
    window < (tr.state n).window := by
  have bound := contract.loss n m c window entering before inside controller event first report
  omega

#print axioms loss_reduces_window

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
  congestion : ∀ run ∈ attempts, ∀ tr : Trace, tr.Within run → CongestionContract tr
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
#print axioms QuicConnSpec.ack_for_ok
#print axioms QuicConnSpec.ack_ranges_exist
#print axioms QuicConnSpec.pad_initial
#print axioms QuicConnSpec.duty_le
#print axioms QuicConnSpec.shape_facts
#print axioms QuicConnSpec.duty_send
#print axioms QuicConnSpec.probe_enabled
#print axioms QuicConnSpec.reachable_probe_facts
#print axioms QuicConnSpec.reachable_send_written
#print axioms QuicConnSpec.send_data_written
#print axioms QuicConnSpec.hello_ready
#print axioms QuicConnSpec.first_send_starts
#print axioms QuicConnSpec.reachable_client_rows
#print axioms QuicConnSpec.first_rows_empty
#print axioms QuicConnSpec.first_room_rows
#print axioms QuicConnSpec.skip_far_no_transmit
#print axioms QuicConnSpec.first_needs_crypto
#print axioms QuicConnSpec.no_hello_no_initial
#print axioms QuicConnSpec.ping_send
#print axioms QuicConnSpec.reachable_window
#print axioms QuicConnSpec.flight_zero
#print axioms QuicConnSpec.first_room_window
#print axioms QuicConnSpec.first_room_of
#print axioms QuicConnSpec.elicit_enabled
#print axioms QuicConnSpec.step_processed
#print axioms QuicConnSpec.covers_le_top
#print axioms QuicConnSpec.sent_frame_valid
#print axioms QuicConnSpec.ack_largest_monotone
#print axioms QuicConnSpec.step_probe_owed
#print axioms QuicConnSpec.reachable_probe_room
#print axioms QuicConnSpec.reachable_key_facts
#print axioms QuicConnSpec.pto_at_keys
#print axioms QuicConnSpec.loss_enabled
#print axioms QuicConnSpec.pto_enabled
#print axioms QuicConnSpec.probe_enabled
#print axioms QuicConnSpec.elicit_enabled
#print axioms QuicConnSpec.ping_send
#print axioms QuicConnSpec.reachable_window
#print axioms QuicConnSpec.flight_zero
#print axioms QuicConnSpec.first_room_window
#print axioms QuicConnSpec.first_room_of
