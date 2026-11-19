import QuicConnDuties

/-!
# QUIC connection: the timer state, wake times and timed theorems (spec done check 6)

RFC 9002's sender state lives in `Machine` (`rtt`, `ptoCount`,
`lastEliciting`, `timerSet`). This file proves what that state promises and
what the scheduler owes it.

* `TimerFacts`: in every reachable state a space with an ack-eliciting packet
  in flight has a last ack-eliciting send time no earlier than that packet
  (RFC 9002 Appendix A.5), and every recorded time is at or before now.
  `reachable_timer_facts`, and its two halves `timer_armed` and `timer_past`.
* `WakeAt`, one constructor per time gate of `Step` and `Due`, and the
  scheduler's contract `Punctual`: the clock never passes a wake time it has
  not stopped at. `punctual_ack`: `AckPunctual` is part of it, so
  `ack_by_deadline_punctual` is `ack_by_deadline` under `Punctual`.
* `pto_fires` (RFC 9002 sections 6.2.1, 6.2.4): under `Urgent` and `Punctual`
  a PTO time is acted on, moved, or stuck before the clock passes it.
* `loss_detected` (RFC 9002 sections 6.1, 7.4): under `Urgent` an allowed
  loss is declared at its clock value, unless a packet from the peer (or a
  Retry) first leaves it no longer allowed.
* `packet_settles` (RFC 9002 section 6.1): under `Urgent`, `Punctual`, the
  path's count `AcksOneOf` and `PeriodsWithin`, an outstanding packet is
  resolved once the clock is `delay + base` past each of `k` later
  ack-eliciting sends of its space (`settle_from` is the step from one
  acknowledged later packet).
-/

namespace QuicConnSpec

open QuicSpec

/-! ## The timer state (RFC 9002 Appendix A.5 and A.8) -/

/-- RFC 9002 Appendix A.5 (OnPacketSent) and A.8 (SetLossDetectionTimer): what
the sender's timer variables say about the rows. -/
structure TimerFacts (s : Machine) : Prop where
  /-- RFC 9002 Appendix A.5: "time_of_last_ack_eliciting_packet[pn_space] =
  now()" at each ack-eliciting send, so a space with an ack-eliciting packet in
  flight has a last send time, no earlier than that packet's. -/
  armed : ∀ sp n r, s.sent sp n = some r → r.acknowledged = false → r.lost = false →
    r.frames.any Eliciting = true → ∃ last, s.lastEliciting sp = some last ∧ r.time ≤ last
  /-- Every last send time is at or before now. -/
  lastPast : ∀ sp last, s.lastEliciting sp = some last → last ≤ s.now
  /-- The timer was set at or before now. -/
  timerPast : s.timerSet ≤ s.now
  /-- Every row was sent at or before now. -/
  rowsPast : ∀ sp n r, s.sent sp n = some r → r.time ≤ s.now

/-- What `TimerFacts` reads. -/
def TimerView (s : Machine) := (s.now, s.timerSet, s.sent, s.lastEliciting)

/-- A step that keeps or forgets rows (changing only their verdict flags),
keeps each last send time or forgets it with the space's rows, sets the timer
to now or keeps it, and does not move the clock back. -/
theorem TimerFacts.mono {s t : Machine} (f : TimerFacts s) (now : s.now ≤ t.now)
    (timer : t.timerSet = s.timerSet ∨ t.timerSet = t.now)
    (rows : ∀ sp n r, t.sent sp n = some r → ∃ r0, s.sent sp n = some r0 ∧ r0.time = r.time ∧
      r0.frames = r.frames ∧ (r.acknowledged = false → r0.acknowledged = false) ∧
      (r.lost = false → r0.lost = false))
    (last : ∀ sp, t.lastEliciting sp = s.lastEliciting sp ∨
      (t.lastEliciting sp = none ∧ ∀ n, t.sent sp n = none)) :
    TimerFacts t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sp n r e ua ul el
    obtain ⟨r0, e0, time, frames, ack0, lost0⟩ := rows sp n r e
    obtain ⟨l, hl, le⟩ := f.armed sp n r0 e0 (ack0 ua) (lost0 ul) (frames ▸ el)
    rcases last sp with same | ⟨_, gone⟩
    · exact ⟨l, by rw [same]; exact hl, time ▸ le⟩
    · rw [gone n] at e; cases e
  · intro sp l hl
    rcases last sp with same | ⟨none_, _⟩
    · rw [same] at hl; exact Nat.le_trans (f.lastPast sp l hl) now
    · rw [none_] at hl; cases hl
  · rcases timer with same | atNow
    · rw [same]; exact Nat.le_trans f.timerPast now
    · rw [atNow]; exact Nat.le_refl _
  · intro sp n r e
    obtain ⟨r0, e0, time, -⟩ := rows sp n r e
    rw [← time]; exact Nat.le_trans (f.rowsPast sp n r0 e0) now

theorem TimerFacts.later {s t : Machine} (f : TimerFacts s) (now : s.now ≤ t.now)
    (timer : t.timerSet = s.timerSet) (sent : t.sent = s.sent)
    (last : t.lastEliciting = s.lastEliciting) : TimerFacts t :=
  f.mono now (.inl timer) (fun sp n r e => ⟨r, by rw [← sent]; exact e, rfl, rfl, id, id⟩)
    (fun sp => .inl (by rw [last]))

theorem TimerFacts.of_view {s t : Machine} (f : TimerFacts s) (v : TimerView t = TimerView s) :
    TimerFacts t := by
  simp only [TimerView, Prod.mk.injEq] at v
  obtain ⟨n, ts, st, l⟩ := v
  exact f.later (Nat.le_of_eq n.symm) ts st l

/-- RFC 9002 section 6.2.2: discarding a space clears its rows and its last
send time and sets the timer again. -/
theorem TimerFacts.discard {s : Machine} (f : TimerFacts s) (space : Space) :
    TimerFacts (QuicConnSpec.discard s space) := by
  refine f.mono (Nat.le_refl _)
    (by by_cases g : s.discarded space = true <;> simp [QuicConnSpec.discard, g])
    (fun sp n r e => ?_) (fun sp => ?_)
  · by_cases same : sp = space
    · subst same; simp [QuicConnSpec.discard] at e
    · simp only [QuicConnSpec.discard, setAt_other _ _ _ _ same] at e
      exact ⟨r, e, rfl, rfl, id, id⟩
  · by_cases same : sp = space
    · subst same; exact .inr ⟨by simp [QuicConnSpec.discard], fun n => by simp [QuicConnSpec.discard]⟩
    · exact .inl (by simp [QuicConnSpec.discard, setAt_other _ _ _ _ same])

/-- A verdict changes one row's flag. -/
theorem TimerFacts.flag {s t : Machine} (f : TimerFacts s) {space : Space} {number : Nat}
    {record record' : Sent} (row : s.sent space number = some record)
    (sent : t.sent = setAt s.sent space (setAt (s.sent space) number (some record')))
    (time : record'.time = record.time) (frames : record'.frames = record.frames)
    (ack : record'.acknowledged = false → record.acknowledged = false)
    (lost : record'.lost = false → record.lost = false)
    (now : t.now = s.now) (timer : t.timerSet = s.timerSet ∨ t.timerSet = t.now)
    (last : t.lastEliciting = s.lastEliciting) : TimerFacts t := by
  refine f.mono (Nat.le_of_eq now.symm) timer (fun sp n r e => ?_) (fun sp => .inl (by rw [last]))
  rw [sent] at e
  by_cases hs : sp = space
  · subst hs
    simp only [setAt_same] at e
    by_cases hn : n = number
    · subst hn
      simp only [setAt_same, Option.some.injEq] at e
      subst e
      exact ⟨record, row, time.symm, frames.symm, ack, lost⟩
    · rw [setAt_other _ _ _ _ hn] at e; exact ⟨r, e, rfl, rfl, id, id⟩
  · rw [setAt_other _ _ _ _ hs] at e; exact ⟨r, e, rfl, rfl, id, id⟩

theorem acknowledge_timer_view (s : Machine) (space : Space) (frames : List Frame) :
    TimerView (acknowledge s space frames) = TimerView s := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem lose_timer_view (s : Machine) (record : Sent) : TimerView (lose s record) = TimerView s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem send_frames_timer_view (address : Address) (s : Machine) (frames : List Frame) :
    TimerView (frames.foldl (sendFrameState address) s) = TimerView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem apply_generation_timer_view (s : Machine) (p : Packet) :
    TimerView (applyGeneration s p) = TimerView s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem credit_new_timer_view (s : Machine) (p : Packet) (t : Machine) :
    TimerView (creditNew s p t) = TimerView t := rfl

theorem observe_timer_view (y : Machine) (p : Packet) (m : Bool) :
    TimerView (observePath y p m) = TimerView y := rfl

/-- RFC 9002 Appendix A.7: an ACK frame sets the timer at now when it newly
acknowledges a packet, and keeps it otherwise. -/
theorem ack_recovery_armed {s : Machine} {space : Space} {ranges : List (Nat × Nat)}
    {delay : Nat} {rtt : Rtt} {count armed : Nat}
    (h : AckRecovery s space ranges delay rtt count armed) : armed = s.now ∨ armed = s.timerSet := by
  rcases h.2 with ⟨_, a, _⟩ | ⟨_, a, _⟩
  · exact .inl a
  · exact .inr a

theorem frame_timer {s t : Machine} {p : Packet} {frame : Frame} {out : List Effect}
    (h : FrameStep s p frame out t) (f : TimerFacts s) : TimerFacts t := by
  cases h
  case ack =>
    rcases ack_recovery_armed ‹AckRecovery _ _ _ _ _ _ _› with a | a
    · apply TimerFacts.mono f
      · exact Nat.le_refl _
      · exact .inr a
      · intro sp n r e; exact ⟨r, e, rfl, rfl, id, id⟩
      · intro _; exact .inl rfl
    · apply TimerFacts.later f
      · exact Nat.le_refl _
      · exact a
      all_goals rfl
  case ackConfirms =>
    apply TimerFacts.discard
    rcases ack_recovery_armed ‹AckRecovery _ _ _ _ _ _ _› with a | a
    · apply TimerFacts.mono f
      · exact Nat.le_refl _
      · exact .inr a
      · intro sp n r e; exact ⟨r, e, rfl, rfl, id, id⟩
      · intro _; exact .inl rfl
    · apply TimerFacts.later f
      · exact Nat.le_refl _
      · exact a
      all_goals rfl
  case handshakeDone => apply TimerFacts.discard; exact f.of_view rfl
  all_goals first | exact f | exact f.of_view rfl

theorem frames_timer {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) (f : TimerFacts s) : TimerFacts t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact f
  | stop => cases result; exact f
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_timer frame f) rfl
  | later => cases result
  | fail => cases result

/-- RFC 9002 Appendix A.5: a send writes its row at now and, when the packet is
ack-eliciting and tracked, the space's last send time. -/
theorem record_send_timer {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (f : TimerFacts s) :
    TimerFacts (recordSend s space number bytes header frames) := by
  have base := send_frames_timer_view header.address s frames
  simp only [TimerView, Prod.mk.injEq] at base
  obtain ⟨baseNow, -, -, -⟩ := base
  let row : Sent := ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩
  have target : TimerFacts
      { frames.foldl (sendFrameState header.address) s with
        sent := if Tracked s frames then setAt s.sent space (setAt (s.sent space) number (some row))
          else s.sent,
        lastEliciting := if Tracked s frames && frames.any Eliciting
          then setAt s.lastEliciting space (some s.now) else s.lastEliciting,
        timerSet := if Tracked s frames then s.now else s.timerSet } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sp n r e ua ul el
      simp only at e ⊢
      cases tracked : Tracked s frames with
      | false =>
          simp only [tracked, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at e ⊢
          exact f.armed sp n r e ua ul el
      | true =>
          simp only [tracked, ↓reduceIte, Bool.true_and] at e ⊢
          by_cases here : sp = space ∧ n = number
          · obtain ⟨rfl, rfl⟩ := here
            simp only [setAt_same, Option.some.injEq] at e
            subst e
            have el' : frames.any Eliciting = true := el
            simp [el', setAt_same, row]
          · have old : s.sent sp n = some r := by
              by_cases hs : sp = space
              · subst hs
                have hn : n ≠ number := fun eq => here ⟨rfl, eq⟩
                simpa [setAt_same, setAt_other _ _ _ _ hn] using e
              · simpa [setAt_other _ _ _ _ hs] using e
            obtain ⟨l, hl, le⟩ := f.armed sp n r old ua ul el
            split
            · by_cases hs : sp = space
              · subst hs
                exact ⟨s.now, by simp [setAt_same], f.rowsPast _ _ _ old⟩
              · exact ⟨l, by simp [setAt_other _ _ _ _ hs, hl], le⟩
            · exact ⟨l, hl, le⟩
    · intro sp l hl
      simp only [baseNow] at hl ⊢
      split at hl
      · by_cases hs : sp = space
        · subst hs; simp only [setAt_same, Option.some.injEq] at hl; omega
        · rw [setAt_other _ _ _ _ hs] at hl; exact f.lastPast sp l hl
      · exact f.lastPast sp l hl
    · simp only [baseNow]
      split
      · exact Nat.le_refl _
      · exact f.timerPast
    · intro sp n r e
      simp only [baseNow] at e ⊢
      split at e
      · by_cases here : sp = space ∧ n = number
        · obtain ⟨rfl, rfl⟩ := here
          simp only [setAt_same, Option.some.injEq] at e
          subst e; exact Nat.le_refl _
        · by_cases hs : sp = space
          · subst hs
            have hn : n ≠ number := fun eq => here ⟨rfl, eq⟩
            simp only [setAt_same, setAt_other _ _ _ _ hn] at e
            exact f.rowsPast _ _ _ e
          · rw [setAt_other _ _ _ _ hs] at e; exact f.rowsPast _ _ _ e
      · exact f.rowsPast _ _ _ e
  simp only [recordSend]
  split
  · apply TimerFacts.discard; exact target.of_view rfl
  · exact target.of_view rfl

/-- Every transition keeps `TimerFacts`. -/
theorem step_timer {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (f : TimerFacts s) : TimerFacts t := by
  cases h
  case receive frames _ _ =>
    have target := frames_timer frames (f.of_view (apply_generation_timer_view _ _))
    refine TimerFacts.of_view ?_ (credit_new_timer_view _ _ _)
    refine TimerFacts.of_view ?_ (observe_timer_view _ _ _)
    split
    · apply TimerFacts.discard; exact target.of_view rfl
    · exact target.of_view rfl
  case send => exact record_send_timer f
  case acked =>
    refine TimerFacts.of_view ?_ (acknowledge_timer_view _ _ _)
    apply TimerFacts.flag f ‹s.sent _ _ = some _›
    · rfl
    · rfl
    · rfl
    · intro h; simp at h
    · exact id
    · rfl
    · exact .inl rfl
    · rfl
  case lost =>
    refine TimerFacts.of_view ?_ (lose_timer_view _ _)
    apply TimerFacts.flag f ‹s.sent _ _ = some _›
    · rfl
    · rfl
    · rfl
    · exact id
    · intro h; simp at h
    · rfl
    · exact .inr rfl
    · rfl
  case probe =>
    apply TimerFacts.mono f
    · exact Nat.le_refl _
    · exact .inr rfl
    · intro sp n r e; exact ⟨r, e, rfl, rfl, id, id⟩
    · intro _; exact .inl rfl
  case retry =>
    apply TimerFacts.mono f
    · exact Nat.le_refl _
    · exact .inr rfl
    · intro sp n r e
      by_cases i : sp = .initial
      · subst i; simp at e
      · simp only [setAt_other _ _ _ _ i] at e; exact ⟨r, e, rfl, rfl, id, id⟩
    · intro sp
      by_cases i : sp = .initial
      · subst i; exact .inr ⟨by simp, fun n => by simp⟩
      · exact .inl (by simp [setAt_other _ _ _ _ i])
  case completeServer => apply TimerFacts.discard; exact f.of_view rfl
  case clock =>
    apply TimerFacts.later f
    · exact Nat.le_max_left _ _
    all_goals rfl
  case expire =>
    apply TimerFacts.later f
    · exact Nat.le_max_left _ _
    all_goals rfl
  case idle =>
    apply TimerFacts.later f
    · exact Nat.le_max_left _ _
    all_goals rfl
  all_goals first | exact f | exact f.of_view rfl


theorem initial_timer (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    TimerFacts (initial role aead config localId original peer token address validatedToken) :=
  ⟨fun _ _ _ h => by simp [initial] at h, fun _ _ h => by simp [initial] at h,
    Nat.le_refl _, fun _ _ _ h => by simp [initial] at h⟩

theorem reachable_timer_facts {s : Machine} (r : Reachable s) : TimerFacts s := by
  induction r with
  | start => exact initial_timer _ _ _ _ _ _ _ _ _
  | step _ h ih => exact step_timer h ih

/-- RFC 9002 Appendix A.5: a space with an ack-eliciting packet in flight has a
last ack-eliciting send time, not later than now and not earlier than any such
packet (Fable's `TimerFacts.armed`). -/
theorem timer_armed {s : Machine} (r : Reachable s) {sp : Space} {n : Nat} {rec : Sent}
    (e : s.sent sp n = some rec) (ua : rec.acknowledged = false) (ul : rec.lost = false)
    (el : rec.frames.any Eliciting = true) :
    ∃ last, s.lastEliciting sp = some last ∧ rec.time ≤ last ∧ last ≤ s.now := by
  have f := reachable_timer_facts r
  obtain ⟨l, hl, le⟩ := f.armed sp n rec e ua ul el
  exact ⟨l, hl, le, f.lastPast sp l hl⟩

/-- Times only move forward (Fable's `TimerFacts.past`). -/
theorem timer_past {s : Machine} (r : Reachable s) :
    s.timerSet ≤ s.now ∧ ∀ sp n rec, s.sent sp n = some rec → rec.time ≤ s.now :=
  ⟨(reachable_timer_facts r).timerPast, (reachable_timer_facts r).rowsPast⟩

#print axioms reachable_timer_facts
#print axioms timer_armed
#print axioms timer_past


/-! ## Wake times and the scheduler's contract -/

/-- The times at which a duty or a step can become possible with no input but
the clock. Each constructor is a time gate of `Step` or of `Due`. -/
inductive WakeAt (s : Machine) : Nat → Prop where
  /-- RFC 9000 section 13.2.1: an owed acknowledgment's deadline. -/
  | ack {space : Space} {number d : Nat} (owed : s.ackOwed space number = some d) : WakeAt s d
  /-- RFC 9002 section 6.2.1: a PTO time (`PtoAt`). -/
  | pto {space : Space} {d : Nat} (armed : PtoAt s space d) : WakeAt s d
  /-- RFC 9002 section 6.1.2: the time threshold of an in-flight packet sent
  before an acknowledged one (`LossAllowed`). -/
  | lossTime {space : Space} {number later : Nat} {record : Sent}
      (sent : s.sent space number = some record) (unacked : record.acknowledged = false)
      (kept : record.lost = false) (flight : InFlight record.frames)
      (open_ : s.peerAcked space number = false) (above : number < later)
      (acked : s.peerAcked space later = true) : WakeAt s (record.time + LossDelay s.rtt)
  /-- RFC 9000 section 10.1: the idle timeout (`IdleDue` is strict, so the
  first idle time is one past the period). -/
  | idle {timeout : Nat} (live : Live s.phase) (effective : EffectiveIdle s = some timeout) :
      WakeAt s (s.idleStart + max timeout (3 * s.pto) + 1)
  /-- RFC 9000 section 10.2: the end of the closing or draining period. -/
  | closed {d : Nat} (retiring : Retiring s.phase) (deadline : s.closeDeadline = some d) : WakeAt s d
  /-- RFC 9002 section 7.7: the burst allowance returns when time moves. -/
  | burst (spent : 0 < s.burst) : WakeAt s (s.now + 1)
  /-- RFC 9000 section 10.2.1: the next CONNECTION_CLOSE sent in reply
  (`Step.send`'s `closingRate`, `Step.replayClose`). -/
  | closeResponse {time : Nat} (at_ : s.closeResponseAt = some time) :
      WakeAt s (time + s.config.closeResponseInterval)
  /-- RFC 9000 section 8.2.1, engine choice: the next PATH_CHALLENGE on a path
  (`Step.send`'s `challengeRate`). -/
  | challenge {address : Address} {time : Nat} (at_ : s.challengeAt address = some time) :
      WakeAt s (time + s.pto * 2 ^ (s.challengeCount address - 1))
  /-- RFC 9000 sections 8.2.4 and 9.3.2: a path validation deadline
  (`expirePaths`, `Step.abandon`). -/
  | validation {address : Address} {d : Nat} (deadline : s.validationDeadline address = some d) :
      WakeAt s d
  /-- RFC 9001 section 6.1: old keys may go once time has passed the first
  packet under the new ones (`Step.dropOldKeys`). -/
  | oldKeys {time : Nat} (at_ : s.newKeysReceivedAt = some time) : WakeAt s (time + 1)
  /-- RFC 9001 section 6.5: previous keys are kept for three PTOs (`expirePaths`). -/
  | oldKeysKept {time : Nat} (at_ : s.newKeysReceivedAt = some time) :
      WakeAt s (time + 3 * s.pto)
  /-- RFC 9001 section 6.5: the next key update waits three PTOs after the
  acknowledgment (`UpdatePermitted`). -/
  | keyUpdate {time : Nat} (at_ : s.updateAcknowledgedAt = some time) :
      WakeAt s (time + 3 * s.pto)

/-- The scheduler's contract: the clock never passes a wake time it has not
stopped at. Not covered: a clock that runs late. -/
def Punctual (tr : Trace) : Prop :=
  ∀ k now, k < tr.steps → tr.event k = .clock now →
    ∀ d, WakeAt (tr.state k) d → (tr.state k).now < d → now ≤ d

/-- `AckPunctual` (QuicConnDuties) is the acknowledgment part of `Punctual`. -/
theorem punctual_ack {tr : Trace} (p : Punctual tr) : AckPunctual tr :=
  fun k now lt ev _ _ d owed early => p k now lt ev d (.ack owed) early

/-- RFC 9000 section 13.2.1: `ack_by_deadline` under `Urgent` and `Punctual`. -/
theorem ack_by_deadline_punctual (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {n deadline number : Nat} {space : Space} (n_le : n ≤ tr.steps)
    (owed : (tr.state n).ackOwed space number = some deadline)
    (early : (tr.state n).now ≤ deadline) :
    ∀ m, n ≤ m → m ≤ tr.steps → deadline < (tr.state m).now →
      ∃ k, n ≤ k ∧ k < m ∧ (tr.state k).now ≤ deadline ∧
        (Meets (tr.state k) (.ack space number) (tr.event k) (tr.output k) ∨
          (tr.state (k + 1)).discarded space = true ∨ ¬ Live (tr.state (k + 1)).phase ∨
          Stuck tr k (.ack space number)) :=
  ack_by_deadline tr urgent (punctual_ack punctual) n_le owed early

/-! ## The PTO fires (RFC 9002 sections 6.2.1 and 6.2.4) -/

/-- A least witness, by induction on a bound (no choice of a least element in a
definition). -/
theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) : ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  classical
  obtain ⟨n, hn⟩ := h
  have bound : ∀ b n, n ≤ b → P n → ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
    intro b
    induction b with
    | zero =>
        intro n le hn
        exact ⟨n, hn, fun y lt => absurd lt (by omega)⟩
    | succ b ih =>
        intro n le hn
        by_cases lower : ∃ y, y < n ∧ P y
        · obtain ⟨y, yn, py⟩ := lower
          exact ih y (by omega) py
        · exact ⟨n, hn, fun y yn py => lower ⟨y, yn, py⟩⟩
  exact bound n n (Nat.le_refl _) hn

/-- RFC 9002 section 6.2.1: some space has the earliest PTO time. -/
theorem earliest_pto {s : Machine} {space : Space} {d : Nat} (at_ : PtoAt s space d) :
    ∃ sp d', PtoAt s sp d' ∧ d' ≤ d ∧ ∀ other x, PtoAt s other x → d' ≤ x := by
  obtain ⟨x, ⟨o, ho⟩, least⟩ := exists_least (fun x => ∃ o, PtoAt s o x) ⟨d, space, at_⟩
  refine ⟨o, x, ho, ?_, fun other y h => ?_⟩
  · exact Nat.le_of_not_lt fun lt => least d lt ⟨space, at_⟩
  · exact Nat.le_of_not_lt fun lt => least y lt ⟨other, h⟩

/-- RFC 9002 sections 6.2.1 and 6.2.4: a PTO time is acted on before the clock
passes it. Under `Urgent` and `Punctual`, before the clock moves past `d` some
step at or before `d` meets an expired PTO (a probe, or a PTO loss), or the PTO
time `d` of `space` stops holding (an acknowledgment, a send, a discard, the
end of the connection), or time moved on while an expired PTO could not be
acted on (`Stuck`). The expiry served may be another space's: RFC 9002 section
6.2.1, "the timer MUST be set to the earlier value". -/
theorem pto_fires (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr) {n d : Nat}
    {space : Space} (armed : PtoAt (tr.state n) space d)
    (early : (tr.state n).now ≤ d) :
    ∀ m, n ≤ m → m ≤ tr.steps → d < (tr.state m).now →
      ∃ k, n ≤ k ∧ k < m ∧ (tr.state k).now ≤ d ∧
        ((∃ sp, Meets (tr.state k) (.pto sp) (tr.event k) (tr.output k)) ∨
          ¬ PtoAt (tr.state (k + 1)) space d ∨ ∃ sp, Stuck tr k (.pto sp)) := by
  classical
  intro m nm m_le late
  have claim : ∀ j, n ≤ j → j ≤ m →
      (∃ k, n ≤ k ∧ k < j ∧ (tr.state k).now ≤ d ∧
        ((∃ sp, Meets (tr.state k) (.pto sp) (tr.event k) (tr.output k)) ∨
          ¬ PtoAt (tr.state (k + 1)) space d ∨ ∃ sp, Stuck tr k (.pto sp))) ∨
      (PtoAt (tr.state j) space d ∧ (tr.state j).now ≤ d) := by
    intro j nj
    induction nj with
    | refl => intro _; exact .inr ⟨armed, early⟩
    | @step j nj ih =>
      have nj : n ≤ j := nj
      intro jm
      rcases ih (by omega) with found | ⟨atJ, nowJ⟩
      · obtain ⟨k, nk, kj, rest⟩ := found
        exact .inl ⟨k, nk, by omega, rest⟩
      have jlt : j < tr.steps := by omega
      have h := tr.step jlt
      by_cases meets : ∃ sp, Meets (tr.state j) (.pto sp) (tr.event j) (tr.output j)
      · exact .inl ⟨j, nj, by omega, nowJ, .inl meets⟩
      by_cases at' : PtoAt (tr.state (j + 1)) space d
      case neg => exact .inl ⟨j, nj, by omega, nowJ, .inr (.inl at')⟩
      rcases step_now h with same | ⟨c, ev, tnow⟩
      · exact .inr ⟨at', by rw [same]; exact nowJ⟩
      by_cases fits : max (tr.state j).now c ≤ d
      · exact .inr ⟨at', by rw [tnow]; exact fits⟩
      have forward : (tr.state j).now < c := by
        rcases Nat.le_total c (tr.state j).now with lec | lec
        · rw [Nat.max_eq_left lec] at fits; omega
        · rw [Nat.max_eq_right lec] at fits; omega
      have reached : d ≤ (tr.state j).now := by
        apply Nat.le_of_not_lt
        intro before
        have := punctual j c jlt ev d (.pto atJ) before
        exact fits (Nat.max_le.mpr ⟨nowJ, this⟩)
      obtain ⟨sp, d', atSp, le', earliest⟩ := earliest_pto atJ
      have due : Due (tr.state j) (.pto sp) := ⟨d', atSp, by omega, earliest⟩
      have adv : Advances tr j := ⟨jlt, c, ev, forward⟩
      exact .inl ⟨j, nj, by omega, nowJ,
        .inr (.inr ⟨sp, adv, due, urgent j adv _ trivial due⟩)⟩
  rcases claim m nm (Nat.le_refl _) with found | ⟨_, nowM⟩
  · exact found
  · omega

/-! ## Peer-controlled fields -/

/-- The fields only the peer's packets (and a Retry) change. -/
def PeerView (s : Machine) := (s.peerAcked, s.rtt)

theorem acknowledge_peer_view (s : Machine) (space : Space) (frames : List Frame) :
    PeerView (acknowledge s space frames) = PeerView s := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem lose_peer_view (s : Machine) (record : Sent) : PeerView (lose s record) = PeerView s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem send_frames_peer_view (address : Address) (s : Machine) (frames : List Frame) :
    PeerView (frames.foldl (sendFrameState address) s) = PeerView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      rw [List.foldl_cons, ih]
      cases frame <;> rfl

theorem record_send_peer_view (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : PeerView (recordSend s space number bytes header frames) = PeerView s := by
  have base := send_frames_peer_view header.address s frames
  simp only [recordSend]
  split
  · exact base
  · exact base

/-- A step that is not a packet from the peer and not a Retry keeps what the
peer acknowledged and the RTT estimate. -/
theorem step_peer_view {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (np : ∀ p, ev ≠ .packet p) (nr : ∀ peer token, ev ≠ .retry peer token) :
    PeerView t = PeerView s := by
  cases h
  case acked => exact acknowledge_peer_view _ _ _
  case lost => exact lose_peer_view _ _
  case send => exact record_send_peer_view _ _ _ _ _ _
  all_goals first | rfl | exact absurd rfl (np _) | exact absurd rfl (nr _ _)

theorem frame_peer_acked {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) {sp : Space} {n : Nat} (acked : s.peerAcked sp n = true) :
    t.peerAcked sp n = true := by
  cases h
  case ack =>
    show setAt s.peerAcked _ _ sp n = true
    unfold setAt
    split
    · rename_i e; subst e; simp [acked]
    · exact acked
  case ackConfirms =>
    show setAt s.peerAcked _ _ sp n = true
    unfold setAt
    split
    · rename_i e; subst e; simp [acked]
    · exact acked
  all_goals exact acked

theorem frames_peer_acked {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) {sp : Space} {n : Nat} (acked : s.peerAcked sp n = true) :
    t.peerAcked sp n = true := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact acked
  | stop => cases result; exact acked
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_peer_acked frame acked) rfl
  | later => cases result
  | fail => cases result

theorem apply_generation_peer (s : Machine) (p : Packet) :
    (applyGeneration s p).peerAcked = s.peerAcked := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem credit_new_peer (s : Machine) (p : Packet) (t : Machine) :
    (creditNew s p t).peerAcked = t.peerAcked := rfl

theorem observe_peer (y : Machine) (p : Packet) (m : Bool) :
    (observePath y p m).peerAcked = y.peerAcked := rfl

theorem record_receive_peer (y : Machine) (p : Packet) (v : Bool) :
    (recordReceive y p v).peerAcked = y.peerAcked := rfl

theorem acknowledge_peer_acked (x : Machine) (sp : Space) (fs : List Frame) :
    (acknowledge x sp fs).peerAcked = x.peerAcked :=
  congrArg Prod.fst (acknowledge_peer_view x sp fs)

theorem lose_peer_acked (x : Machine) (r : Sent) : (lose x r).peerAcked = x.peerAcked :=
  congrArg Prod.fst (lose_peer_view x r)

theorem record_send_peer_acked (x : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    (recordSend x space number bytes header frames).peerAcked = x.peerAcked :=
  congrArg Prod.fst (record_send_peer_view x space number bytes header frames)

theorem discard_peer (y : Machine) (sp : Space) :
    (QuicConnSpec.discard y sp).peerAcked = y.peerAcked := rfl

/-- RFC 9002 Appendix A.7: what the peer acknowledged stays acknowledged. -/
theorem step_peer_acked {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    {sp : Space} {n : Nat} (acked : s.peerAcked sp n = true) : t.peerAcked sp n = true := by
  cases h
  case receive =>
    rw [credit_new_peer, observe_peer]
    have inner := frames_peer_acked ‹Frames _ _ _ (.ok _ _)›
      (show (applyGeneration s _).peerAcked sp n = true by rw [apply_generation_peer]; exact acked)
    split
    · rw [discard_peer, record_receive_peer]; exact inner
    · rw [record_receive_peer]; exact inner
  case acked => rw [acknowledge_peer_acked]; exact acked
  case lost => rw [lose_peer_acked]; exact acked
  case send => rw [record_send_peer_acked]; exact acked
  all_goals exact acked

/-! ## Losses are declared at once (RFC 9002 sections 6.1 and 7.4) -/

/-- A packet has its verdict, or it is gone with its space, or the connection
ended. -/
def PacketResolved (tr : Trace) (j : Nat) (space : Space) (number : Nat) : Prop :=
  tr.event j = .acked space number ∨ tr.event j = .lost space number ∨
    (tr.state (j + 1)).sent space number = none ∨ ¬ Live (tr.state (j + 1)).phase

/-- A row stays as it is, is forgotten, or gets its verdict at its own event. -/
theorem step_row {s t : Machine} {ev : Event} {out : List Effect} (r : Reachable s)
    (h : Step s ev out t) {sp : Space} {n : Nat} {rec : Sent} (row : s.sent sp n = some rec) :
    t.sent sp n = some rec ∨ t.sent sp n = none ∨ ev = .acked sp n ∨ ev = .lost sp n := by
  rcases Liveness.step_sent h sp n with same | gone | a | l | ⟨_, le⟩
  · exact .inl (same ▸ row)
  · exact .inr (.inl gone)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr l))
  · have := (reachable_flight r).below sp n le
    rw [this] at row; cases row

/-- RFC 9002 sections 6.1 and 7.4: a loss is declared at the clock value at
which it is allowed. Under `Urgent`, before the clock moves forward some step at
that clock value resolves the packet, or a packet from the peer (or a Retry)
leaves the loss no longer allowed: it acknowledges the packet, which makes its
verdict due, or a new RTT sample moves the time threshold (RFC 9002 Appendix
A.7 runs loss detection after the RTT update). No clock step can pass an
allowed loss (`loss_enabled`). -/
theorem loss_detected (tr : Trace) (urgent : Urgent tr) {n number : Nat} {space : Space}
    (due : Due (tr.state n) (.loss space number)) :
    ∀ m, n ≤ m → m ≤ tr.steps → (tr.state n).now < (tr.state m).now →
      ∃ j, n ≤ j ∧ j < m ∧ (tr.state j).now = (tr.state n).now ∧
        (PacketResolved tr j space number ∨
          ((∃ p, tr.event j = .packet p) ∨ (∃ peer token, tr.event j = .retry peer token)) ∧
            ¬ Due (tr.state (j + 1)) (.loss space number)) := by
  classical
  intro m nm m_le later
  have claim : ∀ j, n ≤ j → j ≤ m →
      (∃ i, n ≤ i ∧ i < j ∧ (tr.state i).now = (tr.state n).now ∧
        (PacketResolved tr i space number ∨
          ((∃ p, tr.event i = .packet p) ∨ (∃ peer token, tr.event i = .retry peer token)) ∧
            ¬ Due (tr.state (i + 1)) (.loss space number))) ∨
      (Due (tr.state j) (.loss space number) ∧ (tr.state j).now = (tr.state n).now) := by
    intro j nj
    induction nj with
    | refl => intro _; exact .inr ⟨due, rfl⟩
    | @step j nj ih =>
      have nj : n ≤ j := nj
      intro jm
      rcases ih (by omega) with found | ⟨dueJ, nowJ⟩
      · obtain ⟨i, ni, ij, rest⟩ := found
        exact .inl ⟨i, ni, by omega, rest⟩
      have jlt : j < tr.steps := by omega
      have h := tr.step jlt
      by_cases res : PacketResolved tr j space number
      · exact .inl ⟨j, nj, by omega, nowJ, .inl res⟩
      by_cases peer : (∃ p, tr.event j = .packet p) ∨ (∃ peer token, tr.event j = .retry peer token)
      · have same : (tr.state (j + 1)).now = (tr.state j).now := by
          rcases step_now h with same | ⟨c, ev, _⟩
          · exact same
          · rcases peer with ⟨p, e⟩ | ⟨peer, token, e⟩ <;> rw [e] at ev <;> cases ev
        by_cases due' : Due (tr.state (j + 1)) (.loss space number)
        · exact .inr ⟨due', same.trans nowJ⟩
        · exact .inl ⟨j, nj, by omega, nowJ, .inr ⟨peer, due'⟩⟩
      have np : ∀ p, tr.event j ≠ .packet p := fun p e => peer (.inl ⟨p, e⟩)
      have nr : ∀ peer token, tr.event j ≠ .retry peer token := fun a b e => peer (.inr ⟨a, b, e⟩)
      have view := step_peer_view h np nr
      simp only [PeerView, Prod.mk.injEq] at view
      obtain ⟨pa, rt⟩ := view
      obtain ⟨live, rec, row, allowed⟩ := dueJ
      have row' : (tr.state (j + 1)).sent space number = some rec := by
        rcases step_row (tr.reachable (Nat.le_of_lt jlt)) h row with r' | gone | a | l
        · exact r'
        · exact absurd (.inr (.inr (.inl gone))) res
        · exact absurd (.inl a) res
        · exact absurd (.inr (.inl l)) res
      have live' : Live (tr.state (j + 1)).phase := by
        refine Classical.byContradiction fun dead => ?_; exact res (.inr (.inr (.inr dead)))
      have keep : (tr.state (j + 1)).now = (tr.state j).now →
          Due (tr.state (j + 1)) (.loss space number) := by
        intro nw
        obtain ⟨a, b, c, d, lat, lt, pl, th⟩ := allowed
        exact ⟨live', rec, row', a, b, c, by rw [pa]; exact d, lat, lt, by rw [pa]; exact pl,
          by rw [rt, nw]; exact th⟩
      rcases step_now h with same | ⟨c, ev, tnow⟩
      · exact .inr ⟨keep same, same.trans nowJ⟩
      by_cases forward : (tr.state j).now < c
      · have adv : Advances tr j := ⟨jlt, c, ev, forward⟩
        have dueJ : Due (tr.state j) (.loss space number) := ⟨live, rec, row, allowed⟩
        exact absurd (loss_enabled dueJ) (urgent j adv _ trivial dueJ)
      · have nw : (tr.state (j + 1)).now = (tr.state j).now := by
          rw [tnow, Nat.max_eq_left (by omega)]
        exact .inr ⟨keep nw, nw.trans nowJ⟩
  rcases claim m nm (Nat.le_refl _) with found | ⟨_, nowM⟩
  · exact found
  · omega

/-! ## An outstanding packet settles (RFC 9002 section 6.1) -/

/-- The clock never runs back along a trace. -/
theorem trace_now_mono (tr : Trace) {i j : Nat} (ij : i ≤ j) (j_le : j ≤ tr.steps) :
    (tr.state i).now ≤ (tr.state j).now := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j ij ih =>
      have h := tr.step (show j < tr.steps by omega)
      rcases step_now h with same | ⟨c, _, tnow⟩
      · rw [same]; exact ih (by omega)
      · rw [tnow]; exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- An ack-eliciting packet of `space`, numbered `number`, is sent and
transmitted at step `i`. (Fable's sketch reads only the output; the event is
added so the number can be read off the step.) -/
def ElicitingAt (tr : Trace) (space : Space) (i number : Nat) : Prop :=
  i < tr.steps ∧ ∃ bytes header frames, tr.event i = .send space number bytes header frames ∧
    Effect.transmit space number bytes header frames ∈ tr.output i ∧ frames.any Eliciting = true

/-- The path and the peer, counted: of any `k` ack-eliciting packets of `space`
sent from step `start` on, one is acknowledged no later than `delay` after the
last of them was sent. -/
def AcksOneOf (tr : Trace) (space : Space) (start k delay : Nat) : Prop :=
  ∀ sends : List (Nat × Nat), sends.length = k → sends.Pairwise (fun a b => a.1 < b.1) →
    (∀ p ∈ sends, start ≤ p.1 ∧ ElicitingAt tr space p.1 p.2) →
    ∀ m, m ≤ tr.steps → (∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state m).now) →
      ∃ p ∈ sends, (tr.state m).peerAcked space p.2 = true

/-- The recovery periods from `start` on stay within `base`. -/
def PeriodsWithin (tr : Trace) (space : Space) (start base : Nat) : Prop :=
  ∀ i, start ≤ i → i ≤ tr.steps →
    PtoPeriod (tr.state i).rtt space (decide ((tr.state i).phase = .confirmed))
      (peerMaxAckDelay (tr.state i)) 0 ≤ base ∧ LossDelay (tr.state i).rtt ≤ base

/-- A transmitted send is numbered at or above the space's next number. -/
theorem sent_at_next {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (h : Step s (.send space number bytes header frames) out t)
    (tx : Effect.transmit space number bytes header frames ∈ out) : s.next space ≤ number := by
  cases h with
  | send _ _ reserve => exact (reserve_strict reserve).2.1
  | exhaust => simp at tx
  | keysExhausted => simp at tx

theorem trace_next_mono (tr : Trace) (space : Space) {i j : Nat} (ij : i ≤ j) (j_le : j ≤ tr.steps) :
    (tr.state i).next space ≤ (tr.state j).next space := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j ij ih =>
      exact Nat.le_trans (ih (by omega)) (step_numbers (tr.step (show j < tr.steps by omega)) space)

/-- From `start`, a row stays as it was and the connection stays live, or some
step resolves the packet first. -/
theorem row_tracked (tr : Trace) {start i number : Nat} {space : Space} {record : Sent}
    (si : start ≤ i) (i_le : i ≤ tr.steps)
    (row : (tr.state start).sent space number = some record) (live : Live (tr.state start).phase) :
    (∃ j, start ≤ j ∧ j < i ∧ PacketResolved tr j space number) ∨
      ((tr.state i).sent space number = some record ∧ Live (tr.state i).phase) := by
  classical
  induction si with
  | refl => exact .inr ⟨row, live⟩
  | @step i si ih =>
      rcases ih (by omega) with found | ⟨rowI, liveI⟩
      · obtain ⟨j, sj, ji, res⟩ := found
        exact .inl ⟨j, sj, by omega, res⟩
      have ilt : i < tr.steps := by omega
      by_cases res : PacketResolved tr i space number
      · exact .inl ⟨i, si, by omega, res⟩
      have h := tr.step ilt
      refine .inr ⟨?_, Classical.byContradiction fun dead => res (.inr (.inr (.inr dead)))⟩
      rcases step_row (tr.reachable (Nat.le_of_lt ilt)) h rowI with r' | gone | a | l
      · exact r'
      · exact absurd (.inr (.inr (.inl gone))) res
      · exact absurd (.inl a) res
      · exact absurd (.inr (.inl l)) res

/-- RFC 9002 section 6.1: once a later packet of the space is acknowledged, the
packet resolves before the clock passes its time threshold, bounded by `base`.
At the last clock step before `m`, the verdict is due (the packet itself was
acknowledged) or, by `Punctual` at the time threshold (`WakeAt.lossTime`), the
loss is; `Urgent` forbids that step. -/
theorem settle_from (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start base i m number later : Nat} {space : Space} {record : Sent}
    (periods : PeriodsWithin tr space start base) (si : start ≤ i) (im : i ≤ m) (m_le : m ≤ tr.steps)
    (row : (tr.state i).sent space number = some record) (live : Live (tr.state i).phase)
    (ua : record.acknowledged = false) (ul : record.lost = false) (flight : InFlight record.frames)
    (above : number < later) (acked : (tr.state i).peerAcked space later = true)
    (late : record.time + base < (tr.state m).now) (moved : (tr.state i).now < (tr.state m).now) :
    ∃ j, i ≤ j ∧ j < m ∧ PacketResolved tr j space number := by
  classical
  have claim : ∀ j, i ≤ j → j ≤ m →
      (∃ x, i ≤ x ∧ x < j ∧ PacketResolved tr x space number) ∨
      ((tr.state j).sent space number = some record ∧ Live (tr.state j).phase ∧
        (tr.state j).peerAcked space later = true) := by
    intro j ij
    induction ij with
    | refl => intro _; exact .inr ⟨row, live, acked⟩
    | @step j ij ih =>
      intro jm
      rcases ih (by omega) with found | ⟨rowJ, liveJ, ackJ⟩
      · obtain ⟨x, ix, xj, res⟩ := found
        exact .inl ⟨x, ix, by omega, res⟩
      have jlt : j < tr.steps := by omega
      by_cases res : PacketResolved tr j space number
      · exact .inl ⟨j, ij, by omega, res⟩
      have h := tr.step jlt
      refine .inr ⟨?_, Classical.byContradiction fun dead => res (.inr (.inr (.inr dead))), step_peer_acked h ackJ⟩
      rcases step_row (tr.reachable (Nat.le_of_lt jlt)) h rowJ with r' | gone | a | l
      · exact r'
      · exact absurd (.inr (.inr (.inl gone))) res
      · exact absurd (.inl a) res
      · exact absurd (.inr (.inl l)) res
  refine Classical.byContradiction fun hno => ?_
  have inv : ∀ j, i ≤ j → j ≤ m →
      (tr.state j).sent space number = some record ∧ Live (tr.state j).phase ∧
        (tr.state j).peerAcked space later = true := fun j ij jm =>
    (claim j ij jm).resolve_left fun ⟨x, ix, xj, res⟩ => hno ⟨x, ix, by omega, res⟩
  -- The first state at the final clock value.
  have ex : ∃ q, i ≤ q ∧ (tr.state q).now = (tr.state m).now := ⟨m, im, rfl⟩
  obtain ⟨q, qSpec, qMin⟩ : ∃ q, (i ≤ q ∧ (tr.state q).now = (tr.state m).now) ∧
      ∀ y, y < q → ¬ (i ≤ y ∧ (tr.state y).now = (tr.state m).now) :=
    exists_least (fun q => i ≤ q ∧ (tr.state q).now = (tr.state m).now) ex
  have qm : q ≤ m := by
    refine Classical.byContradiction fun gt => ?_
    exact qMin m (by omega) ⟨im, rfl⟩
  have iq : i < q := by
    rcases Nat.lt_or_ge i q with lt | ge
    · exact lt
    · have : q = i := by omega
      rw [this] at qSpec; omega
  have before : (tr.state (q - 1)).now ≠ (tr.state m).now := fun e =>
    qMin (q - 1) (by omega) ⟨by omega, e⟩
  have stepLt : q - 1 < tr.steps := by omega
  have h := tr.step stepLt
  rw [show q - 1 + 1 = q by omega] at h
  have mono := trace_now_mono tr (show q - 1 ≤ m by omega) m_le
  rcases step_now h with same | ⟨c, ev, tnow⟩
  · exact before (by rw [← same]; exact qSpec.2)
  have forward : (tr.state (q - 1)).now < c := by
    have : max (tr.state (q - 1)).now c = (tr.state m).now := by rw [← tnow]; exact qSpec.2
    omega
  have cEq : c = (tr.state m).now := by
    have : max (tr.state (q - 1)).now c = (tr.state m).now := by rw [← tnow]; exact qSpec.2
    omega
  have adv : Advances tr (q - 1) := ⟨stepLt, c, ev, forward⟩
  obtain ⟨rowQ, liveQ, ackQ⟩ := inv (q - 1) (by omega) (by omega)
  cases own : (tr.state (q - 1)).peerAcked space number with
  | true =>
      have due : Due (tr.state (q - 1)) (.verdict space number) := ⟨liveQ, record, rowQ, own, ua⟩
      exact urgent (q - 1) adv (.verdict space number) trivial due (verdict_enabled due)
  | false =>
      have wake : WakeAt (tr.state (q - 1)) (record.time + LossDelay (tr.state (q - 1)).rtt) :=
        .lossTime rowQ ua ul flight own above ackQ
      have bound := (periods (q - 1) (by omega) (by omega)).2
      have reached : record.time + LossDelay (tr.state (q - 1)).rtt ≤ (tr.state (q - 1)).now := by
        apply Nat.le_of_not_lt
        intro early
        have := punctual (q - 1) c stepLt ev _ wake early
        omega
      have due : Due (tr.state (q - 1)) (.loss space number) :=
        ⟨liveQ, record, rowQ, ua, ul, flight, own, later, above, ackQ, .inr reached⟩
      exact urgent (q - 1) adv (.loss space number) trivial due (loss_enabled due)


/-- RFC 9002 section 6.1: an outstanding packet does not outlive `k` later
ack-eliciting packets of its space. Under `Urgent` and `Punctual`, with the
path's count (`AcksOneOf`) and the periods bounded by `base`, once the clock is
past `delay + base` after each of the `k` sends, some step has resolved the
packet: an acknowledgment of one of them makes it lost by the time threshold,
or acknowledged, before the clock passes that threshold. -/
theorem packet_settles (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base number : Nat} {space : Space} {record : Sent}
    (path : AcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (start_le : start ≤ tr.steps)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (sends : List (Nat × Nat)) (count : sends.length = k)
    (ordered : sends.Pairwise (fun a b => a.1 < b.1))
    (later : ∀ p ∈ sends, start ≤ p.1 ∧ ElicitingAt tr space p.1 p.2) :
    ∀ m, m ≤ tr.steps → (∀ p ∈ sends, (tr.state p.1).now + delay + base < (tr.state m).now) →
      ∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number := by
  classical
  intro m m_le past
  obtain ⟨row, ua, ul, el⟩ := outstanding
  have flight := Liveness.eliciting_in_flight el
  have pastDelay : ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state m).now :=
    fun p hp => by have := past p hp; omega
  obtain ⟨p0, hp0, -⟩ := path sends count ordered later m m_le pastDelay
  have p0start := (later p0 hp0).1
  have p0lt := (later p0 hp0).2.1
  have startM : start < m := by
    refine Classical.byContradiction fun ge => ?_
    have := trace_now_mono tr p0start (Nat.le_of_lt p0lt)
    have := trace_now_mono tr (show m ≤ start by omega) start_le
    have := past p0 hp0
    omega
  by_cases live : Live (tr.state start).phase
  case neg =>
    exact ⟨start, Nat.le_refl _, startM,
      .inr (.inr (.inr (step_not_live (tr.step (by omega)) live)))⟩
  -- The first step from `start` at which every send is `delay` in the past.
  have ex : ∃ x, start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state x).now :=
    ⟨m, by omega, pastDelay⟩
  obtain ⟨x, xSpec, xMin⟩ : ∃ x, (start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay <
      (tr.state x).now) ∧ ∀ y, y < x → ¬ (start ≤ y ∧ ∀ p ∈ sends, (tr.state p.1).now + delay <
      (tr.state y).now) :=
    exists_least (fun x => start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state x).now) ex
  have xm : x ≤ m := by
    refine Classical.byContradiction fun gt => ?_
    exact xMin m (by omega) ⟨by omega, pastDelay⟩
  have sx : start < x := by
    rcases Nat.lt_or_ge start x with lt | ge
    · exact lt
    · have xs : x = start := by omega
      have := xSpec.2 p0 hp0
      rw [xs] at this
      have := trace_now_mono tr p0start (Nat.le_of_lt p0lt)
      omega
  -- Before `x`, some send is not yet `delay` in the past.
  obtain ⟨p1, hp1, notYet⟩ : ∃ p ∈ sends, (tr.state (x - 1)).now ≤ (tr.state p.1).now + delay := by
    refine Classical.byContradiction fun none_ => ?_
    apply xMin (x - 1) (by omega)
    refine ⟨by omega, fun p hp => ?_⟩
    apply Nat.lt_of_not_le
    intro le
    exact none_ ⟨p, hp, le⟩
  have xlt : x - 1 < tr.steps := by omega
  have h := tr.step xlt
  rw [show x - 1 + 1 = x by omega] at h
  -- So step `x - 1` moves the clock, and keeps what the peer acknowledged.
  have clockStep : ∃ c, tr.event (x - 1) = .clock c := by
    rcases step_now h with same | ⟨c, ev, _⟩
    · have := xSpec.2 p1 hp1
      omega
    · exact ⟨c, ev⟩
  obtain ⟨c, ev⟩ := clockStep
  have view := step_peer_view h (fun p e => by rw [ev] at e; cases e)
    (fun a b e => by rw [ev] at e; cases e)
  simp only [PeerView, Prod.mk.injEq] at view
  obtain ⟨p2, hp2, ackX⟩ := path sends count ordered later x (by omega) xSpec.2
  have ackI : (tr.state (x - 1)).peerAcked space p2.2 = true := by rw [← view.1]; exact ackX
  -- The acknowledged send is numbered above the packet.
  have above : number < p2.2 := by
    obtain ⟨p2start, p2lt, bytes, header, frames, sendEv, tx, -⟩ := later p2 hp2
    have st := tr.step p2lt
    rw [sendEv] at st
    have atNext := sent_at_next st tx
    have mono := trace_next_mono tr space p2start (Nat.le_of_lt p2lt)
    have below : number < (tr.state start).next space := by
      apply Nat.lt_of_not_le
      intro le
      have := (reachable_flight (tr.reachable start_le)).below space number le
      rw [this] at row; cases row
    omega
  rcases row_tracked tr (show start ≤ x - 1 by omega) (by omega) row live with
    ⟨j, sj, jx, res⟩ | ⟨rowI, liveI⟩
  · exact ⟨j, sj, by omega, res⟩
  have timeStart := (timer_past (tr.reachable start_le)).2 space number record row
  have p1lt := (later p1 hp1).2.1
  have nowP1 := trace_now_mono tr (later p1 hp1).1 (Nat.le_of_lt p1lt)
  have late1 := past p1 hp1
  obtain ⟨j, ij, jm, res⟩ := settle_from tr urgent punctual periods (show start ≤ x - 1 by omega)
    (show x - 1 ≤ m by omega) m_le rowI liveI ua ul flight above ackI (by omega) (by omega)
  exact ⟨j, by omega, jm, res⟩

#print axioms pto_fires
#print axioms loss_detected
#print axioms settle_from
#print axioms packet_settles
#print axioms ack_by_deadline_punctual

/-! ## Toward `packet_settles_by`: the timer at each clock advance -/

/-- A row with no verdict, numbered below the step's next number, was there
before the step unchanged. -/
theorem settled_row {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    {sp : Space} {n : Nat} {r : Sent} (row : t.sent sp n = some r) (ua : r.acknowledged = false)
    (ul : r.lost = false) (below : n < s.next sp) : s.sent sp n = some r := by
  rcases Liveness.step_sent h sp n with same | gone | a | l | ⟨_, le⟩
  · rw [← same]; exact row
  · rw [gone] at row; cases row
  · subst a
    cases h
    rw [Liveness.acknowledge_sent] at row
    simp [setAt] at row
    subst row
    simp at ua
  · subst l
    cases h
    rw [Liveness.lose_sent] at row
    simp [setAt] at row
    subst row
    simp at ul
  · omega

/-- Along a trace, a row with no verdict numbered below `start`'s next number
is the row `start` had. -/
theorem rows_kept (tr : Trace) {start j : Nat} (sj : start ≤ j) (j_le : j ≤ tr.steps)
    {sp : Space} {n : Nat} {r : Sent} (row : (tr.state j).sent sp n = some r)
    (ua : r.acknowledged = false) (ul : r.lost = false) (below : n < (tr.state start).next sp) :
    (tr.state start).sent sp n = some r := by
  induction sj with
  | refl => exact row
  | @step j sj ih =>
      have h := tr.step (show j < tr.steps by omega)
      have mono := trace_next_mono tr sp sj (by omega)
      exact ih (by omega) (settled_row h row ua ul (by omega))

/-- RFC 9002 sections 6.1.2 and 6.2.1 (Appendix A.8: the loss timer takes
priority over the PTO). With no other space holding a packet, once `base` has
passed since `start` and nothing above the packet `number` is acknowledged, no
time-threshold wait is pending at a live clock advance: a wait on a packet
below `number` is over (`rows_kept`, `PeriodsWithin`), and `Urgent` forbids
the advance while that loss is due. A wait on a packet at or above `number`
needs an acknowledgment above `number`. -/
theorem advance_no_loss_pending (tr : Trace) (urgent : Urgent tr)
    {start j base number : Nat} {space : Space}
    (periods : PeriodsWithin tr space start base) (sj : start ≤ j) (adv : Advances tr j)
    (live : Live (tr.state j).phase)
    (others : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n))
    (below : number < (tr.state start).next space)
    (noneAbove : ∀ l, number < l → (tr.state j).peerAcked space l = false)
    (late : (tr.state start).now + base ≤ (tr.state j).now) : ¬ LossPending (tr.state j) := by
  rintro ⟨sp, n, r, l, -, row, ua, ul, fl, pa, lt, acked⟩
  have jlt := adv.1
  by_cases hs : sp = space
  case neg => exact others sp hs n ⟨r, row, ua, ul⟩
  subst hs
  by_cases nb : n < number
  case neg => rw [noneAbove l (by omega)] at acked; cases acked
  have rowStart := rows_kept tr sj (Nat.le_of_lt jlt) row ua ul (by omega)
  have time := (timer_past (tr.reachable (show start ≤ tr.steps by omega))).2 sp n r rowStart
  have delay := (periods j sj (Nat.le_of_lt jlt)).2
  have due : Due (tr.state j) (.loss sp n) :=
    ⟨live, r, row, ua, ul, fl, pa, l, lt, acked, .inr (by omega)⟩
  exact urgent j adv (.loss sp n) trivial due (loss_enabled due)

/-- RFC 9002 sections 6.2.1 and 6.2.4: at a clock advance where the PTO of
`space` is set at `d`, the clock moves to at most `d`, or an expired PTO could
not be acted on (`Stuck`). -/
theorem advance_within_pto (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {j c d : Nat} {space : Space} (adv : Advances tr j) (ev : tr.event j = .clock c)
    (armed : PtoAt (tr.state j) space d) :
    c ≤ d ∨ ∃ sp, Stuck tr j (.pto sp) := by
  by_cases early : (tr.state j).now < d
  · exact .inl (punctual j c adv.1 ev d (.pto armed) early)
  · obtain ⟨sp, d', atSp, le', earliest⟩ := earliest_pto armed
    have due : Due (tr.state j) (.pto sp) := ⟨d', atSp, by omega, earliest⟩
    exact .inr ⟨sp, adv, due, urgent j adv _ trivial due⟩

#print axioms rows_kept
#print axioms advance_no_loss_pending
#print axioms advance_within_pto

/-- The last ack-eliciting send time of `sp` is kept or forgotten. -/
def LastKept (s t : Machine) (sp : Space) : Prop :=
  t.lastEliciting sp = s.lastEliciting sp ∨ t.lastEliciting sp = none

theorem LastKept.trans {s m t : Machine} {sp : Space} (a : LastKept s m sp) (b : LastKept m t sp) :
    LastKept s t sp := by
  rcases b with b | b
  · unfold LastKept; rw [b]; exact a
  · exact .inr b

theorem LastKept.of_eq {s m t : Machine} {sp : Space} (e : m.lastEliciting sp = s.lastEliciting sp)
    (k : LastKept m t sp) : LastKept s t sp := LastKept.trans (Or.inl e) k

theorem last_of_view {s t : Machine} (v : TimerView t = TimerView s) (sp : Space) :
    LastKept s t sp :=
  .inl (congrFun (congrArg (fun x => x.2.2.2) v) sp)

theorem last_discard {s y : Machine} {sp : Space} (e : y.lastEliciting sp = s.lastEliciting sp)
    (x : Space) : LastKept s (QuicConnSpec.discard y x) sp := by
  by_cases hs : sp = x
  · subst hs; exact .inr (by simp [QuicConnSpec.discard])
  · exact .inl (by simp [QuicConnSpec.discard, setAt_other _ _ _ _ hs, e])

theorem frame_last {s t : Machine} {p : Packet} {frame : Frame} {out : List Effect}
    (h : FrameStep s p frame out t) (sp : Space) : LastKept s t sp := by
  cases h
  case ackConfirms => exact last_discard rfl _
  case handshakeDone => exact last_discard rfl _
  all_goals exact .inl rfl

theorem frames_last {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) (sp : Space) : LastKept s t sp := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact .inl rfl
  | stop => cases result; exact .inl rfl
  | cons _ frame _ ih =>
      cases result
      exact (frame_last frame sp).trans (ih rfl)
  | later => cases result
  | fail => cases result

/-- RFC 9002 Appendix A.5: only an ack-eliciting send of `sp` sets its last
ack-eliciting send time; every other step keeps it or forgets it. -/
theorem step_last_eliciting {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (sp : Space) :
    LastKept s t sp ∨ ∃ number bytes header frames,
      ev = .send sp number bytes header frames ∧ frames.any Eliciting = true := by
  by_cases isSend : ∃ space number bytes header frames, ev = .send space number bytes header frames
  · obtain ⟨space, number, bytes, header, frames, rfl⟩ := isSend
    by_cases el : frames.any Eliciting = true ∧ sp = space
    · obtain ⟨el, rfl⟩ := el
      exact .inr ⟨number, bytes, header, frames, rfl, el⟩
    left
    have keep : (if Tracked s frames && frames.any Eliciting then
        setAt s.lastEliciting space (some s.now) else s.lastEliciting) sp = s.lastEliciting sp := by
      split
      · rename_i c
        have hs : sp ≠ space := fun e => el ⟨by simp_all, e⟩
        exact setAt_other _ _ _ _ hs
      · rfl
    cases h with
    | send =>
        simp only [recordSend]
        split
        · exact last_discard keep _
        · exact .inl keep
    | exhaust => exact .inl rfl
    | keysExhausted => exact .inl rfl
  cases h
  case send => exact absurd ⟨_, _, _, _, _, rfl⟩ isSend
  case receive frames _ _ =>
    have inner := LastKept.of_eq
      (congrFun (congrArg (fun x => x.2.2.2) (apply_generation_timer_view _ _)) sp)
      (frames_last frames sp)
    left
    show LastKept s (creditNew s _ (observePath _ _ _)) sp
    simp only [creditNew, observePath]
    split
    · exact inner.trans (last_discard rfl _)
    · exact inner
  case acked => exact .inl (.inl (congrFun (congrArg (fun x => x.2.2.2) (acknowledge_timer_view _ _ _)) sp))
  case lost => exact .inl (.inl (congrFun (congrArg (fun x => x.2.2.2) (lose_timer_view _ _)) sp))
  case retry =>
    by_cases i : sp = .initial
    · subst i; exact .inl (.inr (by simp))
    · exact .inl (.inl (by simp [setAt_other _ _ _ _ i]))
  case completeServer => exact .inl (last_discard rfl _)
  all_goals exact .inl (.inl rfl)

#print axioms step_last_eliciting


/-! ## Idle close and retirement (RFC 9000 sections 10.1 and 10.2) -/

/-- Once the connection is not live it stays so along the trace. -/
theorem trace_not_live (tr : Trace) {i j : Nat} (ij : i ≤ j) (j_le : j ≤ tr.steps)
    (dead : ¬ Live (tr.state i).phase) : ¬ Live (tr.state j).phase := by
  induction ij with
  | refl => exact dead
  | @step j ij ih => exact step_not_live (tr.step (show j < tr.steps by omega)) (ih (by omega))

/-- The step into the first state, from `n` on, at the clock value of `m`
moves the clock to that value. -/
theorem last_clock_step (tr : Trace) {n m : Nat} (nm : n ≤ m) (m_le : m ≤ tr.steps)
    (moved : (tr.state n).now < (tr.state m).now) :
    ∃ j c, n ≤ j ∧ j < m ∧ tr.event j = .clock c ∧ (tr.state j).now < c ∧
      max (tr.state j).now c = (tr.state m).now ∧ (tr.state (j + 1)).now = (tr.state m).now := by
  classical
  obtain ⟨q, qSpec, qMin⟩ := exists_least (fun q => n ≤ q ∧ (tr.state q).now = (tr.state m).now)
    ⟨m, nm, rfl⟩
  have qm : q ≤ m := Classical.byContradiction fun gt => qMin m (by omega) ⟨nm, rfl⟩
  have nq : n < q := by
    rcases Nat.lt_or_ge n q with lt | ge
    · exact lt
    · have : q = n := by omega
      rw [this] at qSpec; omega
  have before : (tr.state (q - 1)).now ≠ (tr.state m).now := fun e =>
    qMin (q - 1) (by omega) ⟨by omega, e⟩
  have h := tr.step (show q - 1 < tr.steps by omega)
  rw [show q - 1 + 1 = q by omega] at h
  rcases step_now h with same | ⟨c, ev, tnow⟩
  · exact absurd (same ▸ qSpec.2) before
  have mx : max (tr.state (q - 1)).now c = (tr.state m).now := by rw [← tnow]; exact qSpec.2
  refine ⟨q - 1, c, by omega, by omega, ev, ?_, mx, by rw [show q - 1 + 1 = q by omega]; exact qSpec.2⟩
  omega

/-- RFC 9000 section 10.2: the close deadline belongs to closing and draining.
A live connection has none, a retiring one has one, and a retiring
connection's clock is at or before it: `closing` and `draining` set it from
now, and the clock step past it is `Step.expire`, which closes. -/
def DeadlineFacts (s : Machine) : Prop :=
  (∀ d, s.closeDeadline = some d → ¬ Live s.phase ∧ (Retiring s.phase → s.now ≤ d)) ∧
  (Retiring s.phase → ∃ d, s.closeDeadline = some d)

theorem deadline_none {t : Machine} (none_ : t.closeDeadline = none) (notRet : ¬ Retiring t.phase) :
    DeadlineFacts t :=
  ⟨fun d e => (by rw [none_] at e; cases e), fun r => absurd r notRet⟩

theorem deadline_closing (s : Machine) (error : Error) (reason : List UInt8) (period : Nat) :
    DeadlineFacts (closing s error reason period) := by
  refine ⟨fun d e => ?_, fun _ => ⟨_, rfl⟩⟩
  simp only [closing, Option.some.injEq] at e
  subst e
  exact ⟨by simp [closing, Live], fun _ => Nat.le_add_right _ _⟩

theorem draining_from (s : Machine) (response : Option Error) (period : Nat)
    (none_ : s.closeDeadline = none) :
    Retiring (draining s response period).phase ∧
      ∃ d, (draining s response period).closeDeadline = some d ∧ (draining s response period).now ≤ d :=
  ⟨by simp [draining, Retiring], s.now + period, by simp [draining, none_], Nat.le_add_right _ _⟩

theorem deadline_silence (s : Machine) : DeadlineFacts (silence s) :=
  ⟨fun _ _ => ⟨by simp [silence, Live], fun r => by simp [silence, Retiring] at r⟩,
    fun r => by simp [silence, Retiring] at r⟩

/-- From a live connection with no deadline: still none and not retiring, or
retiring with a deadline at or after now. -/
def DeadlineFrom (t : Machine) : Prop :=
  (t.closeDeadline = none ∧ ¬ Retiring t.phase) ∨
    (Retiring t.phase ∧ ∃ d, t.closeDeadline = some d ∧ t.now ≤ d)

theorem DeadlineFrom.facts {t : Machine} (h : DeadlineFrom t) : DeadlineFacts t := by
  rcases h with ⟨none_, notRet⟩ | ⟨r, d, e, le⟩
  · exact deadline_none none_ notRet
  · refine ⟨fun d' e' => ⟨retiring_not_live r, fun _ => ?_⟩, fun _ => ⟨d, e⟩⟩
    rw [e] at e'
    cases e'
    exact le

theorem frame_deadline {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) (live : Live s.phase) (none_ : s.closeDeadline = none) :
    DeadlineFrom t := by
  cases h
  all_goals first
    | exact .inl ⟨none_, fun r => retiring_not_live r live⟩
    | exact .inl ⟨none_, by simp [Retiring]⟩
    | exact .inr (draining_from _ _ _ none_)

theorem frames_deadline {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) :
    (Live s.phase → s.closeDeadline = none → DeadlineFrom t) ∧
    (Retiring s.phase → (∃ d, s.closeDeadline = some d ∧ s.now ≤ d) → DeadlineFrom t) := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil =>
      cases result
      exact ⟨fun live n => .inl ⟨n, fun r => retiring_not_live r live⟩, fun r d => .inr ⟨r, d⟩⟩
  | stop retiring =>
      cases result
      exact ⟨fun live _ => absurd live (retiring_not_live retiring), fun r d => .inr ⟨r, d⟩⟩
  | cons live frame _ ih =>
      cases result
      have rest := ih rfl
      refine ⟨fun _ none_ => ?_, fun r _ => absurd live (retiring_not_live r)⟩
      rcases frame_deadline frame live none_ with ⟨n, notRet⟩ | ⟨r, d⟩
      · obtain ⟨-, phase, -⟩ := frame_step_core frame
        refine rest.1 ?_ n
        rcases phase with same | conf | dr
        · rw [same]; exact live
        · rw [conf]; simp [Live]
        · rw [dr] at notRet; simp [Retiring] at notRet
      · exact rest.2 r d
  | later => cases result
  | fail => cases result

/-- A step from a live connection with no deadline keeps `DeadlineFacts`. -/
theorem live_step_deadline {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (live : Live s.phase) (none_ : s.closeDeadline = none) : DeadlineFacts t := by
  cases h
  case receive frames _ _ =>
    have df := (frames_deadline frames).1 (by rw [(apply_generation_stable _ _).2.1]; exact live)
      (by rw [(apply_generation_stable _ _).2.2]; exact none_)
    simp only [creditNew, observePath]
    split
    · exact df.facts
    · exact df.facts
  case send =>
    refine deadline_none ?_ ?_
    · show (recordSend _ _ _ _ _ _).closeDeadline = none
      rw [(record_send_stable).2]; exact none_
    · show ¬ Retiring (recordSend _ _ _ _ _ _).phase
      rw [(record_send_stable).1]; exact fun r => retiring_not_live r live
  case acked =>
    refine deadline_none ?_ ?_
    · show (acknowledge _ _ _).closeDeadline = none
      rw [(acknowledge_stable _ _ _).2.2]; exact none_
    · show ¬ Retiring (acknowledge _ _ _).phase
      rw [(acknowledge_stable _ _ _).1]; exact fun r => retiring_not_live r live
  case lost =>
    refine deadline_none ?_ ?_
    · show (lose _ _).closeDeadline = none
      rw [(lose_stable _ _).2.2]; exact none_
    · show ¬ Retiring (lose _ _).phase
      rw [(lose_stable _ _).1]; exact fun r => retiring_not_live r live
  all_goals first
    | exact deadline_closing _ _ _ _
    | exact DeadlineFrom.facts (.inr (draining_from _ _ _ none_))
    | exact deadline_silence _
    | (exfalso; simp_all [Live, Retiring]; done)
    | exact deadline_none none_ (fun r => retiring_not_live r live)
    | (refine deadline_none none_ ?_; simp [Retiring, silence]; done)

/-- Every step keeps `DeadlineFacts`. -/
theorem step_deadline {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (f : DeadlineFacts s) : DeadlineFacts t := by
  by_cases closed : s.phase = .closed
  · exact (closed_no_step h closed).elim
  by_cases live : Live s.phase
  · have none_ : s.closeDeadline = none := by
      cases e : s.closeDeadline with
      | none => rfl
      | some d => exact absurd live (f.1 d e).1
    exact live_step_deadline h live none_
  have ret : Retiring s.phase := by
    cases ph : s.phase <;> simp_all [Live, Retiring]
  obtain ⟨d, dl⟩ := f.2 ret
  have le := (f.1 d dl).2 ret
  rcases retiring_step h ret dl with closedT | ⟨ret', dl'⟩
  · refine ⟨fun _ _ => ⟨by rw [closedT]; simp [Live], fun r => ?_⟩, fun r => ?_⟩
    · rw [closedT] at r; simp [Retiring] at r
    · rw [closedT] at r; simp [Retiring] at r
  refine ⟨fun d' e' => ?_, fun _ => ⟨d, dl'⟩⟩
  rw [dl'] at e'
  cases e'
  refine ⟨retiring_not_live ret', fun _ => ?_⟩
  rcases step_now h with same | ⟨c, evc, tnow⟩
  · rw [same]; exact le
  rw [tnow]
  refine Classical.byContradiction fun over => ?_
  subst evc
  have closedT := expired_clock h ret dl (by omega)
  rw [closedT] at ret'
  simp [Retiring] at ret'

theorem reachable_deadline {s : Machine} (r : Reachable s) : DeadlineFacts s := by
  induction r with
  | start => exact deadline_none (by simp [initial]) (by simp [initial, Retiring])
  | step _ h ih => exact step_deadline h ih

/-- RFC 9000 section 10.2: closing and draining end at the close deadline.
Needs no contract: the clock step past the deadline is `Step.expire`, and a
retiring connection's clock is never past its deadline (`reachable_deadline`). -/
theorem retirement_by (tr : Trace) {n d : Nat} (retiring : Retiring (tr.state n).phase)
    (deadline : (tr.state n).closeDeadline = some d) :
    ∀ m, n ≤ m → m ≤ tr.steps → d < (tr.state m).now → (tr.state m).phase = .closed := by
  intro m nm m_le late
  have early : (tr.state n).now ≤ d :=
    ((reachable_deadline (tr.reachable (Nat.le_trans nm m_le))).1 d deadline).2 retiring
  have inv : ∀ j, n ≤ j → j ≤ tr.steps → (tr.state j).phase = .closed ∨
      (Retiring (tr.state j).phase ∧ (tr.state j).closeDeadline = some d ∧ (tr.state j).now ≤ d) := by
    intro j nj
    induction nj with
    | refl => intro _; exact .inr ⟨retiring, deadline, early⟩
    | @step j nj ih =>
      intro j_le
      have h := tr.step (show j < tr.steps by omega)
      rcases ih (by omega) with closed | ⟨ret, dl, le⟩
      · exact (closed_no_step h closed).elim
      rcases retiring_step h ret dl with closed | ⟨ret', dl'⟩
      · exact .inl closed
      refine .inr ⟨ret', dl', ?_⟩
      rcases step_now h with same | ⟨c, ev, tnow⟩
      · rw [same]; exact le
      · rw [tnow]
        refine Classical.byContradiction fun over => ?_
        have hc : Step (tr.state j) (.clock c) (tr.output j) (tr.state (j + 1)) := ev ▸ h
        have closed := expired_clock hc ret dl (by omega)
        rw [closed] at ret'
        simp [Retiring] at ret'
  rcases inv m nm m_le with closed | ⟨-, -, le⟩
  · exact closed
  · omega

/-- RFC 9000 section 10.1; RFC 9002 section 6.2.1: "The total length of time
over which consecutive PTOs expire is limited by the idle timeout." While the
idle timer is not restarted, the advertised timeouts stay within `limit` and
the current PTO within `base`, the connection is no longer live once the clock
has moved past one idle period. Needs no contract: the clock step past it is
`Step.idle`. `moved` is needed because the idle check runs at clock steps. -/
theorem idle_closes_by (tr : Trace) {n m limit base : Nat} (order : n ≤ m) (m_le : m ≤ tr.steps)
    (quiet : ∀ k, n ≤ k → k < m → (tr.state (k + 1)).idleStart = (tr.state k).idleStart)
    (timeout : ∀ k, n ≤ k → k ≤ m → ∃ t, EffectiveIdle (tr.state k) = some t ∧ t ≤ limit)
    (pto : ∀ k, n ≤ k → k ≤ m → (tr.state k).pto ≤ base)
    (late : (tr.state n).idleStart + max limit (3 * base) < (tr.state m).now)
    (moved : (tr.state n).now < (tr.state m).now) : ¬ Live (tr.state m).phase := by
  classical
  obtain ⟨j, c, nj, jm, ev, -, mx, next⟩ := last_clock_step tr order m_le moved
  have same : ∀ k, n ≤ k → k ≤ j → (tr.state k).idleStart = (tr.state n).idleStart := by
    intro k nk
    induction nk with
    | refl => intro _; rfl
    | @step k nk ih => intro kj; rw [quiet k nk (by omega)]; exact ih (by omega)
  have h := tr.step (show j < tr.steps by omega)
  rw [ev] at h
  by_cases live : Live (tr.state j).phase
  case neg => exact trace_not_live tr (show j ≤ m by omega) m_le live
  obtain ⟨t, eff, small⟩ := timeout j nj (by omega)
  have ptoJ := pto j nj (by omega)
  have due : IdleDue (tr.state j) (max (tr.state j).now c) := by
    refine ⟨live, t, eff, ?_⟩
    rw [same j nj (Nat.le_refl _), mx]
    have : max t (3 * (tr.state j).pto) ≤ max limit (3 * base) :=
      Nat.max_le.mpr ⟨Nat.le_trans small (Nat.le_max_left _ _),
        Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
    omega
  have closed := (idle_silent h due).1
  have dead : ¬ Live (tr.state (j + 1)).phase := by rw [closed]; simp [Live]
  exact trace_not_live tr (show j + 1 ≤ m by omega) m_le dead

/-- RFC 9001 section 4.1; RFC 9000 section 10.1: a handshake does not outlive
one idle period of silence. -/
theorem handshake_ends_by (tr : Trace) {n m limit base : Nat} (order : n ≤ m) (m_le : m ≤ tr.steps)
    (quiet : ∀ k, n ≤ k → k < m → (tr.state (k + 1)).idleStart = (tr.state k).idleStart)
    (timeout : ∀ k, n ≤ k → k ≤ m → ∃ t, EffectiveIdle (tr.state k) = some t ∧ t ≤ limit)
    (pto : ∀ k, n ≤ k → k ≤ m → (tr.state k).pto ≤ base)
    (late : (tr.state n).idleStart + max limit (3 * base) < (tr.state m).now)
    (moved : (tr.state n).now < (tr.state m).now) : (tr.state m).phase ≠ .handshaking := by
  intro hs
  exact idle_closes_by tr order m_le quiet timeout pto late moved (by rw [hs]; simp [Live])

#print axioms reachable_deadline
#print axioms retirement_by
#print axioms idle_closes_by
#print axioms handshake_ends_by

/-! ## Every outstanding packet has a timer (task 4) -/

/-- A pending time-threshold wait is a wake time. -/
theorem loss_pending_wake {s : Machine} (lp : LossPending s) : ∃ d, WakeAt s d := by
  obtain ⟨_, _, _, _, _, row, ua, ul, fl, pa, lt, acked⟩ := lp
  exact ⟨_, .lossTime row ua ul fl pa lt acked⟩

/-- An eligible space has a PTO time, unless the loss timer or the
amplification limit holds it. -/
theorem eligible_wake {s : Machine} (r : Reachable s) (live : Live s.phase) {space : Space}
    (elig : PtoEligible s space) : AmplificationBlocked s ∨ ∃ d, WakeAt s d := by
  by_cases blocked : AmplificationBlocked s
  · exact .inl blocked
  by_cases lp : LossPending s
  · exact .inr (loss_pending_wake lp)
  obtain ⟨n, rec, e, ua, ul, el⟩ := elig.2.1
  obtain ⟨last, hl, -, -⟩ := timer_armed r e ua ul el
  exact .inr ⟨_, .pto ⟨live, blocked, lp, .inl ⟨elig, last, hl, rfl⟩⟩⟩

/-- RFC 9002 section 6.2.1: an outstanding ack-eliciting packet has a timer.
`AmplificationBlocked` (section 6.2.2.1) is the only escape; a pending loss
time is a wake (`WakeAt.lossTime`). -/
theorem outstanding_has_wake {s : Machine} (r : Reachable s) (live : Live s.phase)
    {space : Space} {number : Nat} {record : Sent}
    (out : Liveness.Outstanding s space number record) (kept : s.discarded space = false)
    (eligible : space = .application → s.phase = .confirmed) :
    AmplificationBlocked s ∨ ∃ d, WakeAt s d := by
  obtain ⟨row, ua, ul, el⟩ := out
  exact eligible_wake r live ⟨kept, ⟨number, record, row, ua, ul, el⟩, eligible⟩

/-- RFC 9002 section 6.2.2.1: a client that has no proof the server validated
its address has a timer, even with nothing in flight (the anti-deadlock PTO). -/
theorem handshake_has_wake {s : Machine} (r : Reachable s) (live : Live s.phase)
    (client : s.role = .client) (waiting : ¬ PeerValidated s) : ∃ d, WakeAt s d := by
  have notBlocked : ¬ AmplificationBlocked s := fun b => by rw [b.1] at client; cases client
  by_cases some_ : ∃ sp, PtoEligible s sp
  · obtain ⟨sp, elig⟩ := some_
    rcases eligible_wake r live elig with b | w
    · exact absurd b notBlocked
    · exact w
  by_cases lp : LossPending s
  · exact loss_pending_wake lp
  exact ⟨_, .pto (space := if s.writeKeys .handshake = true then .handshake else .initial)
    ⟨live, notBlocked, lp, .inr ⟨waiting, fun other e => some_ ⟨other, e⟩, rfl, rfl⟩⟩⟩

#print axioms outstanding_has_wake
#print axioms handshake_has_wake

end QuicConnSpec
