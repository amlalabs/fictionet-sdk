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
  refine f.mono (Nat.le_refl _) (.inr rfl) (fun sp n r e => ?_) (fun sp => ?_)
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

end QuicConnSpec
