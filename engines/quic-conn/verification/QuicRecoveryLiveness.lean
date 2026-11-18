import QuicConnEngineSpec

/-! # Loss recovery: the sent history (RFC 9002)

Facts about the sent table that the timed recovery theorems build on: which
steps change a row (`step_sent`), that every row lies below the space's next
number (`run_sent_below`), that a declared loss is fed back to the stream
engine (`lost_feedback`), and that a lost HANDSHAKE_DONE becomes pending
again (`lost_done_pending`).

The earlier liveness statements of this file (`AckFair`, `LossDetection`,
`ElicitingRecurs`, `packet_resolves`, `crypto_retransmitted`, and the run
`quietRun` that met them by sending nothing) were deleted with the liveness
design of 2026-11-18: their fairness antecedents hold on no run, because the
packet numbers of a space are finite (`reserve_strict`, `Step.exhaust`). The
duties and the urgency contract that replace them are in `QuicConnDuties.lean`.
-/

namespace QuicConnSpec.Liveness

open QuicSpec

/-- An ack-eliciting packet the connection sent, neither acknowledged nor
declared lost. -/
def Outstanding (s : Machine) (space : Space) (number : Nat) (record : Sent) : Prop :=
  s.sent space number = some record ∧ record.acknowledged = false ∧ record.lost = false ∧
    record.frames.any Eliciting = true

/-! ## The sent history -/

theorem frame_sent (h : FrameStep s p f out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none := by
  cases h with
  | ackConfirms =>
      by_cases same : space = .handshake
      · subst same; right; simp [discard]
      · left; simp [discard, setAt_other _ _ _ _ same]
  | handshakeDone =>
      by_cases same : space = .handshake
      · subst same; right; simp [discard]
      · left; simp [discard, setAt_other _ _ _ _ same]
  | _ => exact .inl rfl

theorem frames_sent (h : Frames s p fs (.ok out t)) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact .inl rfl
  | stop => cases result; exact .inl rfl
  | cons _ frame _ ih =>
      cases result
      rcases ih rfl with same | gone
      · rw [same]; exact frame_sent frame space k
      · exact .inr gone
  | later => cases result
  | fail => cases result

theorem acknowledge_sent (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).sent = s.sent := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_sent (s : Machine) (record : Sent) : (lose s record).sent = s.sent := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem discard_sent (s : Machine) (space other : Space) (k : Nat) :
    (discard s space).sent other k = s.sent other k ∨ (discard s space).sent other k = none := by
  by_cases same : other = space
  · subst same; right; simp [discard]
  · left; simp [discard, setAt_other _ _ _ _ same]

theorem record_send_sent (s : Machine) (sp : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) (space : Space) (k : Nat) :
    (recordSend s sp number bytes header frames).sent space k = s.sent space k ∨
      (recordSend s sp number bytes header frames).sent space k = none ∨ (space = sp ∧ k = number) := by
  by_cases here : space = sp ∧ k = number
  · exact .inr (.inr here)
  · have inner : (if Tracked s frames = true then setAt s.sent sp (setAt (s.sent sp) number
        (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
        else s.sent) space k = s.sent space k := by
      split
      · by_cases sameSpace : space = sp
        · subst sameSpace
          have : k ≠ number := fun e => here ⟨rfl, e⟩
          simp [setAt_other _ _ _ _ this]
        · simp [setAt_other _ _ _ _ sameSpace]
      · rfl
    simp only [recordSend]
    split
    · by_cases initialSpace : space = .initial
      · subst initialSpace; right; left; simp [discard]
      · left; simp only [discard, setAt_other _ _ _ _ initialSpace]; exact inner
    · left; exact inner

theorem send_sent (h : Step s (.send sp number bytes header frames) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none ∨ (space = sp ∧ k = number ∧ s.next sp ≤ k) := by
  cases h with
  | send _ _ reserve =>
      rcases record_send_sent s sp number bytes header frames space k with same | gone | ⟨rfl, rfl⟩
      · exact .inl same
      · exact .inr (.inl gone)
      · exact .inr (.inr ⟨rfl, rfl, (reserve_strict reserve).2.1⟩)
  | exhaust => exact .inl rfl
  | keysExhausted => exact .inl rfl

theorem acked_sent (h : Step s (.acked sp number) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ (space = sp ∧ k = number) := by
  cases h
  rw [acknowledge_sent]
  by_cases here : space = sp ∧ k = number
  · exact .inr here
  · left
    by_cases sameSpace : space = sp
    · subst sameSpace
      have : k ≠ number := fun e => here ⟨rfl, e⟩
      simp [setAt_other _ _ _ _ this]
    · simp [setAt_other _ _ _ _ sameSpace]

theorem lost_sent (h : Step s (.lost sp number) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ (space = sp ∧ k = number) := by
  cases h
  rw [lose_sent]
  by_cases here : space = sp ∧ k = number
  · exact .inr here
  · left
    by_cases sameSpace : space = sp
    · subst sameSpace
      have : k ≠ number := fun e => here ⟨rfl, e⟩
      simp [setAt_other _ _ _ _ this]
    · simp [setAt_other _ _ _ _ sameSpace]

theorem apply_generation_sent (s : Machine) (p : Packet) : (applyGeneration s p).sent = s.sent := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- RFC 9000 section 12.3 and RFC 9002 section 6.4: in one step a sent record
stays as it was, is forgotten (its space discarded or reset by a Retry),
changes only at the recovery neighbor's acknowledgment or loss notification
for it, or is the new packet the step sends, numbered at or above the
counter. -/
theorem step_sent (h : Step s event out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none ∨
      event = .acked space k ∨ event = .lost space k ∨
      ((∃ bytes header frames, event = .send space k bytes header frames) ∧ s.next space ≤ k) := by
  by_cases isSend : ∃ sp number bytes header frames, event = .send sp number bytes header frames
  · obtain ⟨sp, number, bytes, header, frames, rfl⟩ := isSend
    rcases send_sent h space k with same | gone | ⟨rfl, rfl, bound⟩
    · exact .inl same
    · exact .inr (.inl gone)
    · exact .inr (.inr (.inr (.inr ⟨⟨bytes, header, frames, rfl⟩, bound⟩)))
  by_cases isAcked : ∃ sp number, event = .acked sp number
  · obtain ⟨sp, number, rfl⟩ := isAcked
    rcases acked_sent h space k with same | ⟨rfl, rfl⟩
    · exact .inl same
    · exact .inr (.inr (.inl rfl))
  by_cases isLost : ∃ sp number, event = .lost sp number
  · obtain ⟨sp, number, rfl⟩ := isLost
    rcases lost_sent h space k with same | ⟨rfl, rfl⟩
    · exact .inl same
    · exact .inr (.inr (.inr (.inl rfl)))
  cases h with
  | send => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | exhaust => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | keysExhausted => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | acked => exact (isAcked ⟨_, _, rfl⟩).elim
  | lost => exact (isLost ⟨_, _, rfl⟩).elim
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have inner := frames_sent frames space k
      rw [apply_generation_sent] at inner
      simp only [creditNew, observePath]
      split
      · rcases discard_sent (recordReceive _ _ _) .initial space k with same | gone
        · rw [same]
          rcases inner with old | gone'
          · exact .inl old
          · exact .inr (.inl gone')
        · exact .inr (.inl gone)
      · rcases inner with old | gone'
        · exact .inl old
        · exact .inr (.inl gone')
  | completeServer =>
      rcases discard_sent _ .handshake space k with same | gone
      · exact .inl same
      · exact .inr (.inl gone)
  | retry =>
      by_cases initialSpace : space = .initial
      · subst initialSpace; right; left; simp
      · left; simp [setAt_other _ _ _ _ initialSpace]
  | _ => exact .inl rfl

theorem acked_inv (h : Step s (.acked sp number) out t) : ∃ r, s.sent sp number = some r := by
  cases h with
  | acked _ sent => exact ⟨_, sent⟩

theorem lost_inv (h : Step s (.lost sp number) out t) : ∃ r, s.sent sp number = some r := by
  cases h with
  | lost _ sent => exact ⟨_, sent⟩

theorem send_below (h : Step s (.send sp number bytes header frames) out t)
    (below : ∀ k, (s.sent sp k).isSome = true → k < s.next sp)
    (has : (t.sent sp number).isSome = true) : number < t.next sp := by
  cases h with
  | send => rw [record_send_next, setAt_same]; exact Nat.lt_succ_self _
  | exhaust => exact below number has
  | keysExhausted => exact below number has

/-- RFC 9000 section 12.3: every sent record is numbered below the space's
counter, in every state of a run. -/
theorem run_sent_below (run : Run) :
    ∀ n space k, ((run.state n).sent space k).isSome = true → k < (run.state n).next space := by
  intro n
  induction n with
  | zero =>
      intro space k h
      obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
        run.start
      rw [start] at h
      simp [initial] at h
  | succ n ih =>
      intro space k h
      rcases run.valid n with step | ⟨_, same, _empty⟩
      · have grow := step_numbers step space
        have st := step
        rcases step_sent step space k with old | gone | acked | lost | ⟨⟨bytes, header, frames, event⟩, _⟩
        · rw [old] at h; exact Nat.lt_of_lt_of_le (ih space k h) grow
        · rw [gone] at h; cases h
        · rw [acked] at st
          obtain ⟨r, hr⟩ := acked_inv st
          exact Nat.lt_of_lt_of_le (ih space k (by rw [hr]; rfl)) grow
        · rw [lost] at st
          obtain ⟨r, hr⟩ := lost_inv st
          exact Nat.lt_of_lt_of_le (ih space k (by rw [hr]; rfl)) grow
        · rw [event] at st
          exact send_below st (ih space) h
      · rw [same] at h ⊢; exact ih space k h

theorem eliciting_in_flight {frames : List Frame} (h : frames.any Eliciting = true) : InFlight frames := by
  unfold InFlight CountsInFlight
  obtain ⟨f, mem, e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨f, mem, by simp [e]⟩

/-! ## What a lost packet carried is sent again -/

/-- RFC 9000 section 13.3 and RFC 9002 section 6.4: a loss notification for
a packet of the current congestion epoch is fed back to the stream engine,
which owns retransmission of STREAM and flow control frames (quic-streams,
`QuicStreamsRetransmission`). -/
theorem lost_feedback (h : Step s (.lost space number) out t) (sent : s.sent space number = some record)
    (current : record.epoch = s.pathEpoch) : Effect.feedback space number false ∈ out := by
  cases h with
  | lost _ sent' =>
      rw [sent] at sent'
      cases sent'
      simp [current]

/-- RFC 9000 section 13.3: "The HANDSHAKE_DONE frame MUST be retransmitted
until it is acknowledged." Losing a packet that carried it makes it pending
again, unless an earlier copy was acknowledged. -/
theorem lost_done_pending (h : Step s (.lost space number) out t) (sent : s.sent space number = some record)
    (carried : Frame.handshakeDone ∈ record.frames) (unacked : Frame.handshakeDone ∉ s.controlAcked) :
    t.donePending = true := by
  cases h with
  | lost _ sent' =>
      rw [sent] at sent'
      cases sent'
      unfold lose
      generalize record.frames = frames at carried
      have controlSame : ∀ (x : Machine) (fs : List Frame),
          (fs.foldl loseFrame x).controlAcked = x.controlAcked := by
        intro x fs
        induction fs generalizing x with
        | nil => rfl
        | cons f fs ih =>
            have h := ih (loseFrame x f)
            cases f <;> simpa [List.foldl_cons, loseFrame] using h
      have keep : ∀ (x : Machine) (fs : List Frame), Frame.handshakeDone ∉ x.controlAcked →
          (x.donePending = true ∨ Frame.handshakeDone ∈ fs) → (fs.foldl loseFrame x).donePending = true := by
        intro x fs notAcked pending
        induction fs generalizing x with
        | nil =>
            rcases pending with done | mem
            · exact done
            · cases mem
        | cons f fs ih =>
            simp only [List.foldl_cons]
            apply ih
            · cases f <;> simpa [loseFrame] using notAcked
            · rcases pending with done | mem
              · left; cases f <;> simp_all [loseFrame]
              · rcases List.mem_cons.mp mem with here | there
                · left; subst here; simp [loseFrame, notAcked]
                · right; exact there
      exact keep _ frames unacked (.inr carried)

#print axioms step_sent
#print axioms run_sent_below
#print axioms lost_feedback
#print axioms lost_done_pending

end QuicConnSpec.Liveness
