import QuicConnFlight

/-!
# QUIC connection: first facts about the PTO timer in `Machine`

RFC 9002 sections 6.1 and 6.2. Small lemmas the repaired proofs and the timed
theorems use.
-/

namespace QuicConnSpec

open QuicSpec

/-- RFC 9002 section 6.2.2: the current PTO of a new connection is the initial
PTO, about one second. -/
theorem initial_pto (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    (initial role aead config localId original peer token address validatedToken).pto = InitialPto := by
  simp [Machine.pto, initial, InitialPto, PtoPeriod, RttSpec.Quic.pto]

/-- RFC 9002 section 6.2.1: a space has one PTO time. -/
theorem pto_at_unique (a : PtoAt s space d) (b : PtoAt s space d') : d = d' := by
  obtain ⟨-, -, -, own | anti⟩ := a <;> obtain ⟨-, -, -, own' | anti'⟩ := b
  · obtain ⟨-, last, some_, rfl⟩ := own
    obtain ⟨-, last', some', rfl⟩ := own'
    rw [some_] at some'
    cases some'
    rfl
  · exact absurd own.1 (anti'.2.1 space)
  · exact absurd own'.1 (anti.2.1 space)
  · rw [anti.2.2.2, anti'.2.2.2]

/-- RFC 9002 section 6.2.1: "An endpoint MUST NOT set its PTO timer for the
Application Data packet number space until the handshake is confirmed." -/
theorem pto_at_application (h : PtoAt s .application d) : s.phase = .confirmed := by
  obtain ⟨-, -, -, own | anti⟩ := h
  · exact own.1.2.2 rfl
  · have space := anti.2.2.1
    split at space <;> cases space

/-- RFC 9002 section 6.2.2.1: no PTO at a server that is at its
anti-amplification limit. -/
theorem blocked_no_pto (blocked : AmplificationBlocked s) : ¬ PtoDue s space := by
  rintro ⟨d, ⟨-, open_, -⟩, -⟩
  exact open_ blocked

/-- RFC 9002 section 6.1.2 and Appendix A.8: while a packet meets a loss
threshold, the timer is the loss timer, so no PTO has expired. A threshold
loss and a PTO expiry never compete for one `.lost` event. -/
theorem loss_excludes_pto (sent : s.sent space number = some record)
    (kept : s.discarded space = false) (allowed : LossAllowed s space number record) :
    ¬ PtoDue s timer := by
  rintro ⟨d, ⟨-, -, none_, -⟩, -⟩
  obtain ⟨unacked, once, flight, open_, later, above, acked, -⟩ := allowed
  exact none_ ⟨space, number, record, later, kept, sent, unacked, once, flight, open_, above, acked⟩

/-- So the two causes of a loss exclude each other, and the backoff after a
`.lost` step is determined by the state before it. -/
theorem loss_cause_unique (sent : s.sent space number = some record)
    (kept : s.discarded space = false) (a : LossCause s space number record count)
    (b : LossCause s space number record count') : count = count' := by
  rcases a with ⟨allowed, rfl⟩ | ⟨⟨-, -, -, -, ⟨timer, due⟩, -⟩, rfl⟩ <;>
    rcases b with ⟨allowed', rfl⟩ | ⟨⟨-, -, -, -, ⟨timer', due'⟩, -⟩, rfl⟩
  · rfl
  · exact absurd due' (loss_excludes_pto sent kept allowed)
  · exact absurd due (loss_excludes_pto sent kept allowed')
  · rfl

/-- RFC 9002 section 6.2.1: "When a PTO timer expires, the PTO backoff MUST be
increased"; section 6.2.4: one probe is owed in the space of the expiry. -/
theorem probe_step_timer (h : Step s (.probe space) out t) :
    PtoDue s space ∧ t.ptoCount = s.ptoCount + 1 ∧ t.timerSet = s.now ∧
      t.probeOwed = some space ∧ t.rtt = s.rtt ∧ t.lastEliciting = s.lastEliciting := by
  cases h with
  | probe live keys expired room => exact ⟨expired, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9002 sections 6.1 and 6.2.4: both ways to declare a loss have one
shape. The state after differs only in the backoff. -/
theorem lost_shape (h : Step s (.lost space number) out t) :
    ∃ record count, Live s.phase ∧ s.sent space number = some record ∧
      record.acknowledged = false ∧ record.lost = false ∧ InFlight record.frames ∧
      s.peerAcked space number = false ∧ LossCause s space number record count ∧
      out = (if record.epoch = s.pathEpoch then [.feedback space number false] else []) ∧
      t = lose { s with
        inFlight := s.inFlight - CurrentBytes s record,
        sent := setAt s.sent space (setAt (s.sent space) number (some { record with lost := true })),
        ptoCount := count, timerSet := s.now } record := by
  cases h with
  | lost live sent unacked once cause =>
      refine ⟨_, _, live, sent, unacked, once, ?_, ?_, cause, rfl, rfl⟩
      · rcases cause with ⟨allowed, -⟩ | ⟨pto, -⟩
        · exact allowed.2.2.1
        · exact pto.2.2.1
      · rcases cause with ⟨allowed, -⟩ | ⟨pto, -⟩
        · exact allowed.2.2.2.1
        · exact pto.2.2.2.1

/-- RFC 9002 section 6.1: no step declares lost a packet the peer has
acknowledged (review finding Q2-3). -/
theorem acked_not_lost (h : Step s (.lost space number) out t)
    (acked : s.peerAcked space number = true) : False := by
  obtain ⟨_, _, _, _, _, _, _, open_, _⟩ := lost_shape h
  rw [acked] at open_
  cases open_

/-- RFC 9002 section 6.1: a threshold loss needs a later acknowledged packet.
With none, a `.lost` event is the PTO alternative of section 6.2.4, which
needs an expired PTO and a full table. -/
theorem lost_needs_later (h : Step s (.lost space number) out t)
    (none_ : ∀ later, number < later → s.peerAcked space later = false) :
    (∃ timer, PtoDue s timer) ∧ ¬ AtMost (SentHeld s) (s.config.sentLimit - 1) := by
  obtain ⟨record, _, _, _, _, _, _, _, threshold | ⟨pto, -⟩, _⟩ := lost_shape h
  · obtain ⟨⟨-, -, -, -, later, above, acked, -⟩, -⟩ := threshold
    rw [none_ later above] at acked
    cases acked
  · exact ⟨pto.2.2.2.2.1, pto.2.2.2.2.2⟩

/-- RFC 9002 section 7.7: a recovery report no longer sets the bytes in
flight; they follow the table. -/
theorem recovery_keeps_flight (h : Step s (.recovery window entering) out t) :
    t.inFlight = s.inFlight ∧ t.window = window ∧ t.rtt = s.rtt ∧ t.ptoCount = s.ptoCount := by
  cases h with
  | recovery live minimum => exact ⟨rfl, rfl, rfl, rfl⟩

/-- RFC 9002 section 7.7: a new clock value starts a new burst. -/
theorem clock_burst (h : Step s (.clock now) out t) (forward : s.now < now) (live : Live t.phase) :
    t.burst = 0 := by
  cases h with
  | clock retained notDue notIdle => simp [forward]
  | expire retiring deadline due => simp [silence, Live] at live
  | idle due => simp [silence, Live] at live

#print axioms pto_at_unique
#print axioms loss_excludes_pto
#print axioms lost_shape
#print axioms lost_needs_later

end QuicConnSpec
