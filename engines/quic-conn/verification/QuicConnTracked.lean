import QuicConnBound
import QuicRecoveryLiveness

/-!
# QUIC connection: which sent packets get a row (RFC 9002 sections 2, 6.1 and 7)

The sent table holds exactly the in-flight packets of a live connection
(`Tracked`). An ACK-only packet and a close packet get no row and add nothing
to the bytes in flight: "packets containing only ACK frames do not count
toward bytes in flight and are not congestion controlled" (RFC 9002 section
7), and a closing endpoint "retains only enough information to generate a
packet containing a CONNECTION_CLOSE frame" (RFC 9000 section 10.2.1).
-/

namespace QuicConnSpec

open QuicSpec
open QuicConnSpec.Liveness

variable {s t : Machine} {ev : Event} {out : List Effect}

/-- A row of the table after `recordSend` was there before, or is the new
packet, which is tracked. -/
theorem record_send_row (s : Machine) (sp : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) (space : Space) (k : Nat) (rec : Sent)
    (at_ : (recordSend s sp number bytes header frames).sent space k = some rec) :
    s.sent space k = some rec ∨ (Tracked s frames = true ∧ rec.frames = frames) := by
  have inner : (if Tracked s frames = true then setAt s.sent sp (setAt (s.sent sp) number
      (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
      else s.sent) space k = some rec := by
    simp only [recordSend] at at_
    split at at_
    · simp only [QuicConnSpec.discard, setAt] at at_
      split at at_
      · cases at_
      · exact at_
    · exact at_
  split at inner
  · rename_i tracked
    by_cases same : space = sp ∧ k = number
    · obtain ⟨rfl, rfl⟩ := same
      simp only [setAt_same, Option.some.injEq] at inner
      exact .inr ⟨tracked, by rw [← inner]⟩
    · left
      by_cases sameSpace : space = sp
      · subst sameSpace
        have : k ≠ number := fun e => same ⟨rfl, e⟩
        simpa [setAt_same, setAt_other _ _ _ _ this] using inner
      · simpa [setAt_other _ _ _ _ sameSpace] using inner
  · exact .inl inner

/-- An untracked packet adds no bytes in flight. -/
theorem record_untracked_flight (s : Machine) (sp : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) (untracked : Tracked s frames = false) :
    (recordSend s sp number bytes header frames).inFlight ≤ s.inFlight := by
  simp only [recordSend, untracked, Bool.false_eq_true, ↓reduceIte]
  split
  · simp only [QuicConnSpec.discard]
    exact Nat.sub_le _ _
  · exact Nat.le_refl _

/-- One step keeps every row an in-flight packet. -/
theorem step_rows_in_flight (h : Step s ev out t)
    (rows : ∀ sp n rec, s.sent sp n = some rec → InFlight rec.frames) :
    ∀ sp n rec, t.sent sp n = some rec → InFlight rec.frames := by
  intro sp n rec at_
  rcases step_sent h sp n with same | gone | rfl | rfl | ⟨⟨bytes, header, frames, rfl⟩, -⟩
  · exact rows sp n rec (same ▸ at_)
  · rw [gone] at at_
    cases at_
  · cases h with
    | acked _ sent _ _ =>
      rw [acknowledge_sent] at at_
      simp only [setAt_same, Option.some.injEq] at at_
      subst at_
      have inFlight := rows sp n _ sent
      exact inFlight
  · cases h with
    | lost _ sent _ _ =>
      rw [lose_sent] at at_
      simp only [setAt_same, Option.some.injEq] at at_
      subst at_
      have inFlight := rows sp n _ sent
      exact inFlight
  · cases h with
    | send =>
      rcases record_send_row _ _ _ _ _ _ _ _ _ at_ with old | ⟨tracked, frames⟩
      · exact rows _ _ _ old
      · simp only [Tracked, Bool.and_eq_true] at tracked
        rw [InFlight, frames]
        exact tracked.2
    | exhaust => exact rows _ _ _ at_
    | keysExhausted => exact rows _ _ _ at_

/-- RFC 9002 sections 2 and 7: every row the connection keeps is an in-flight
packet. ACK-only and close packets have none. -/
theorem sent_in_flight {sp : Space} {n : Nat} {rec : Sent} (r : Reachable s)
    (h : s.sent sp n = some rec) : InFlight rec.frames := by
  induction r generalizing sp n rec with
  | start => simp [initial] at h
  | step _ step ih => exact step_rows_in_flight step (fun _ _ _ at_ => ih at_) sp n rec h

/-- What sending an untracked packet does to the table: no row is added
(rows can only disappear, when the client's first Handshake packet discards
the Initial space, RFC 9001 section 4.9.1) and no bytes in flight are added. -/
theorem untracked_send {sp : Space} {n b : Nat} {hdr : Header} {fr : List Frame}
    (h : Step s (.send sp n b hdr fr) out t) (untracked : Tracked s fr = false) :
    (∀ space k rec, t.sent space k = some rec → s.sent space k = some rec) ∧
      t.inFlight ≤ s.inFlight := by
  cases h with
  | send =>
    refine ⟨fun space k rec at_ => ?_, record_untracked_flight _ _ _ _ _ _ untracked⟩
    rcases record_send_row _ _ _ _ _ _ _ _ _ at_ with old | ⟨tracked, _⟩
    · exact old
    · rw [untracked] at tracked
      cases tracked
  | exhaust => exact ⟨fun _ _ _ at_ => at_, Nat.le_refl _⟩
  | keysExhausted => exact ⟨fun _ _ _ at_ => at_, Nat.le_refl _⟩

/-- RFC 9002 section 7: an ACK-only packet gets no row and adds no bytes in
flight. -/
theorem ack_only_untracked {sp : Space} {n b : Nat} {hdr : Header} {fr : List Frame}
    (h : Step s (.send sp n b hdr fr) out t) (pure : CountsInFlight fr = false) :
    (∀ space k rec, t.sent space k = some rec → s.sent space k = some rec) ∧
      t.inFlight ≤ s.inFlight :=
  untracked_send h (by simp [Tracked, pure])

/-- RFC 9000 section 10.2.1: a close packet sent while closing or draining gets
no row and adds no bytes in flight. -/
theorem close_untracked {sp : Space} {n b : Nat} {hdr : Header} {fr : List Frame}
    (h : Step s (.send sp n b hdr fr) out t) (retiring : Retiring s.phase) :
    (∀ space k rec, t.sent space k = some rec → s.sent space k = some rec) ∧
      t.inFlight ≤ s.inFlight := by
  have notLive : ¬ Live s.phase := by
    unfold Live
    unfold Retiring at retiring
    rcases retiring with e | e <;> rw [e] <;> simp
  exact untracked_send h (by simp [Tracked, notLive])

#print axioms sent_in_flight
#print axioms ack_only_untracked
#print axioms close_untracked

end QuicConnSpec
