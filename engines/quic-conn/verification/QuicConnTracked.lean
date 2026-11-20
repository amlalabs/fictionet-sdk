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

/-- The row `recordSend` adds for a tracked packet. -/
theorem record_send_new (s : Machine) (sp : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) (tracked : Tracked s frames = true) :
    (recordSend s sp number bytes header frames).sent sp number =
      some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩ := by
  simp only [recordSend, tracked, ↓reduceIte]
  split
  · rename_i client
    have ne : sp ≠ .initial := by rw [client.2]; decide
    simp [QuicConnSpec.discard, setAt_other _ _ _ _ ne, setAt_same]
  · simp [setAt_same]

/-- An outstanding row after a step was the same outstanding row before, or is
the new row of a tracked packet the step sends. -/
theorem step_held {k : Space × Nat} {rec : Sent} (h : Step s ev out t)
    (at_ : t.sent k.1 k.2 = some rec) (unacked : rec.acknowledged = false)
    (unlost : rec.lost = false) :
    s.sent k.1 k.2 = some rec ∨
      ∃ bytes header frames, ev = .send k.1 k.2 bytes header frames ∧
        Tracked s frames = true ∧ rec.frames = frames := by
  rcases step_sent h k.1 k.2 with same | gone | rfl | rfl | ⟨⟨bytes, header, frames, rfl⟩, -⟩
  · exact .inl (same ▸ at_)
  · rw [gone] at at_; cases at_
  · cases h with
    | acked =>
      rw [acknowledge_sent] at at_
      simp only [setAt_same, Option.some.injEq] at at_
      subst at_
      simp at unacked
  · cases h with
    | lost =>
      rw [lose_sent] at at_
      simp only [setAt_same, Option.some.injEq] at at_
      subst at_
      simp at unlost
  · cases h with
    | send =>
      rcases record_send_row _ _ _ _ _ _ _ _ _ at_ with old | ⟨tracked, frames⟩
      · exact .inl old
      · exact .inr ⟨bytes, header, _, rfl, tracked, frames⟩
    | exhaust => exact .inl at_
    | keysExhausted => exact .inl at_

/-- Room for an ack-eliciting packet, or an outstanding ack-eliciting packet. -/
def RoomOrEliciting (s : Machine) : Prop :=
  AtMost (SentHeld s) (s.config.sentLimit - 1) ∨
    ∃ (k : Space × Nat) (rec : Sent), s.sent k.1 k.2 = some rec ∧ rec.acknowledged = false ∧ rec.lost = false ∧
      rec.frames.any Eliciting = true

theorem step_room_or_eliciting (r : Reachable s) (h : Step s ev out t)
    (inv : RoomOrEliciting s) : RoomOrEliciting t := by
  have config := step_config h
  have all := reachable_sent_held r
  have two : 2 ≤ s.config.sentLimit :=
    (reachable_bounded r).receive.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold RoomOrEliciting
  rw [config]
  by_cases fresh : ∃ (k : Space × Nat) (rec : Sent), t.sent k.1 k.2 = some rec ∧ rec.acknowledged = false ∧
      rec.lost = false ∧ s.sent k.1 k.2 ≠ some rec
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
    · exact .inr ⟨k, rec, at_, unacked, unlost, recFrames ▸ probe.1⟩
    · left
      simp only [probe, ↓reduceIte] at room
      have more := AtMost.insert (x := k) (Q := SentHeld t) (fun x ⟨rx, atx, ax, lx⟩ => by
        rcases step_held h atx ax lx with old | ⟨_, _, _, e, _, _⟩
        · exact .inl ⟨rx, old, ax, lx⟩
        · simp only [Event.send.injEq] at e
          exact .inr (Prod.ext e.1.symm e.2.1.symm)) room
      exact AtMost.le (by omega) more
  · -- No new outstanding row: every outstanding row was there before, unchanged.
    have back : ∀ (x : Space × Nat) (rx : Sent), t.sent x.1 x.2 = some rx → rx.acknowledged = false → rx.lost = false →
        s.sent x.1 x.2 = some rx := fun x rx atx ax lx => by
      exact Classical.byContradiction fun notOld =>
        fresh ⟨x, rx, atx, ax, lx, notOld⟩
    rcases inv with room | ⟨k, rec, at_, unacked, unlost, eliciting⟩
    · exact .inl (AtMost.mono (fun x ⟨rx, atx, ax, lx⟩ => ⟨rx, back x rx atx ax lx, ax, lx⟩) room)
    · by_cases kept : SentHeld t k
      · obtain ⟨rk, atk, ak, lk⟩ := kept
        have := back k rk atk ak lk
        rw [at_] at this
        cases this
        exact .inr ⟨k, rec, atk, unacked, unlost, eliciting⟩
      · exact .inl (AtMost.remove all ⟨rec, at_, unacked, unlost⟩ (fun x ⟨rx, atx, ax, lx⟩ =>
          ⟨⟨rx, back x rx atx ax lx, ax, lx⟩, fun e => kept (e ▸ ⟨rx, atx, ax, lx⟩)⟩))

/-- RFC 9002 sections 2 and 6.2: in every reachable state there is room for an
ack-eliciting packet, or an ack-eliciting packet is outstanding, so a PTO is
armed. ACK-only packets, which take no row, cannot fill the table. -/
theorem room_or_eliciting (r : Reachable s) :
    AtMost (SentHeld s) (s.config.sentLimit - 1) ∨
      ∃ (k : Space × Nat) (rec : Sent), s.sent k.1 k.2 = some rec ∧ rec.acknowledged = false ∧ rec.lost = false ∧
        rec.frames.any Eliciting = true := by
  induction r with
  | start => exact .inl (AtMost.le (Nat.zero_le _) (AtMost.none (fun k ⟨_, at_, _⟩ => by
      simp [initial] at at_)))
  | step reach step ih => exact step_room_or_eliciting reach step ih

/-- An ACK-only send does not read the sent table: the same send is a step from
any state that differs only in its table, provided the client's first-Initial
condition (`Step.send`'s `firstCrypto`, the one premise that reads the table)
is the same in both, and the datagram it leaves is ready to flush. A send that
leaves its datagram to a later coalesced packet (`Step.send`'s `padded`, RFC
9000 section 14.1) depends on that packet, which is tracked and so reads the
table. -/
theorem ack_send_ignores_table {sp : Space} {n b : Nat} {hdr : Header} {fr : List Frame}
    (h : Step s (.send sp n b hdr fr) out t) (pure : CountsInFlight fr = false)
    (table : Space → Nat → Option Sent)
    (firstSame : s.role = .client → sp = .initial →
      ((∀ k, table .initial k = none) ↔ (∀ k, s.sent .initial k = none)))
    (ready : FlushOk (recordSend { s with sent := table } sp n b hdr fr)) :
    ∃ out' t', Step { s with sent := table } (.send sp n b hdr fr) out' t' := by
  match h with
  | .send ok _ =>
    exact ⟨_, _, .send
      { sending := ok.sending, keys := ok.keys, reserve := ok.reserve, skip := ok.skip,
        applicationReady := ok.applicationReady, fresh := ok.fresh, usable := ok.usable,
        nonempty := ok.nonempty, version := ok.version, negotiated := ok.negotiated,
        framesValid := ok.framesValid, encoded := ok.encoded, oldLevel := ok.oldLevel,
        headerOk := ok.headerOk, path := ok.path, preferredId := ok.preferredId,
        closingRate := ok.closingRate, noAckLoop := ok.noAckLoop, ackOnly := ok.ackOnly,
        ackPiggyback := ok.ackPiggyback, oneAck := ok.oneAck, closeContents := ok.closeContents,
        closeLevel := ok.closeLevel, pathUsable := ok.pathUsable, oneChallenge := ok.oneChallenge,
        challengeRate := ok.challengeRate, challengeRoom := ok.challengeRoom,
        room := fun _ inFlight => absurd inFlight (by simp [InFlight, pure]),
        responseCount := ok.responseCount, doneFirst := ok.doneFirst,
        firstCrypto := fun client initial none live =>
          ok.firstCrypto client initial ((firstSame client initial).mp none) live,
        lastShort := ok.lastShort, onePerLevel := ok.onePerLevel, sameId := ok.sameId,
        packetSize := ok.packetSize, resetCover := ok.resetCover, permit := ok.permit,
        paced := fun _ inFlight => absurd inFlight (by simp [InFlight, pure]) }
      (.inl ready)⟩
  | .exhaust live exhausted => exact ⟨_, _, .exhaust live exhausted⟩
  | .keysExhausted retained spent => exact ⟨_, _, .keysExhausted retained spent⟩

#print axioms sent_in_flight
#print axioms ack_only_untracked
#print axioms close_untracked
#print axioms room_or_eliciting
#print axioms ack_send_ignores_table

end QuicConnSpec
