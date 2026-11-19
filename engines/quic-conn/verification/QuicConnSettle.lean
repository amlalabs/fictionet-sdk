import QuicConnTimed

/-!
# QUIC connection: an outstanding packet settles by a closed bound

`packet_settles_by` (RFC 9002 sections 6.1, 6.2.1 and 6.2.4; Appendix A.8).
Under `Urgent`, `Punctual`, the path's count `AcksOneOf` and the recovery
periods bounded by `base`, an outstanding ack-eliciting packet has its verdict
(or its space or the connection is gone) once the clock is past
`record.time + (SettleSpan age base c k).1 + delay + base`, unless a PTO or an
owed probe is stuck or the amplification limit holds the server's timer.

One hypothesis comes from RFC 9002 Appendix A.8 (SetLossDetectionTimer): a
loss time in any space replaces the PTO. So the theorem asks that no other
space holds a packet over the window (`others`). Without it a peer that
acknowledges every other packet of a second space keeps the loss timer set at
every clock advance, and the PTO of this packet's space never fires.

How the bound arises. Between two ack-eliciting sends of the space the last
send time `L` is fixed (`step_last_eliciting`). At each clock advance the clock
moves to at most `L + base * 2 ^ ptoCount`, or to the end of a time-threshold
wait on an older packet, which is over `base` after `start`
(`advance_bound`). The backoff grows only at an expired PTO
(`step_backoff`): by a probe, after which the next clock advance leaves the
probe owed and is `Stuck` (`step_space_kept`), or by a PTO loss, which frees a
row that no send but an ack-eliciting one of this space can fill again
(`step_room_kept`), so the table is never full again in the interval. Several
probes can fall at one clock value (RTT samples from the peer at that value
can shorten the period; a client keeps its backoff on Initial
acknowledgments, RFC 9002 section 6.2.1), so the backoff after the probes is
bounded by the elapsed time (`due_backoff`: `L + 2 ^ ptoCount ≤ now` at every
expiry), not by a count of expiries. `SettleSpan` carries these bounds from
one interval to the next.
-/

namespace QuicConnSpec

open QuicSpec

/-! ## The PTO period -/

/-- RFC 9002 section 6.2.1: the backed-off period is the period without
backoff doubled `count` times. -/
theorem pto_period_pow (rtt : Rtt) (space : Space) (confirmed : Bool) (mad count : Nat) :
    PtoPeriod rtt space confirmed mad count = PtoPeriod rtt space confirmed mad 0 * 2 ^ count := by
  induction count with
  | zero => simp
  | succ n ih => rw [pto_backoff, ih, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]

/-- RFC 9002 section 6.2.1: the period is at least the 1 ms granularity. -/
theorem pto_period_pos (rtt : Rtt) (space : Space) (confirmed : Bool) (mad : Nat) :
    1 ≤ PtoPeriod rtt space confirmed mad 0 := by
  have g : 1 ≤ max (4 * rtt.variance) rttConfig.granularity :=
    Nat.le_trans (by decide) (Nat.le_max_right _ _)
  simp only [PtoPeriod, RttSpec.Quic.pto, Rtt.shared, Nat.pow_zero, Nat.mul_one]
  exact Nat.le_trans g (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

/-! ## A space that keeps a row: its discard flag and its owed probe -/

/-- The discard flag of `sp` is kept, and so is a probe owed in `sp`. -/
def SpaceKept (s t : Machine) (sp : Space) : Prop :=
  t.discarded sp = s.discarded sp ∧ (s.probeOwed = some sp → t.probeOwed = some sp)

theorem SpaceKept.trans {a b c : Machine} {sp : Space} (ab : SpaceKept a b sp)
    (bc : SpaceKept b c sp) : SpaceKept a c sp :=
  ⟨bc.1.trans ab.1, fun o => bc.2 (ab.2 o)⟩

/-- A row left after `discard` is in another space, which keeps its flag and its
owed probe. -/
theorem discard_space_kept {x : Machine} {y sp : Space} {n : Nat} {r : Sent}
    (row : (discard x y).sent sp n = some r) :
    SpaceKept x (discard x y) sp ∧ x.sent sp n = some r := by
  have ne : sp ≠ y := by
    rintro rfl
    simp [discard] at row
  refine ⟨⟨by simp [discard, setAt_other _ _ _ _ ne], fun o => by simp [discard, o, ne]⟩, ?_⟩
  simpa [discard, setAt_other _ _ _ _ ne] using row

theorem frame_space_kept {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) {sp : Space} {n : Nat} {r : Sent} (row : t.sent sp n = some r) :
    SpaceKept s t sp ∧ s.sent sp n = some r := by
  cases h
  case ackConfirms =>
    obtain ⟨k, row'⟩ := discard_space_kept row
    exact ⟨⟨k.1, k.2⟩, row'⟩
  case handshakeDone =>
    obtain ⟨k, row'⟩ := discard_space_kept row
    exact ⟨⟨k.1, k.2⟩, row'⟩
  all_goals exact ⟨⟨rfl, id⟩, row⟩

theorem frames_space_kept {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) {sp : Space} {n : Nat} {r : Sent}
    (row : t.sent sp n = some r) : SpaceKept s t sp ∧ s.sent sp n = some r := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact ⟨⟨rfl, id⟩, row⟩
  | stop => cases result; exact ⟨⟨rfl, id⟩, row⟩
  | cons _ frame _ ih =>
      cases result
      obtain ⟨k2, row2⟩ := ih row rfl
      obtain ⟨k1, row1⟩ := frame_space_kept frame row2
      exact ⟨k1.trans k2, row1⟩
  | later => cases result
  | fail => cases result

theorem apply_generation_space_kept (s : Machine) (p : Packet) (sp : Space) :
    SpaceKept s (applyGeneration s p) sp := by
  unfold applyGeneration
  split
  · exact ⟨rfl, id⟩
  · split <;> exact ⟨rfl, id⟩

theorem receive_space_kept {s target : Machine} {p : Packet} {out : List Effect}
    {validates migrate : Bool} (frames : Frames (applyGeneration s p) p p.frames (.ok out target))
    {sp : Space} {n : Nat} {r : Sent}
    (row : (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates) p migrate)).sent sp n = some r) :
    SpaceKept s (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p validates) .initial
       else recordReceive target p validates) p migrate)) sp := by
  have k0 := apply_generation_space_kept s p sp
  have row' : (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p validates) .initial
      else recordReceive target p validates).sent sp n = some r := row
  show SpaceKept s (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p validates) .initial
      else recordReceive target p validates) sp
  by_cases c : s.role = .server ∧ p.space = .handshake
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c)] at row' ⊢
    obtain ⟨k1, row1⟩ := discard_space_kept row'
    obtain ⟨kf, -⟩ := frames_space_kept frames (show target.sent sp n = some r from row1)
    exact (k0.trans kf).trans (SpaceKept.trans ⟨rfl, id⟩ k1)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at row' ⊢
    obtain ⟨kf, -⟩ := frames_space_kept frames (show target.sent sp n = some r from row')
    exact (k0.trans kf).trans ⟨rfl, id⟩

/-- `recordSend` keeps the flag of a space with a row after it, and its owed
probe unless the packet is an ack-eliciting one of that space. -/
theorem record_send_space_kept {s : Machine} {space : Space} {number bytes : Nat}
    {header : Header} {frames : List Frame} {sp : Space} {n : Nat} {r : Sent}
    (row : (recordSend s space number bytes header frames).sent sp n = some r) :
    (recordSend s space number bytes header frames).discarded sp = s.discarded sp ∧
    (s.probeOwed = some sp → (recordSend s space number bytes header frames).probeOwed = some sp ∨
      (sp = space ∧ frames.any Eliciting = true)) := by
  have base := send_frames_watched header.address s frames
  simp only [Watched, Prod.mk.injEq] at base
  obtain ⟨-, -, -, disc, -, probe⟩ := base
  have owed : s.probeOwed = some sp →
      (if s.probeOwed = some space ∧ frames.any Eliciting = true then none else s.probeOwed) = some sp ∨
        (sp = space ∧ frames.any Eliciting = true) := by
    intro o
    by_cases e : sp = space ∧ frames.any Eliciting = true
    · exact .inr e
    · left
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [o]; simpa using e))]
      exact o
  by_cases c : s.role = .client ∧ space = .handshake
  · simp only [recordSend] at row ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true c)] at row ⊢
    obtain ⟨k, -⟩ := discard_space_kept row
    refine ⟨k.1.trans (by rw [← disc]), fun o => ?_⟩
    rcases owed o with q | q
    · exact .inl (k.2 q)
    · exact .inr q
  · simp only [recordSend]
    rw [ite_eq_right_of_eq_false _ _ (eq_false c)]
    exact ⟨by rw [← disc], owed⟩

/-- What a step does to a space that has a row after it: the discard flag is
kept, and an owed probe of the space stays owed unless the step sends an
ack-eliciting packet of the space, owes a new probe, or is an accepted Retry,
which resets loss recovery and the backoff (RFC 9002 section 6.3). -/
theorem step_space_kept {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    {sp : Space} {n : Nat} {r : Sent} (row : t.sent sp n = some r) :
    t.discarded sp = s.discarded sp ∧
    (s.probeOwed = some sp → t.probeOwed = some sp ∨
      (∃ number bytes header frames, ev = .send sp number bytes header frames ∧
        frames.any Eliciting = true) ∨
      (∃ other, ev = .probe other ∧ t.probeOwed = some other ∧ PtoDue s other) ∨
      ∃ peer token, ev = .retry peer token ∧ t.probeOwed = none ∧ t.ptoCount = 0) := by
  cases h
  case receive frames _ _ =>
    have k := receive_space_kept frames row
    exact ⟨k.1, fun o => .inl (k.2 o)⟩
  case send =>
    obtain ⟨d, p⟩ := record_send_space_kept (show (recordSend _ _ _ _ _ _).sent sp n = some r from row)
    refine ⟨d, fun o => ?_⟩
    rcases p o with q | ⟨rfl, el⟩
    · exact .inl q
    · exact .inr (.inl ⟨_, _, _, _, rfl, el⟩)
  case acked =>
    have w : ∀ x sp' fs, (acknowledge x sp' fs).discarded = x.discarded ∧
        (acknowledge x sp' fs).probeOwed = x.probeOwed := fun x sp' fs =>
      ⟨congrArg (fun w => w.2.2.2.1) (acknowledge_watched x sp' fs),
        congrArg (fun w => w.2.2.2.2.2) (acknowledge_watched x sp' fs)⟩
    refine ⟨?_, fun o => .inl ?_⟩
    · rw [(w _ _ _).1]
    · rw [(w _ _ _).2]; exact o
  case lost =>
    have w : ∀ x r', (lose x r').discarded = x.discarded ∧ (lose x r').probeOwed = x.probeOwed :=
      fun x r' => ⟨congrArg (fun w => w.2.2.2.1) (lose_watched x r'),
        congrArg (fun w => w.2.2.2.2.2) (lose_watched x r')⟩
    refine ⟨?_, fun o => .inl ?_⟩
    · rw [(w _ _).1]
    · rw [(w _ _).2]; exact o
  case probe => exact ⟨rfl, fun _ => .inr (.inr (.inl ⟨_, rfl, rfl, ‹PtoDue s _›⟩))⟩
  case retry => exact ⟨rfl, fun _ => .inr (.inr (.inr ⟨_, _, rfl, rfl, rfl⟩))⟩
  case completeServer =>
    obtain ⟨k, -⟩ := discard_space_kept row
    exact ⟨k.1, fun o => .inl (k.2 o)⟩
  all_goals exact ⟨rfl, fun o => .inl o⟩

/-! ## The phase after confirmation -/

theorem frame_confirmed_or_done {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) (c : ConfirmedOrDone s.phase) : ConfirmedOrDone t.phase := by
  obtain ⟨-, phase, -⟩ := frame_step_core h
  rcases phase with same | conf | dr
  · rw [same]; exact c
  · exact .inl conf
  · exact .inr (by rw [dr]; simp [Live])

theorem frames_confirmed_or_done {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) (c : ConfirmedOrDone s.phase) : ConfirmedOrDone t.phase := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact c
  | stop => cases result; exact c
  | cons _ frame _ ih =>
      cases result
      exact ih (frame_confirmed_or_done frame c) rfl
  | later => cases result
  | fail => cases result

/-- RFC 9001 section 4.1.2: a confirmed connection stays confirmed while it is
live. -/
theorem step_confirmed_or_done {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (c : ConfirmedOrDone s.phase) : ConfirmedOrDone t.phase := by
  cases h
  case receive frames _ _ =>
    have inner := frames_confirmed_or_done frames (by rw [apply_generation_phase]; exact c)
    simp only [creditNew, observePath]
    split <;> exact inner
  case send =>
    show ConfirmedOrDone (recordSend _ _ _ _ _ _).phase
    rw [record_send_phase]; exact c
  case acked =>
    show ConfirmedOrDone (acknowledge _ _ _).phase
    rw [acknowledge_phase]; exact c
  case lost =>
    show ConfirmedOrDone (lose _ _).phase
    rw [lose_phase]; exact c
  case completeServer => exact .inl rfl
  case completeClient =>
    exfalso
    rcases c with c | c <;> simp_all [Live]
  all_goals first
    | exact c
    | (right; simp [Live, closing, draining, silence]; done)
    | exact .inl rfl

/-! ## The PTO backoff grows only at an expired PTO -/

theorem acknowledge_backoff (x : Machine) (sp : Space) (fs : List Frame) :
    (acknowledge x sp fs).ptoCount = x.ptoCount := by
  unfold acknowledge
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons, ih]; cases f <;> rfl

theorem lose_backoff (x : Machine) (record : Sent) : (lose x record).ptoCount = x.ptoCount := by
  unfold lose
  generalize record.frames = fs
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons, ih]; cases f <;> rfl

theorem discard_backoff_le (x : Machine) (sp : Space) : (discard x sp).ptoCount ≤ x.ptoCount := by
  simp only [discard]
  split <;> omega

theorem apply_generation_backoff (s : Machine) (p : Packet) :
    (applyGeneration s p).ptoCount = s.ptoCount := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem ack_recovery_count {s : Machine} {space : Space} {ranges : List (Nat × Nat)}
    {delay : Nat} {rtt : Rtt} {count armed : Nat}
    (h : AckRecovery s space ranges delay rtt count armed) : count ≤ s.ptoCount := by
  rcases h.2 with ⟨_, _, ⟨_, c⟩ | ⟨_, c⟩⟩ | ⟨_, _, c⟩ <;> omega

theorem frame_backoff {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : t.ptoCount ≤ s.ptoCount := by
  cases h
  case ack => exact ack_recovery_count ‹AckRecovery _ _ _ _ _ _ _›
  case ackConfirms =>
    exact Nat.le_trans (discard_backoff_le _ _) (ack_recovery_count ‹AckRecovery _ _ _ _ _ _ _›)
  case handshakeDone => exact discard_backoff_le _ _
  all_goals exact Nat.le_refl _

theorem frames_backoff {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : t.ptoCount ≤ s.ptoCount := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact Nat.le_refl _
  | stop => cases result; exact Nat.le_refl _
  | cons _ frame _ ih =>
      cases result
      exact Nat.le_trans (ih rfl) (frame_backoff frame)
  | later => cases result
  | fail => cases result

theorem record_send_backoff_le (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : (recordSend s space number bytes header frames).ptoCount ≤ s.ptoCount := by
  have fb := send_frames_backoff header.address s frames
  simp only [recordSend]
  split
  · exact Nat.le_trans (discard_backoff_le _ _) (Nat.le_of_eq fb.1)
  · exact Nat.le_of_eq fb.1

/-- RFC 9002 sections 6.2.1 and 6.2.4: the backoff grows only at an expired PTO,
by `Step.probe` or by a PTO loss; every other step keeps it or resets it. -/
theorem step_backoff {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t) :
    t.ptoCount ≤ s.ptoCount ∨
    (∃ sp, ev = .probe sp ∧ PtoDue s sp ∧ t.ptoCount = s.ptoCount + 1 ∧ t.probeOwed = some sp) ∨
    (∃ sp n rec, ev = .lost sp n ∧ s.sent sp n = some rec ∧ PtoLoss s sp n rec ∧
      t.ptoCount = s.ptoCount + 1) := by
  cases h
  case receive frames _ _ =>
    left
    have inner := frames_backoff frames
    rw [apply_generation_backoff] at inner
    simp only [creditNew, observePath]
    split
    · exact Nat.le_trans (discard_backoff_le _ _) inner
    · exact inner
  case send => exact .inl (record_send_backoff_le _ _ _ _ _ _)
  case acked => exact .inl (Nat.le_of_eq (acknowledge_backoff _ _ _))
  case lost =>
    rcases ‹LossCause _ _ _ _ _› with ⟨_, c⟩ | ⟨loss, c⟩
    · exact .inl (by rw [lose_backoff]; exact Nat.le_of_eq c)
    · exact .inr (.inr ⟨_, _, _, rfl, ‹_›, loss, by rw [lose_backoff]; exact c⟩)
  case probe => exact .inr (.inl ⟨_, rfl, ‹PtoDue s _›, rfl, rfl⟩)
  case completeServer => exact .inl (discard_backoff_le _ _)
  all_goals first
    | exact .inl (Nat.le_refl _)
    | exact .inl (Nat.zero_le _)

/-- A loss takes its row out of the held rows. -/
theorem lost_unheld {s t : Machine} {sp : Space} {n : Nat} {out : List Effect}
    (h : Step s (.lost sp n) out t) {x : Space × Nat} (held : SentHeld t x) :
    SentHeld s x ∧ x ≠ (sp, n) := by
  obtain ⟨rx, atx, ax, lx⟩ := held
  rcases step_held h atx ax lx with old | ⟨_, _, _, e, _, _⟩
  · refine ⟨⟨rx, old, ax, lx⟩, fun same => ?_⟩
    subst same
    cases h with
    | lost =>
      rw [Liveness.lose_sent] at atx
      simp only [setAt_same, Option.some.injEq] at atx
      subst atx
      simp at lx
  · cases e

/-! ## Room after a PTO loss -/

/-- RFC 9002 section 6.2.4 and `Step.send`'s `room`: a table with a free row
keeps one, unless the step sends an ack-eliciting packet, the only kind that
may take the last row. -/
theorem step_room_kept {s t : Machine} {ev : Event} {out : List Effect} (r : Reachable s)
    (h : Step s ev out t) (room : AtMost (SentHeld s) (s.config.sentLimit - 1)) :
    AtMost (SentHeld t) (t.config.sentLimit - 1) ∨
      ∃ sp n bytes header frames, ev = .send sp n bytes header frames ∧
        frames.any Eliciting = true ∧ SentHeld t (sp, n) := by
  classical
  have two : 2 ≤ s.config.sentLimit :=
    (reachable_bounded r).receive.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [step_config h]
  by_cases fresh : ∃ (k : Space × Nat) (rec : Sent), t.sent k.1 k.2 = some rec ∧
      rec.acknowledged = false ∧ rec.lost = false ∧ s.sent k.1 k.2 ≠ some rec
  · obtain ⟨k, rec, at_, unacked, unlost, notOld⟩ := fresh
    obtain ⟨bytes, header, frames, rfl, tracked, -⟩ :=
      (step_held h at_ unacked unlost).resolve_left notOld
    by_cases el : frames.any Eliciting = true
    · exact .inr ⟨k.1, k.2, bytes, header, frames, rfl, el, rec, at_, unacked, unlost⟩
    have both := tracked
    simp only [Tracked, Bool.and_eq_true, decide_eq_true_eq] at both
    have room2 : AtMost (SentHeld s) (s.config.sentLimit -
        (if frames.any Eliciting = true ∧ s.probeOwed = some k.1 then 1 else 2)) := by
      match h with
      | .send (room := room) .. => exact room both.1 both.2
      | .exhaust .. => exact absurd at_ notOld
      | .keysExhausted .. => exact absurd at_ notOld
    simp [el] at room2
    left
    have more := AtMost.insert (x := k) (Q := SentHeld t) (fun x ⟨rx, atx, ax, lx⟩ => by
      rcases step_held h atx ax lx with old | ⟨_, _, _, e, _, _⟩
      · exact .inl ⟨rx, old, ax, lx⟩
      · simp only [Event.send.injEq] at e
        exact .inr (Prod.ext e.1.symm e.2.1.symm)) room2
    exact AtMost.le (by omega) more
  · left
    have back : ∀ (x : Space × Nat) (rx : Sent), t.sent x.1 x.2 = some rx →
        rx.acknowledged = false → rx.lost = false → s.sent x.1 x.2 = some rx :=
      fun x rx atx ax lx => Classical.byContradiction fun notOld => fresh ⟨x, rx, atx, ax, lx, notOld⟩
    exact AtMost.mono (fun x ⟨rx, atx, ax, lx⟩ => ⟨rx, back x rx atx ax lx, ax, lx⟩) room

/-! ## The PTO of the packet's space -/

/-- With no other space holding a packet, every PTO time is the packet's
space's, from its last ack-eliciting send (RFC 9002 Appendix A.8). -/
theorem pto_at_space {s : Machine} {space : Space} {number : Nat} {record : Sent}
    (row : s.sent space number = some record) (ua : record.acknowledged = false)
    (ul : record.lost = false) (el : record.frames.any Eliciting = true)
    (kept : s.discarded space = false) (conf : space = .application → s.phase = .confirmed)
    (others : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld s (sp, n)) {sp : Space} {d : Nat}
    (at_ : PtoAt s sp d) :
    sp = space ∧ ∃ last, s.lastEliciting space = some last ∧
      d = last + PtoPeriod s.rtt space (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount := by
  obtain ⟨-, -, -, branch⟩ := at_
  rcases branch with ⟨elig, last, hl, hd⟩ | ⟨-, none_, -, -⟩
  · obtain ⟨n, rec, e, ua', ul', -⟩ := elig.2.1
    have same : sp = space := Classical.byContradiction fun ne => others sp ne n ⟨rec, e, ua', ul'⟩
    subst same
    exact ⟨rfl, last, hl, hd⟩
  · exact absurd ⟨kept, ⟨number, record, row, ua, ul, el⟩, conf⟩ (none_ space)

/-- RFC 9002 section 6.2.1: at an expired PTO the backoff is small against the
time since the last ack-eliciting send: `last + 2 ^ ptoCount ≤ now`. -/
theorem due_backoff {s : Machine} {space : Space} {number : Nat} {record : Sent}
    (row : s.sent space number = some record) (ua : record.acknowledged = false)
    (ul : record.lost = false) (el : record.frames.any Eliciting = true)
    (kept : s.discarded space = false) (conf : space = .application → s.phase = .confirmed)
    (others : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld s (sp, n)) {sp : Space} (due : PtoDue s sp) :
    sp = space ∧ ∃ last, s.lastEliciting space = some last ∧ last + 2 ^ s.ptoCount ≤ s.now := by
  obtain ⟨d, at_, le, -⟩ := due
  obtain ⟨same, last, hl, hd⟩ := pto_at_space row ua ul el kept conf others at_
  refine ⟨same, last, hl, ?_⟩
  have pos := Nat.mul_le_mul_right (2 ^ s.ptoCount)
    (pto_period_pos s.rtt space (decide (s.phase = .confirmed)) (peerMaxAckDelay s))
  rw [Nat.one_mul, ← pto_period_pow] at pos
  omega

/-- At a live clock advance the clock moves to at most the end of an older
packet's time-threshold wait (over `base` after `start`) or the space's PTO
time `L + base * 2 ^ ptoCount`, unless the server's timer is held by the
amplification limit or an expired PTO is stuck. -/
theorem advance_bound (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start j base number c : Nat} {space : Space} {record : Sent}
    (periods : PeriodsWithin tr space start base) (sj : start ≤ j) (adv : Advances tr j)
    (ev : tr.event j = .clock c) (live : Live (tr.state j).phase)
    (row : (tr.state j).sent space number = some record) (ua : record.acknowledged = false)
    (ul : record.lost = false) (el : record.frames.any Eliciting = true)
    (kept : (tr.state j).discarded space = false)
    (conf : space = .application → (tr.state j).phase = .confirmed)
    (others : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n))
    (below : number < (tr.state start).next space)
    (noneAbove : ∀ l, number < l → (tr.state j).peerAcked space l = false)
    {L : Nat} (last : (tr.state j).lastEliciting space = some L) :
    AmplificationBlocked (tr.state j) ∨ (∃ sp, Stuck tr j (.pto sp)) ∨
      c ≤ max ((tr.state start).now + base) (L + base * 2 ^ (tr.state j).ptoCount) := by
  have jlt := adv.1
  by_cases blocked : AmplificationBlocked (tr.state j)
  · exact .inl blocked
  have bounds := periods j sj (Nat.le_of_lt jlt)
  by_cases lp : LossPending (tr.state j)
  · obtain ⟨sp, n, r, l, -, rowN, uaN, ulN, fl, pa, lt, acked⟩ := lp
    have spEq : sp = space := Classical.byContradiction fun ne => others sp ne n ⟨r, rowN, uaN, ulN⟩
    subst spEq
    have nb : n < number := by
      refine Nat.lt_of_not_le fun ge => ?_
      rw [noneAbove l (by omega)] at acked
      cases acked
    have rowStart := rows_kept tr sj (Nat.le_of_lt jlt) rowN uaN ulN (by omega)
    have time := (timer_past (tr.reachable (show start ≤ tr.steps by omega))).2 sp n r rowStart
    have wake : WakeAt (tr.state j) (r.time + LossDelay (tr.state j).rtt) :=
      .lossTime rowN uaN ulN fl pa lt acked
    right; right
    by_cases early : (tr.state j).now < r.time + LossDelay (tr.state j).rtt
    · have := punctual j c jlt ev _ wake early
      have := bounds.2
      exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
    · have due : Due (tr.state j) (.loss sp n) :=
        ⟨live, r, rowN, uaN, ulN, fl, pa, l, lt, acked, .inr (by omega)⟩
      exact absurd (loss_enabled due) (urgent j adv (.loss sp n) trivial due)
  have armed : PtoAt (tr.state j) space (L + PtoPeriod (tr.state j).rtt space
      (decide ((tr.state j).phase = .confirmed)) (peerMaxAckDelay (tr.state j)) (tr.state j).ptoCount) :=
    ⟨live, blocked, lp, .inl ⟨⟨kept, ⟨number, record, row, ua, ul, el⟩, conf⟩, L, last, rfl⟩⟩
  rcases advance_within_pto tr urgent punctual adv ev armed with le | stuck
  · right; right
    have scale := Nat.mul_le_mul_right (2 ^ (tr.state j).ptoCount) bounds.1
    rw [← pto_period_pow] at scale
    exact Nat.le_trans le (Nat.le_trans (by omega) (Nat.le_max_right _ _))
  · exact .inr (.inl stuck)

#print axioms step_space_kept
#print axioms step_confirmed_or_done
#print axioms step_backoff
#print axioms step_room_kept
#print axioms due_backoff
#print axioms advance_bound

/-! ## The closed bound -/

/-- The bounds `packet_settles_by` carries from one interval between two
ack-eliciting sends of the space to the next, as offsets from the packet's
send time. After `i` sends, the space's last ack-eliciting send is at most
`(SettleSpan age base c i).1` after the packet, and `2 ^ ptoCount` is at most
`(SettleSpan age base c i).2` when the interval begins. `age` is how long
before `start` the packet was sent, `c` the backoff at `start`. -/
def SettleSpan (age base c : Nat) : Nat → Nat × Nat
  | 0 => (age, 2 ^ c)
  | i + 1 =>
      let p := SettleSpan age base c i
      let reach := max (age + base) (p.1 + base * (2 * p.2))
      (reach, 2 * max p.2 reach)

/-- The backoff bound of every interval is at least one. -/
theorem settle_span_pos (age base c : Nat) : ∀ i, 1 ≤ (SettleSpan age base c i).2
  | 0 => Nat.one_le_two_pow
  | i + 1 => by
      have := settle_span_pos age base c i
      have := Nat.le_max_left (SettleSpan age base c i).2
        (max (age + base) ((SettleSpan age base c i).1 + base * (2 * (SettleSpan age base c i).2)))
      simp only [SettleSpan]
      omega

/-- How far past the packet's send time the clock gets in interval `i`: the
end of an older packet's time-threshold wait, or the PTO time after at most
one PTO loss. -/
def SettleReach (age base c i : Nat) : Nat :=
  max (age + base) ((SettleSpan age base c i).1 + base * (2 * (SettleSpan age base c i).2))

theorem settle_span_succ (age base c i : Nat) :
    SettleSpan age base c (i + 1) =
      (SettleReach age base c i, 2 * max (SettleSpan age base c i).2 (SettleReach age base c i)) := rfl

theorem span_le_reach (age base c i : Nat) : (SettleSpan age base c i).1 ≤ SettleReach age base c i :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)

theorem reach_le_succ (age base c i : Nat) :
    SettleReach age base c i ≤ SettleReach age base c (i + 1) := by
  have := span_le_reach age base c (i + 1)
  rw [settle_span_succ] at this
  exact this

theorem span_mono (age base c : Nat) {i j : Nat} (ij : i ≤ j) :
    (SettleSpan age base c i).1 ≤ (SettleSpan age base c j).1 := by
  induction ij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      refine Nat.le_trans ih ?_
      rw [settle_span_succ]
      exact span_le_reach _ _ _ _

theorem reach_le_span (age base c : Nat) {i k : Nat} (lt : i < k) :
    SettleReach age base c i ≤ (SettleSpan age base c k).1 := by
  have := span_mono age base c (show i + 1 ≤ k from lt)
  rw [settle_span_succ] at this
  exact this

theorem age_le_span (age base c k : Nat) : age ≤ (SettleSpan age base c k).1 :=
  span_mono age base c (Nat.zero_le k)

/-- What `packet_settles_by` tracks at step `j` after the ack-eliciting sends
`sends` of the space: the packet is outstanding on a live connection with
nothing above it acknowledged, and the last send time, the clock and the
backoff are within `SettleSpan`. The backoff is in one of three modes: as at
the interval's start; doubled once by a PTO loss, with a row free since; or
raised by probes, with the probe still owed. -/
structure Tracking (tr : Trace) (space : Space) (number : Nat) (record : Sent)
    (start age base c : Nat) (sends : List (Nat × Nat)) (j : Nat) : Prop where
  row : (tr.state j).sent space number = some record
  live : Live (tr.state j).phase
  kept : (tr.state j).discarded space = false
  conf : space = .application → (tr.state j).phase = .confirmed
  noneAbove : ∀ l, number < l → (tr.state j).peerAcked space l = false
  last : ∃ L, (tr.state j).lastEliciting space = some L ∧
    L ≤ record.time + (SettleSpan age base c sends.length).1
  now : (tr.state j).now ≤ record.time + SettleReach age base c sends.length
  backoff : (2 ^ (tr.state j).ptoCount ≤ (SettleSpan age base c sends.length).2 ∨
      2 ^ (tr.state j).ptoCount ≤ 2 * (SettleSpan age base c sends.length).2 ∧
        AtMost (SentHeld (tr.state j)) ((tr.state j).config.sentLimit - 1)) ∨
    ((tr.state j).probeOwed = some space ∧
      2 ^ (tr.state j).ptoCount ≤
        2 * max (SettleSpan age base c sends.length).2 (SettleReach age base c sends.length))
  ordered : sends.Pairwise (fun a b => a.1 < b.1)
  sent : ∀ p ∈ sends, start ≤ p.1 ∧ p.1 < j ∧ ElicitingAt tr space p.1 p.2 ∧
    (tr.state p.1).now ≤ record.time + (SettleSpan age base c sends.length).1

/-- What ends the tracking by step `j`: a step that resolves the packet, a
stuck PTO or probe, or the amplification limit; an acknowledgment above the
packet with the clock within `bound`; or `k` ack-eliciting sends of the space,
all within `bound`. -/
def SettleEscape (tr : Trace) (space : Space) (number : Nat) (record : Sent)
    (start j k bound : Nat) : Prop :=
  (∃ i, start ≤ i ∧ i < j ∧ (PacketResolved tr i space number ∨
    (∃ sp, Stuck tr i (.pto sp) ∨ Stuck tr i (.probe sp)) ∨ AmplificationBlocked (tr.state i))) ∨
  (∃ i later, start ≤ i ∧ i ≤ j ∧ (tr.state i).now ≤ bound ∧
    (tr.state i).sent space number = some record ∧ Live (tr.state i).phase ∧
    number < later ∧ (tr.state i).peerAcked space later = true) ∨
  (∃ sends : List (Nat × Nat), sends.length = k ∧ sends.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ p ∈ sends, start ≤ p.1 ∧ ElicitingAt tr space p.1 p.2 ∧ (tr.state p.1).now ≤ bound)

theorem SettleEscape.next {tr : Trace} {space : Space} {number : Nat} {record : Sent}
    {start j k bound : Nat} (e : SettleEscape tr space number record start j k bound) :
    SettleEscape tr space number record start (j + 1) k bound := by
  rcases e with ⟨i, si, ij, bad⟩ | ⟨i, later, si, ij, rest⟩ | sends
  · exact .inl ⟨i, si, by omega, bad⟩
  · exact .inr (.inl ⟨i, later, si, by omega, rest⟩)
  · exact .inr (.inr sends)

/-- A transmitted packet of a send that leaves the connection live. -/
theorem send_transmits {s t : Machine} {space : Space} {n bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect} (h : Step s (.send space n bytes header frames) out t)
    (live : Live t.phase) : Effect.transmit space n bytes header frames ∈ out := by
  cases h with
  | send => simp
  | exhaust => exact absurd live (by simp [Live, silence])
  | keysExhausted => exact absurd live (by simp [Live, silence])

/-- One step of the tracking: from `Tracking` at `j`, step `j` either ends it
(`SettleEscape`) or keeps it, with one more send when it is an ack-eliciting
send of the space. -/
theorem tracking_step (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start j k base c age number : Nat} {space : Space} {record : Sent}
    (periods : PeriodsWithin tr space start base) (sj : start ≤ j) (jlt : j < tr.steps)
    (othersJ : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n))
    (othersNext : ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state (j + 1)) (sp, n))
    (ua : record.acknowledged = false) (ul : record.lost = false)
    (el : record.frames.any Eliciting = true)
    (below : number < (tr.state start).next space)
    (startNow : (tr.state start).now = record.time + age)
    {sends : List (Nat × Nat)} (len : sends.length < k)
    (T : Tracking tr space number record start age base c sends j) :
    SettleEscape tr space number record start (j + 1) k (record.time + (SettleSpan age base c k).1) ∨
      ∃ sends' : List (Nat × Nat), sends'.length < k ∧
        Tracking tr space number record start age base c sends' (j + 1) := by
  classical
  have h := tr.step jlt
  have r := tr.reachable (Nat.le_of_lt jlt)
  have r' := tr.reachable (show j + 1 ≤ tr.steps by omega)
  have reachK : SettleReach age base c sends.length ≤ (SettleSpan age base c k).1 :=
    reach_le_span _ _ _ len
  by_cases bad : PacketResolved tr j space number ∨
      (∃ sp, Stuck tr j (.pto sp) ∨ Stuck tr j (.probe sp)) ∨ AmplificationBlocked (tr.state j)
  · exact .inl (.inl ⟨j, sj, Nat.lt_succ_self _, bad⟩)
  have notRes : ¬ PacketResolved tr j space number := fun x => bad (.inl x)
  have notPto : ∀ sp, ¬ Stuck tr j (.pto sp) := fun sp x => bad (.inr (.inl ⟨sp, .inl x⟩))
  have notProbe : ∀ sp, ¬ Stuck tr j (.probe sp) := fun sp x => bad (.inr (.inl ⟨sp, .inr x⟩))
  have notBlocked : ¬ AmplificationBlocked (tr.state j) := fun x => bad (.inr (.inr x))
  have row' : (tr.state (j + 1)).sent space number = some record := by
    rcases step_row r h T.row with same | gone | a | l
    · exact same
    · exact absurd (.inr (.inr (.inl gone))) notRes
    · exact absurd (.inl a) notRes
    · exact absurd (.inr (.inl l)) notRes
  have live' : Live (tr.state (j + 1)).phase :=
    Classical.byContradiction fun dead => notRes (.inr (.inr (.inr dead)))
  obtain ⟨discEq, probeKeep⟩ := step_space_kept h row'
  have kept' : (tr.state (j + 1)).discarded space = false := by rw [discEq]; exact T.kept
  have conf' : space = .application → (tr.state (j + 1)).phase = .confirmed := fun app => by
    rcases step_confirmed_or_done h (.inl (T.conf app)) with cf | dead
    · exact cf
    · exact absurd live' dead
  obtain ⟨L, hL, Lle⟩ := T.last
  have timeL : record.time ≤ L := by
    obtain ⟨L', hL', le', -⟩ := timer_armed r T.row ua ul el
    rw [hL] at hL'
    cases hL'
    exact le'
  -- The clock after the step stays within the interval's reach.
  have nowNext : (tr.state (j + 1)).now ≤ record.time + SettleReach age base c sends.length := by
    rcases step_now h with same | ⟨c', ev, tnow⟩
    · rw [same]; exact T.now
    rw [tnow]
    by_cases fwd : (tr.state j).now < c'
    case neg => rw [Nat.max_eq_left (by omega)]; exact T.now
    have adv : Advances tr j := ⟨jlt, c', ev, fwd⟩
    rcases T.backoff with modeA | ⟨owed, -⟩
    · rcases advance_bound tr urgent punctual periods sj adv ev T.live T.row ua ul el T.kept T.conf
          othersJ below T.noneAbove hL with blk | ⟨sp, st⟩ | le
      · exact absurd blk notBlocked
      · exact absurd st (notPto sp)
      · have two : 2 ^ (tr.state j).ptoCount ≤ 2 * (SettleSpan age base c sends.length).2 := by
          rcases modeA with a | ⟨a, -⟩ <;> omega
        have scale := Nat.mul_le_mul_left base two
        have hA : (tr.state start).now + base ≤ record.time + SettleReach age base c sends.length := by
          have := Nat.le_max_left (age + base)
            ((SettleSpan age base c sends.length).1 + base * (2 * (SettleSpan age base c sends.length).2))
          unfold SettleReach
          omega
        have hB : L + base * 2 ^ (tr.state j).ptoCount ≤
            record.time + SettleReach age base c sends.length := by
          have := Nat.le_max_right (age + base)
            ((SettleSpan age base c sends.length).1 + base * (2 * (SettleSpan age base c sends.length).2))
          unfold SettleReach
          omega
        exact Nat.max_le.mpr ⟨T.now, Nat.le_trans le (Nat.max_le.mpr ⟨hA, hB⟩)⟩
    · have due : Due (tr.state j) (.probe space) := ⟨T.live, owed⟩
      exact absurd ⟨adv, due, urgent j adv (.probe space) trivial due⟩ (notProbe space)
  have boundNext : (tr.state (j + 1)).now ≤ record.time + (SettleSpan age base c k).1 := by omega
  -- An acknowledgment above the packet ends the tracking.
  by_cases above : ∃ l, number < l ∧ (tr.state (j + 1)).peerAcked space l = true
  · obtain ⟨l, lt, acked⟩ := above
    exact .inl (.inr (.inl ⟨j + 1, l, by omega, Nat.le_refl _, boundNext, row', live', lt, acked⟩))
  have noneAbove' : ∀ l, number < l → (tr.state (j + 1)).peerAcked space l = false :=
    fun l lt => by
      cases e : (tr.state (j + 1)).peerAcked space l with
      | false => rfl
      | true => exact absurd ⟨l, lt, e⟩ above
  have powStep : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun ab => Nat.pow_le_pow_right (by decide) ab
  have reachSucc := reach_le_succ age base c sends.length
  by_cases isSend : ∃ n' bytes header frames, tr.event j = .send space n' bytes header frames ∧
      frames.any Eliciting = true
  · -- An ack-eliciting send of the space: one more send, a new interval.
    obtain ⟨n', bytes, header, frames, evj, elf⟩ := isSend
    have tx : Effect.transmit space n' bytes header frames ∈ tr.output j := by
      have h' := h
      rw [evj] at h'
      exact send_transmits h' live'
    have at_ : ElicitingAt tr space j n' := ⟨jlt, bytes, header, frames, evj, tx, elf⟩
    have ordered' : (sends ++ [(j, n')]).Pairwise (fun a b => a.1 < b.1) :=
      List.pairwise_append.mpr ⟨T.ordered, List.pairwise_singleton _ _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact (T.sent a ha).2.1⟩
    have count' : (tr.state (j + 1)).ptoCount ≤ (tr.state j).ptoCount := by
      rcases step_backoff h with le | ⟨_, e, -⟩ | ⟨_, _, _, e, -⟩
      · exact le
      · rw [evj] at e; cases e
      · rw [evj] at e; cases e
    have powNext : 2 ^ (tr.state (j + 1)).ptoCount ≤
        2 * max (SettleSpan age base c sends.length).2 (SettleReach age base c sends.length) := by
      have := powStep count'
      have := Nat.le_max_left (SettleSpan age base c sends.length).2 (SettleReach age base c sends.length)
      rcases T.backoff with (a | ⟨a, -⟩) | ⟨-, a⟩ <;> omega
    have nowJ : (tr.state j).now ≤ record.time + SettleReach age base c sends.length := T.now
    by_cases full : sends.length + 1 = k
    · refine .inl (.inr (.inr ⟨sends ++ [(j, n')], by simp [full], ordered', fun p hp => ?_⟩))
      rcases List.mem_append.mp hp with old | new
      · obtain ⟨sp, -, at_p, time⟩ := T.sent p old
        exact ⟨sp, at_p, Nat.le_trans time (by
          have := span_mono age base c (Nat.le_of_lt len); omega)⟩
      · simp only [List.mem_singleton] at new
        subst new
        exact ⟨sj, at_, by show (tr.state j).now ≤ _; omega⟩
    refine .inr ⟨sends ++ [(j, n')], by simp; omega, ?_⟩
    have lenEq : (sends ++ [(j, n')]).length = sends.length + 1 := by simp
    obtain ⟨L', hL', -, le'⟩ := timer_armed r' row' ua ul el
    refine ⟨row', live', kept', conf', noneAbove', ⟨L', hL', ?_⟩, ?_, ?_, ordered', ?_⟩
    · rw [lenEq, settle_span_succ]; omega
    · rw [lenEq]; omega
    · rw [lenEq, settle_span_succ]; exact .inl (.inl powNext)
    · intro p hp
      rw [lenEq, settle_span_succ]
      rcases List.mem_append.mp hp with old | new
      · obtain ⟨sp, pj, at_p, time⟩ := T.sent p old
        exact ⟨sp, by omega, at_p, by
          have := span_le_reach age base c sends.length
          show (tr.state p.1).now ≤ record.time + SettleReach age base c sends.length
          omega⟩
      · simp only [List.mem_singleton] at new
        subst new
        exact ⟨sj, Nat.lt_succ_self _, at_, nowJ⟩
  -- Any other step: the interval goes on with the same last send time.
  have notSend : ∀ n' bytes header frames, tr.event j = .send space n' bytes header frames →
      frames.any Eliciting = true → False := fun n' b hd fr e el' => isSend ⟨n', b, hd, fr, e, el'⟩
  have lastNext : (tr.state (j + 1)).lastEliciting space = some L := by
    obtain ⟨L', hL', -⟩ := timer_armed r' row' ua ul el
    rcases step_last_eliciting h space with (same | gone) | ⟨n', b, hd, fr, e, el'⟩
    · rw [same]; exact hL
    · rw [gone] at hL'; cases hL'
    · exact (notSend n' b hd fr e el').elim
  refine .inr ⟨sends, len, row', live', kept', conf', noneAbove', ⟨L, lastNext, Lle⟩, nowNext, ?_,
    T.ordered, fun p hp => ?_⟩
  · rcases step_backoff h with le | ⟨sp', evp, due, cnt, owed⟩ | ⟨sp', n', rec, evl, rowl, loss, cnt⟩
    · rcases T.backoff with (a | ⟨a, room⟩) | ⟨owed, a⟩
      · exact .inl (.inl (Nat.le_trans (powStep le) a))
      · rcases step_room_kept r h room with room' | ⟨sp'', n'', b, hd, fr, evs, elf, held⟩
        · exact .inl (.inr ⟨Nat.le_trans (powStep le) a, room'⟩)
        · by_cases same : sp'' = space
          · subst same; exact (notSend n'' b hd fr evs elf).elim
          · exact (othersNext sp'' same n'' held).elim
      · rcases probeKeep owed with o | ⟨n'', b, hd, fr, evs, elf⟩ | ⟨other, -, owedT, due⟩ |
          ⟨-, -, -, -, zero⟩
        · exact .inr ⟨o, Nat.le_trans (powStep le) a⟩
        · exact (notSend n'' b hd fr evs elf).elim
        · obtain ⟨same, -⟩ := due_backoff T.row ua ul el T.kept T.conf othersJ due
          subst same
          exact .inr ⟨owedT, Nat.le_trans (powStep le) a⟩
        · exact .inl (.inl (by rw [zero]; exact settle_span_pos age base c _))
    · -- A probe: the backoff is bounded by the time since the last send.
      obtain ⟨same, L'', hL'', le''⟩ := due_backoff T.row ua ul el T.kept T.conf othersJ due
      subst same
      rw [hL] at hL''
      cases hL''
      refine .inr ⟨owed, ?_⟩
      rw [cnt, Nat.pow_succ]
      have := Nat.le_max_right (SettleSpan age base c sends.length).2 (SettleReach age base c sends.length)
      have := T.now
      omega
    · -- A PTO loss: only with the table full, so only in the first mode.
      have full := loss.2.2.2.2.2
      rcases T.backoff with (a | ⟨-, room⟩) | ⟨owed, -⟩
      · refine .inl (.inr ⟨?_, ?_⟩)
        · rw [cnt, Nat.pow_succ]; omega
        · have h' := h
          rw [evl] at h'
          rw [step_config h]
          exact AtMost.remove (reachable_sent_held r) ⟨rec, rowl, loss.1, loss.2.1⟩
            (fun x held => lost_unheld h' held)
      · exact (full room).elim
      · exact (full (reachable_probe_room r T.live owed)).elim
  · obtain ⟨sp, pj, at_p, time⟩ := T.sent p hp
    exact ⟨sp, by omega, at_p, time⟩

/-- RFC 9002 sections 6.1, 6.2.1 and 6.2.4: an outstanding packet has its
verdict within a bound that depends only on its age at `start`, the period
bound `base`, the backoff `c` at `start`, the path's count `k` and its delay.
Under `Urgent` and `Punctual`, while no other space holds a packet (RFC 9002
Appendix A.8: a loss time in another space would replace this space's PTO),
once the clock is past `record.time + (SettleSpan age base c k).1 + delay +
base`, some step has resolved the packet, or a PTO or an owed probe was stuck,
or the amplification limit held the server's timer. -/
theorem packet_settles_by (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base c number : Nat} {space : Space} {record : Sent}
    (path : AcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (kept : (tr.state start).discarded space = false)
    (eligible : space = .application → (tr.state start).phase = .confirmed)
    (backoff : (tr.state start).ptoCount = c) :
    ∀ m, start ≤ m → m ≤ tr.steps →
      (∀ j, start ≤ j → j ≤ m → ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n)) →
      record.time + (SettleSpan ((tr.state start).now - record.time) base c k).1 + delay + base <
        (tr.state m).now →
      (∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number) ∨
      (∃ j sp, start ≤ j ∧ j < m ∧ (Stuck tr j (.pto sp) ∨ Stuck tr j (.probe sp))) ∨
      (∃ j, start ≤ j ∧ j < m ∧ AmplificationBlocked (tr.state j)) := by
  classical
  intro m sm m_le others late
  obtain ⟨row, ua, ul, el⟩ := outstanding
  have rs := tr.reachable (show start ≤ tr.steps by omega)
  have timeRec : record.time ≤ (tr.state start).now := (timer_past rs).2 space number record row
  generalize ageDef : (tr.state start).now - record.time = age at late
  have startNow : (tr.state start).now = record.time + age := by omega
  have ageK := age_le_span age base c k
  have below : number < (tr.state start).next space := by
    apply Nat.lt_of_not_le
    intro le
    have := (reachable_flight rs).below space number le
    rw [this] at row
    cases row
  have startM : start < m := by
    rcases Nat.lt_or_ge start m with lt | ge
    · exact lt
    · have : m = start := by omega
      subst this
      omega
  by_cases live : Live (tr.state start).phase
  case neg =>
    exact .inl ⟨start, Nat.le_refl _, startM,
      .inr (.inr (.inr (step_not_live (tr.step (by omega)) live)))⟩
  have claim : ∀ j, start ≤ j → j ≤ m →
      SettleEscape tr space number record start j k (record.time + (SettleSpan age base c k).1) ∨
      ∃ sends : List (Nat × Nat), sends.length < k ∧
        Tracking tr space number record start age base c sends j := by
    intro j sj
    induction sj with
    | refl =>
        intro _
        by_cases kz : k = 0
        · exact .inl (.inr (.inr ⟨[], by simp [kz], List.Pairwise.nil, by simp⟩))
        by_cases above : ∃ l, number < l ∧ (tr.state start).peerAcked space l = true
        · obtain ⟨l, lt, acked⟩ := above
          exact .inl (.inr (.inl ⟨start, l, Nat.le_refl _, Nat.le_refl _, by omega, row, live, lt,
            acked⟩))
        obtain ⟨L, hL, timeL, nowL⟩ := timer_armed rs row ua ul el
        refine .inr ⟨[], by simp; omega, row, live, kept, eligible, fun l lt => ?_, ⟨L, hL, ?_⟩, ?_, ?_,
          List.Pairwise.nil, by simp⟩
        · cases e : (tr.state start).peerAcked space l with
          | false => rfl
          | true => exact absurd ⟨l, lt, e⟩ above
        · show L ≤ record.time + age
          omega
        · have := Nat.le_max_left (age + base)
            ((SettleSpan age base c 0).1 + base * (2 * (SettleSpan age base c 0).2))
          show (tr.state start).now ≤ record.time + SettleReach age base c 0
          unfold SettleReach
          omega
        · refine .inl (.inl (show 2 ^ (tr.state start).ptoCount ≤ 2 ^ c from ?_))
          rw [backoff]
          exact Nat.le_refl _
    | @step j sj ih =>
        have sj : start ≤ j := sj
        intro jm
        rcases ih (by omega) with e | ⟨sends, len, T⟩
        · exact .inl e.next
        · exact tracking_step tr urgent punctual periods sj (by omega)
            (others j sj (by omega)) (others (j + 1) (by omega) jm) ua ul el below startNow len T
  rcases claim m sm (Nat.le_refl _) with
      (⟨i, si, im, bad⟩ | ⟨i, later, si, im, nowI, rowI, liveI, lt, acked⟩ |
        ⟨sends, count, ordered, all⟩) | ⟨sends, len, T⟩
  · rcases bad with res | ⟨sp, st⟩ | blk
    · exact .inl ⟨i, si, im, res⟩
    · exact .inr (.inl ⟨i, sp, si, im, st⟩)
    · exact .inr (.inr ⟨i, si, im, blk⟩)
  · obtain ⟨j, ij, jm, res⟩ := settle_from tr urgent punctual periods si im m_le rowI liveI ua ul
      (Liveness.eliciting_in_flight el) lt acked (by omega) (by omega)
    exact .inl ⟨j, by omega, jm, res⟩
  · obtain ⟨j, sj, jm, res⟩ := packet_settles tr urgent punctual path periods (by omega)
      ⟨row, ua, ul, el⟩ sends count ordered (fun p hp => ⟨(all p hp).1, (all p hp).2.1⟩) m m_le
      (fun p hp => by have := (all p hp).2.2; omega)
    exact .inl ⟨j, sj, jm, res⟩
  · have := T.now
    have := reach_le_span age base c len
    omega

/-- One interval multiplies the sum of the bounds by at most `6 * base + 6`. -/
theorem span_step (age base c i : Nat) :
    (SettleSpan age base c (i + 1)).1 + (SettleSpan age base c (i + 1)).2 + age + base ≤
      (6 * base + 6) * ((SettleSpan age base c i).1 + (SettleSpan age base c i).2 + age + base) := by
  rw [settle_span_succ]
  generalize hY : (SettleSpan age base c i).1 = Y
  generalize hE : (SettleSpan age base c i).2 = E
  have reach : SettleReach age base c i ≤ age + base + Y + base * (2 * E) := by
    unfold SettleReach
    rw [hY, hE]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  generalize hB : Y + E + age + base = B
  have eB : base * E ≤ base * B := Nat.mul_le_mul_left base (by omega)
  have two : base * (2 * E) = 2 * (base * E) := by rw [Nat.mul_left_comm]
  have six : (6 * base + 6) * B = 6 * (base * B) + 6 * B := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have mx : max E (SettleReach age base c i) ≤ E + SettleReach age base c i :=
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  simp only
  omega

/-- RFC 9002 section 6.2.1: the bound of `packet_settles_by` in closed form.
After `k` intervals the last send is at most `(2 * age + base + 2 ^ c) *
(6 * base + 6) ^ k` after the packet. -/
theorem settle_span_le (age base c k : Nat) :
    (SettleSpan age base c k).1 ≤ (2 * age + base + 2 ^ c) * (6 * base + 6) ^ k := by
  have all : (SettleSpan age base c k).1 + (SettleSpan age base c k).2 + age + base ≤
      (2 * age + base + 2 ^ c) * (6 * base + 6) ^ k := by
    induction k with
    | zero =>
        show age + 2 ^ c + age + base ≤ (2 * age + base + 2 ^ c) * (6 * base + 6) ^ 0
        rw [Nat.pow_zero, Nat.mul_one]
        omega
    | succ k ih =>
        refine Nat.le_trans (span_step age base c k)
          (Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_of_eq ?_))
        rw [Nat.pow_succ, Nat.mul_comm ((6 * base + 6) ^ k) (6 * base + 6)]
        exact Nat.mul_left_comm _ _ _
  omega

/-- `packet_settles_by` with the closed bound `settle_span_le`. -/
theorem packet_settles_by_closed (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base c number : Nat} {space : Space} {record : Sent}
    (path : AcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (kept : (tr.state start).discarded space = false)
    (eligible : space = .application → (tr.state start).phase = .confirmed)
    (backoff : (tr.state start).ptoCount = c) :
    ∀ m, start ≤ m → m ≤ tr.steps →
      (∀ j, start ≤ j → j ≤ m → ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n)) →
      record.time + (2 * ((tr.state start).now - record.time) + base + 2 ^ c) * (6 * base + 6) ^ k +
        delay + base < (tr.state m).now →
      (∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number) ∨
      (∃ j sp, start ≤ j ∧ j < m ∧ (Stuck tr j (.pto sp) ∨ Stuck tr j (.probe sp))) ∨
      (∃ j, start ≤ j ∧ j < m ∧ AmplificationBlocked (tr.state j)) := by
  intro m sm m_le others late
  have := settle_span_le ((tr.state start).now - record.time) base c k
  exact packet_settles_by tr urgent punctual path periods outstanding kept eligible backoff m sm m_le
    others (by omega)

/-- RFC 9002 sections 6.2.1 and 6.2.4: on an urgent trace no PTO is `Stuck`. An
expired PTO is met by a probe or a loss, or a verdict is due first
(`pto_enabled`), and a due verdict can always be reported (`verdict_enabled`),
so `Urgent` forbids the clock step. -/
theorem urgent_no_stuck_pto {tr : Trace} (urgent : Urgent tr) {j : Nat} {sp : Space} :
    ¬ Stuck tr j (.pto sp) := by
  rintro ⟨adv, due, disabled⟩
  have r := tr.reachable (Nat.le_of_lt adv.1)
  rcases pto_enabled r due with en | ⟨other, n, verdict⟩
  · exact disabled en
  · exact urgent j adv (.verdict other n) trivial verdict (verdict_enabled verdict)

/-- `packet_settles_by_closed` without the `Stuck` PTO escape, which an urgent
trace never takes (`urgent_no_stuck_pto`). -/
theorem packet_settles_by_urgent (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base c number : Nat} {space : Space} {record : Sent}
    (path : AcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (kept : (tr.state start).discarded space = false)
    (eligible : space = .application → (tr.state start).phase = .confirmed)
    (backoff : (tr.state start).ptoCount = c) :
    ∀ m, start ≤ m → m ≤ tr.steps →
      (∀ j, start ≤ j → j ≤ m → ∀ sp, sp ≠ space → ∀ n, ¬ SentHeld (tr.state j) (sp, n)) →
      record.time + (2 * ((tr.state start).now - record.time) + base + 2 ^ c) * (6 * base + 6) ^ k +
        delay + base < (tr.state m).now →
      (∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number) ∨
      (∃ j sp, start ≤ j ∧ j < m ∧ Stuck tr j (.probe sp)) ∨
      (∃ j, start ≤ j ∧ j < m ∧ AmplificationBlocked (tr.state j)) := by
  intro m sm m_le others late
  rcases packet_settles_by_closed tr urgent punctual path periods outstanding kept eligible backoff
    m sm m_le others late with done_ | ⟨j, sp, sj, jm, stuck | stuck⟩ | blocked
  · exact .inl done_
  · exact absurd stuck (urgent_no_stuck_pto urgent)
  · exact .inr (.inl ⟨j, sp, sj, jm, stuck⟩)
  · exact .inr (.inr blocked)

#print axioms tracking_step
#print axioms packet_settles_by
#print axioms settle_span_le
#print axioms packet_settles_by_closed
#print axioms urgent_no_stuck_pto
#print axioms packet_settles_by_urgent

end QuicConnSpec
