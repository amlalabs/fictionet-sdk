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
ack-eliciting packet of the space or owes a new probe. -/
theorem step_space_kept {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    {sp : Space} {n : Nat} {r : Sent} (row : t.sent sp n = some r) :
    t.discarded sp = s.discarded sp ∧
    (s.probeOwed = some sp → t.probeOwed = some sp ∨
      (∃ number bytes header frames, ev = .send sp number bytes header frames ∧
        frames.any Eliciting = true) ∨
      ∃ other, ev = .probe other ∧ t.probeOwed = some other ∧ PtoDue s other) := by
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
  case probe => exact ⟨rfl, fun _ => .inr (.inr ⟨_, rfl, rfl, ‹PtoDue s _›⟩)⟩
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

end QuicConnSpec
