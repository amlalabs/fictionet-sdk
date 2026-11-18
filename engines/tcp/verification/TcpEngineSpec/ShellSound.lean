import TcpEngineSpec.ShellLaws

/-!
The machine against the public relation (Fable's completion plan,
"Decision 1: the domain"): `shell_sound`, every machine step is a run of
`EngineStep`s (`Steps`), with no hypothesis beyond `Inv`; and
`shell_clock`, for a caller's time inside the domain every step leaves the
engine's clock at the caller's time, unless a due timer waits for room.

Each poll of the clock part is a `tick` (`TimerAdvance.service`), a clock
part that moves past no deadline is a `tick` (`TimerAdvance.done`), and a
stalled timer is no step at all; each input, the end of a batch, each send
and each delivery is an `event` whose result fits (the room lemmas).
-/

namespace TcpSpec

open Machines Aeneas.Std

/-! ## Each part of a step is a run of the public relation -/

theorem Steps.single {src : IssSource} {s s' : Engine} {i : Input} {o : Observation}
    (h : EngineStep src s i o s') : Steps src s [i] [o] s' :=
  .cons h (.nil _)

/-- A run of steps, inputs and observations hidden. -/
def Reaches (src : IssSource) (s s' : Engine) : Prop := ∃ is os, Steps src s is os s'

theorem Reaches.refl (src : IssSource) (s : Engine) : Reaches src s s := ⟨[], [], .nil s⟩

theorem Reaches.trans {src : IssSource} {a b c : Engine} (h₁ : Reaches src a b)
    (h₂ : Reaches src b c) : Reaches src a c := by
  obtain ⟨is, os, s₁⟩ := h₁
  obtain ⟨js, ps, s₂⟩ := h₂
  exact ⟨is ++ js, os ++ ps, s₁.append s₂⟩

theorem Reaches.one {src : IssSource} {s s' : Engine} {i : Input} {o : Observation}
    (h : EngineStep src s i o s') : Reaches src s s' := ⟨[i], [o], Steps.single h⟩

/-- An event the engine takes at its own clock, with no batch pending or as
the end of one, whose result fits, is a step of the public relation. -/
theorem Mid.event {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine}
    (h : Mid P L c e) (ev : Event) (iss : ev.freshIss (src.forPair e.pair) e.tcb.now)
    (batch : (e.tcb.batchPending = false ∨ ∃ a iss, ev = .segment a iss) ∨ ev = .finishBatch)
    (fits : (enqueue e (step e.tcb c e.tcb.now ev)).Fits) :
    Reaches src e (enqueue e (step e.tcb c e.tcb.now ev)) :=
  Reaches.one (EngineStep.event e ev c h.allowed iss batch fits)

/-- The clock part, from a clock at or before its target, is a run of
ticks. -/
theorem Clock.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat}
    {e e' : Engine} {target : Tick} {did : Bool} (clock : Clock engineReserve c n e target did e')
    (off : c.reopenTimeWait = false) (h : Mid P L c e) (clear : e.tcb.Clear)
    (forward : e.tcb.now ≤ target) : Reaches src e e' := by
  induction clock with
  | @rest n s target far =>
    obtain ⟨ms, rfl⟩ : ∃ ms, target = s.tcb.now + ms := ⟨target - s.tcb.now, (Nat.add_sub_cancel' forward).symm⟩
    exact Reaches.one (EngineStep.tick s _ ms clear.1
      (TimerAdvance.done s _ (Nat.le_add_right _ _) far))
  | stall _ _ _ => exact Reaches.refl src _
  | @service n s target d did s' earliest due room more ih =>
    obtain ⟨m, c'⟩ := h.own off clear target .poll (Or.inl rfl) room
    have next : (enqueue s (step s.tcb c target .poll)).tcb.now = target := by
      rw [enqueue_step_now]
      exact Nat.max_eq_right forward
    refine Reaches.trans ?_ (ih m c' (Nat.le_of_eq next))
    obtain ⟨ms, rfl⟩ : ∃ ms, target = s.tcb.now + ms := ⟨target - s.tcb.now, (Nat.add_sub_cancel' forward).symm⟩
    exact Reaches.one (EngineStep.tick s _ ms clear.1
      (TimerAdvance.service s _ _ d c earliest (Nat.max_le.mpr ⟨forward, due⟩) h.allowed rfl
        (work_fits s c _ .poll h.clear (Or.inl rfl) room)))
  | out => exact Reaches.refl src _

theorem TakeBelow.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Below} (take : TakeBelow src c a x a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (room : a.Free engineReserve.ip engineReserve.user) : Reaches src a a' := by
  have fits := takeBelow_fits src c a a' x h.clear off room take
  obtain ⟨iss, fresh, rfl⟩ := take
  split
  · rename_i first
    simp only [first, ↓reduceIte] at fits
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at first
    obtain ⟨m, clear⟩ := h.endBatch off
    refine Reaches.trans (h.event (src := src) .finishBatch trivial (Or.inr rfl)
      (finishBatch_fits a c h.fits)) ?_
    have pair := (enqueue_queues a (step a.tcb c a.tcb.now .finishBatch)).1
    have now := enqueue_step_same a c .finishBatch
    refine m.event (x.event iss) ?_ (Or.inl (Or.inl clear.1)) fits
    rw [pair, now]
    exact fresh
  · rename_i first
    have fits' : (enqueue a (step a.tcb c a.tcb.now (x.event iss))).Fits := by
      simpa [first] using fits
    refine h.event (x.event iss) fresh (Or.inl ?_) fits'
    cases seg : x.isSegment with
    | true =>
      cases x with
      | segment arr => exact Or.inr ⟨arr, iss, rfl⟩
      | _ => simp [Below.isSegment] at seg
    | false =>
      left
      cases b : a.tcb.batchPending
      · rfl
      · simp [b, seg] at first

theorem TakeAbove.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Command} (take : TakeAbove src c a x a') (h : Mid P L c a)
    (clear : a.tcb.Clear) (room : a.Free engineReserve.ip engineReserve.user) :
    Reaches src a a' := by
  obtain ⟨iss, fresh, rfl⟩ := take
  exact h.event (x.event iss) fresh (Or.inl (Or.inl clear.1)) (room_fits a c _ h.clear room)

theorem Takes.soundBelow {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {xs : List Below} (takes : Takes engineReserve (TakeBelow src c) a xs a')
    (off : c.reopenTimeWait = false) (h : Mid P L c a) : Reaches src a a' := by
  induction takes with
  | nil => exact Reaches.refl src _
  | cons room take _ ih =>
    exact (take.sound off h room.2.free).trans (ih (take.mid off h room.2.free))

theorem Takes.soundAbove {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {ws : List Command} (takes : Takes engineReserve (TakeAbove src c) a ws a')
    (off : c.reopenTimeWait = false) (h : Mid P L c a) (clear : a.tcb.Clear) :
    Reaches src a a' := by
  induction takes with
  | nil => exact Reaches.refl src _
  | cons room take _ ih =>
    obtain ⟨m, c'⟩ := take.mid off h clear room.2.free
    exact (take.sound h clear room.2.free).trans (ih m c')

theorem Sends.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {e e' : Engine}
    (sends : Sends engineReserve c e e') (off : c.reopenTimeWait = false) (h : Mid P L c e)
    (clear : e.tcb.Clear) : Reaches src e e' := by
  induction sends with
  | stop _ => exact Reaches.refl src _
  | @grew s s2 room _ _ _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room
    exact (h.event (.dispatch (ownCount s.tcb c)) trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inl ⟨_, rfl⟩)) room)).trans (ih m c')
  | @flat s room _ _ =>
    exact h.event _ trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inl ⟨_, rfl⟩)) room)

theorem Delivers.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {e e' : Engine} (delivers : Delivers engineReserve c e e') (off : c.reopenTimeWait = false)
    (h : Mid P L c e) (clear : e.tcb.Clear) : Reaches src e e' := by
  induction delivers with
  | stop _ => exact Reaches.refl src _
  | @deliver s s2 _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now .deliver (Or.inr (Or.inr rfl)) room
    exact (h.event .deliver trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inr rfl)) room)).trans (ih m c')

theorem Settle.sound {src : IssSource} {P : SocketPair} {L : UInt64} {s s' : Shell}
    (settle : Settle engineReserve s s') (off : s.choice.reopenTimeWait = false)
    (h : Mid P L s.choice s.engine) : Reaches src s.engine s'.engine := by
  obtain ⟨e₂, e₃, sends, delivers, engine, -, -, -⟩ := settle
  have first : Reaches src s.engine (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) ∧ Mid P L s.choice (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) ∧ (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine).tcb.Clear := by
    split
    · exact ⟨h.event _ trivial (Or.inr rfl) (finishBatch_fits _ _ h.fits), h.endBatch off⟩
    · rename_i b
      exact ⟨Reaches.refl src _, h, h.batched.clear (by simpa using b)⟩
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at sends first
  obtain ⟨r₁, m₁, c₁⟩ := first
  have second : Reaches src s.engine e₂ ∧ Mid P L s.choice e₂ ∧ e₂.tcb.Clear := by
    split at sends
    · rw [sends]
      exact ⟨r₁, m₁, c₁⟩
    · exact ⟨r₁.trans (sends.sound off m₁ c₁), sends.mid off m₁ c₁⟩
  rw [engine]
  exact second.1.trans (delivers.sound off second.2.1 second.2.2)

/-- A step is a run of the public relation, given that its inputs are one
when the first is taken with room for one input. -/
theorem StepWith.sound {X : Type} {src : IssSource} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} {P : SocketPair} {L : UInt64} {s s₁ : Shell} {now : U64}
    {xs : List X} {did : Bool} (h : StepWith engineReserve room T s now xs did s₁)
    (off : s.choice.reopenTimeWait = false) (mid : Mid P L s.choice s.engine)
    (clear : s.engine.tcb.Clear) (inside : s.engine.tcb.now < horizon)
    (roomOf : room s → s.engine.Room engineReserve)
    (takes : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.Free engineReserve.ip engineReserve.user →
      (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) →
      Reaches src e₁ e₂ ∧ Mid P L s.choice e₂) :
    Reaches src s.engine s₁.engine := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  obtain ⟨m₁, c₁⟩ := clock.mid off mid clear
  have r₁ := clock.sound (src := src) off mid clear (le_target now.val inside)
  have r₂ : Reaches src s.engine e₂ ∧ Mid P L s.choice e₂ := by
    cases xs with
    | nil =>
      simp only at taken
      rw [taken]
      exact ⟨r₁, m₁⟩
    | cons x rest =>
      obtain ⟨r, more⟩ := taken
      obtain ⟨r', m'⟩ := takes m₁ c₁ (clock_keeps_room mid.clear off (roomOf r) clock) more
      exact ⟨r₁.trans r', m'⟩
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom engineReserve)
  · exact r₂.1.trans (((yes ran).2).sound off r₂.2)
  · obtain ⟨-, rfl⟩ := no ran
    exact r₂.1

/-- Every machine step from IP is a run of the public relation
(`EngineStep`), with no hypothesis beyond the invariant. -/
theorem shell_sound {src : IssSource} {start s s' : Shell} {now : U64} {xs : List Below}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') :
    ∃ inputs observations, Steps src s.engine inputs observations s'.engine := by
  obtain ⟨s₁, step, rfl⟩ := h
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  exact step.sound off mid clear inv.2.2.2.2.2.2.2.2.1 (fun r => r.2)
    (fun m₁ _ free ⟨_, take, more⟩ =>
      ⟨(take.sound off m₁ free).trans (more.soundBelow off (take.mid off m₁ free)),
        more.midBelow off (take.mid off m₁ free)⟩)

/-- The same for commands. -/
theorem shell_sound_above {src : IssSource} {start s s' : Shell} {now : U64} {ws : List Command}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') :
    ∃ inputs observations, Steps src s.engine inputs observations s'.engine := by
  obtain ⟨s₁, step, rfl⟩ := h
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  exact step.sound off mid clear inv.2.2.2.2.2.2.2.2.1 (fun r => r.2.2)
    (fun m₁ c₁ free ⟨_, take, more⟩ =>
      ⟨(take.sound m₁ c₁ free).trans
          (more.soundAbove off (take.mid off m₁ c₁ free).1 (take.mid off m₁ c₁ free).2),
        (more.midAbove off (take.mid off m₁ c₁ free).1 (take.mid off m₁ c₁ free).2).1⟩)

/-! ## The clock follows the caller -/

/-- A clock part that starts at its target stays there. -/
theorem Clock.stays {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    {did : Bool} (h : Clock k c n s target did e) (at_ : s.tcb.now = target) :
    e.tcb.now = target := by
  induction h with
  | rest _ =>
    show max _ _ = _
    rw [at_, Nat.max_self]
  | stall _ _ _ => exact at_
  | service _ _ _ _ ih =>
    apply ih
    rw [enqueue_step_now, at_, Nat.max_self]
  | out => exact at_

/-- With at least one poll, the clock part reaches its target unless the
first due timer had no room. -/
theorem Clock.reaches {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    {did : Bool} (h : Clock k c n s target did e) (polls : 0 < n) (forward : s.tcb.now ≤ target) :
    e.tcb.now = target ∨
      (∃ d, nextDeadline s.tcb = some d ∧ d ≤ target ∧ ¬ s.WorkRoom k ∧ e = s) := by
  cases h with
  | rest _ =>
    left
    exact Nat.max_eq_right forward
  | stall earliest due full => exact Or.inr ⟨_, earliest, due, full, rfl⟩
  | service _ _ _ more =>
    left
    apply more.stays
    rw [enqueue_step_now]
    exact Nat.max_eq_right forward
  | out => omega

/-- Assuming the caller's time is inside the domain, a step leaves the
engine's clock at the caller's time (never behind its own), unless a timer
was due by then with no room for the engine's own work. -/
theorem StepWith.clock {X : Type} {k : Reserve} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} (keep : ∀ a x a', T a x a' → a'.tcb.now = a.tcb.now)
    (polls : 0 < k.polls) {s s' : Shell} {now : U64} {xs : List X} {did : Bool}
    (h : StepWith k room T s now xs did s') (inside : s.engine.tcb.now < horizon)
    (caller : now.val < horizon) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  have same : s'.engine.tcb.now = e₁.tcb.now := by
    have m : e₂.tcb.now = e₁.tcb.now := by
      cases xs with
      | nil =>
        simp only at taken
        rw [taken]
      | cons x rest =>
        obtain ⟨-, m, take, more⟩ := taken
        rw [more.now keep, keep _ _ _ take]
    by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom k)
    · rw [((yes ran).2).now]
      exact m
    · obtain ⟨-, rfl⟩ := no ran
      exact m
  have eq := target_eq inside caller
  rcases clock.reaches polls (le_target now.val inside) with reached | ⟨d, next, due, full, rfl⟩
  · left
    rw [same, reached, eq]
  · by_cases early : now.val ≤ s.engine.tcb.now
    · left
      rw [same, Nat.max_eq_left early]
    · right
      rw [eq, Nat.max_eq_right (Nat.le_of_not_le early)] at due
      exact ⟨d, next, due, full⟩

/-- `shell_clock`: assuming the caller's time does not pass the horizon,
every step from IP leaves the engine's clock at the caller's (or its own,
if later), unless a due timer is waiting for room. -/
theorem shell_clock {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {xs : List Below} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeBelow s now xs did s') (clock : now.val < horizon) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k := by
  obtain ⟨s₁, step, rfl⟩ := h
  exact step.clock (fun _ _ _ take => take.now) polls inv.2.2.2.2.2.2.2.2.1 clock

/-- The same for commands. -/
theorem shell_clock_above {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {ws : List Command} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeAbove s now ws did s') (clock : now.val < horizon) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k := by
  obtain ⟨s₁, step, rfl⟩ := h
  exact step.clock (fun _ _ _ take => take.now) polls inv.2.2.2.2.2.2.2.2.1 clock

#print axioms shell_sound
#print axioms shell_sound_above
#print axioms shell_clock
#print axioms shell_clock_above

end TcpSpec
