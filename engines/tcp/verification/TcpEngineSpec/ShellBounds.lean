import TcpEngineSpec.Effects
import TcpEngineSpec.ShellClock

/-!
Decision 1, fail closed (Fable's completion plan, `shell_bounded`): whatever
time the caller gives, a machine step leaves the engine's clock inside the
domain and never moves it back. The clock part moves the clock to the
step's target or not at all; inputs, sends and deliveries run at the
engine's clock and keep it (`step_framed`).
-/

namespace TcpSpec

theorem enqueue_step_now (e : Engine) (c : Choice) (time : Tick) (ev : Event) :
    (enqueue e (step e.tcb c time ev)).tcb.now = max e.tcb.now time := by
  rw [enqueue_now]
  exact (step_framed e.tcb c time ev).1

theorem enqueue_step_same (e : Engine) (c : Choice) (ev : Event) :
    (enqueue e (step e.tcb c e.tcb.now ev)).tcb.now = e.tcb.now := by
  rw [enqueue_step_now]
  exact Nat.max_self _

/-- The clock part moves the clock forward, at most to the target. -/
theorem Clock.now_bounds {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    {did : Bool} (h : Clock k c n s target did e) :
    s.tcb.now ≤ e.tcb.now ∧ e.tcb.now ≤ max s.tcb.now target := by
  induction h with
  | rest _ => exact ⟨Nat.le_max_left _ _, Nat.le_refl _⟩
  | stall _ _ _ => exact ⟨Nat.le_refl _, Nat.le_max_left _ _⟩
  | @service n s target d did s' _ _ _ _ ih =>
    rw [enqueue_step_now] at ih
    refine ⟨(Nat.le_max_left _ _).trans ih.1, ih.2.trans ?_⟩
    rw [Nat.max_assoc, Nat.max_self]
  | out => exact ⟨Nat.le_refl _, Nat.le_max_left _ _⟩

theorem TakeBelow.now {src : IssSource} {c : Choice} {a a' : Engine} {x : Below}
    (h : TakeBelow src c a x a') : a'.tcb.now = a.tcb.now := by
  obtain ⟨iss, -, -, rfl⟩ := h
  split
  · rw [enqueue_step_same, enqueue_step_same]
  · exact enqueue_step_same a c _

theorem TakeAbove.now {src : IssSource} {c : Choice} {a a' : Engine} {x : Command}
    (h : TakeAbove src c a x a') : a'.tcb.now = a.tcb.now := by
  obtain ⟨iss, -, -, rfl⟩ := h
  exact enqueue_step_same a c _

theorem Takes.now {X : Type} {k : Reserve} {T : Engine → X → Engine → Prop}
    (keep : ∀ a x a', T a x a' → a'.tcb.now = a.tcb.now) {s s' : Engine} {xs : List X}
    (h : Takes k T s xs s') : s'.tcb.now = s.tcb.now := by
  induction h with
  | nil => rfl
  | cons _ take _ ih => rw [ih, keep _ _ _ take]

theorem Sends.now {k : Reserve} {c : Choice} {s s' : Engine} (h : Sends k c s s') :
    s'.tcb.now = s.tcb.now := by
  induction h with
  | stop _ => rfl
  | grew _ _ _ _ ih => rw [ih, enqueue_step_same]
  | flat _ _ _ => exact enqueue_step_same _ _ _

theorem Delivers.now {k : Reserve} {c : Choice} {s s' : Engine} (h : Delivers k c s s') :
    s'.tcb.now = s.tcb.now := by
  induction h with
  | stop _ => rfl
  | deliver _ _ _ ih => rw [ih, enqueue_step_same]

theorem Settle.now {k : Reserve} {s s' : Shell} (h : Settle k s s') :
    s'.engine.tcb.now = s.engine.tcb.now := by
  obtain ⟨e₂, e₃, sends, delivers, engine, -, -, -⟩ := h
  rw [engine, delivers.now]
  have first : (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine).tcb.now = s.engine.tcb.now := by
    split
    · exact enqueue_step_same _ _ _
    · rfl
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at sends first
  split at sends
  · rw [sends, first]
  · rw [sends.now, first]

/-- A step's clock: forward, at most to the step's target. -/
theorem StepWith.now_bounds {X : Type} {k : Reserve} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} (keep : ∀ a x a', T a x a' → a'.tcb.now = a.tcb.now)
    {s : Shell} {now : Aeneas.Std.U64} {xs : List X} {did : Bool} {s' : Shell}
    (h : StepWith k room T s now xs did s') :
    s.engine.tcb.now ≤ s'.engine.tcb.now ∧
      s'.engine.tcb.now ≤ max s.engine.tcb.now (target s.engine.tcb.now now.val) := by
  obtain ⟨ticked, e₁, e₂, clock, takes, yes, no⟩ := h
  have middle : e₂.tcb.now = e₁.tcb.now := by
    cases xs with
    | nil => rw [takes]
    | cons x rest =>
      obtain ⟨-, m, take, more⟩ := takes
      rw [more.now keep, keep _ _ _ take]
  have bounds := clock.now_bounds
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom k)
  · have settled := ((yes ran).2).now
    rw [settled]
    show s.engine.tcb.now ≤ e₂.tcb.now ∧ e₂.tcb.now ≤ _
    rw [middle]
    exact bounds
  · obtain ⟨-, rfl⟩ := no ran
    show s.engine.tcb.now ≤ e₂.tcb.now ∧ e₂.tcb.now ≤ _
    rw [middle]
    exact bounds

/-- Fail closed (decision 1): whatever time the caller gives, the clock
stays inside the domain, so no deadline, timestamp or sample is computed
from a wrapped value, and it never runs back. -/
theorem shell_bounded {src : IssSource} {k : Reserve} {start s s' : Shell}
    {now : Aeneas.Std.U64} {xs : List Below} {did : Bool}
    (inv : (shell src k start).Inv s) (h : (shell src k start).takeBelow s now xs did s') :
    s'.engine.tcb.now < horizon ∧ s.engine.tcb.now ≤ s'.engine.tcb.now := by
  obtain ⟨s₁, step, rfl⟩ := h
  have b := step.now_bounds (fun _ _ _ take => take.now)
  have inside : s.engine.tcb.now < horizon := inv.2.2.2.2.2.2.2.2.1
  have reach := target_lt_horizon s.engine.tcb.now now.val
  refine ⟨Nat.lt_of_le_of_lt b.2 (Nat.max_lt.mpr ⟨inside, reach⟩), b.1⟩

/-- The same for commands. -/
theorem shell_bounded_above {src : IssSource} {k : Reserve} {start s s' : Shell}
    {now : Aeneas.Std.U64} {ws : List Command} {did : Bool}
    (inv : (shell src k start).Inv s) (h : (shell src k start).takeAbove s now ws did s') :
    s'.engine.tcb.now < horizon ∧ s.engine.tcb.now ≤ s'.engine.tcb.now := by
  obtain ⟨s₁, step, rfl⟩ := h
  have b := step.now_bounds (fun _ _ _ take => take.now)
  have inside : s.engine.tcb.now < horizon := inv.2.2.2.2.2.2.2.2.1
  have reach := target_lt_horizon s.engine.tcb.now now.val
  refine ⟨Nat.lt_of_le_of_lt b.2 (Nat.max_lt.mpr ⟨inside, reach⟩), b.1⟩

#print axioms shell_bounded
#print axioms shell_bounded_above

end TcpSpec
