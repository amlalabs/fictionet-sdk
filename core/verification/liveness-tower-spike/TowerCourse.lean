module
public import TowerRuns
@[expose] public section

/-! # A fair course of a tower serves every inner wake

A course is a machine's states at the moments of an infinite run, and its
move at each moment, if it moved (`Spec.Course`). A machine that did not move
keeps its state, so several machines share the moments of one world.

Fair scheduling of a machine (`Spec.Course.Fair`) is the driver doing its job:
the clock reaches every wake the machine reports, and outputs the machine
holds are pulled until it holds none. A 64-bit clock cannot be asked to grow
without bound, so `wakes` asks only for a step at or after each reported wake.

* `Spec.Course.serves`: for a machine that rests after every step, a fair
  course reaches a step at or after any moment `w`, or a moment with no wake.
  The rank is `w - now`: after a step at `now` the wake is past `now`, so the
  step the clock owes it comes later than `now`.
* `Spec.stack_serves`: in a fair course of a stack, every inner wake `w` is
  served. A step of the pair comes at some `now` at or after `w`, it is a run
  of each machine's own steps at `now`, and it leaves no inner wake due at
  `now`. Otherwise both inner wakes become never.
* `Spec.forkSecond_serves`, `Spec.forkFirst_serves`: the same for the three
  machines of a fork.

The explicit `∀ i, P i → ∃ j, i ≤ j ∧ Q j` forms are the design's
`Leads P Q`, written out because `Leads` is not in core yet (unit L1). -/

open Aeneas.Std

namespace Machines

section Course

variable {A B U W D : Type}

/-- One move of a machine, as a neighbor or the driver makes it. -/
inductive Spec.Move (B W : Type) where
  | below (now : U64) (xs : List B)
  | above (now : U64) (ws : List W)
  | up
  | down

/-- What a move does. -/
def Spec.Moves (Sp : Spec A B U W D) (a : A) : Spec.Move B W → A → Prop
  | .below now xs, a' => ∃ did, Sp.takeBelow a now xs did a'
  | .above now ws, a' => ∃ did, Sp.takeAbove a now ws did a'
  | .up, a' => ∃ o, Sp.up.give a o a'
  | .down, a' => ∃ o, Sp.down.give a o a'

/-- A machine's states at the moments of a run, and its move at each, if it
moved. -/
structure Spec.Course (Sp : Spec A B U W D) where
  state : Nat → A
  move : Nat → Option (Spec.Move B W)
  init : Sp.init (state 0)
  moves : ∀ n m, move n = some m → Sp.Moves (state n) m (state (n + 1))
  still : ∀ n, move n = none → state (n + 1) = state n

namespace Spec.Course

variable {Sp : Spec A B U W D} (c : Sp.Course)

/-- At moment `j` the machine took a step at `now`, from below or from above. -/
def StepAt (j : Nat) (now : U64) : Prop :=
  (∃ xs, c.move j = some (.below now xs)) ∨ ∃ ws, c.move j = some (.above now ws)

/-- At moment `j` the machine took a step at a time at or after `w`. -/
def SteppedAt (j : Nat) (w : U64) : Prop :=
  ∃ now, w ≤ now ∧ c.StepAt j now

/-- Fair scheduling of one machine: the clock reaches every wake it reports,
and the outputs it holds are pulled until it holds none. -/
structure Fair : Prop where
  wakes : ∀ i w, Sp.wake (c.state i) = some w → ∃ j, i ≤ j ∧ c.SteppedAt j w
  up : ∀ i, Sp.up.holds (c.state i) → ∃ j, i ≤ j ∧ ¬ Sp.up.holds (c.state j)
  down : ∀ i, Sp.down.holds (c.state i) → ∃ j, i ≤ j ∧ ¬ Sp.down.holds (c.state j)

variable {c}

/-- A step of the course at `now` is a step of the spec at `now`. -/
theorem stepAt_spec {j : Nat} {now : U64} (h : c.StepAt j now) :
    Sp.StepAt now (c.state j) (c.state (j + 1)) := by
  rcases h with ⟨xs, e⟩ | ⟨ws, e⟩
  · obtain ⟨did, h⟩ := c.moves j _ e
    exact Or.inl ⟨xs, did, h⟩
  · obtain ⟨did, h⟩ := c.moves j _ e
    exact Or.inr ⟨ws, did, h⟩

variable (c)

/-- From one moment to the next the machine keeps its state or makes one move,
at some moment. -/
theorem next (j : Nat) :
    c.state (j + 1) = c.state j ∨ ∃ now, Sp.MoveAt now (c.state j) (c.state (j + 1)) := by
  cases e : c.move j with
  | none => exact Or.inl (c.still j e)
  | some m =>
    have h := c.moves j m e
    cases m with
    | below now xs =>
      obtain ⟨did, h⟩ := h
      exact Or.inr ⟨now, Or.inl ⟨xs, did, h⟩⟩
    | above now ws =>
      obtain ⟨did, h⟩ := h
      exact Or.inr ⟨now, Or.inr (Or.inl ⟨ws, did, h⟩)⟩
    | up =>
      obtain ⟨o, h⟩ := h
      exact Or.inr ⟨0#u64, Or.inr (Or.inr (Or.inl ⟨o, h⟩))⟩
    | down =>
      obtain ⟨o, h⟩ := h
      exact Or.inr ⟨0#u64, Or.inr (Or.inr (Or.inr ⟨o, h⟩))⟩

/-- A fact every move keeps, once true, stays true. -/
theorem keeps (P : A → Prop) (h : ∀ {now a a'}, P a → Sp.MoveAt now a a' → P a')
    {i : Nat} (p : P (c.state i)) : ∀ j, i ≤ j → P (c.state j) := by
  intro j ij
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  induction n with
  | zero => exact p
  | succ n ih =>
    rcases c.next (i + n) with e | ⟨now, m⟩
    · rw [Nat.add_succ, e]
      exact ih (Nat.le_add_right i n)
    · rw [Nat.add_succ]
      exact h (ih (Nat.le_add_right i n)) m

/-- Every state of a course keeps the spec's invariant. -/
theorem inv (L : Sp.Laws) (n : Nat) : Sp.Inv (c.state n) := by
  refine c.keeps Sp.Inv (fun i m => ?_) (L.inv_init c.init) n (Nat.zero_le n)
  rcases m with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact L.inv_takeBelow i h
  · exact L.inv_takeAbove i h
  · exact L.inv_giveUp i h
  · exact L.inv_giveDown i h

/-- After a step at `now`, a machine that rests has no wake due at `now`. -/
theorem rest_after (R : Sp.Rests) {j : Nat} {now : U64} (h : c.StepAt j now) :
    ¬ Due (Sp.wake (c.state (j + 1))) now :=
  R (stepAt_spec h)

/-- A fair course of a machine that rests after every step reaches, from any
moment with a wake, a step at or after `w`, or a moment with no wake. -/
theorem serves (R : Sp.Rests) (fair : c.Fair) (w : U64) :
    ∀ i, Sp.wake (c.state i) ≠ none →
      ∃ j, i ≤ j ∧ (c.SteppedAt j w ∨ Sp.wake (c.state j) = none) := by
  have after : ∀ n j now, w.val - now.val = n → c.StepAt j now →
      ∃ k, j ≤ k ∧ (c.SteppedAt k w ∨ Sp.wake (c.state k) = none) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j now hn step
      have rest := c.rest_after R step
      cases hw : Sp.wake (c.state (j + 1)) with
      | none => exact ⟨j + 1, Nat.le_succ j, Or.inr hw⟩
      | some v =>
        rw [hw] at rest
        have later : now < v := by
          simp only [Due] at rest
          scalar_tac
        obtain ⟨k, jk, now', vn, step'⟩ := fair.wakes (j + 1) v hw
        by_cases wn : w ≤ now'
        · exact ⟨k, Nat.le_trans (Nat.le_succ j) jk, Or.inl ⟨now', wn, step'⟩⟩
        · have lower : w.val - now'.val < n := by scalar_tac
          obtain ⟨m, km, hm⟩ := ih _ lower k now' rfl step'
          exact ⟨m, Nat.le_trans (Nat.le_succ j) (Nat.le_trans jk km), hm⟩
  intro i set
  cases hv : Sp.wake (c.state i) with
  | none => exact absurd hv set
  | some v =>
    obtain ⟨j, ij, now, vn, step⟩ := fair.wakes i v hv
    by_cases wn : w ≤ now
    · exact ⟨j, ij, Or.inl ⟨now, wn, step⟩⟩
    · obtain ⟨k, jk, hk⟩ := after _ j now rfl step
      exact ⟨k, Nat.le_trans ij jk, hk⟩

end Spec.Course

end Course

/-! ## The stack serves its inner wakes -/

section Pair

variable {A₁ A₂ B X X' U W Y Y' D : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}

/-- `stack_serves`. In a fair course of a pair, from a moment at which either
machine has a wake, and for any `w`: a step of the pair comes at some `now` at
or after `w`; it is a run of each machine's own steps at `now`; and after it
neither machine's wake is due at `now`. Otherwise both wakes become never. -/
theorem Spec.stack_serves (J : Joint Sp₁ Sp₂ f g) (c : (Spec.stack J).Course) (fair : c.Fair)
    (w : U64) {i : Nat}
    (set : Sp₁.wake (c.state i).1 ≠ none ∨ Sp₂.wake (c.state i).2 ≠ none) :
    ∃ j, i ≤ j ∧
      ((∃ now, w ≤ now ∧ c.StepAt j now ∧
          Sp₁.RunAt now (c.state j).1 (c.state (j + 1)).1 ∧
          Sp₂.RunAt now (c.state j).2 (c.state (j + 1)).2 ∧
          ¬ Due (Sp₁.wake (c.state (j + 1)).1) now ∧ ¬ Due (Sp₂.wake (c.state (j + 1)).2) now) ∨
        (Sp₁.wake (c.state j).1 = none ∧ Sp₂.wake (c.state j).2 = none)) := by
  obtain ⟨j, ij, h⟩ := c.serves (Spec.stack_rests J) fair w i (Spec.stackWake_set (Or.inr set))
  refine ⟨j, ij, ?_⟩
  rcases h with ⟨now, wn, step⟩ | none
  · exact Or.inl ⟨now, wn, step, Spec.settle_runs J (Spec.Course.stepAt_spec step)⟩
  · exact Or.inr (Spec.stackWake_none none)

end Pair

/-! ## The fork serves its inner wakes -/

section Fork

variable {A Ap Aq B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}
  {Sp₁ : Spec A B X₁ Y₁ D} {Sp₂ : Spec A B X₂ Y₂ D}
  {SpP : Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Spec Aq X₂' U₂ W₂ Y₂'}
  {f₁ : X₁ → X₁'} {g₁ : Y₁' → Y₁} {f₂ : X₂ → X₂'} {g₂ : Y₂' → Y₂}

/-- What it is for a fork's step at `now`, from moment `j` to `j + 1`, to serve
its three machines: each ran its own steps at `now`, the lower on either of
its faces, and none of their wakes is due at `now` after it. -/
def Spec.ForkServed (Sp₁ : Spec A B X₁ Y₁ D) (Sp₂ : Spec A B X₂ Y₂ D)
    (SpP : Spec Ap X₁' U₁ W₁ Y₁') (SpQ : Spec Aq X₂' U₂ W₂ Y₂') (now : U64)
    (a a' : (A × Ap) × Aq) : Prop :=
  (Sp₁.RunAt₂ Sp₂ now a.1.1 a'.1.1 ∧ SpP.RunAt now a.1.2 a'.1.2 ∧ SpQ.RunAt now a.2 a'.2) ∧
    ¬ Due (Sp₁.wake a'.1.1) now ∧ ¬ Due (SpP.wake a'.1.2) now ∧ ¬ Due (SpQ.wake a'.2) now

/-- `stack_serves` for the fork from above its second upper machine. -/
theorem Spec.forkSecond_serves (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂)
    (c : (Spec.forkSecond J₂).Course) (fair : c.Fair) (w : U64) {i : Nat}
    (set : Sp₁.wake (c.state i).1.1 ≠ none ∨ SpP.wake (c.state i).1.2 ≠ none ∨
      SpQ.wake (c.state i).2 ≠ none) :
    ∃ j, i ≤ j ∧
      ((∃ now, w ≤ now ∧ c.StepAt j now ∧
          Spec.ForkServed Sp₁ Sp₂ SpP SpQ now (c.state j) (c.state (j + 1))) ∨
        (Sp₁.wake (c.state j).1.1 = none ∧ SpP.wake (c.state j).1.2 = none ∧
          SpQ.wake (c.state j).2 = none)) := by
  obtain ⟨j, ij, h⟩ :=
    c.serves (Spec.forkSecond_rests J₂) fair w i (Spec.fork_wake_set (f₁ := f₁) (g₁ := g₁) set)
  refine ⟨j, ij, ?_⟩
  rcases h with ⟨now, wn, step⟩ | none
  · exact Or.inl ⟨now, wn, step, Spec.forkSecond_settle_runs J₂ (Spec.Course.stepAt_spec step)⟩
  · exact Or.inr (Spec.fork_wake_none (f₁ := f₁) (g₁ := g₁) none)

/-- `stack_serves` for the fork from above its first upper machine. -/
theorem Spec.forkFirst_serves (J₁ : Joint Sp₁ SpP f₁ g₁)
    (c : (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).Course) (fair : c.Fair) (w : U64) {i : Nat}
    (set : Sp₁.wake (c.state i).1.1 ≠ none ∨ SpP.wake (c.state i).1.2 ≠ none ∨
      SpQ.wake (c.state i).2 ≠ none) :
    ∃ j, i ≤ j ∧
      ((∃ now, w ≤ now ∧ c.StepAt j now ∧
          Spec.ForkServed Sp₁ Sp₂ SpP SpQ now (c.state j) (c.state (j + 1))) ∨
        (Sp₁.wake (c.state j).1.1 = none ∧ SpP.wake (c.state j).1.2 = none ∧
          SpQ.wake (c.state j).2 = none)) := by
  obtain ⟨j, ij, h⟩ :=
    c.serves (Spec.forkFirst_rests J₁) fair w i (Spec.fork_wake_set (f₁ := f₁) (g₁ := g₁) set)
  refine ⟨j, ij, ?_⟩
  rcases h with ⟨now, wn, step⟩ | none
  · exact Or.inl ⟨now, wn, step, Spec.forkFirst_settle_runs J₁ (Spec.Course.stepAt_spec step)⟩
  · exact Or.inr (Spec.fork_wake_none (f₁ := f₁) (g₁ := g₁) none)

end Fork

#print axioms Spec.Course.serves
#print axioms Spec.stack_serves
#print axioms Spec.forkSecond_serves
#print axioms Spec.forkFirst_serves

end Machines
