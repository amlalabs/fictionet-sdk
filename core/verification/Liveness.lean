module
public import Machine
@[expose] public section

/-! # Liveness: what a run does sooner or later

A run is an infinite sequence of moments, numbered from zero. A fact about a
moment is a `Nat → Prop`. The rules name no machine, so the same rules serve
every layer: a layer's facts about its own state are facts about the moments
of the world's run, and a refinement that matches moment for moment carries
a liveness fact with no work.

* `Leads P Q`: from every moment at which `P` holds, `Q` holds then or later.
* `Often H`: `H` holds again after every moment. Fair scheduling is `Often`
  of each party's step.
* `Until P Q`: `P` holds from one moment to the next until `Q` does.

The rules:

* `Leads.trans`, `Leads.imp`, `Leads.or`, `Leads.mono`: chaining, weakening,
  cases.
* `Leads.ensure`: `P` holds until `Q`, a helpful moment comes again and
  again, and a helpful moment under `P` brings `Q`. This is the rule for one
  fair step.
* `Leads.after`: `P` holds until `Q`, and from some moment on `P` brings `Q`.
  This is the rule for finite loss: what happens before the loss ends does
  not matter.
* `Leads.rank`: each time, `Q` comes or a rank falls. This is the rule for a
  count of work left. It takes a `Rank`, so `Rank.lex` gives lexicographic
  ranks.

Then a machine's infinite form of `Spec.Run`:

* `Spec.Course`: a machine's states at the moments of a run, and its move at
  each moment, if it moved. A machine that did not move keeps its state, so
  several machines share the moments of one world.
* `Spec.Course.Fair`: the driver does its job. The clock reaches every wake
  the machine reports, and outputs it holds are pulled until it holds none.
-/

open Aeneas.Std

namespace Machines

/-- From every moment at which `P` holds, `Q` holds then or later. -/
def Leads (P Q : Nat → Prop) : Prop := ∀ i, P i → ∃ j, i ≤ j ∧ Q j

/-- `H` holds again after every moment. -/
def Often (H : Nat → Prop) : Prop := ∀ i, ∃ j, i ≤ j ∧ H j

/-- `P` holds from one moment to the next until `Q` does. -/
def Until (P Q : Nat → Prop) : Prop := ∀ i, P i → ¬ Q i → P (i + 1) ∨ Q (i + 1)

namespace Leads

variable {P Q R P' Q' : Nat → Prop}

theorem imp (h : ∀ i, P i → Q i) : Leads P Q := fun i p => ⟨i, Nat.le_refl i, h i p⟩

theorem refl (P : Nat → Prop) : Leads P P := imp fun _ p => p

theorem trans (h₁ : Leads P Q) (h₂ : Leads Q R) : Leads P R := by
  intro i p
  obtain ⟨j, ij, q⟩ := h₁ i p
  obtain ⟨k, jk, r⟩ := h₂ j q
  exact ⟨k, Nat.le_trans ij jk, r⟩

theorem mono (h : Leads P Q) (hp : ∀ i, P' i → P i) (hq : ∀ i, Q i → Q' i) : Leads P' Q' := by
  intro i p
  obtain ⟨j, ij, q⟩ := h i (hp i p)
  exact ⟨j, ij, hq j q⟩

theorem or (h₁ : Leads P R) (h₂ : Leads Q R) : Leads (fun i => P i ∨ Q i) R := by
  intro i pq
  rcases pq with p | q
  · exact h₁ i p
  · exact h₂ i q

/-- Chaining when the first step may already bring the goal. -/
theorem trans_or (h₁ : Leads P (fun i => Q i ∨ R i)) (h₂ : Leads Q R) : Leads P R :=
  trans h₁ (or h₂ (refl R))

end Leads

/-- `P` holds until `Q`: at every later moment `P` still holds, or `Q` held
on the way. -/
theorem Until.reach {P Q : Nat → Prop} (st : Until P Q) {i : Nat} (p : P i) :
    ∀ n, P (i + n) ∨ ∃ j, i ≤ j ∧ j ≤ i + n ∧ Q j := by
  intro n
  induction n with
  | zero => exact .inl p
  | succ n ih =>
    rcases ih with p' | ⟨j, ij, jn, q⟩
    · by_cases q : Q (i + n)
      · exact .inr ⟨i + n, Nat.le_add_right i n, Nat.le_succ _, q⟩
      · rcases st (i + n) p' q with p'' | q'
        · exact .inl p''
        · exact .inr ⟨i + n + 1, Nat.le_add_right i (n + 1), Nat.le_refl _, q'⟩
    · exact .inr ⟨j, ij, Nat.le_trans jn (Nat.le_succ _), q⟩

/-- One fair step. `P` holds until `Q`; a helpful moment comes again and
again; a helpful moment under `P` brings `Q`. -/
theorem Leads.ensure {P Q H : Nat → Prop} (st : Until P Q) (often : Often H)
    (help : ∀ i, P i → H i → ∃ j, i ≤ j ∧ Q j) : Leads P Q := by
  intro i p
  obtain ⟨j, ij, h⟩ := often i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  rcases st.reach p n with p' | ⟨k, ik, _, q⟩
  · obtain ⟨k, jk, q⟩ := help (i + n) p' h
    exact ⟨k, Nat.le_trans ij jk, q⟩
  · exact ⟨k, ik, q⟩

/-- Finite loss. `P` holds until `Q`, and from the moment `n₀` on `P` brings
`Q`. What happens before `n₀` does not matter. -/
theorem Leads.after {P Q : Nat → Prop} (st : Until P Q) (n₀ : Nat)
    (late : ∀ i, n₀ ≤ i → P i → ∃ j, i ≤ j ∧ Q j) : Leads P Q := by
  intro i p
  rcases st.reach p n₀ with p' | ⟨k, ik, _, q⟩
  · obtain ⟨k, jk, q⟩ := late (i + n₀) (Nat.le_add_left n₀ i) p'
    exact ⟨k, Nat.le_trans (Nat.le_add_right i n₀) jk, q⟩
  · exact ⟨k, ik, q⟩

/-- Work left. If, from every moment at which `P` holds with rank `k`, `Q`
comes or `P` holds again with a lower rank, then `P` leads to `Q`. -/
theorem Leads.rank {K : Type} (r : Rank K) (μ : Nat → K) {P Q : Nat → Prop}
    (falls : ∀ k, Leads (fun i => P i ∧ μ i = k) (fun j => Q j ∨ (P j ∧ r.lt (μ j) k))) :
    Leads P Q := by
  have all : ∀ k i, P i → μ i = k → ∃ j, i ≤ j ∧ Q j := by
    intro k
    induction k using r.wf.induction with
    | _ k ih =>
      intro i p e
      obtain ⟨j, ij, q | ⟨p', lower⟩⟩ := falls k i ⟨p, e⟩
      · exact ⟨j, ij, q⟩
      · obtain ⟨m, jm, q⟩ := ih (μ j) lower j p' rfl
        exact ⟨m, Nat.le_trans ij jm, q⟩
  exact fun i p => all (μ i) i p rfl

/-- A fact that, once true, stays true. -/
def Stays (S : Nat → Prop) : Prop := ∀ i, S i → S (i + 1)

theorem Stays.later {S : Nat → Prop} (st : Stays S) {i : Nat} (s : S i) : ∀ n, S (i + n) := by
  intro n
  induction n with
  | zero => exact s
  | succ n ih => exact st (i + n) ih

theorem Stays.le {S : Nat → Prop} (st : Stays S) {i j : Nat} (ij : i ≤ j) (s : S i) : S j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  exact st.later s n

#print axioms Leads.ensure
#print axioms Leads.after
#print axioms Leads.rank

/-! ## Courses -/

/-- One move of a machine, as a neighbor makes it: a step from below or from
above at `now`, which took the items and answered whether it did
something, or a run of pulls of its upward or downward outputs, which gave
the items. -/
inductive Spec.Move (B U W D : Type) where
  | below (now : U64) (xs : List B) (did : Bool)
  | above (now : U64) (ws : List W) (did : Bool)
  | up (xs : List U)
  | down (xs : List D)

/-- What a move is specified to do: the step it is, or the pulls it is. -/
def Spec.Moves {A B U W D : Type} (Sp : Spec A B U W D) (a : A) :
    Spec.Move B U W D → A → Prop
  | .below now xs did, a' => Sp.takeBelow a now xs did a'
  | .above now ws did, a' => Sp.takeAbove a now ws did a'
  | .up xs, a' => Gives Sp.up.give a xs a'
  | .down xs, a' => Gives Sp.down.give a xs a'

/-- A machine's states at the moments of a run, from a start, and its move
at each moment, if it moved. A machine that did not move keeps its state. -/
structure Spec.Course {A B U W D : Type} (Sp : Spec A B U W D) where
  state : Nat → A
  move : Nat → Option (Spec.Move B U W D)
  init : Sp.init (state 0)
  moves : ∀ n m, move n = some m → Sp.Moves (state n) m (state (n + 1))
  rests : ∀ n, move n = none → state (n + 1) = state n

namespace Spec.Course

variable {A B U W D : Type} {Sp : Spec A B U W D}

/-- The machine took a step at moment `n`, from below or from above, at a
time at or after `t`. -/
def SteppedAt (c : Sp.Course) (n : Nat) (t : U64) : Prop :=
  ∃ now, t ≤ now ∧
    ((∃ xs did, c.move n = some (.below now xs did)) ∨
      (∃ ws did, c.move n = some (.above now ws did)))

/-- Fair scheduling of one machine: the driver does its job. The clock
reaches every wake the machine reports, in the only form a 64-bit clock
allows. Outputs the machine holds are pulled until it holds none. -/
structure Fair (c : Sp.Course) : Prop where
  wakes : ∀ i w, Sp.wake (c.state i) = some w → ∃ j, i ≤ j ∧ c.SteppedAt j w
  up : Leads (fun i => Sp.up.holds (c.state i)) (fun j => ¬ Sp.up.holds (c.state j))
  down : Leads (fun i => Sp.down.holds (c.state i)) (fun j => ¬ Sp.down.holds (c.state j))

/-- A wake that is reported is reached by a step at a time at which it has
come. -/
theorem Fair.due {c : Sp.Course} (fair : c.Fair) {i : Nat} {w : U64}
    (e : Sp.wake (c.state i) = some w) :
    ∃ j now, i ≤ j ∧ Due (some w) now ∧
      ((∃ xs did, c.move j = some (.below now xs did)) ∨
        (∃ ws did, c.move j = some (.above now ws did))) := by
  obtain ⟨j, ij, now, le, mv⟩ := fair.wakes i w e
  exact ⟨j, now, ij, le, mv⟩

/-- A run of pulls is a run of the spec. -/
theorem run_gives_up {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') : Sp.Run a a' := by
  induction h with
  | nil => exact .start _
  | some g _ ih => exact Spec.Run.trans (.giveUp (.start _) g) ih
  | none g _ ih => exact Spec.Run.trans (.giveUp (.start _) g) ih

theorem run_gives_down {a a' : A} {xs : List D} (h : Gives Sp.down.give a xs a') :
    Sp.Run a a' := by
  induction h with
  | nil => exact .start _
  | some g _ ih => exact Spec.Run.trans (.giveDown (.start _) g) ih
  | none g _ ih => exact Spec.Run.trans (.giveDown (.start _) g) ih

/-- A move is a run of the spec. -/
theorem run_move {a a' : A} {m : Spec.Move B U W D} (h : Sp.Moves a m a') : Sp.Run a a' := by
  cases m with
  | below now xs did => exact .fromBelow (.start _) h
  | above now ws did => exact .fromAbove (.start _) h
  | up xs => exact run_gives_up h
  | down xs => exact run_gives_down h

/-- One moment of a course is a run of the spec. -/
theorem run_succ (c : Sp.Course) (n : Nat) : Sp.Run (c.state n) (c.state (n + 1)) := by
  cases e : c.move n with
  | none =>
    rw [c.rests n e]
    exact .start _
  | some m => exact run_move (c.moves n m e)

/-- From any moment to a later one, a course is a run of the spec. -/
theorem run_le (c : Sp.Course) {i j : Nat} (ij : i ≤ j) : Sp.Run (c.state i) (c.state j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ij
  induction n with
  | zero => exact .start _
  | succ n ih =>
    exact Spec.Run.trans (ih (Nat.le_add_right i n)) (c.run_succ (i + n))

/-- Every state of a course is reached from the start. The finite form of a
course is `Spec.Run`. -/
theorem run (c : Sp.Course) (n : Nat) : Sp.Run (c.state 0) (c.state n) :=
  c.run_le (Nat.zero_le n)

/-- Every state of a course keeps the invariant. -/
theorem inv (c : Sp.Course) (L : Sp.Laws) (n : Nat) : Sp.Inv (c.state n) :=
  L.run_inv (L.inv_init c.init) (c.run n)

/-- What a machine has taken and given, on each of its four sides, only
grows along a run. -/
theorem trace_run (L : Sp.Laws) {a a' : A} (h : Sp.Run a a') :
    (Sp.trace a).below <+: (Sp.trace a').below ∧ (Sp.trace a).up <+: (Sp.trace a').up ∧
      (Sp.trace a).above <+: (Sp.trace a').above ∧ (Sp.trace a).down <+: (Sp.trace a').down := by
  induction h with
  | start => exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | fromBelow _ t ih =>
    rw [L.takeBelow t]
    exact ⟨ih.1.trans (List.prefix_append _ _), ih.2.1, ih.2.2.1, ih.2.2.2⟩
  | fromAbove _ t ih =>
    rw [L.takeAbove t]
    exact ⟨ih.1, ih.2.1, ih.2.2.1.trans (List.prefix_append _ _), ih.2.2.2⟩
  | giveUp _ g ih =>
    rw [L.giveUp g]
    exact ⟨ih.1, ih.2.1.trans (List.prefix_append _ _), ih.2.2.1, ih.2.2.2⟩
  | giveDown _ g ih =>
    rw [L.giveDown g]
    exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.trans (List.prefix_append _ _)⟩

/-- Along a course, what the machine has taken and given at a moment is a
prefix of what it has taken and given at any later moment. -/
theorem trace_le (c : Sp.Course) (L : Sp.Laws) {i j : Nat} (ij : i ≤ j) :
    (Sp.trace (c.state i)).below <+: (Sp.trace (c.state j)).below ∧
      (Sp.trace (c.state i)).up <+: (Sp.trace (c.state j)).up ∧
      (Sp.trace (c.state i)).above <+: (Sp.trace (c.state j)).above ∧
      (Sp.trace (c.state i)).down <+: (Sp.trace (c.state j)).down :=
  trace_run L (c.run_le ij)

#print axioms trace_le

end Spec.Course

end Machines
