module
public import FullStack.Contracts
@[expose] public section

/-! Two machines that meet their contracts, joined at a boundary that meets
its contract, are one machine that meets the same contract. The tower is
this step three times. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace FullStack

open Machines

/-! ## `Starts` under a change of configuration -/

section Starts

variable {Cfg Cfg' S A B U W D : Type} {new : Cfg → Result (Option S)}
  {Sp : Cfg → Spec A B U W D} {R : S → A → Prop} {V V' : Cfg → Prop}

/-- A constructor that refuses only configurations outside `V` refuses only
configurations outside anything narrower. -/
theorem starts_narrow (h : Starts new Sp R V) (hv : ∀ cfg, V' cfg → V cfg) :
    Starts new Sp R V' := by
  intro cfg
  obtain ⟨result, e, start⟩ := h cfg
  refine ⟨result, e, ?_⟩
  cases result with
  | none => exact fun v => start (hv cfg v)
  | some s => exact start

/-- A constructor that first computes its configuration from another. -/
theorem starts_comap (h : Starts new Sp R V) (k : Cfg' → Cfg) :
    Starts (fun cfg => new (k cfg)) (fun cfg => Sp (k cfg)) R (fun cfg => V (k cfg)) :=
  fun cfg => h (k cfg)

end Starts

/-! ## One machine -/

section One

variable {Cfg Cfg' S A B U W D : Type}

/-- The machine built from a configuration computed by `k`. -/
def Machine.comap (m : Machine Cfg S A B U W D) (k : Cfg' → Cfg) :
    Machine Cfg' S A B U W D where
  layer := m.layer
  new := fun cfg => m.new (k cfg)
  spec := fun cfg => m.spec (k cfg)
  R := m.R
  Valid := fun cfg => m.Valid (k cfg)

/-- The same machine with validity restated as `V`. -/
def Machine.narrow (m : Machine Cfg S A B U W D) (V : Cfg → Prop) : Machine Cfg S A B U W D where
  layer := m.layer
  new := m.new
  spec := m.spec
  R := m.R
  Valid := V

theorem Machine.Proved.comap {m : Machine Cfg S A B U W D} (h : m.Proved) (k : Cfg' → Cfg) :
    (m.comap k).Proved where
  starts := starts_comap h.starts k
  refines := fun cfg v => h.refines (k cfg) v
  laws := fun cfg v => h.laws (k cfg) v
  progress := fun cfg v => h.progress (k cfg) v

theorem Machine.Proved.narrow {m : Machine Cfg S A B U W D} (h : m.Proved) {V : Cfg → Prop}
    (hv : ∀ cfg, V cfg → m.Valid cfg) : (m.narrow V).Proved where
  starts := starts_narrow h.starts hv
  refines := fun cfg v => h.refines cfg (hv cfg v)
  laws := fun cfg v => h.laws cfg (hv cfg v)
  progress := fun cfg v => h.progress cfg (hv cfg v)

/-- What the contract gives about the translated machine alone. A valid
configuration builds a machine. Whatever a world then does to it (steps from
below and from above on any sources, pulls and skips of its outputs, in any
order), every translated call returns into a state that is related to a spec
state in which the spec's invariant holds. -/
theorem Machine.Proved.reach {m : Machine Cfg S A B U W D} (h : m.Proved) {cfg : Cfg}
    (valid : m.Valid cfg) :
    ∃ s a, m.new cfg = ok (some s) ∧ (m.spec cfg).init a ∧ m.R s a ∧
      ∀ s', Reach m.layer s s' → ∃ a', m.R s' a' ∧ (m.spec cfg).Inv a' := by
  obtain ⟨s, a, e, init, related⟩ := h.starts.related valid
  exact ⟨s, a, e, init, related, fun s' run =>
    (h.refines cfg valid).reach (h.laws cfg valid) related ((h.laws cfg valid).inv_init init) run⟩

end One

/-! ## The pair -/

section Pair

variable {C₁ C₂ L U A₁ A₂ B X Y D Uo W : Type}

/-- A lower and an upper machine as one machine: the translated `Stack` of
the two with the identity join, built by building both, against the pair's
spec. Its configuration is the two configurations; it is valid when both are
and they agree. -/
noncomputable def Machine.stack (l : Machine C₁ L A₁ B X Y D) (u : Machine C₂ U A₂ X Uo W Y)
    (b : Boundary l u) : Machine (C₁ × C₂) (stack.Stack L U (Same X Y)) (A₁ × A₂) B Uo W D where
  layer := l.layer.stack u.layer (same X Y)
  new := stackNew l.new u.new ()
  spec := fun cfg => Spec.stack (b.joint cfg.1 cfg.2)
  R := stackR l.R u.R
  Valid := fun cfg => l.Valid cfg.1 ∧ u.Valid cfg.2 ∧ b.Agree cfg.1 cfg.2

/-- Two machines that start in their specs start, stacked, in the pair's:
`stack_starts`. The pair is refused only when one of its machines is. -/
theorem Machine.stack_starts {l : Machine C₁ L A₁ B X Y D} {u : Machine C₂ U A₂ X Uo W Y}
    {b : Boundary l u} {V₁ : C₁ → Prop} {V₂ : C₂ → Prop} (hl : Starts l.new l.spec l.R V₁)
    (hu : Starts u.new u.spec u.R V₂) :
    Starts (l.stack u b).new (l.stack u b).spec (l.stack u b).R
      (fun cfg => V₁ cfg.1 ∧ V₂ cfg.2) :=
  Machines.stack_starts hl hu () (fun cfg : C₁ × C₂ => b.joint cfg.1 cfg.2)

/-- The pair meets the contract its parts meet. `refines` is `stack_refines`,
`starts` is `stack_starts`, `laws` is `Spec.stack_laws` on the boundary's two
fits, and `progress` is `Spec.stack_progress` on the boundary's `free`. -/
theorem Machine.Proved.stack {l : Machine C₁ L A₁ B X Y D} {u : Machine C₂ U A₂ X Uo W Y}
    {b : Boundary l u} (hl : l.Proved) (hu : u.Proved) (hb : b.Proved) :
    (l.stack u b).Proved where
  starts := starts_narrow (Machine.stack_starts hl.starts hu.starts) (fun _ v => ⟨v.1, v.2.1⟩)
  refines := fun cfg v =>
    stack_refines (hl.refines cfg.1 v.1) (hu.refines cfg.2 v.2.1) (same_refines X Y)
      (hl.laws cfg.1 v.1) (hu.laws cfg.2 v.2.1) (hl.progress cfg.1 v.1)
      (hu.progress cfg.2 v.2.1) (b.joint cfg.1 cfg.2)
  laws := fun cfg v =>
    Spec.stack_laws (hl.laws cfg.1 v.1) (hu.laws cfg.2 v.2.1)
      (hb.fitUp cfg.1 cfg.2 v.1 v.2.1 v.2.2) (hb.fitDown cfg.1 cfg.2 v.1 v.2.1 v.2.2)
      (b.joint cfg.1 cfg.2)
  progress := fun cfg v =>
    Spec.stack_progress (hl.progress cfg.1 v.1) (hu.progress cfg.2 v.2.1)
      (b.joint cfg.1 cfg.2) (hb.free cfg.1 cfg.2 v.1 v.2.1 v.2.2)

#print axioms Machine.Proved.stack

end Pair

/-! ## `Free` at an outer boundary

The second and third boundaries of the tower have a pair below them, so the
`Free` that `Spec.stack_progress` takes there is stated over the pair's
states and the pair's wake. It is not the `Free` of the two machines that
touch. `free_over_pair` reduces it to the `Free` of the two that touch, the lowest
machine's progress, and one case they do not cover: all three machines hold
an item for a neighbor and no neighbor has room. -/

section Ring

variable {A₁ A₂ A₃ B X X' Y Y' D T T' V V' U W : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' T V Y'} {Sp₃ : Spec A₃ T' U W V'}
  {f : X → X'} {g : Y' → Y} {f₂ : T → T'} {g₂ : V' → V}

variable (Sp₁ Sp₂ Sp₃ f g f₂ g₂) in
/-- Three machines in a row never wait in a ring. When each inner side
holds an item and no inner side has room for it, something else can clear
one of the three: an output of the whole, a wake, or a machine that is
spent. -/
def Ring : Prop :=
  ∀ a : (A₁ × A₂) × A₃, Sp₁.stackInv Sp₂ f g a.1 → Sp₂.stackInv Sp₃ f₂ g₂ (a.1.2, a.2) →
    Sp₁.up.holds a.1.1 → ¬ Sp₂.roomBelow a.1.2 → Sp₂.down.holds a.1.2 → ¬ Sp₁.roomAbove a.1.1 →
    Sp₂.up.holds a.1.2 → ¬ Sp₃.roomBelow a.2 → Sp₃.down.holds a.2 → ¬ Sp₂.roomAbove a.1.2 →
    Sp₃.up.holds a.2 ∨ Sp₁.down.holds a.1.1 ∨ Sp₁.wake a.1.1 ≠ none ∨ Sp₂.wake a.1.2 ≠ none ∨
      Sp₃.wake a.2 ≠ none ∨ Sp₁.spent a.1.1 ∨ Sp₂.spent a.1.2 ∨ Sp₃.spent a.2

/-- `Free` between a pair and the machine above it, from the `Free` of the
two that touch, the lowest machine's progress, and `Ring`. -/
theorem free_over_pair (J : Joint Sp₁ Sp₂ f g) (P₁ : Sp₁.Progress)
    (free₂ : Sp₂.Free Sp₃ f₂ g₂)
    (ring : Ring Sp₁ Sp₂ Sp₃ f g f₂ g₂) : (Spec.stack J).Free Sp₃ f₂ g₂ := by
  rintro a ⟨i₁₂, i₃, e₁, e₂, as₁, as₂⟩ hu nr hd nra
  have i₂₃ : Sp₂.stackInv Sp₃ f₂ g₂ (a.1.2, a.2) := ⟨i₁₂.2.1, i₃, e₁, e₂, as₁, as₂⟩
  have set := Spec.stackWake_set (Sp₁ := Sp₁) (Sp₂ := Sp₂) (a := a.1)
  have lowerWake : Sp₁.wake a.1.1 ≠ none → Sp₁.stackWake Sp₂ a.1 ≠ none :=
    fun h => set (Or.inr (Or.inl h))
  have upperWake : Sp₂.wake a.1.2 ≠ none → Sp₁.stackWake Sp₂ a.1 ≠ none :=
    fun h => set (Or.inr (Or.inr h))
  rcases free₂ (a.1.2, a.2) i₂₃ hu nr hd nra with h | h | h | h | h | h
  · exact Or.inl h
  · -- The middle machine holds an item for the lowest.
    by_cases r₁ : Sp₁.roomAbove a.1.1
    · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inr ⟨h, r₁⟩)))))
    · rcases P₁.blocked i₁₂.1 (Or.inr r₁) with k | k | k | k
      · by_cases r₂ : Sp₂.roomBelow a.1.2
        · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inl ⟨k, r₂⟩)))))
        · rcases ring a i₁₂ i₂₃ k r₂ h r₁ hu nr hd nra with m | m | m | m | m | m | m | m
          · exact Or.inl m
          · exact Or.inr (Or.inl m)
          · exact Or.inr (Or.inr (Or.inl (lowerWake m)))
          · exact Or.inr (Or.inr (Or.inl (upperWake m)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl m)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl m)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr m)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr m))))
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl (lowerWake k)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl k)))))
  · exact Or.inr (Or.inr (Or.inl (upperWake h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

#print axioms free_over_pair

end Ring

end FullStack
