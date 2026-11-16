module
public import Aeneas
@[expose] public section

/-! What a machine is specified to do, and how the specs of a lower and an
upper machine combine into the spec of the pair. Spec level only: nothing
here reads a translation. -/

open Aeneas.Std

namespace Machines

/-! ## Ranks -/

/-- A well-founded strict order. A machine that does something at the same
moment without taking an input lowers its rank, so stepping machines until
they are quiet ends. -/
structure Rank (K : Type) where
  lt : K → K → Prop
  wf : WellFounded lt
  trans : ∀ {x y z}, lt x y → lt y z → lt x z

namespace Rank

variable {K K₁ K₂ : Type}

def le (r : Rank K) (x y : K) : Prop := r.lt x y ∨ x = y

theorem irrefl (r : Rank K) (x : K) : ¬ r.lt x x := fun h =>
  (r.wf.apply x).rec (motive := fun y _ => ¬ r.lt y y)
    (fun y _ ih hy => ih y hy hy) h

theorem le_refl (r : Rank K) (x : K) : r.le x x := Or.inr rfl

theorem le_of_lt {r : Rank K} {x y : K} (h : r.lt x y) : r.le x y := Or.inl h

theorem le_trans {r : Rank K} {x y z : K} (h₁ : r.le x y) (h₂ : r.le y z) :
    r.le x z := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (r.trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

theorem lt_of_lt_of_le {r : Rank K} {x y z : K} (h₁ : r.lt x y) (h₂ : r.le y z) :
    r.lt x z := by
  rcases h₂ with h₂ | rfl
  · exact r.trans h₁ h₂
  · exact h₁

theorem lt_of_le_of_lt {r : Rank K} {x y z : K} (h₁ : r.le x y) (h₂ : r.lt y z) :
    r.lt x z := by
  rcases h₁ with h₁ | rfl
  · exact r.trans h₁ h₂
  · exact h₂

/-- The lexicographic rank on pairs. -/
def lex (r₁ : Rank K₁) (r₂ : Rank K₂) : Rank (K₁ × K₂) where
  lt := Prod.Lex r₁.lt r₂.lt
  wf := ⟨fun (a, b) => Prod.lexAccessible (r₁.wf.apply a) r₂.wf.apply b⟩
  trans := by
    intro x y z h₁ h₂
    rw [Prod.lex_def] at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact Or.inl (r₁.trans h₁ h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, r₂.trans h₁ h₂⟩

theorem lex_lt_of_fst {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h : r₁.lt x.1 y.1) : (lex r₁ r₂).lt x y :=
  Prod.lex_def.mpr (Or.inl h)

theorem lex_lt_of_snd {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (e : x.1 = y.1) (h : r₂.lt x.2 y.2) : (lex r₁ r₂).lt x y :=
  Prod.lex_def.mpr (Or.inr ⟨e, h⟩)

/-- A pair is no higher when its first part went down, or stayed and its
second part did not go up. -/
theorem lex_le {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h₁ : r₁.le x.1 y.1) (h₂ : x.1 = y.1 → r₂.le x.2 y.2) : (lex r₁ r₂).le x y := by
  rcases h₁ with h₁ | e
  · exact Or.inl (lex_lt_of_fst h₁)
  · rcases h₂ e with h₂ | e₂
    · exact Or.inl (lex_lt_of_snd e h₂)
    · exact Or.inr (Prod.ext e e₂)

end Rank

/-! ## Pulls -/

/-- From `b`, a run of pulls gives `xs` in order and ends at `b'`. Pulls that
give nothing may come anywhere in the run. -/
inductive Gives {B T : Type} (give : B → Option T → B → Prop) : B → List T → B → Prop
  | nil (b : B) : Gives give b [] b
  | some {b b₁ b₂ : B} {x : T} {xs : List T} :
      give b (.some x) b₁ → Gives give b₁ xs b₂ → Gives give b (x :: xs) b₂
  | none {b b₁ b₂ : B} {xs : List T} :
      give b .none b₁ → Gives give b₁ xs b₂ → Gives give b xs b₂

theorem Gives.append {B T : Type} {give : B → Option T → B → Prop}
    {b b₁ b₂ : B} {xs ys : List T}
    (h₁ : Gives give b xs b₁) (h₂ : Gives give b₁ ys b₂) :
    Gives give b (xs ++ ys) b₂ := by
  induction h₁ with
  | nil => exact h₂
  | some hg _ ih => exact Gives.some hg (ih h₂)
  | none hg _ ih => exact Gives.none hg (ih h₂)

/-- What a pull from a source is specified to do. A pull that gives an item
lowers the rank; a pull that gives nothing does not raise it. -/
structure Outlet (B T : Type) where
  K : Type
  rank : Rank K
  measure : B → K
  give : B → Option T → B → Prop
  some_lt : ∀ {b b' : B} {x : T}, give b (.some x) b' → rank.lt (measure b') (measure b)
  none_le : ∀ {b b' : B}, give b .none b' → rank.le (measure b') (measure b)

theorem Outlet.gives_le {B T : Type} (O : Outlet B T) {b b' : B} {xs : List T}
    (h : Gives O.give b xs b') : O.rank.le (O.measure b') (O.measure b) := by
  induction h with
  | nil => exact Rank.le_refl _ _
  | some hg _ ih => exact Rank.le_trans ih (Rank.le_of_lt (O.some_lt hg))
  | none hg _ ih => exact Rank.le_trans ih (O.none_le hg)

theorem Outlet.gives_lt {B T : Type} (O : Outlet B T) {b b' : B} {xs : List T}
    (h : Gives O.give b xs b') (ne : xs ≠ []) : O.rank.lt (O.measure b') (O.measure b) := by
  induction h with
  | nil => exact absurd rfl ne
  | some hg hs _ => exact Rank.lt_of_le_of_lt (O.gives_le hs) (O.some_lt hg)
  | none hg _ ih => exact Rank.lt_of_lt_of_le (ih ne) (O.none_le hg)

/-! ## Specs -/

/-- A machine's spec. `take a now xs a'`: a step at `now` takes `xs` from its
inputs. `out.give a o a'`: a pull of its outputs gives `o`. `heard` and
`said` are what it has taken and given so far. `Assumes` is what it needs of
the inputs it ever takes, `Guarantees` what it promises of the outputs it
ever gives, and `Inv` holds in every state a run of the spec reaches. -/
structure Spec (A In Out : Type) where
  init : A → Prop
  take : A → U64 → List In → A → Prop
  out : Outlet A Out
  heard : A → List In
  said : A → List Out
  Inv : A → Prop
  Assumes : List In → Prop
  Guarantees : List Out → Prop

/-- The facts every spec must prove about itself. -/
structure Spec.Laws {A In Out : Type} (Sp : Spec A In Out) : Prop where
  init_heard : ∀ {a}, Sp.init a → Sp.heard a = []
  init_said : ∀ {a}, Sp.init a → Sp.said a = []
  take_heard : ∀ {a now xs a'}, Sp.take a now xs a' → Sp.heard a' = Sp.heard a ++ xs
  take_said : ∀ {a now xs a'}, Sp.take a now xs a' → Sp.said a' = Sp.said a
  take_nil : ∀ {a now a'}, Sp.take a now [] a' →
    Sp.out.rank.le (Sp.out.measure a') (Sp.out.measure a)
  give_heard : ∀ {a o a'}, Sp.out.give a o a' → Sp.heard a' = Sp.heard a
  give_said : ∀ {a o a'}, Sp.out.give a o a' → Sp.said a' = Sp.said a ++ o.toList
  inv_init : ∀ {a}, Sp.init a → Sp.Inv a
  inv_take : ∀ {a now xs a'}, Sp.Inv a → Sp.take a now xs a' → Sp.Inv a'
  inv_give : ∀ {a o a'}, Sp.Inv a → Sp.out.give a o a' → Sp.Inv a'
  guarantees : ∀ {a}, Sp.Inv a → Sp.Guarantees (Sp.said a)

namespace Spec

variable {A In Out : Type} {Sp : Spec A In Out}

theorem Laws.gives_heard (L : Sp.Laws) {a a' : A} {xs : List Out}
    (h : Gives Sp.out.give a xs a') : Sp.heard a' = Sp.heard a := by
  induction h with
  | nil => rfl
  | some hg _ ih => rw [ih, L.give_heard hg]
  | none hg _ ih => rw [ih, L.give_heard hg]

theorem Laws.gives_said (L : Sp.Laws) {a a' : A} {xs : List Out}
    (h : Gives Sp.out.give a xs a') : Sp.said a' = Sp.said a ++ xs := by
  induction h with
  | nil => simp
  | some hg _ ih => rw [ih, L.give_said hg]; simp
  | none hg _ ih => rw [ih, L.give_said hg]; simp

theorem Laws.gives_inv (L : Sp.Laws) {a a' : A} {xs : List Out}
    (h : Gives Sp.out.give a xs a') (ha : Sp.Inv a) : Sp.Inv a' := by
  induction h with
  | nil => exact ha
  | some hg _ ih => exact ih (L.inv_give ha hg)
  | none hg _ ih => exact ih (L.inv_give ha hg)

end Spec

/-! ## The pair -/

/-- Runs of steps, each taking some inputs; the run takes them all in order. -/
inductive Rounds {X In : Type} (round : X → List In → X → Prop) : X → List In → X → Prop
  | nil (x : X) : Rounds round x [] x
  | cons {x y z : X} {xs ys : List In} :
      round x xs y → Rounds round y ys z → Rounds round x (xs ++ ys) z

variable {A₁ A₂ In Mid Out : Type}

/-- One round of a pair: the lower takes `xs` from the pair's inputs, then
the upper takes `mids`, which the lower gives. -/
def Spec.round (Sp₁ : Spec A₁ In Mid) (Sp₂ : Spec A₂ Mid Out) (now : U64)
    (a : A₁ × A₂) (xs : List In) (a' : A₁ × A₂) : Prop :=
  ∃ m₁ mids, Sp₁.take a.1 now xs m₁ ∧ Gives Sp₁.out.give m₁ mids a'.1 ∧
    Sp₂.take a.2 now mids a'.2

/-- The pair's outputs are the upper's. Its rank is the lower's, then the
upper's. -/
def Spec.overOut (Sp₁ : Spec A₁ In Mid) (Sp₂ : Spec A₂ Mid Out) : Outlet (A₁ × A₂) Out where
  K := Sp₁.out.K × Sp₂.out.K
  rank := Rank.lex Sp₁.out.rank Sp₂.out.rank
  measure a := (Sp₁.out.measure a.1, Sp₂.out.measure a.2)
  give a o a' := a'.1 = a.1 ∧ Sp₂.out.give a.2 o a'.2
  some_lt := by
    intro b b' x ⟨e, h⟩
    exact Rank.lex_lt_of_snd (congrArg Sp₁.out.measure e) (Sp₂.out.some_lt h)
  none_le := by
    intro b b' ⟨e, h⟩
    exact Rank.lex_le (by rw [e]; exact Rank.le_refl _ _) (fun _ => Sp₂.out.none_le h)

/-- The spec of a lower and an upper machine stepped together: a step is a
run of rounds; the pair takes what the lower takes and gives what the upper
gives. In every state it reaches, the upper has heard exactly what the lower
said, and that satisfies what the upper assumes. -/
def Spec.over (Sp₁ : Spec A₁ In Mid) (Sp₂ : Spec A₂ Mid Out) : Spec (A₁ × A₂) In Out where
  init a := Sp₁.init a.1 ∧ Sp₂.init a.2
  take a now xs a' := Rounds (Sp₁.round Sp₂ now) a xs a'
  out := Sp₁.overOut Sp₂
  heard a := Sp₁.heard a.1
  said a := Sp₂.said a.2
  Inv a := Sp₁.Inv a.1 ∧ Sp₂.Inv a.2 ∧ Sp₂.heard a.2 = Sp₁.said a.1 ∧
    Sp₂.Assumes (Sp₂.heard a.2)
  Assumes := Sp₁.Assumes
  Guarantees := Sp₂.Guarantees

namespace Spec

variable {Sp₁ : Spec A₁ In Mid} {Sp₂ : Spec A₂ Mid Out}

/-- A round that takes no input does not raise the pair's rank. -/
theorem round_nil_le (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) {now : U64} {a a' : A₁ × A₂}
    (h : Sp₁.round Sp₂ now a [] a') :
    (Sp₁.overOut Sp₂).rank.le ((Sp₁.overOut Sp₂).measure a') ((Sp₁.overOut Sp₂).measure a) := by
  obtain ⟨m₁, mids, h₁, hg, h₂⟩ := h
  have e₁ := L₁.take_nil h₁
  have g₁ := Sp₁.out.gives_le hg
  cases mids with
  | nil =>
    exact Rank.lex_le (Rank.le_trans g₁ e₁) (fun _ => L₂.take_nil h₂)
  | cons x xs =>
    exact Rank.le_of_lt (Rank.lex_lt_of_fst
      (Rank.lt_of_lt_of_le (Sp₁.out.gives_lt hg (List.cons_ne_nil _ _)) e₁))

theorem rounds_nil_le (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) {now : U64} {a a' : A₁ × A₂}
    {xs : List In} (h : Rounds (Sp₁.round Sp₂ now) a xs a') (e : xs = []) :
    (Sp₁.overOut Sp₂).rank.le ((Sp₁.overOut Sp₂).measure a') ((Sp₁.overOut Sp₂).measure a) := by
  induction h with
  | nil => exact Rank.le_refl _ _
  | @cons x y z xs ys hr _ ih =>
    obtain ⟨ex, ey⟩ := List.append_eq_nil_iff.mp e
    subst ex
    exact Rank.le_trans (ih ey) (round_nil_le L₁ L₂ hr)

/-- What a round does to the bookkeeping and the invariant. -/
theorem round_laws (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws)
    (fit : ∀ tr, Sp₁.Guarantees tr → Sp₂.Assumes tr)
    {now : U64} {a a' : A₁ × A₂} {xs : List In} (h : Sp₁.round Sp₂ now a xs a') :
    Sp₁.heard a'.1 = Sp₁.heard a.1 ++ xs ∧ Sp₂.said a'.2 = Sp₂.said a.2 ∧
    ((Sp₁.over Sp₂).Inv a → (Sp₁.over Sp₂).Inv a') := by
  obtain ⟨m₁, mids, h₁, hg, h₂⟩ := h
  refine ⟨by rw [L₁.gives_heard hg, L₁.take_heard h₁], L₂.take_said h₂, ?_⟩
  rintro ⟨i₁, i₂, e, _⟩
  have j₁ : Sp₁.Inv a'.1 := L₁.gives_inv hg (L₁.inv_take i₁ h₁)
  have e' : Sp₂.heard a'.2 = Sp₁.said a'.1 := by
    rw [L₂.take_heard h₂, L₁.gives_said hg, L₁.take_said h₁, e]
  exact ⟨j₁, L₂.inv_take i₂ h₂, e', by rw [e']; exact fit _ (L₁.guarantees j₁)⟩

/-- The pair's spec keeps the laws, given that what the lower guarantees is
what the upper assumes. -/
theorem over_laws (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws)
    (fit : ∀ tr, Sp₁.Guarantees tr → Sp₂.Assumes tr) : (Sp₁.over Sp₂).Laws where
  init_heard h := L₁.init_heard h.1
  init_said h := L₂.init_said h.2
  take_heard := by
    intro a now xs a' h
    induction h with
    | nil => simp [Spec.over]
    | cons hr _ ih =>
      simp only [Spec.over] at ih ⊢
      rw [ih, (round_laws L₁ L₂ fit hr).1, List.append_assoc]
  take_said := by
    intro a now xs a' h
    induction h with
    | nil => rfl
    | cons hr _ ih =>
      simp only [Spec.over] at ih ⊢
      rw [ih, (round_laws L₁ L₂ fit hr).2.1]
  take_nil h := rounds_nil_le L₁ L₂ h rfl
  give_heard h := by simp only [Spec.over, Spec.overOut] at h ⊢; rw [h.1]
  give_said h := L₂.give_said h.2
  inv_init := by
    intro a ⟨h₁, h₂⟩
    have e : Sp₂.heard a.2 = Sp₁.said a.1 := by rw [L₂.init_heard h₂, L₁.init_said h₁]
    have j₁ := L₁.inv_init h₁
    exact ⟨j₁, L₂.inv_init h₂, e, by rw [e]; exact fit _ (L₁.guarantees j₁)⟩
  inv_take := by
    intro a now xs a' ha h
    induction h with
    | nil => exact ha
    | cons hr _ ih => exact ih ((round_laws L₁ L₂ fit hr).2.2 ha)
  inv_give := by
    intro a o a' ⟨i₁, i₂, e, hs⟩ ⟨e₁, hg⟩
    refine ⟨e₁ ▸ i₁, L₂.inv_give i₂ hg, ?_, ?_⟩
    · rw [L₂.give_heard hg, e₁, e]
    · rw [L₂.give_heard hg]; exact hs
  guarantees h := L₂.guarantees h.2.1

end Spec

end Machines
