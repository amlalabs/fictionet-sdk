module
public import Aeneas
@[expose] public section

/-! What a two-way machine is specified to do, and how the specs of a lower
and an upper machine combine into the spec of the pair, which is again the
spec of a two-way machine. Spec level only: nothing here reads a
translation. -/

open Aeneas.Std

namespace Machines

/-! ## Ranks -/

/-- A well-founded strict order. Stepping machines until they are quiet ends
because every step that does something lowers a rank. -/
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

/-- `x` is no higher than `y`, and lower when `strict` holds. -/
def Falls (r : Rank K) (strict : Prop) (x y : K) : Prop :=
  r.le x y ∧ (strict → r.lt x y)

theorem Falls.of_lt {r : Rank K} {p : Prop} {x y : K} (h : r.lt x y) : r.Falls p x y :=
  ⟨Or.inl h, fun _ => h⟩

theorem Falls.same (r : Rank K) {p : Prop} (x : K) (h : ¬ p) : r.Falls p x x :=
  ⟨Or.inr rfl, fun hp => absurd hp h⟩

theorem Falls.mono {r : Rank K} {p q : Prop} {x y : K} (h : r.Falls p x y) (pq : q → p) :
    r.Falls q x y :=
  ⟨h.1, fun hq => h.2 (pq hq)⟩

theorem Falls.trans {r : Rank K} {p q : Prop} {x y z : K}
    (h₁ : r.Falls p x y) (h₂ : r.Falls q y z) : r.Falls (p ∨ q) x z :=
  ⟨le_trans h₁.1 h₂.1, fun h => h.elim
    (fun hp => lt_of_lt_of_le (h₁.2 hp) h₂.1) (fun hq => lt_of_le_of_lt h₁.1 (h₂.2 hq))⟩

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

theorem lex_le_fst {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h : (lex r₁ r₂).le x y) : r₁.le x.1 y.1 := by
  rcases h with h | rfl
  · rcases Prod.lex_def.mp h with h | ⟨e, _⟩
    · exact Or.inl h
    · exact Or.inr e
  · exact Or.inr rfl

/-- A pair's two parts, each no higher or the first lower. -/
theorem lex_cases {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h : (lex r₁ r₂).le x y) : r₁.lt x.1 y.1 ∨ (x.1 = y.1 ∧ r₂.le x.2 y.2) := by
  rcases h with h | rfl
  · rcases Prod.lex_def.mp h with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inl h⟩
  · exact Or.inr ⟨rfl, Or.inr rfl⟩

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

/-- If each pull lowers a rank when it gives an item and does not raise it
otherwise, a run of pulls lowers it when it gives any item. -/
theorem Gives.falls {B T K : Type} {give : B → Option T → B → Prop} {r : Rank K} {μ : B → K}
    (step : ∀ {b o b'}, give b o b' → r.Falls (o.isSome = true) (μ b') (μ b))
    {b b' : B} {xs : List T} (h : Gives give b xs b') : r.Falls (xs ≠ []) (μ b') (μ b) := by
  induction h with
  | nil => exact Rank.Falls.same r _ (fun h => h rfl)
  | some hg _ ih =>
    exact Rank.Falls.of_lt (Rank.lt_of_le_of_lt ih.1 ((step hg).2 rfl))
  | none hg _ ih =>
    exact ⟨Rank.le_trans ih.1 (step hg).1,
      fun ne => Rank.lt_of_lt_of_le (ih.2 ne) (step hg).1⟩

/-- What a pull from a source is specified to do. A pull that gives an item
lowers the rank; a pull that gives nothing does not raise it. -/
structure Outlet (B T : Type) where
  K : Type
  rank : Rank K
  measure : B → K
  give : B → Option T → B → Prop
  some_lt : ∀ {b b' : B} {x : T}, give b (.some x) b' → rank.lt (measure b') (measure b)
  none_le : ∀ {b b' : B}, give b .none b' → rank.le (measure b') (measure b)

namespace Outlet

variable {B T T' : Type}

theorem gives_falls (O : Outlet B T) {b b' : B} {xs : List T} (h : Gives O.give b xs b') :
    O.rank.Falls (xs ≠ []) (O.measure b') (O.measure b) :=
  Gives.falls (fun {_ o _} hg => by
    cases o with
    | none => exact ⟨O.none_le hg, fun e => by cases e⟩
    | some x => exact Rank.Falls.of_lt (O.some_lt hg)) h

/-- The same source with every item passed through `f`. -/
def map (O : Outlet B T) (f : T → T') : Outlet B T' where
  K := O.K
  rank := O.rank
  measure := O.measure
  give b o b' := ∃ o₀, O.give b o₀ b' ∧ o = o₀.map f
  some_lt := by
    rintro b b' x ⟨o₀, h, e⟩
    cases o₀ with
    | none => cases e
    | some y => exact O.some_lt h
  none_le := by
    rintro b b' ⟨o₀, h, e⟩
    cases o₀ with
    | none => exact O.none_le h
    | some y => cases e

theorem gives_of_map {O : Outlet B T} {f : T → T'} {b b' : B} {ys : List T'}
    (h : Gives (O.map f).give b ys b') : ∃ xs, ys = xs.map f ∧ Gives O.give b xs b' := by
  induction h with
  | nil b => exact ⟨[], rfl, Gives.nil b⟩
  | some hg _ ih =>
    obtain ⟨xs, rfl, hs⟩ := ih
    obtain ⟨o₀, h₀, e⟩ := hg
    cases o₀ with
    | none => cases e
    | some y =>
      cases e
      exact ⟨y :: xs, rfl, Gives.some h₀ hs⟩
  | none hg _ ih =>
    obtain ⟨xs, rfl, hs⟩ := ih
    obtain ⟨o₀, h₀, e⟩ := hg
    cases o₀ with
    | none => exact ⟨xs, rfl, Gives.none h₀ hs⟩
    | some y => cases e

end Outlet

/-! ## Specs -/

/-- What a machine has taken and given so far, on each of its four sides. -/
structure Trace (B U W D : Type) where
  /-- Taken from below. -/
  below : List B
  /-- Given up. -/
  up : List U
  /-- Taken from above. -/
  above : List W
  /-- Given down. -/
  down : List D

/-- A two-way machine's spec. It takes `B`s from below and `W`s from above,
and gives `U`s up and `D`s down.

`takeBelow a now xs did a'`: a step at `now` on inputs from below takes `xs`,
and `did` says whether the step answered that it did something. `takeAbove`
is the same for inputs from above. `up.give a o a'` and `down.give a o a'`: a
pull of its upward or downward outputs gives `o`. `Inv` holds in every state
a run reaches. `AssumesBelow` and `AssumesAbove` are what it needs of
everything it ever takes; `GuaranteesUp` and `GuaranteesDown` are what it
promises of everything it ever gives. -/
structure Spec (A B U W D : Type) where
  init : A → Prop
  Inv : A → Prop
  takeBelow : A → U64 → List B → Bool → A → Prop
  takeAbove : A → U64 → List W → Bool → A → Prop
  /-- Room for the most one input can require, before inspecting it. -/
  roomBelow : A → Prop
  roomAbove : A → Prop
  /-- The next requested step when the machine has done no work. -/
  wake : A → Option U64
  /-- Enabled work that needs no new input at this time. -/
  pending : A → U64 → Prop
  /-- A terminal resource limit, after which no input is taken. -/
  spent : A → Prop
  sameButClock : A → A → Prop
  up : Outlet A U
  down : Outlet A D
  trace : A → Trace B U W D
  AssumesBelow : List B → Prop
  AssumesAbove : List W → Prop
  GuaranteesUp : List U → Prop
  GuaranteesDown : List D → Prop

/-- Construction returns normally for every configuration. It relates
every constructed machine to an initial spec state, and refuses only
invalid configurations. The spec family converts configuration on the
spec side, without prescribing a state abstraction to the implementation. -/
def Starts {Cfg S A B U W D : Type} (new : Cfg → Result (Option S))
    (Sp : Cfg → Spec A B U W D) (R : S → A → Prop) (Valid : Cfg → Prop) : Prop :=
  ∀ cfg, ∃ result, new cfg = .ok result ∧ match result with
    | some s => ∃ a, (Sp cfg).init a ∧ R s a
    | none => ¬ Valid cfg

/-- A valid configuration rules out an empty implementation relation. -/
theorem Starts.related {Cfg S A B U W D : Type} {new : Cfg → Result (Option S)}
    {Sp : Cfg → Spec A B U W D} {R : S → A → Prop} {Valid : Cfg → Prop}
    (h : Starts new Sp R Valid) {cfg : Cfg} (valid : Valid cfg) :
    ∃ s a, new cfg = .ok (some s) ∧ (Sp cfg).init a ∧ R s a := by
  obtain ⟨result, e, start⟩ := h cfg
  cases result with
  | none => exact False.elim (start valid)
  | some s =>
    obtain ⟨a, init, related⟩ := start
    exact ⟨s, a, e, init, related⟩

#print axioms Starts.related

/-- Capacity and local progress, on both input sides. A blocked stack can
also clear space by doing internal work before an external output is ready. -/
structure Spec.Progress {A B U W D : Type} (Sp : Spec A B U W D) : Prop where
  blocked : ∀ a, Sp.Inv a → (¬ Sp.roomBelow a ∨ ¬ Sp.roomAbove a) →
    (∃ o a', Sp.up.give a (some o) a') ∨ (∃ o a', Sp.down.give a (some o) a') ∨
      (∃ now, Sp.pending a now) ∨ Sp.spent a
  works : ∀ {a now a'}, Sp.Inv a → Sp.pending a now →
    ¬ Sp.takeBelow a now [] false a' ∧ ¬ Sp.takeAbove a now [] false a'
  quiet : ∀ {a now a'},
    (Sp.takeBelow a now [] false a' ∨ Sp.takeAbove a now [] false a') → Sp.sameButClock a a'

/-- The facts every spec must prove about itself. -/
structure Spec.Laws {A B U W D : Type} (Sp : Spec A B U W D) : Prop where
  init_trace : ∀ {a}, Sp.init a → Sp.trace a = ⟨[], [], [], []⟩
  takeBelow : ∀ {a now xs did a'}, Sp.takeBelow a now xs did a' →
    Sp.trace a' = { Sp.trace a with below := (Sp.trace a).below ++ xs }
  takeAbove : ∀ {a now ws did a'}, Sp.takeAbove a now ws did a' →
    Sp.trace a' = { Sp.trace a with above := (Sp.trace a).above ++ ws }
  giveUp : ∀ {a o a'}, Sp.up.give a o a' →
    Sp.trace a' = { Sp.trace a with up := (Sp.trace a).up ++ o.toList }
  giveDown : ∀ {a o a'}, Sp.down.give a o a' →
    Sp.trace a' = { Sp.trace a with down := (Sp.trace a).down ++ o.toList }
  inv_init : ∀ {a}, Sp.init a → Sp.Inv a
  inv_takeBelow : ∀ {a now xs did a'}, Sp.Inv a → Sp.takeBelow a now xs did a' → Sp.Inv a'
  inv_takeAbove : ∀ {a now ws did a'}, Sp.Inv a → Sp.takeAbove a now ws did a' → Sp.Inv a'
  inv_giveUp : ∀ {a o a'}, Sp.Inv a → Sp.up.give a o a' → Sp.Inv a'
  inv_giveDown : ∀ {a o a'}, Sp.Inv a → Sp.down.give a o a' → Sp.Inv a'
  guarantees : ∀ {a}, Sp.Inv a →
    Sp.GuaranteesUp (Sp.trace a).up ∧ Sp.GuaranteesDown (Sp.trace a).down

namespace Spec.Laws

variable {A B U W D : Type} {Sp : Spec A B U W D}

theorem givesUp (L : Sp.Laws) {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') :
    Sp.trace a' = { Sp.trace a with up := (Sp.trace a).up ++ xs } ∧ (Sp.Inv a → Sp.Inv a') := by
  induction h with
  | nil => simp
  | some hg _ ih =>
    exact ⟨by rw [ih.1, L.giveUp hg]; simp, fun i => ih.2 (L.inv_giveUp i hg)⟩
  | none hg _ ih =>
    exact ⟨by rw [ih.1, L.giveUp hg]; simp, fun i => ih.2 (L.inv_giveUp i hg)⟩

theorem givesDown (L : Sp.Laws) {a a' : A} {xs : List D} (h : Gives Sp.down.give a xs a') :
    Sp.trace a' = { Sp.trace a with down := (Sp.trace a).down ++ xs } ∧
      (Sp.Inv a → Sp.Inv a') := by
  induction h with
  | nil => simp
  | some hg _ ih =>
    exact ⟨by rw [ih.1, L.giveDown hg]; simp, fun i => ih.2 (L.inv_giveDown i hg)⟩
  | none hg _ ih =>
    exact ⟨by rw [ih.1, L.giveDown hg]; simp, fun i => ih.2 (L.inv_giveDown i hg)⟩

end Spec.Laws

/-- A step takes a finite prefix, reserving room before each item, then
does its timer work. Transitions queue their outputs in the protocol state;
the outlets expose them only when a neighbor pulls. -/
inductive Spec.Takes {A In Out B : Type} (T : A → In → List Out → A → Prop)
    (input : U64 → B → In) (room : A → Prop)
    (tick : A → U64 → Bool → A → Prop) (now : U64) :
    A → List B → Bool → A → Prop
  | done {a a' did} : tick a now did a' → Takes T input room tick now a [] did a'
  | take {a a₁ a' x xs did} : room a → T a (input now x) [] a₁ →
      Takes T input room tick now a₁ xs did a' → Takes T input room tick now a (x :: xs) true a'

/-- Keep a protocol's transitions and queues while using the common
machine obligation shape. Input transitions have no externally pulled
output; any replies they create stay in the state's output queues. -/
def Spec.ofTransitions {A In Out B U W D : Type}
    (T : A → In → List Out → A → Prop) (below : U64 → B → In) (above : U64 → W → In)
    (tick : A → U64 → Bool → A → Prop)
    (init Inv roomBelow roomAbove : A → Prop) (wake : A → Option U64)
    (pending : A → U64 → Prop) (spent : A → Prop) (sameButClock : A → A → Prop)
    (up : Outlet A U) (down : Outlet A D) (trace : A → Trace B U W D)
    (AssumesBelow : List B → Prop) (AssumesAbove : List W → Prop)
    (GuaranteesUp : List U → Prop) (GuaranteesDown : List D → Prop) : Spec A B U W D where
  init := init
  Inv := Inv
  takeBelow a now := Takes T below roomBelow tick now a
  takeAbove a now := Takes T above roomAbove tick now a
  roomBelow := roomBelow
  roomAbove := roomAbove
  wake := wake
  pending := pending
  spent := spent
  sameButClock := sameButClock
  up := up
  down := down
  trace := trace
  AssumesBelow := AssumesBelow
  AssumesAbove := AssumesAbove
  GuaranteesUp := GuaranteesUp
  GuaranteesDown := GuaranteesDown

/-- An idle step consumes no input. -/
theorem Spec.Takes.quiet {A In Out B : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → Prop} {tick : A → U64 → Bool → A → Prop}
    {now : U64} {a a' : A} {xs : List B} (h : Takes T input room tick now a xs false a') :
    xs = [] ∧ tick a now false a' := by
  cases h with
  | done h => exact ⟨rfl, h⟩

#print axioms Spec.Takes.quiet

/-- Express a spec over the items a translated machine can hold. The
extra trace records those items before conversion; conversions need not
be injective. This is ghost history, not additional machine storage. -/
def Spec.over {A B U W D B' U' W' D' : Type} (Sp : Spec A B U W D)
    (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) :
    Spec (A × Trace B' U' W' D') B' U' W' D' where
  init a := Sp.init a.1 ∧ a.2 = ⟨[], [], [], []⟩
  Inv a := Sp.Inv a.1 ∧
    Trace.mk (a.2.below.map b) (a.2.up.map u) (a.2.above.map w) (a.2.down.map d) =
      Sp.trace a.1
  takeBelow a now xs did a' := Sp.takeBelow a.1 now (xs.map b) did a'.1 ∧
    a'.2 = { a.2 with below := a.2.below ++ xs }
  takeAbove a now xs did a' := Sp.takeAbove a.1 now (xs.map w) did a'.1 ∧
    a'.2 = { a.2 with above := a.2.above ++ xs }
  roomBelow a := Sp.roomBelow a.1
  roomAbove a := Sp.roomAbove a.1
  wake a := Sp.wake a.1
  pending a := Sp.pending a.1
  spent a := Sp.spent a.1
  sameButClock a a' := Sp.sameButClock a.1 a'.1 ∧ a.2 = a'.2
  up :=
    { K := Sp.up.K
      rank := Sp.up.rank
      measure a := Sp.up.measure a.1
      give a o a' := Sp.up.give a.1 (o.map u) a'.1 ∧
        a'.2 = { a.2 with up := a.2.up ++ o.toList }
      some_lt h := Sp.up.some_lt h.1
      none_le h := Sp.up.none_le h.1 }
  down :=
    { K := Sp.down.K
      rank := Sp.down.rank
      measure a := Sp.down.measure a.1
      give a o a' := Sp.down.give a.1 (o.map d) a'.1 ∧
        a'.2 = { a.2 with down := a.2.down ++ o.toList }
      some_lt h := Sp.down.some_lt h.1
      none_le h := Sp.down.none_le h.1 }
  trace a := a.2
  AssumesBelow xs := Sp.AssumesBelow (xs.map b)
  AssumesAbove xs := Sp.AssumesAbove (xs.map w)
  GuaranteesUp xs := Sp.GuaranteesUp (xs.map u)
  GuaranteesDown xs := Sp.GuaranteesDown (xs.map d)

/-- Conversion keeps every trace, invariant and neighbor law. -/
theorem Spec.over_laws {A B U W D B' U' W' D' : Type} {Sp : Spec A B U W D}
    (L : Sp.Laws) (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) :
    (Sp.over b u w d).Laws where
  init_trace h := h.2
  takeBelow h := h.2
  takeAbove h := h.2
  giveUp h := h.2
  giveDown h := h.2
  inv_init := by
    rintro a ⟨init, trace⟩
    exact ⟨L.inv_init init, by simp [trace, L.init_trace init]⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨inv, trace⟩ ⟨take, taken⟩
    refine ⟨L.inv_takeBelow inv take, ?_⟩
    rw [taken, L.takeBelow take, ← trace]
    simp
  inv_takeAbove := by
    rintro a now xs did a' ⟨inv, trace⟩ ⟨take, taken⟩
    refine ⟨L.inv_takeAbove inv take, ?_⟩
    rw [taken, L.takeAbove take, ← trace]
    simp
  inv_giveUp := by
    rintro a o a' ⟨inv, trace⟩ ⟨give, given⟩
    refine ⟨L.inv_giveUp inv give, ?_⟩
    rw [given, L.giveUp give, ← trace]
    cases o <;> simp
  inv_giveDown := by
    rintro a o a' ⟨inv, trace⟩ ⟨give, given⟩
    refine ⟨L.inv_giveDown inv give, ?_⟩
    rw [given, L.giveDown give, ← trace]
    cases o <;> simp
  guarantees := by
    rintro a ⟨inv, trace⟩
    have promises := L.guarantees inv
    rw [← trace] at promises
    exact promises

#print axioms Spec.over_laws

/-- Conversion preserves room, wakes and all three progress laws. -/
theorem Spec.over_progress {A B U W D B' U' W' D' : Type} {Sp : Spec A B U W D}
    (P : Sp.Progress) (u : U' → U) (d : D' → D)
    (uCover : ∀ a o a', Sp.Inv a → Sp.up.give a (some o) a' → ∃ x, u x = o)
    (dCover : ∀ a o a', Sp.Inv a → Sp.down.give a (some o) a' → ∃ x, d x = o)
    (b : B' → B) (w : W' → W) :
    (Sp.over b u w d).Progress where
  blocked := by
    rintro a inv blocked
    rcases P.blocked a.1 inv.1 blocked with up | down | work | spent
    · obtain ⟨o, a', give⟩ := up
      obtain ⟨o', rfl⟩ := uCover _ _ _ inv.1 give
      exact Or.inl ⟨o', (a', { a.2 with up := a.2.up ++ [o'] }), give, rfl⟩
    · obtain ⟨o, a', give⟩ := down
      obtain ⟨o', rfl⟩ := dCover _ _ _ inv.1 give
      exact Or.inr (Or.inl ⟨o', (a', { a.2 with down := a.2.down ++ [o'] }), give, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl work))
    · exact Or.inr (Or.inr (Or.inr spent))
  works := by
    intro a now a' inv pending
    have works := P.works (a' := a'.1) inv.1 pending
    exact ⟨fun h => works.1 h.1, fun h => works.2 h.1⟩
  quiet := by
    rintro a now a' (h | h)
    · exact ⟨P.quiet (Or.inl h.1), by simpa using h.2.symm⟩
    · exact ⟨P.quiet (Or.inr h.1), by simpa using h.2.symm⟩

#print axioms Spec.over_progress

/-! ## Two machines settling

`settle` runs a first and a second machine. Each round, the first takes the
inputs, the second takes what the first gives it, and the first takes what
the second gives back. A `Talk` names those five parts. -/

/-- The parts of two machines that one `settle` uses. -/
structure Talk (F G I T R : Type) where
  /-- The first machine's step on the inputs. -/
  take : F → U64 → List I → Bool → F → Prop
  /-- What the first gives the second. -/
  give : Outlet F T
  /-- The second machine's step on what the first gives. -/
  hear : G → U64 → List T → Bool → G → Prop
  /-- What the second gives back. -/
  reply : Outlet G R
  /-- The first machine's step on what the second gives back. -/
  back : F → U64 → List R → Bool → F → Prop

/-- One round. `did` says whether any of the three steps did something. -/
def Talk.round {F G I T R : Type} (t : Talk F G I T R) (now : U64)
    (a : F × G) (xs : List I) (did : Bool) (a' : F × G) : Prop :=
  ∃ f₁ d₁ ts f₂ d₂ g₁ rs d₃,
    t.take a.1 now xs d₁ f₁ ∧ Gives t.give.give f₁ ts f₂ ∧ t.hear a.2 now ts d₂ g₁ ∧
    Gives t.reply.give g₁ rs a'.2 ∧ t.back f₂ now rs d₃ a'.1 ∧ did = (d₁ || d₂ || d₃)

/-- A run of rounds. It takes every round's inputs in order, and `did` says
whether any round did something. -/
inductive Rounds {X I : Type} (round : X → List I → Bool → X → Prop) :
    X → List I → Bool → X → Prop
  | nil (x : X) : Rounds round x [] false x
  | cons {x y z : X} {xs ys : List I} {d e : Bool} :
      round x xs d y → Rounds round y ys e z → Rounds round x (xs ++ ys) (d || e) z

/-- Why a `settle` ends: a rank on the two machines together that no part of
a round raises when the inputs give nothing, and that every part lowers when
it moves an item or says it did something. -/
structure Talk.Ends {F G I T R K : Type} (t : Talk F G I T R) (rank : Rank K)
    (μ : F × G → K) : Prop where
  take : ∀ {f now did f'} (g : G), t.take f now [] did f' →
    rank.Falls (did = true) (μ (f', g)) (μ (f, g))
  hear : ∀ {f ts f' g now did g'}, Gives t.give.give f ts f' → t.hear g now ts did g' →
    rank.Falls (ts ≠ [] ∨ did = true) (μ (f', g')) (μ (f, g))
  back : ∀ {g rs g' f now did f'}, Gives t.reply.give g rs g' → t.back f now rs did f' →
    rank.Falls (rs ≠ [] ∨ did = true) (μ (f', g')) (μ (f, g))

namespace Talk.Ends

variable {F G I T R K : Type} {t : Talk F G I T R} {rank : Rank K} {μ : F × G → K}

/-- A round on no inputs does not raise the rank, and lowers it if it did
something. -/
theorem round (E : t.Ends rank μ) {now : U64} {a a' : F × G} {did : Bool}
    (h : t.round now a [] did a') : rank.Falls (did = true) (μ a') (μ a) := by
  obtain ⟨f₁, d₁, ts, f₂, d₂, g₁, rs, d₃, h₁, h₂, h₃, h₄, h₅, rfl⟩ := h
  refine ((E.back h₄ h₅).trans ((E.hear h₂ h₃).trans (E.take a.2 h₁))).mono ?_
  cases d₁ <;> cases d₂ <;> cases d₃ <;> simp

theorem rounds (E : t.Ends rank μ) {now : U64} {a a' : F × G} {xs : List I} {did : Bool}
    (h : Rounds (t.round now) a xs did a') (e : xs = []) :
    rank.Falls (did = true) (μ a') (μ a) := by
  induction h with
  | nil => exact Rank.Falls.same rank _ (by simp)
  | @cons x y z xs ys d₁ d₂ hr _ ih =>
    obtain ⟨ex, ey⟩ := List.append_eq_nil_iff.mp e
    subst ex
    refine ((ih ey).trans (E.round hr)).mono ?_
    cases d₁ <;> cases d₂ <;> simp

end Talk.Ends

/-! ## The pair -/

section Pair

variable {A₁ A₂ B X X' U W Y Y' D : Type}
variable (Sp₁ : Spec A₁ B X Y D) (Sp₂ : Spec A₂ X' U W Y') (f : X → X') (g : Y' → Y)

/-- A step of the pair from below: the lower machine is first. What it gives
up passes through `f`; what the upper gives down passes through `g`. -/
def Spec.talkUp : Talk A₁ A₂ B X' Y where
  take := Sp₁.takeBelow
  give := Sp₁.up.map f
  hear := Sp₂.takeBelow
  reply := Sp₂.down.map g
  back := Sp₁.takeAbove

/-- A step of the pair from above: the upper machine is first. -/
def Spec.talkDown : Talk A₂ A₁ W Y X' where
  take := Sp₂.takeAbove
  give := Sp₂.down.map g
  hear := Sp₁.takeAbove
  reply := Sp₁.up.map f
  back := Sp₂.takeBelow

/-- The rank of an adjacent pair: one rank on the two machines together
under which both ways of stepping the pair end, and which a pull of the
pair's outputs lowers. Each adjacent pair owes one. -/
structure Joint where
  K : Type
  rank : Rank K
  measure : A₁ × A₂ → K
  up : (Sp₁.talkUp Sp₂ f g).Ends rank measure
  down : (Sp₁.talkDown Sp₂ f g).Ends rank (fun a => measure (a.2, a.1))
  giveUp : ∀ {a₂ o a₂'} (a₁ : A₁), Sp₂.up.give a₂ o a₂' →
    rank.Falls (o.isSome = true) (measure (a₁, a₂')) (measure (a₁, a₂))
  giveDown : ∀ {a₁ o a₁'} (a₂ : A₂), Sp₁.down.give a₁ o a₁' →
    rank.Falls (o.isSome = true) (measure (a₁', a₂)) (measure (a₁, a₂))

/-- The pair's trace: the lower machine's two lower sides and the upper
machine's two upper sides. -/
def Spec.stackTrace (a : A₁ × A₂) : Trace B U W D :=
  ⟨(Sp₁.trace a.1).below, (Sp₂.trace a.2).up, (Sp₂.trace a.2).above, (Sp₁.trace a.1).down⟩

/-- What holds in every state the pair reaches: each machine's own
invariant; the upper has taken from below exactly what the lower gave up,
through `f`; the lower has taken from above exactly what the upper gave
down, through `g`; and both meet what their takers assume. -/
def Spec.stackInv (a : A₁ × A₂) : Prop :=
  Sp₁.Inv a.1 ∧ Sp₂.Inv a.2 ∧
  (Sp₂.trace a.2).below = (Sp₁.trace a.1).up.map f ∧
  (Sp₁.trace a.1).above = (Sp₂.trace a.2).down.map g ∧
  Sp₂.AssumesBelow (Sp₂.trace a.2).below ∧ Sp₁.AssumesAbove (Sp₁.trace a.1).above

variable {Sp₁ Sp₂ f g}

/-- The spec of a lower and an upper machine as one machine. A step from
below or from above is a run of rounds. The pair takes from below what the
lower takes and from above what the upper takes; it gives up what the upper
gives and down what the lower gives. -/
def Spec.stack (J : Joint Sp₁ Sp₂ f g) : Spec (A₁ × A₂) B U W D where
  init a := Sp₁.init a.1 ∧ Sp₂.init a.2
  Inv := Sp₁.stackInv Sp₂ f g
  takeBelow a now xs did a' := Rounds ((Sp₁.talkUp Sp₂ f g).round now) a xs did a'
  takeAbove a now ws did a' := Rounds ((Sp₁.talkDown Sp₂ f g).round now) (a.2, a.1) ws did (a'.2, a'.1)
  roomBelow a := Sp₁.roomBelow a.1
  roomAbove a := Sp₂.roomAbove a.2
  wake a := match Sp₁.wake a.1, Sp₂.wake a.2 with
    | none, w => w
    | w, none => w
    | some x, some y => some (if x ≤ y then x else y)
  pending a now := Sp₁.pending a.1 now ∨ Sp₂.pending a.2 now ∨
    (∃ x a₁', Sp₁.up.give a.1 (some x) a₁' ∧ Sp₂.roomBelow a.2) ∨
    (∃ y a₂', Sp₂.down.give a.2 (some y) a₂' ∧ Sp₁.roomAbove a.1)
  spent a := Sp₁.spent a.1 ∨ Sp₂.spent a.2
  sameButClock a a' := Sp₁.sameButClock a.1 a'.1 ∧ Sp₂.sameButClock a.2 a'.2
  up :=
    { K := J.K
      rank := J.rank
      measure := J.measure
      give := fun a o a' => ∃ a₂', Sp₂.up.give a.2 o a₂' ∧ a' = (a.1, a₂')
      some_lt := by
        rintro a _ x ⟨a₂', h, rfl⟩
        exact (J.giveUp a.1 h).2 rfl
      none_le := by
        rintro a _ ⟨a₂', h, rfl⟩
        exact (J.giveUp a.1 h).1 }
  down :=
    { K := J.K
      rank := J.rank
      measure := J.measure
      give := fun a o a' => ∃ a₁', Sp₁.down.give a.1 o a₁' ∧ a' = (a₁', a.2)
      some_lt := by
        rintro a _ x ⟨a₁', h, rfl⟩
        exact (J.giveDown a.2 h).2 rfl
      none_le := by
        rintro a _ ⟨a₁', h, rfl⟩
        exact (J.giveDown a.2 h).1 }
  trace := Sp₁.stackTrace Sp₂
  AssumesBelow := Sp₁.AssumesBelow
  AssumesAbove := Sp₂.AssumesAbove
  GuaranteesUp := Sp₂.GuaranteesUp
  GuaranteesDown := Sp₁.GuaranteesDown

/-! ### The pair's spec keeps the laws -/

variable (Sp₁ Sp₂ f g) in
/-- From `a` to `a'` the pair took `xs` from below and `ws` from above, gave
nothing, and kept its invariant. -/
def Keeps (a a' : A₁ × A₂) (xs : List B) (ws : List W) : Prop :=
  Sp₁.stackTrace Sp₂ a' = { Sp₁.stackTrace Sp₂ a with
    below := (Sp₁.stackTrace Sp₂ a).below ++ xs
    above := (Sp₁.stackTrace Sp₂ a).above ++ ws } ∧
  (Sp₁.stackInv Sp₂ f g a → Sp₁.stackInv Sp₂ f g a')

theorem Keeps.refl (a : A₁ × A₂) : Keeps Sp₁ Sp₂ f g a a [] [] :=
  ⟨by simp, id⟩

theorem Keeps.trans {a b c : A₁ × A₂} {xs xs' : List B} {ws ws' : List W}
    (h₁ : Keeps Sp₁ Sp₂ f g a b xs ws) (h₂ : Keeps Sp₁ Sp₂ f g b c xs' ws') :
    Keeps Sp₁ Sp₂ f g a c (xs ++ xs') (ws ++ ws') :=
  ⟨by rw [h₂.1, h₁.1]; simp, fun i => h₂.2 (h₁.2 i)⟩

section Moves

variable (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws)
  (fitUp : ∀ tr, Sp₁.GuaranteesUp tr → Sp₂.AssumesBelow (tr.map f))
  (fitDown : ∀ tr, Sp₂.GuaranteesDown tr → Sp₁.AssumesAbove (tr.map g))

include L₁ in
/-- The lower machine steps on the pair's inputs from below. -/
theorem keeps_below {a₁ a₁' : A₁} {a₂ : A₂} {now : U64} {xs : List B} {did : Bool}
    (h : Sp₁.takeBelow a₁ now xs did a₁') :
    Keeps Sp₁ Sp₂ f g (a₁, a₂) (a₁', a₂) xs [] := by
  have e := L₁.takeBelow h
  refine ⟨by simp [Spec.stackTrace, e], ?_⟩
  rintro ⟨i₁, i₂, lu, ld, au, ad⟩
  simp only [] at lu ld au ad
  refine ⟨L₁.inv_takeBelow i₁ h, i₂, ?_, ?_, au, ?_⟩
  · simpa [e] using lu
  · simpa [e] using ld
  · simpa [e] using ad

include L₂ in
/-- The upper machine steps on the pair's inputs from above. -/
theorem keeps_above {a₁ : A₁} {a₂ a₂' : A₂} {now : U64} {ws : List W} {did : Bool}
    (h : Sp₂.takeAbove a₂ now ws did a₂') :
    Keeps Sp₁ Sp₂ f g (a₁, a₂) (a₁, a₂') [] ws := by
  have e := L₂.takeAbove h
  refine ⟨by simp [Spec.stackTrace, e], ?_⟩
  rintro ⟨i₁, i₂, lu, ld, au, ad⟩
  simp only [] at lu ld au ad
  refine ⟨i₁, L₂.inv_takeAbove i₂ h, ?_, ?_, ?_, ad⟩
  · simpa [e] using lu
  · simpa [e] using ld
  · simpa [e] using au

include L₁ L₂ fitUp in
/-- The upper machine steps on what the lower gives up. -/
theorem keeps_up {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {ts : List X'} {did : Bool}
    (hg : Gives (Sp₁.up.map f).give a₁ ts a₁') (h : Sp₂.takeBelow a₂ now ts did a₂') :
    Keeps Sp₁ Sp₂ f g (a₁, a₂) (a₁', a₂') [] [] := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  clear hg
  have hg := hm
  have e₁ := (L₁.givesUp hg).1
  have e₂ := L₂.takeBelow h
  refine ⟨by simp [Spec.stackTrace, e₁, e₂], ?_⟩
  rintro ⟨i₁, i₂, lu, ld, au, ad⟩
  simp only [] at lu ld au ad
  have j₁ := (L₁.givesUp hg).2 i₁
  have link : (Sp₂.trace a₂').below = (Sp₁.trace a₁').up.map f := by simp [e₁, e₂, lu]
  refine ⟨j₁, L₂.inv_takeBelow i₂ h, link, ?_, ?_, ?_⟩
  · simpa [e₁, e₂] using ld
  · simp only []
    rw [link]
    exact fitUp _ (L₁.guarantees j₁).1
  · simpa [e₁] using ad

include L₁ L₂ fitDown in
/-- The lower machine steps on what the upper gives down. -/
theorem keeps_down {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {rs : List Y} {did : Bool}
    (hg : Gives (Sp₂.down.map g).give a₂ rs a₂') (h : Sp₁.takeAbove a₁ now rs did a₁') :
    Keeps Sp₁ Sp₂ f g (a₁, a₂) (a₁', a₂') [] [] := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  clear hg
  have hg := hm
  have e₂ := (L₂.givesDown hg).1
  have e₁ := L₁.takeAbove h
  refine ⟨by simp [Spec.stackTrace, e₁, e₂], ?_⟩
  rintro ⟨i₁, i₂, lu, ld, au, ad⟩
  simp only [] at lu ld au ad
  have j₂ := (L₂.givesDown hg).2 i₂
  have link : (Sp₁.trace a₁').above = (Sp₂.trace a₂').down.map g := by simp [e₁, e₂, ld]
  refine ⟨L₁.inv_takeAbove i₁ h, j₂, ?_, link, ?_, ?_⟩
  · simpa [e₁, e₂] using lu
  · simpa [e₂] using au
  · simp only []
    rw [link]
    exact fitDown _ (L₂.guarantees j₂).2

include L₁ L₂ fitUp fitDown in
theorem keeps_roundUp {a a' : A₁ × A₂} {now : U64} {xs : List B} {did : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).round now a xs did a') : Keeps Sp₁ Sp₂ f g a a' xs [] := by
  obtain ⟨f₁, d₁, ts, f₂, d₂, g₁, rs, d₃, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  have k := ((keeps_below (Sp₂ := Sp₂) (f := f) (g := g) (a₂ := a.2) L₁ h₁).trans
    (keeps_up L₁ L₂ fitUp h₂ h₃)).trans (keeps_down L₁ L₂ fitDown h₄ h₅)
  simp only [List.append_nil] at k
  exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_roundDown {a a' : A₂ × A₁} {now : U64} {ws : List W} {did : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).round now a ws did a') :
    Keeps Sp₁ Sp₂ f g (a.2, a.1) (a'.2, a'.1) [] ws := by
  obtain ⟨f₁, d₁, ts, f₂, d₂, g₁, rs, d₃, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  have k := ((keeps_above (Sp₁ := Sp₁) (f := f) (g := g) (a₁ := a.2) L₂ h₁).trans
    (keeps_down L₁ L₂ fitDown h₂ h₃)).trans (keeps_up L₁ L₂ fitUp h₄ h₅)
  simp only [List.append_nil] at k
  exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_roundsUp {a a' : A₁ × A₂} {now : U64} {xs : List B} {did : Bool}
    (h : Rounds ((Sp₁.talkUp Sp₂ f g).round now) a xs did a') :
    Keeps Sp₁ Sp₂ f g a a' xs [] := by
  induction h with
  | nil => exact Keeps.refl _
  | cons hr _ ih =>
    have k := (keeps_roundUp L₁ L₂ fitUp fitDown hr).trans ih
    simp only [List.append_nil] at k
    exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_roundsDown {a a' : A₂ × A₁} {now : U64} {ws : List W} {did : Bool}
    (h : Rounds ((Sp₁.talkDown Sp₂ f g).round now) a ws did a') :
    Keeps Sp₁ Sp₂ f g (a.2, a.1) (a'.2, a'.1) [] ws := by
  induction h with
  | nil => exact Keeps.refl _
  | cons hr _ ih =>
    have k := (keeps_roundDown L₁ L₂ fitUp fitDown hr).trans ih
    simp only [List.append_nil] at k
    exact k

include L₁ L₂ fitUp fitDown in
/-- The pair's spec keeps the laws, given that what each machine guarantees
its neighbor is, through the join, what the neighbor assumes. -/
theorem Spec.stack_laws (J : Joint Sp₁ Sp₂ f g) : (Spec.stack J).Laws where
  init_trace := by
    rintro a ⟨h₁, h₂⟩
    show Sp₁.stackTrace Sp₂ a = _
    simp [Spec.stackTrace, L₁.init_trace h₁, L₂.init_trace h₂]
  takeBelow h := by
    have k := (keeps_roundsUp L₁ L₂ fitUp fitDown h).1
    simp only [List.append_nil] at k
    exact k
  takeAbove h := by
    have k := (keeps_roundsDown L₁ L₂ fitUp fitDown h).1
    simp only [List.append_nil] at k
    exact k
  giveUp := by
    rintro a o _ ⟨a₂', h, rfl⟩
    simp [Spec.stack, Spec.stackTrace, L₂.giveUp h]
  giveDown := by
    rintro a o _ ⟨a₁', h, rfl⟩
    simp [Spec.stack, Spec.stackTrace, L₁.giveDown h]
  inv_init := by
    rintro a ⟨h₁, h₂⟩
    have j₁ := L₁.inv_init h₁
    have j₂ := L₂.inv_init h₂
    have e₁ := L₁.init_trace h₁
    have e₂ := L₂.init_trace h₂
    refine ⟨j₁, j₂, by simp [e₁, e₂], by simp [e₁, e₂], ?_, ?_⟩
    · have := fitUp _ (L₁.guarantees j₁).1
      simpa [e₁, e₂] using this
    · have := fitDown _ (L₂.guarantees j₂).2
      simpa [e₁, e₂] using this
  inv_takeBelow i h := (keeps_roundsUp L₁ L₂ fitUp fitDown h).2 i
  inv_takeAbove i h := (keeps_roundsDown L₁ L₂ fitUp fitDown h).2 i
  inv_giveUp := by
    rintro ⟨a₁, a₂⟩ o _ ⟨i₁, i₂, lu, ld, au, ad⟩ ⟨a₂', h, rfl⟩
    have e := L₂.giveUp h
    simp only [] at lu ld au ad
    refine ⟨i₁, L₂.inv_giveUp i₂ h, ?_, ?_, ?_, ad⟩
    · simpa [e] using lu
    · simpa [e] using ld
    · simpa [e] using au
  inv_giveDown := by
    rintro ⟨a₁, a₂⟩ o _ ⟨i₁, i₂, lu, ld, au, ad⟩ ⟨a₁', h, rfl⟩
    have e := L₁.giveDown h
    simp only [] at lu ld au ad
    refine ⟨L₁.inv_giveDown i₁ h, i₂, ?_, ?_, au, ?_⟩
    · simpa [e] using lu
    · simpa [e] using ld
    · simpa [e] using ad
  guarantees := by
    rintro a ⟨i₁, i₂, -⟩
    exact ⟨(L₂.guarantees i₂).1, (L₁.guarantees i₁).2⟩

end Moves

end Pair

/-! ## A law that gives every pair its rank

A machine is calm when what it takes from above never raises what it can
still give up at the same moment. Two calm machines have a joint rank, and
their pair is calm, so a stack of calm machines of any depth ends. -/

/-- A calm machine has a rank in two parts, `up` then `rest`. A step that
takes nothing, and a pull that gives nothing, do not raise the whole rank; a
step that says it did something without taking an input, and a pull that
gives an item, lower it. A pull that gives an item up lowers `up`, and a
step from above, whatever it takes, does not raise `up`. -/
structure Calm {A B U W D : Type} (Sp : Spec A B U W D) where
  Kup : Type
  Krest : Type
  rup : Rank Kup
  rrest : Rank Krest
  up : A → Kup
  rest : A → Krest
  takeBelow : ∀ {a now did a'}, Sp.takeBelow a now [] did a' →
    (Rank.lex rup rrest).Falls (did = true) (up a', rest a') (up a, rest a)
  takeAbove : ∀ {a now did a'}, Sp.takeAbove a now [] did a' →
    (Rank.lex rup rrest).Falls (did = true) (up a', rest a') (up a, rest a)
  above_up : ∀ {a now ws did a'}, Sp.takeAbove a now ws did a' → rup.le (up a') (up a)
  giveUp : ∀ {a o a'}, Sp.up.give a o a' →
    (Rank.lex rup rrest).Falls (o.isSome = true) (up a', rest a') (up a, rest a)
  giveUp_up : ∀ {a x a'}, Sp.up.give a (some x) a' → rup.lt (up a') (up a)
  giveDown : ∀ {a o a'}, Sp.down.give a o a' →
    (Rank.lex rup rrest).Falls (o.isSome = true) (up a', rest a') (up a, rest a)

namespace Calm

section One

variable {A B U W D : Type} {Sp : Spec A B U W D} (c : Calm Sp)

theorem givesUp {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') :
    (Rank.lex c.rup c.rrest).Falls (xs ≠ []) (c.up a', c.rest a') (c.up a, c.rest a) :=
  Gives.falls (μ := fun a => (c.up a, c.rest a)) c.giveUp h

theorem givesUp_up {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') :
    c.rup.Falls (xs ≠ []) (c.up a') (c.up a) :=
  Gives.falls (μ := c.up) (fun {_ o _} hg => by
    cases o with
    | none => exact ⟨Rank.lex_le_fst (c.giveUp hg).1, fun e => by cases e⟩
    | some x => exact Rank.Falls.of_lt (c.giveUp_up hg)) h

theorem givesDown {a a' : A} {xs : List D} (h : Gives Sp.down.give a xs a') :
    (Rank.lex c.rup c.rrest).Falls (xs ≠ []) (c.up a', c.rest a') (c.up a, c.rest a) :=
  Gives.falls (μ := fun a => (c.up a, c.rest a)) c.giveDown h

end One

/-! The order on two calm machines: the lower's `up`, the upper's `up`, the
upper's `rest`, the lower's `rest`. -/

section Order

variable {Ku₁ Kr₁ Ku₂ Kr₂ : Type} {ru₁ : Rank Ku₁} {rr₁ : Rank Kr₁} {ru₂ : Rank Ku₂}
  {rr₂ : Rank Kr₂} {u₁ u₁' : Ku₁} {r₁ r₁' : Kr₁} {u₂ u₂' : Ku₂} {r₂ r₂' : Kr₂}

theorem order_lt_of_lt (h : ru₁.lt u₁' u₁) :
    (Rank.lex (Rank.lex ru₁ ru₂) (Rank.lex rr₂ rr₁)).lt
      ((u₁', u₂'), (r₂', r₁')) ((u₁, u₂), (r₂, r₁)) :=
  Rank.lex_lt_of_fst (Rank.lex_lt_of_fst h)

theorem order_lt_of_le_of_lt (h₁ : ru₁.le u₁' u₁)
    (h₂ : (Rank.lex ru₂ rr₂).lt (u₂', r₂') (u₂, r₂)) :
    (Rank.lex (Rank.lex ru₁ ru₂) (Rank.lex rr₂ rr₁)).lt
      ((u₁', u₂'), (r₂', r₁')) ((u₁, u₂), (r₂, r₁)) := by
  rcases h₁ with h₁ | rfl
  · exact order_lt_of_lt h₁
  · rcases Prod.lex_def.mp h₂ with h₂ | ⟨e, h₂⟩
    · exact Rank.lex_lt_of_fst (Rank.lex_lt_of_snd rfl h₂)
    · simp only at e
      subst e
      exact Rank.lex_lt_of_snd rfl (Rank.lex_lt_of_fst h₂)

theorem order_falls {p q : Prop}
    (h₁ : (Rank.lex ru₁ rr₁).Falls p (u₁', r₁') (u₁, r₁))
    (h₂ : (Rank.lex ru₂ rr₂).Falls q (u₂', r₂') (u₂, r₂)) :
    (Rank.lex (Rank.lex ru₁ ru₂) (Rank.lex rr₂ rr₁)).Falls (p ∨ q)
      ((u₁', u₂'), (r₂', r₁')) ((u₁, u₂), (r₂, r₁)) := by
  rcases Rank.lex_cases h₁.1 with l₁ | ⟨e₁, l₁⟩
  · exact Rank.Falls.of_lt (order_lt_of_lt l₁)
  · simp only at e₁ l₁
    subst e₁
    rcases h₂.1 with l₂ | e₂
    · exact Rank.Falls.of_lt (order_lt_of_le_of_lt (Rank.le_refl _ _) l₂)
    · cases e₂
      rcases l₁ with l₁ | rfl
      · exact Rank.Falls.of_lt (Rank.lex_lt_of_snd rfl (Rank.lex_lt_of_snd rfl l₁))
      · exact Rank.Falls.same _ _ (fun h => h.elim
          (fun hp => Rank.irrefl _ _ (h₁.2 hp)) (fun hq => Rank.irrefl _ _ (h₂.2 hq)))

end Order

section Two

variable {A₁ A₂ B X X' U W Y Y' D : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}
  (c₁ : Calm Sp₁) (c₂ : Calm Sp₂)

/-- The rank of a pair of calm machines. -/
abbrev order : Rank ((c₁.Kup × c₂.Kup) × (c₂.Krest × c₁.Krest)) :=
  Rank.lex (Rank.lex c₁.rup c₂.rup) (Rank.lex c₂.rrest c₁.rrest)

abbrev size (a : A₁ × A₂) : (c₁.Kup × c₂.Kup) × (c₂.Krest × c₁.Krest) :=
  ((c₁.up a.1, c₂.up a.2), (c₂.rest a.2, c₁.rest a.1))

/-- The upper machine steps on what the lower gives up. -/
theorem carry_up {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {ts : List X'} {did : Bool}
    (hg : Gives (Sp₁.up.map f).give a₁ ts a₁') (h : Sp₂.takeBelow a₂ now ts did a₂') :
    (order c₁ c₂).Falls (ts ≠ [] ∨ did = true) (size c₁ c₂ (a₁', a₂')) (size c₁ c₂ (a₁, a₂)) := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  by_cases e : ms = []
  · subst e
    exact (order_falls (c₁.givesUp hm) (c₂.takeBelow h)).mono (by simp)
  · exact Rank.Falls.of_lt (order_lt_of_lt ((c₁.givesUp_up hm).2 e))

/-- The lower machine steps on what the upper gives down. -/
theorem carry_down {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {rs : List Y} {did : Bool}
    (hg : Gives (Sp₂.down.map g).give a₂ rs a₂') (h : Sp₁.takeAbove a₁ now rs did a₁') :
    (order c₁ c₂).Falls (rs ≠ [] ∨ did = true) (size c₁ c₂ (a₁', a₂')) (size c₁ c₂ (a₁, a₂)) := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  by_cases e : ms = []
  · subst e
    exact (order_falls (c₁.takeAbove h) (c₂.givesDown hm)).mono (by simp)
  · exact Rank.Falls.of_lt (order_lt_of_le_of_lt (c₁.above_up h) ((c₂.givesDown hm).2 e))

variable (f g) in
/-- Two calm machines have a joint rank. -/
def joint : Joint Sp₁ Sp₂ f g where
  K := (c₁.Kup × c₂.Kup) × (c₂.Krest × c₁.Krest)
  rank := order c₁ c₂
  measure := size c₁ c₂
  up :=
    { take := fun g h =>
        (order_falls (c₁.takeBelow h) (Rank.Falls.same _ (c₂.up g, c₂.rest g) id)).mono
          Or.inl
      hear := fun hg h => carry_up c₁ c₂ hg h
      back := fun hg h => carry_down c₁ c₂ hg h }
  down :=
    { take := fun g h =>
        (order_falls (Rank.Falls.same _ (c₁.up g, c₁.rest g) id) (c₂.takeAbove h)).mono
          Or.inr
      hear := fun hg h => carry_down c₁ c₂ hg h
      back := fun hg h => carry_up c₁ c₂ hg h }
  giveUp := fun a₁ h =>
    (order_falls (Rank.Falls.same _ (c₁.up a₁, c₁.rest a₁) id) (c₂.giveUp h)).mono Or.inr
  giveDown := fun a₂ h =>
    (order_falls (c₁.giveDown h) (Rank.Falls.same _ (c₂.up a₂, c₂.rest a₂) id)).mono Or.inl

/-- A step of the pair from above does not raise what the pair can still
give up. -/
theorem stack_above_up {b b' : A₂ × A₁} {now : U64} {ws : List W} {did : Bool}
    (h : Rounds ((Sp₁.talkDown Sp₂ f g).round now) b ws did b') :
    (Rank.lex c₁.rup c₂.rup).le (c₁.up b'.2, c₂.up b'.1) (c₁.up b.2, c₂.up b.1) := by
  induction h with
  | nil => exact Rank.le_refl _ _
  | @cons x y z xs ys d e hr _ ih =>
    refine Rank.le_trans ih ?_
    obtain ⟨m₂, d₁, ts, m₂', d₂, m₁, rs, d₃, h₁, h₂, h₃, h₄, h₅, -⟩ := hr
    obtain ⟨ds, rfl, k₂⟩ := Outlet.gives_of_map h₂
    obtain ⟨us, rfl, k₄⟩ := Outlet.gives_of_map h₄
    have upper : c₂.rup.le (c₂.up m₂') (c₂.up x.1) :=
      Rank.le_trans (Rank.lex_le_fst (c₂.givesDown k₂).1) (c₂.above_up h₁)
    have lower : c₁.rup.le (c₁.up m₁) (c₁.up x.2) := c₁.above_up h₃
    by_cases e : us = []
    · subst e
      exact Rank.lex_le (Rank.le_trans (c₁.givesUp_up k₄).1 lower)
        (fun _ => Rank.le_trans (Rank.lex_le_fst (c₂.takeBelow h₅).1) upper)
    · exact Rank.le_of_lt (Rank.lex_lt_of_fst
        (Rank.lt_of_lt_of_le ((c₁.givesUp_up k₄).2 e) lower))

variable (f g) in
/-- The pair of two calm machines, with their joint rank, is calm. -/
def stack : Calm (Spec.stack (c₁.joint f g c₂)) where
  Kup := c₁.Kup × c₂.Kup
  Krest := c₂.Krest × c₁.Krest
  rup := Rank.lex c₁.rup c₂.rup
  rrest := Rank.lex c₂.rrest c₁.rrest
  up a := (c₁.up a.1, c₂.up a.2)
  rest a := (c₂.rest a.2, c₁.rest a.1)
  takeBelow h := (c₁.joint f g c₂).up.rounds h rfl
  takeAbove h := (c₁.joint f g c₂).down.rounds h rfl
  above_up h := stack_above_up c₁ c₂ h
  giveUp := by
    rintro a o _ ⟨a₂', h, rfl⟩
    exact (c₁.joint f g c₂).giveUp a.1 h
  giveUp_up := by
    rintro a x _ ⟨a₂', h, rfl⟩
    exact Rank.lex_lt_of_snd rfl (c₂.giveUp_up h)
  giveDown := by
    rintro a o _ ⟨a₁', h, rfl⟩
    exact (c₁.joint f g c₂).giveDown a.2 h

end Two

end Calm

end Machines
