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

/-- What a pull from a source is specified to do. `holds b` says the next
pull gives an item: a pull gives nothing only when it does not hold, and
then changes nothing. A pull that gives an item lowers the rank. -/
structure Outlet (B T : Type) where
  K : Type
  rank : Rank K
  measure : B → K
  give : B → Option T → B → Prop
  holds : B → Prop
  some_lt : ∀ {b b' : B} {x : T}, give b (.some x) b' → rank.lt (measure b') (measure b)
  some_holds : ∀ {b b' : B} {x : T}, give b (.some x) b' → holds b
  none_same : ∀ {b b' : B}, give b .none b' → ¬ holds b ∧ b' = b

namespace Outlet

variable {B T T' : Type}

theorem none_le (O : Outlet B T) {b b' : B} (h : O.give b .none b') :
    O.rank.le (O.measure b') (O.measure b) := by
  rw [(O.none_same h).2]
  exact Or.inr rfl

/-- A source that holds an item gives one. -/
theorem holds_some (O : Outlet B T) {b b' : B} {o : Option T} (hb : O.holds b)
    (h : O.give b o b') : ∃ x, o = some x := by
  cases o with
  | none => exact absurd hb (O.none_same h).1
  | some x => exact ⟨x, rfl⟩

theorem gives_falls (O : Outlet B T) {b b' : B} {xs : List T} (h : Gives O.give b xs b') :
    O.rank.Falls (xs ≠ []) (O.measure b') (O.measure b) :=
  Gives.falls (fun {_ o _} hg => by
    cases o with
    | none => exact ⟨O.none_le hg, fun e => by cases e⟩
    | some x => exact Rank.Falls.of_lt (O.some_lt hg)) h

/-- Pulls that give nothing change nothing. -/
theorem gives_nil (O : Outlet B T) {b b' : B} {xs : List T} (h : Gives O.give b xs b')
    (e : xs = []) : b' = b := by
  induction h with
  | nil => rfl
  | some => cases e
  | none hg _ ih => rw [ih e, (O.none_same hg).2]

/-- The same source with every item passed through `f`. -/
def map (O : Outlet B T) (f : T → T') : Outlet B T' where
  K := O.K
  rank := O.rank
  measure := O.measure
  give b o b' := ∃ o₀, O.give b o₀ b' ∧ o = o₀.map f
  holds := O.holds
  some_lt := by
    rintro b b' x ⟨o₀, h, e⟩
    cases o₀ with
    | none => cases e
    | some y => exact O.some_lt h
  some_holds := by
    rintro b b' x ⟨o₀, h, e⟩
    cases o₀ with
    | none => cases e
    | some y => exact O.some_holds h
  none_same := by
    rintro b b' ⟨o₀, h, e⟩
    cases o₀ with
    | none => exact O.none_same h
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

/-- The outlet holds an item at `b`, and a taker whose room is `room` has
room for whichever item it gives next. -/
def fits (O : Outlet B T) (b : B) (room : T → Prop) : Prop :=
  O.holds b ∧ ∀ (x : T) (b' : B), O.give b (some x) b' → room x

/-- A taker whose room is `room` answers the same for every item the outlet
may give next at `b`. An outlet that gives one item at a time
(`Determined`) has this for every `room`, and so does every `room` that does
not look at the item. -/
def Even (O : Outlet B T) (b : B) (room : T → Prop) : Prop :=
  ∀ (x₁ x₂ : T) (b₁ b₂ : B), O.give b (some x₁) b₁ → O.give b (some x₂) b₂ →
    (room x₁ ↔ room x₂)

/-- The outlet's next item is one item: two pulls from one state give the
same item. -/
def Determined (O : Outlet B T) : Prop :=
  ∀ (b : B) (x₁ x₂ : T) (b₁ b₂ : B), O.give b (some x₁) b₁ → O.give b (some x₂) b₂ → x₁ = x₂

theorem Determined.even {O : Outlet B T} (h : O.Determined) (b : B) (room : T → Prop) :
    O.Even b room := by
  intro x₁ x₂ b₁ b₂ h₁ h₂
  rw [h b x₁ x₂ b₁ b₂ h₁ h₂]

/-- A room that does not look at the item is even on every outlet. -/
theorem even_const (O : Outlet B T) (b : B) (p : Prop) : O.Even b (fun _ => p) :=
  fun _ _ _ _ _ _ => Iff.rfl

/-- With an even room, the outlet fits the taker exactly when the item it
gives next is one the taker has room for. -/
theorem Even.fits_iff {O : Outlet B T} {b b' : B} {room : T → Prop} {x : T}
    (e : O.Even b room) (h : O.give b (some x) b') : O.fits b room ↔ room x := by
  constructor
  · rintro ⟨-, k⟩
    exact k x b' h
  · intro r
    exact ⟨O.some_holds h, fun x' b'' h' => (e x x' b' b'' h h').mp r⟩

/-- An outlet that holds an item and does not fit has an item to give that
the taker has no room for. -/
theorem not_fits {O : Outlet B T} {b : B} {room : T → Prop} (hb : O.holds b)
    (h : ¬ O.fits b room) : ∃ x b', O.give b (some x) b' ∧ ¬ room x := by
  by_contra no
  exact h ⟨hb, fun x b' g => by
    by_contra r
    exact no ⟨x, b', g, r⟩⟩

/-- What fits through `f` is what fits a room read through `f`. -/
theorem map_fits (O : Outlet B T) (f : T → T') (b : B) (room : T' → Prop) :
    (O.map f).fits b room ↔ O.fits b (fun x => room (f x)) := by
  constructor
  · rintro ⟨hb, k⟩
    exact ⟨hb, fun x b' g => k (f x) b' ⟨some x, g, rfl⟩⟩
  · rintro ⟨hb, k⟩
    refine ⟨hb, ?_⟩
    rintro x b' ⟨o₀, g, e⟩
    cases o₀ with
    | none => cases e
    | some y =>
      cases e
      exact k y b' g

theorem map_even (O : Outlet B T) (f : T → T') (b : B) (room : T' → Prop) :
    (O.map f).Even b room ↔ O.Even b (fun x => room (f x)) := by
  constructor
  · intro e x₁ x₂ b₁ b₂ h₁ h₂
    exact e (f x₁) (f x₂) b₁ b₂ ⟨some x₁, h₁, rfl⟩ ⟨some x₂, h₂, rfl⟩
  · intro e x₁ x₂ b₁ b₂ h₁ h₂
    obtain ⟨o₁, g₁, e₁⟩ := h₁
    obtain ⟨o₂, g₂, e₂⟩ := h₂
    cases o₁ with
    | none => cases e₁
    | some y₁ =>
      cases o₂ with
      | none => cases e₂
      | some y₂ =>
        cases e₁
        cases e₂
        exact e y₁ y₂ b₁ b₂ g₁ g₂

/-- Rooms that agree on every item fit alike. -/
theorem fits_congr (O : Outlet B T) (b : B) {room room' : T → Prop}
    (h : ∀ x, room x ↔ room' x) : O.fits b room ↔ O.fits b room' := by
  have e : room = room' := funext fun x => propext (h x)
  rw [e]

/-- An outlet fits a taker with room for everything exactly when it holds
an item. -/
theorem fits_true (O : Outlet B T) (b : B) : O.fits b (fun _ => True) ↔ O.holds b :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩

end Outlet

/-! ## Wakes -/

/-- A wake that has come: the machine has work waiting at `now`. -/
def Due (w : Option U64) (now : U64) : Prop :=
  match w with
  | none => False
  | some t => t ≤ now

/-- The earlier of two wakes; `none` is never. -/
def earliest (a b : Option U64) : Option U64 :=
  match a with
  | none => b
  | some x =>
    match b with
    | none => a
    | some y => if x ≤ y then a else b

theorem earliest_or (a b : Option U64) : earliest a b = a ∨ earliest a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some x =>
    cases b with
    | none => exact Or.inl rfl
    | some y =>
      by_cases h : x ≤ y
      · exact Or.inl (by simp [earliest, h])
      · exact Or.inr (by simp [earliest, h])

theorem due_earliest {a b : Option U64} {now : U64} :
    Due (earliest a b) now ↔ Due a now ∨ Due b now := by
  cases a with
  | none => simp [earliest, Due]
  | some x =>
    cases b with
    | none => simp [earliest, Due]
    | some y =>
      by_cases h : x ≤ y
      · simp only [earliest, h, ↓reduceIte, Due]
        constructor
        · exact Or.inl
        · rintro (hx | hy)
          · exact hx
          · scalar_tac
      · simp only [earliest, h, ↓reduceIte, Due]
        constructor
        · exact Or.inr
        · rintro (hx | hy)
          · scalar_tac
          · exact hy

theorem earliest_comm (a b : Option U64) : earliest a b = earliest b a := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      by_cases h : x ≤ y <;> by_cases k : y ≤ x
      · have e : x = y := by scalar_tac
        subst e
        rfl
      · simp [earliest, h, k]
      · simp [earliest, h, k]
      · exfalso
        scalar_tac

/-- A wake that is exactly `now` has come. -/
theorem due_now (now : U64) : Due (some now) now := by
  show now ≤ now
  scalar_tac

/-- The first moment there is has always come. -/
theorem due_zero (now : U64) : Due (some 0#u64) now := by
  show 0#u64 ≤ now
  scalar_tac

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
promises of everything it ever gives.

`roomBelow a x` and `roomAbove a w`: a step takes `x` (or `w`) when it is the
next item offered on that side. The room question carries the item, so a
machine whose room depends on the item (a demux) is asked about the item it
would be given. `wake a` is the earliest moment at which a step does something with no
new input; a wake that has come is work waiting. `spent a`: a counter or
clock is at its last value and the machine takes nothing more, for good. -/
structure Spec (A B U W D : Type) where
  init : A → Prop
  Inv : A → Prop
  takeBelow : A → U64 → List B → Bool → A → Prop
  takeAbove : A → U64 → List W → Bool → A → Prop
  roomBelow : A → B → Prop
  roomAbove : A → W → Prop
  wake : A → Option U64
  spent : A → Prop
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

/-- Two states a neighbor cannot tell apart: the same room for each item on
both sides, outputs that fit each taker alike, the same wake. Neither is
spent unless the other is, so a step that did nothing cannot spend a
machine. -/
structure Spec.Same {A B U W D : Type} (Sp : Spec A B U W D) (a a' : A) : Prop where
  roomBelow : ∀ x, Sp.roomBelow a x ↔ Sp.roomBelow a' x
  roomAbove : ∀ w, Sp.roomAbove a w ↔ Sp.roomAbove a' w
  up : ∀ room : U → Prop, Sp.up.fits a room ↔ Sp.up.fits a' room
  down : ∀ room : D → Prop, Sp.down.fits a room ↔ Sp.down.fits a' room
  wake : Sp.wake a = Sp.wake a'
  spent : Sp.spent a ↔ Sp.spent a'

theorem Spec.Same.refl {A B U W D : Type} (Sp : Spec A B U W D) (a : A) : Sp.Same a a :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, Iff.rfl⟩

/-- States a neighbor cannot tell apart hold the same outputs. -/
theorem Spec.Same.holdsUp {A B U W D : Type} {Sp : Spec A B U W D} {a a' : A}
    (h : Sp.Same a a') : Sp.up.holds a ↔ Sp.up.holds a' := by
  rw [← Outlet.fits_true, ← Outlet.fits_true]
  exact h.up _

theorem Spec.Same.holdsDown {A B U W D : Type} {Sp : Spec A B U W D} {a a' : A}
    (h : Sp.Same a a') : Sp.down.holds a ↔ Sp.down.holds a' := by
  rw [← Outlet.fits_true, ← Outlet.fits_true]
  exact h.down _

/-- Room, wake and progress, on both input sides.

`quiet`: a step that says it did nothing took nothing, and left the state
one a neighbor cannot tell from the one before. `works`: a step with work
waiting says it did something. `idle`: the converse, a step that took
nothing and says it did something had work waiting, so a wake that has not
come hides no work from a scheduler that steps only for a reason. `blocked`:
no room for some item has a cause, which is an output a neighbor can pull, a
wake, or the machine being spent. `live`: a machine starts unspent, so being spent is
reached only by a run that did something (`Spec.Progress.spent_reached`). -/
structure Spec.Progress {A B U W D : Type} (Sp : Spec A B U W D) : Prop where
  quietBelow : ∀ {a now xs a'}, Sp.takeBelow a now xs false a' → xs = [] ∧ Sp.Same a a'
  quietAbove : ∀ {a now ws a'}, Sp.takeAbove a now ws false a' → ws = [] ∧ Sp.Same a a'
  worksBelow : ∀ {a now xs did a'}, Sp.Inv a → Due (Sp.wake a) now →
    Sp.takeBelow a now xs did a' → did = true
  worksAbove : ∀ {a now ws did a'}, Sp.Inv a → Due (Sp.wake a) now →
    Sp.takeAbove a now ws did a' → did = true
  idleBelow : ∀ {a now a'}, Sp.Inv a → Sp.takeBelow a now [] true a' → Due (Sp.wake a) now
  idleAbove : ∀ {a now a'}, Sp.Inv a → Sp.takeAbove a now [] true a' → Due (Sp.wake a) now
  blocked : ∀ {a}, Sp.Inv a → ((∃ x, ¬ Sp.roomBelow a x) ∨ (∃ w, ¬ Sp.roomAbove a w)) →
    Sp.up.holds a ∨ Sp.down.holds a ∨ Sp.wake a ≠ none ∨ Sp.spent a
  live : ∀ {a}, Sp.init a → ¬ Sp.spent a

/-- Every state a spec reaches from `a` by steps from below and from above
and by pulls of its outputs. -/
inductive Spec.Run {A B U W D : Type} (Sp : Spec A B U W D) : A → A → Prop
  | start (a : A) : Spec.Run Sp a a
  | fromBelow {a a₁ a₂ : A} {now : U64} {xs : List B} {did : Bool} :
      Spec.Run Sp a a₁ → Sp.takeBelow a₁ now xs did a₂ → Spec.Run Sp a a₂
  | fromAbove {a a₁ a₂ : A} {now : U64} {ws : List W} {did : Bool} :
      Spec.Run Sp a a₁ → Sp.takeAbove a₁ now ws did a₂ → Spec.Run Sp a a₂
  | giveUp {a a₁ a₂ : A} {o : Option U} : Spec.Run Sp a a₁ → Sp.up.give a₁ o a₂ → Spec.Run Sp a a₂
  | giveDown {a a₁ a₂ : A} {o : Option D} : Spec.Run Sp a a₁ → Sp.down.give a₁ o a₂ → Spec.Run Sp a a₂

theorem Spec.Run.trans {A B U W D : Type} {Sp : Spec A B U W D} {a a₁ a₂ : A}
    (h₁ : Sp.Run a a₁) (h₂ : Sp.Run a₁ a₂) : Sp.Run a a₂ := by
  induction h₂ with
  | start => exact h₁
  | fromBelow _ h ih => exact .fromBelow ih h
  | fromAbove _ h ih => exact .fromAbove ih h
  | giveUp _ h ih => exact .giveUp ih h
  | giveDown _ h ih => exact .giveDown ih h

/-- One move of a run that did something: a step that took an input or had
work waiting, or a pull that gave an item. -/
def Spec.Did {A B U W D : Type} (Sp : Spec A B U W D) (a a' : A) : Prop :=
  (∃ now xs did, Sp.takeBelow a now xs did a' ∧ (xs ≠ [] ∨ Due (Sp.wake a) now)) ∨
  (∃ now ws did, Sp.takeAbove a now ws did a' ∧ (ws ≠ [] ∨ Due (Sp.wake a) now)) ∨
  (∃ x, Sp.up.give a (some x) a') ∨ (∃ x, Sp.down.give a (some x) a')

/-- A step from below that spends a machine took an input or had work
waiting. -/
theorem Spec.Progress.spent_below {A B U W D : Type} {Sp : Spec A B U W D} (P : Sp.Progress)
    {a a' : A} {now : U64} {xs : List B} {did : Bool} (inv : Sp.Inv a)
    (h : Sp.takeBelow a now xs did a') (fresh : ¬ Sp.spent a) (spent : Sp.spent a') :
    xs ≠ [] ∨ Due (Sp.wake a) now := by
  cases did with
  | false => exact absurd ((P.quietBelow h).2.spent.mpr spent) fresh
  | true =>
    by_cases e : xs = []
    · subst e
      exact Or.inr (P.idleBelow inv h)
    · exact Or.inl e

/-- The same from above. -/
theorem Spec.Progress.spent_above {A B U W D : Type} {Sp : Spec A B U W D} (P : Sp.Progress)
    {a a' : A} {now : U64} {ws : List W} {did : Bool} (inv : Sp.Inv a)
    (h : Sp.takeAbove a now ws did a') (fresh : ¬ Sp.spent a) (spent : Sp.spent a') :
    ws ≠ [] ∨ Due (Sp.wake a) now := by
  cases did with
  | false => exact absurd ((P.quietAbove h).2.spent.mpr spent) fresh
  | true =>
    by_cases e : ws = []
    · subst e
      exact Or.inr (P.idleAbove inv h)
    · exact Or.inl e

/-- A pull that spends a machine gave an item. -/
theorem Outlet.spent_some {A T : Type} (O : Outlet A T) (p : A → Prop) {a a' : A} {o : Option T}
    (h : O.give a o a') (fresh : ¬ p a) (spent : p a') : ∃ x, o = some x := by
  cases o with
  | none =>
    rw [(O.none_same h).2] at spent
    exact absurd spent fresh
  | some x => exact ⟨x, rfl⟩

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

/-- Every state a run reaches keeps the invariant. -/
theorem run_inv (L : Sp.Laws) {a a' : A} (inv : Sp.Inv a) (run : Sp.Run a a') : Sp.Inv a' := by
  induction run with
  | start => exact inv
  | fromBelow _ h ih => exact L.inv_takeBelow ih h
  | fromAbove _ h ih => exact L.inv_takeAbove ih h
  | giveUp _ h ih => exact L.inv_giveUp ih h
  | giveDown _ h ih => exact L.inv_giveDown ih h

end Spec.Laws

/-- Why a machine is spent. A run from a start that reaches a spent state
passed, unspent, through a move that did something, and that move spent
it: a step that took an input or had work waiting, or a pull that gave an
item. So a machine that is spent was not blocked from its start. -/
theorem Spec.Progress.spent_reached {A B U W D : Type} {Sp : Spec A B U W D} (P : Sp.Progress)
    (L : Sp.Laws) {a a' : A} (init : Sp.init a) (run : Sp.Run a a') (spent : Sp.spent a') :
    ∃ a₁ a₂, Sp.Run a a₁ ∧ ¬ Sp.spent a₁ ∧ Sp.Did a₁ a₂ ∧ Sp.spent a₂ ∧ Sp.Run a₂ a' := by
  have inv := L.inv_init init
  induction run with
  | start => exact absurd spent (P.live init)
  | @fromBelow a₁ a₂ now xs did r h ih =>
    by_cases s₁ : Sp.spent a₁
    · obtain ⟨b₁, b₂, r₁, f, d, s, r₂⟩ := ih s₁
      exact ⟨b₁, b₂, r₁, f, d, s, .fromBelow r₂ h⟩
    · exact ⟨a₁, a₂, r, s₁,
        Or.inl ⟨now, xs, did, h, P.spent_below (L.run_inv inv r) h s₁ spent⟩, spent, .start _⟩
  | @fromAbove a₁ a₂ now ws did r h ih =>
    by_cases s₁ : Sp.spent a₁
    · obtain ⟨b₁, b₂, r₁, f, d, s, r₂⟩ := ih s₁
      exact ⟨b₁, b₂, r₁, f, d, s, .fromAbove r₂ h⟩
    · exact ⟨a₁, a₂, r, s₁,
        Or.inr (Or.inl ⟨now, ws, did, h, P.spent_above (L.run_inv inv r) h s₁ spent⟩), spent,
        .start _⟩
  | @giveUp a₁ a₂ o r h ih =>
    by_cases s₁ : Sp.spent a₁
    · obtain ⟨b₁, b₂, r₁, f, d, s, r₂⟩ := ih s₁
      exact ⟨b₁, b₂, r₁, f, d, s, .giveUp r₂ h⟩
    · obtain ⟨x, rfl⟩ := Sp.up.spent_some Sp.spent h s₁ spent
      exact ⟨a₁, a₂, r, s₁, Or.inr (Or.inr (Or.inl ⟨x, h⟩)), spent, .start _⟩
  | @giveDown a₁ a₂ o r h ih =>
    by_cases s₁ : Sp.spent a₁
    · obtain ⟨b₁, b₂, r₁, f, d, s, r₂⟩ := ih s₁
      exact ⟨b₁, b₂, r₁, f, d, s, .giveDown r₂ h⟩
    · obtain ⟨x, rfl⟩ := Sp.down.spent_some Sp.spent h s₁ spent
      exact ⟨a₁, a₂, r, s₁, Or.inr (Or.inr (Or.inr ⟨x, h⟩)), spent, .start _⟩

#print axioms Spec.Progress.spent_reached

/-- A step takes a finite prefix, reserving room before each item, then
does its timer work. Transitions queue their outputs in the protocol state;
the outlets expose them only when a neighbor pulls. -/
inductive Spec.Takes {A In Out B : Type} (T : A → In → List Out → A → Prop)
    (input : U64 → B → In) (room : A → B → Prop)
    (tick : A → U64 → Bool → A → Prop) (now : U64) :
    A → List B → Bool → A → Prop
  | done {a a' did} : tick a now did a' → Takes T input room tick now a [] did a'
  | take {a a₁ a' x xs did} : room a x → T a (input now x) [] a₁ →
      Takes T input room tick now a₁ xs did a' → Takes T input room tick now a (x :: xs) true a'

/-- Keep a protocol's transitions and queues while using the common
machine obligation shape. Input transitions have no externally pulled
output; any replies they create stay in the state's output queues. -/
def Spec.ofTransitions {A In Out B U W D : Type}
    (T : A → In → List Out → A → Prop) (below : U64 → B → In) (above : U64 → W → In)
    (tick : A → U64 → Bool → A → Prop)
    (init Inv : A → Prop) (roomBelow : A → B → Prop) (roomAbove : A → W → Prop)
    (wake : A → Option U64) (spent : A → Prop)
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
  spent := spent
  up := up
  down := down
  trace := trace
  AssumesBelow := AssumesBelow
  AssumesAbove := AssumesAbove
  GuaranteesUp := GuaranteesUp
  GuaranteesDown := GuaranteesDown

/-- An idle step consumes no input. -/
theorem Spec.Takes.quiet {A In Out B : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop}
    {now : U64} {a a' : A} {xs : List B} (h : Takes T input room tick now a xs false a') :
    xs = [] ∧ tick a now false a' := by
  cases h with
  | done h => exact ⟨rfl, h⟩

#print axioms Spec.Takes.quiet

/-- A step that took nothing and did something did it in its tick. So a
spec built with `Spec.ofTransitions` meets the `idle` laws when a tick that
does something has its wake come. -/
theorem Spec.Takes.idle {A In Out B : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop}
    {now : U64} {a a' : A} (h : Takes T input room tick now a [] true a') :
    tick a now true a' := by
  cases h with
  | done h => exact h

#print axioms Spec.Takes.idle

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
  roomBelow a x := Sp.roomBelow a.1 (b x)
  roomAbove a x := Sp.roomAbove a.1 (w x)
  wake a := Sp.wake a.1
  spent a := Sp.spent a.1
  up :=
    { K := Sp.up.K
      rank := Sp.up.rank
      measure a := Sp.up.measure a.1
      give a o a' := Sp.up.give a.1 (o.map u) a'.1 ∧
        a'.2 = { a.2 with up := a.2.up ++ o.toList }
      holds a := Sp.up.holds a.1
      some_lt h := Sp.up.some_lt h.1
      some_holds h := Sp.up.some_holds h.1
      none_same := by
        rintro ⟨a, tr⟩ ⟨a', tr'⟩ ⟨give, given⟩
        have same := Sp.up.none_same give
        simp only [Option.toList_none, List.append_nil] at given
        exact ⟨same.1, Prod.ext same.2 given⟩ }
  down :=
    { K := Sp.down.K
      rank := Sp.down.rank
      measure a := Sp.down.measure a.1
      give a o a' := Sp.down.give a.1 (o.map d) a'.1 ∧
        a'.2 = { a.2 with down := a.2.down ++ o.toList }
      holds a := Sp.down.holds a.1
      some_lt h := Sp.down.some_lt h.1
      some_holds h := Sp.down.some_holds h.1
      none_same := by
        rintro ⟨a, tr⟩ ⟨a', tr'⟩ ⟨give, given⟩
        have same := Sp.down.none_same give
        simp only [Option.toList_none, List.append_nil] at given
        exact ⟨same.1, Prod.ext same.2 given⟩ }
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

/-- The converted outlet fits a taker exactly when the spec's outlet fits a
taker with room for an item when it has room for every item converting to
it. -/
theorem Spec.over_fits_up {A B U W D B' U' W' D' : Type} (Sp : Spec A B U W D)
    (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) (a : A × Trace B' U' W' D')
    (room : U' → Prop) :
    (Sp.over b u w d).up.fits a room ↔ Sp.up.fits a.1 (fun y => ∀ x, u x = y → room x) := by
  constructor
  · rintro ⟨hb, k⟩
    refine ⟨hb, fun y c g x e => ?_⟩
    subst e
    exact k x (c, { a.2 with up := a.2.up ++ [x] }) ⟨g, rfl⟩
  · rintro ⟨hb, k⟩
    exact ⟨hb, fun x a' g => k _ _ g.1 x rfl⟩

theorem Spec.over_fits_down {A B U W D B' U' W' D' : Type} (Sp : Spec A B U W D)
    (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) (a : A × Trace B' U' W' D')
    (room : D' → Prop) :
    (Sp.over b u w d).down.fits a room ↔
      Sp.down.fits a.1 (fun y => ∀ x, d x = y → room x) := by
  constructor
  · rintro ⟨hb, k⟩
    refine ⟨hb, fun y c g x e => ?_⟩
    subst e
    exact k x (c, { a.2 with down := a.2.down ++ [x] }) ⟨g, rfl⟩
  · rintro ⟨hb, k⟩
    exact ⟨hb, fun x a' g => k _ _ g.1 x rfl⟩

/-- States the spec cannot tell apart, under any ghost history, cannot be
told apart converted. -/
theorem Spec.over_same {A B U W D B' U' W' D' : Type} {Sp : Spec A B U W D}
    (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) {a a' : A × Trace B' U' W' D'}
    (same : Sp.Same a.1 a'.1) : (Sp.over b u w d).Same a a' where
  roomBelow x := same.roomBelow (b x)
  roomAbove x := same.roomAbove (w x)
  up room := by
    rw [Spec.over_fits_up, Spec.over_fits_up]
    exact same.up _
  down room := by
    rw [Spec.over_fits_down, Spec.over_fits_down]
    exact same.down _
  wake := same.wake
  spent := same.spent

/-- Conversion keeps room, wakes and every progress law. -/
theorem Spec.over_progress {A B U W D B' U' W' D' : Type} {Sp : Spec A B U W D}
    (P : Sp.Progress) (b : B' → B) (u : U' → U) (w : W' → W) (d : D' → D) :
    (Sp.over b u w d).Progress where
  quietBelow := by
    rintro a now xs a' ⟨take, -⟩
    obtain ⟨nil, same⟩ := P.quietBelow take
    exact ⟨List.map_eq_nil_iff.mp nil, Spec.over_same b u w d same⟩
  quietAbove := by
    rintro a now xs a' ⟨take, -⟩
    obtain ⟨nil, same⟩ := P.quietAbove take
    exact ⟨List.map_eq_nil_iff.mp nil, Spec.over_same b u w d same⟩
  worksBelow inv due take := P.worksBelow inv.1 due take.1
  worksAbove inv due take := P.worksAbove inv.1 due take.1
  idleBelow inv take := P.idleBelow inv.1 take.1
  idleAbove inv take := P.idleAbove inv.1 take.1
  blocked := by
    rintro a inv (⟨x, h⟩ | ⟨x, h⟩)
    · exact P.blocked inv.1 (Or.inl ⟨b x, h⟩)
    · exact P.blocked inv.1 (Or.inr ⟨w x, h⟩)
  live init := P.live init.1

#print axioms Spec.over_progress

/-! ## Two machines settling

`settle` runs a first and a second machine. The first takes the inputs,
once. After that the second takes what the first gives it, and the first
takes what the second gives back, each only when it has a reason to step:
its own work is waiting, or the other holds an item it has room for. The
step ends when neither has a reason. A `Talk` names the parts. -/

/-- The parts of two machines that one `settle` uses. -/
structure Talk (F G I T R : Type) where
  /-- The first machine's step on the inputs. -/
  take : F → U64 → List I → Bool → F → Prop
  /-- What the first gives the second. -/
  give : Outlet F T
  /-- The second machine's step on what the first gives. -/
  hear : G → U64 → List T → Bool → G → Prop
  /-- The second has room for this item the first gives. -/
  hearRoom : G → T → Prop
  /-- What the second gives back. -/
  reply : Outlet G R
  /-- The first machine's step on what the second gives back. -/
  back : F → U64 → List R → Bool → F → Prop
  /-- The first has room for this item the second gives back. -/
  backRoom : F → R → Prop
  firstWake : F → Option U64
  secondWake : G → Option U64

namespace Talk

variable {F G I T R : Type}

/-- The second machine has a reason to step: its work is waiting, or the
first holds an item it has room for. -/
def crosses (t : Talk F G I T R) (now : U64) (a : F × G) : Prop :=
  Due (t.secondWake a.2) now ∨ t.give.fits a.1 (t.hearRoom a.2)

/-- The first machine has a reason to step again: its work is waiting, or
the second holds an item it has room for. -/
def returns (t : Talk F G I T R) (now : U64) (a : F × G) : Prop :=
  Due (t.firstWake a.1) now ∨ t.reply.fits a.2 (t.backRoom a.1)

/-- Each machine's room for what the other gives it is the same whichever
item the other gives, where the other may give more than one. A `settle`
of translated machines asks about the item the giver shows; this makes that
answer the talk's. -/
structure Even (t : Talk F G I T R) : Prop where
  hear : ∀ f g, t.give.Even f (t.hearRoom g)
  back : ∀ f g, t.reply.Even g (t.backRoom f)

/-- The steps after the first machine's step on the inputs. Each is taken
for a reason and does something. The run ends only at rest, when neither
machine has a reason to step. The flag says whether there was any step. -/
inductive Passes (t : Talk F G I T R) (now : U64) : F × G → Bool → F × G → Prop
  | rest {a : F × G} : ¬ t.crosses now a → ¬ t.returns now a → Passes t now a false a
  | across {a a' : F × G} {f : F} {g : G} {ts : List T} {e : Bool} :
      t.crosses now a → Gives t.give.give a.1 ts f → t.hear a.2 now ts true g →
      Passes t now (f, g) e a' → Passes t now a true a'
  | back {a a' : F × G} {f : F} {g : G} {rs : List R} {e : Bool} :
      t.returns now a → Gives t.reply.give a.2 rs g → t.back a.1 now rs true f →
      Passes t now (f, g) e a' → Passes t now a true a'

/-- One whole step of the two machines: the first takes `xs` from the
inputs, then the passes run to rest. -/
def settle (t : Talk F G I T R) (now : U64) (a : F × G) (xs : List I) (did : Bool)
    (a' : F × G) : Prop :=
  ∃ f d e, t.take a.1 now xs d f ∧ t.Passes now (f, a.2) e a' ∧ did = (d || e)

/-- A run of passes ends at rest. -/
theorem Passes.rests {t : Talk F G I T R} {now : U64} {a a' : F × G} {e : Bool}
    (h : t.Passes now a e a') : ¬ t.crosses now a' ∧ ¬ t.returns now a' := by
  induction h with
  | rest hc hr => exact ⟨hc, hr⟩
  | across _ _ _ _ ih => exact ih
  | back _ _ _ _ ih => exact ih

/-- A run of passes with no step started at rest and changed nothing. -/
theorem Passes.idle {t : Talk F G I T R} {now : U64} {a a' : F × G} {e : Bool}
    (h : t.Passes now a e a') (quiet : e = false) :
    a' = a ∧ ¬ t.crosses now a ∧ ¬ t.returns now a := by
  cases h with
  | rest hc hr => exact ⟨rfl, hc, hr⟩
  | across => cases quiet
  | back => cases quiet

/-- Why a `settle` ends: a rank on the two machines together that no step
raises when it takes nothing, and that every step lowers when it moves an
item or says it did something. -/
structure Ends {K : Type} (t : Talk F G I T R) (rank : Rank K) (μ : F × G → K) : Prop where
  take : ∀ {f now did f'} (g : G), t.take f now [] did f' →
    rank.Falls (did = true) (μ (f', g)) (μ (f, g))
  hear : ∀ {f ts f' g now did g'}, Gives t.give.give f ts f' → t.hear g now ts did g' →
    rank.Falls (ts ≠ [] ∨ did = true) (μ (f', g')) (μ (f, g))
  back : ∀ {g rs g' f now did f'}, Gives t.reply.give g rs g' → t.back f now rs did f' →
    rank.Falls (rs ≠ [] ∨ did = true) (μ (f', g')) (μ (f, g))

namespace Ends

variable {K : Type} {t : Talk F G I T R} {rank : Rank K} {μ : F × G → K}

/-- A run of passes does not raise the rank, and lowers it if it had a step. -/
theorem passes (E : t.Ends rank μ) {now : U64} {a a' : F × G} {e : Bool}
    (h : t.Passes now a e a') : rank.Falls (e = true) (μ a') (μ a) := by
  induction h with
  | rest => exact Rank.Falls.same rank _ (by simp)
  | across _ hg hh _ ih =>
    exact Rank.Falls.of_lt (Rank.lt_of_le_of_lt ih.1 ((E.hear hg hh).2 (Or.inr rfl)))
  | back _ hg hb _ ih =>
    exact Rank.Falls.of_lt (Rank.lt_of_le_of_lt ih.1 ((E.back hg hb).2 (Or.inr rfl)))

/-- A whole step on no inputs does not raise the rank, and lowers it if it
did something. -/
theorem settle (E : t.Ends rank μ) {now : U64} {a a' : F × G} {did : Bool}
    (h : t.settle now a [] did a') : rank.Falls (did = true) (μ a') (μ a) := by
  obtain ⟨f, d, e, ht, hp, rfl⟩ := h
  refine ((E.passes hp).trans (E.take a.2 ht)).mono ?_
  cases d <;> cases e <;> simp

end Ends

/-- What the two machines' own laws give a talk. Each part of a step keeps
the invariant of the machine it changes. A step of the second on what the
first gives, and of the first on what the second gives back, says it did
something when it took an item or had work waiting. -/
structure Sound (t : Talk F G I T R) (If : F → Prop) (Ig : G → Prop) : Prop where
  take_inv : ∀ {f now xs d f'}, If f → t.take f now xs d f' → If f'
  give_inv : ∀ {f ts f'}, If f → Gives t.give.give f ts f' → If f'
  hear_inv : ∀ {g now ts d g'}, Ig g → t.hear g now ts d g' → Ig g'
  reply_inv : ∀ {g rs g'}, Ig g → Gives t.reply.give g rs g' → Ig g'
  back_inv : ∀ {f now rs d f'}, If f → t.back f now rs d f' → If f'
  hear_quiet : ∀ {g now ts g'}, t.hear g now ts false g' → ts = []
  back_quiet : ∀ {f now rs f'}, t.back f now rs false f' → rs = []
  hear_works : ∀ {g now ts d g'}, Ig g → Due (t.secondWake g) now → t.hear g now ts d g' →
    d = true
  back_works : ∀ {f now rs d f'}, If f → Due (t.firstWake f) now → t.back f now rs d f' →
    d = true

end Talk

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
  hearRoom := Sp₂.roomBelow
  reply := Sp₂.down.map g
  back := Sp₁.takeAbove
  backRoom := Sp₁.roomAbove
  firstWake := Sp₁.wake
  secondWake := Sp₂.wake

/-- A step of the pair from above: the upper machine is first. -/
def Spec.talkDown : Talk A₂ A₁ W Y X' where
  take := Sp₂.takeAbove
  give := Sp₂.down.map g
  hear := Sp₁.takeAbove
  hearRoom := Sp₁.roomAbove
  reply := Sp₁.up.map f
  back := Sp₂.takeBelow
  backRoom := Sp₂.roomBelow
  firstWake := Sp₂.wake
  secondWake := Sp₁.wake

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

/-- An item can cross between the two machines: one holds it and the other
has room for it. -/
def Spec.crossing (a : A₁ × A₂) : Prop :=
  (Sp₁.up.map f).fits a.1 (Sp₂.roomBelow a.2) ∨ (Sp₂.down.map g).fits a.2 (Sp₁.roomAbove a.1)

/-- Each machine's room for what the other gives it is the same whichever
item the other gives, where the other may give more than one. A `Stack` of
translated machines asks about the item its giver shows; this makes that
answer the pair's. A pair whose givers give one item at a time has it
(`Spec.Even.of_determined`), and so does a pair whose rooms do not look at
the item. -/
structure Spec.Even : Prop where
  up : ∀ a₁ a₂, (Sp₁.up.map f).Even a₁ (Sp₂.roomBelow a₂)
  down : ∀ a₁ a₂, (Sp₂.down.map g).Even a₂ (Sp₁.roomAbove a₁)

open Classical in
/-- The pair's wake. An item that can cross is work that waits for no
moment, so the wake is then the first moment there is. Otherwise it is the
earlier of the two machines' wakes. -/
noncomputable def Spec.stackWake (a : A₁ × A₂) : Option U64 :=
  if Sp₁.crossing Sp₂ f g a then some 0#u64 else earliest (Sp₁.wake a.1) (Sp₂.wake a.2)

variable {Sp₁ Sp₂ f g}

theorem Spec.Even.of_determined (h₁ : Sp₁.up.Determined) (h₂ : Sp₂.down.Determined) :
    Spec.Even Sp₁ Sp₂ f g where
  up a₁ a₂ := (Outlet.map_even Sp₁.up f a₁ (Sp₂.roomBelow a₂)).mpr (h₁.even _ _)
  down a₁ a₂ := (Outlet.map_even Sp₂.down g a₂ (Sp₁.roomAbove a₁)).mpr (h₂.even _ _)

/-- A pair whose seam rooms do not look at the item is even. -/
theorem Spec.Even.of_rooms (h₂ : ∀ a x y, Sp₂.roomBelow a x ↔ Sp₂.roomBelow a y)
    (h₁ : ∀ a x y, Sp₁.roomAbove a x ↔ Sp₁.roomAbove a y) : Spec.Even Sp₁ Sp₂ f g where
  up _ a₂ x₁ x₂ _ _ _ _ := h₂ a₂ x₁ x₂
  down a₁ _ y₁ y₂ _ _ _ _ := h₁ a₁ y₁ y₂

/-- The talk of a step from below of an even pair is even. -/
theorem Spec.Even.talkUp (h : Spec.Even Sp₁ Sp₂ f g) : (Sp₁.talkUp Sp₂ f g).Even where
  hear a₁ a₂ := h.up a₁ a₂
  back a₁ a₂ := h.down a₁ a₂

/-- The talk of a step from above of an even pair is even. -/
theorem Spec.Even.talkDown (h : Spec.Even Sp₁ Sp₂ f g) : (Sp₁.talkDown Sp₂ f g).Even where
  hear a₂ a₁ := h.down a₁ a₂
  back a₂ a₁ := h.up a₁ a₂

theorem Spec.due_stackWake {a : A₁ × A₂} {now : U64} :
    Due (Sp₁.stackWake Sp₂ f g a) now ↔
      Sp₁.crossing Sp₂ f g a ∨ Due (Sp₁.wake a.1) now ∨ Due (Sp₂.wake a.2) now := by
  unfold Spec.stackWake
  by_cases h : Sp₁.crossing Sp₂ f g a
  · simp [h, due_zero]
  · simp [h, due_earliest]

/-- With no item able to cross, the pair's wake is the earlier of the two. -/
theorem Spec.stackWake_still {a : A₁ × A₂} (h : ¬ Sp₁.crossing Sp₂ f g a) :
    Sp₁.stackWake Sp₂ f g a = earliest (Sp₁.wake a.1) (Sp₂.wake a.2) := by
  simp [Spec.stackWake, h]

theorem Spec.stackWake_congr {a a' : A₁ × A₂} (s₁ : Sp₁.Same a.1 a'.1) (s₂ : Sp₂.Same a.2 a'.2) :
    Sp₁.stackWake Sp₂ f g a = Sp₁.stackWake Sp₂ f g a' := by
  have cross : Sp₁.crossing Sp₂ f g a = Sp₁.crossing Sp₂ f g a' := by
    unfold Spec.crossing
    rw [Outlet.map_fits, Outlet.map_fits, Outlet.map_fits, Outlet.map_fits,
      propext (s₁.up _), propext (Outlet.fits_congr _ _ fun x => s₂.roomBelow (f x)),
      propext (s₂.down _), propext (Outlet.fits_congr _ _ fun y => s₁.roomAbove (g y))]
  unfold Spec.stackWake
  rw [cross, s₁.wake, s₂.wake]

/-- From below, the two machines are at rest exactly when the pair's wake
has not come. -/
theorem Spec.rest_up {a : A₁ × A₂} {now : U64} :
    (¬ (Sp₁.talkUp Sp₂ f g).crosses now a ∧ ¬ (Sp₁.talkUp Sp₂ f g).returns now a) ↔
      ¬ Due (Sp₁.stackWake Sp₂ f g a) now := by
  rw [Spec.due_stackWake]
  simp only [Talk.crosses, Talk.returns, Spec.talkUp, Spec.crossing]
  tauto

/-- The same from above, where the upper machine is first. -/
theorem Spec.rest_down {a : A₂ × A₁} {now : U64} :
    (¬ (Sp₁.talkDown Sp₂ f g).crosses now a ∧ ¬ (Sp₁.talkDown Sp₂ f g).returns now a) ↔
      ¬ Due (Sp₁.stackWake Sp₂ f g (a.2, a.1)) now := by
  rw [Spec.due_stackWake]
  simp only [Talk.crosses, Talk.returns, Spec.talkDown, Spec.crossing]
  tauto

/-- At rest from below, the pair's wake is the earlier of the two. -/
theorem Spec.wake_rest_up {a : A₁ × A₂} {now : U64}
    (hc : ¬ (Sp₁.talkUp Sp₂ f g).crosses now a) (hr : ¬ (Sp₁.talkUp Sp₂ f g).returns now a) :
    Sp₁.stackWake Sp₂ f g a = earliest (Sp₁.wake a.1) (Sp₂.wake a.2) := by
  refine Spec.stackWake_still fun cross => ?_
  rcases cross with h | h
  · exact hc (Or.inr h)
  · exact hr (Or.inr h)

/-- The same from above, where the upper machine is first. -/
theorem Spec.wake_rest_down {a : A₂ × A₁} {now : U64}
    (hc : ¬ (Sp₁.talkDown Sp₂ f g).crosses now a)
    (hr : ¬ (Sp₁.talkDown Sp₂ f g).returns now a) :
    Sp₁.stackWake Sp₂ f g (a.2, a.1) = earliest (Sp₂.wake a.1) (Sp₁.wake a.2) := by
  rw [earliest_comm]
  refine Spec.stackWake_still (a := (a.2, a.1)) fun cross => ?_
  rcases cross with h | h
  · exact hr (Or.inr h)
  · exact hc (Or.inr h)

/-- The spec of a lower and an upper machine as one machine. A step from
below or from above is one `settle`. The pair takes from below what the
lower takes and from above what the upper takes; it gives up what the upper
gives and down what the lower gives. -/
noncomputable def Spec.stack (J : Joint Sp₁ Sp₂ f g) : Spec (A₁ × A₂) B U W D where
  init a := Sp₁.init a.1 ∧ Sp₂.init a.2
  Inv := Sp₁.stackInv Sp₂ f g
  takeBelow a now xs did a' := (Sp₁.talkUp Sp₂ f g).settle now a xs did a'
  takeAbove a now ws did a' := (Sp₁.talkDown Sp₂ f g).settle now (a.2, a.1) ws did (a'.2, a'.1)
  roomBelow a x := Sp₁.roomBelow a.1 x
  roomAbove a w := Sp₂.roomAbove a.2 w
  wake := Sp₁.stackWake Sp₂ f g
  spent a := Sp₁.spent a.1 ∨ Sp₂.spent a.2
  up :=
    { K := J.K
      rank := J.rank
      measure := J.measure
      give := fun a o a' => ∃ a₂', Sp₂.up.give a.2 o a₂' ∧ a' = (a.1, a₂')
      holds := fun a => Sp₂.up.holds a.2
      some_lt := by
        rintro a _ x ⟨a₂', h, rfl⟩
        exact (J.giveUp a.1 h).2 rfl
      some_holds := by
        rintro a _ x ⟨a₂', h, rfl⟩
        exact Sp₂.up.some_holds h
      none_same := by
        rintro a _ ⟨a₂', h, rfl⟩
        exact ⟨(Sp₂.up.none_same h).1, by rw [(Sp₂.up.none_same h).2]⟩ }
  down :=
    { K := J.K
      rank := J.rank
      measure := J.measure
      give := fun a o a' => ∃ a₁', Sp₁.down.give a.1 o a₁' ∧ a' = (a₁', a.2)
      holds := fun a => Sp₁.down.holds a.1
      some_lt := by
        rintro a _ x ⟨a₁', h, rfl⟩
        exact (J.giveDown a.2 h).2 rfl
      some_holds := by
        rintro a _ x ⟨a₁', h, rfl⟩
        exact Sp₁.down.some_holds h
      none_same := by
        rintro a _ ⟨a₁', h, rfl⟩
        exact ⟨(Sp₁.down.none_same h).1, by rw [(Sp₁.down.none_same h).2]⟩ }
  trace := Sp₁.stackTrace Sp₂
  AssumesBelow := Sp₁.AssumesBelow
  AssumesAbove := Sp₂.AssumesAbove
  GuaranteesUp := Sp₂.GuaranteesUp
  GuaranteesDown := Sp₁.GuaranteesDown

/-- The pair's upward outputs fit a taker as the upper machine's do. -/
theorem Spec.stack_fits_up (J : Joint Sp₁ Sp₂ f g) (a : A₁ × A₂) (room : U → Prop) :
    (Spec.stack J).up.fits a room ↔ Sp₂.up.fits a.2 room := by
  constructor
  · rintro ⟨hb, k⟩
    exact ⟨hb, fun x a₂' h => k x (a.1, a₂') ⟨a₂', h, rfl⟩⟩
  · rintro ⟨hb, k⟩
    refine ⟨hb, ?_⟩
    rintro x a' ⟨a₂', h, rfl⟩
    exact k _ _ h

/-- The pair's downward outputs fit a taker as the lower machine's do. -/
theorem Spec.stack_fits_down (J : Joint Sp₁ Sp₂ f g) (a : A₁ × A₂) (room : D → Prop) :
    (Spec.stack J).down.fits a room ↔ Sp₁.down.fits a.1 room := by
  constructor
  · rintro ⟨hb, k⟩
    exact ⟨hb, fun x a₁' h => k x (a₁', a.2) ⟨a₁', h, rfl⟩⟩
  · rintro ⟨hb, k⟩
    refine ⟨hb, ?_⟩
    rintro x a' ⟨a₁', h, rfl⟩
    exact k _ _ h

/-- States of the two machines that neither's neighbors can tell apart
make states of the pair its neighbors cannot tell apart. -/
theorem Spec.stack_same (J : Joint Sp₁ Sp₂ f g) {a a' : A₁ × A₂} (s₁ : Sp₁.Same a.1 a'.1)
    (s₂ : Sp₂.Same a.2 a'.2) : (Spec.stack J).Same a a' where
  roomBelow x := s₁.roomBelow x
  roomAbove w := s₂.roomAbove w
  up room := by
    rw [Spec.stack_fits_up, Spec.stack_fits_up]
    exact s₂.up room
  down room := by
    rw [Spec.stack_fits_down, Spec.stack_fits_down]
    exact s₁.down room
  wake := Spec.stackWake_congr s₁ s₂
  spent := by
    show Sp₁.spent a.1 ∨ Sp₂.spent a.2 ↔ Sp₁.spent a'.1 ∨ Sp₂.spent a'.2
    rw [s₁.spent, s₂.spent]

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
theorem keeps_passesUp {a a' : A₁ × A₂} {now : U64} {e : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).Passes now a e a') : Keeps Sp₁ Sp₂ f g a a' [] [] := by
  induction h with
  | rest => exact Keeps.refl _
  | across _ hg hh _ ih =>
    have k := (keeps_up L₁ L₂ fitUp hg hh).trans ih
    simp only [List.append_nil] at k
    exact k
  | back _ hg hb _ ih =>
    have k := (keeps_down L₁ L₂ fitDown hg hb).trans ih
    simp only [List.append_nil] at k
    exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_passesDown {a a' : A₂ × A₁} {now : U64} {e : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).Passes now a e a') :
    Keeps Sp₁ Sp₂ f g (a.2, a.1) (a'.2, a'.1) [] [] := by
  induction h with
  | rest => exact Keeps.refl _
  | across _ hg hh _ ih =>
    have k := (keeps_down L₁ L₂ fitDown hg hh).trans ih
    simp only [List.append_nil] at k
    exact k
  | back _ hg hb _ ih =>
    have k := (keeps_up L₁ L₂ fitUp hg hb).trans ih
    simp only [List.append_nil] at k
    exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_settleUp {a a' : A₁ × A₂} {now : U64} {xs : List B} {did : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).settle now a xs did a') : Keeps Sp₁ Sp₂ f g a a' xs [] := by
  obtain ⟨f₁, d, e, ht, hp, -⟩ := h
  have k := (keeps_below (Sp₂ := Sp₂) (f := f) (g := g) (a₂ := a.2) L₁ ht).trans
    (keeps_passesUp L₁ L₂ fitUp fitDown hp)
  simp only [List.append_nil] at k
  exact k

include L₁ L₂ fitUp fitDown in
theorem keeps_settleDown {a a' : A₂ × A₁} {now : U64} {ws : List W} {did : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).settle now a ws did a') :
    Keeps Sp₁ Sp₂ f g (a.2, a.1) (a'.2, a'.1) [] ws := by
  obtain ⟨f₁, d, e, ht, hp, -⟩ := h
  have k := (keeps_above (Sp₁ := Sp₁) (f := f) (g := g) (a₁ := a.2) L₂ ht).trans
    (keeps_passesDown L₁ L₂ fitUp fitDown hp)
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
    have k := (keeps_settleUp L₁ L₂ fitUp fitDown h).1
    simp only [List.append_nil] at k
    exact k
  takeAbove h := by
    have k := (keeps_settleDown L₁ L₂ fitUp fitDown h).1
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
  inv_takeBelow i h := (keeps_settleUp L₁ L₂ fitUp fitDown h).2 i
  inv_takeAbove i h := (keeps_settleDown L₁ L₂ fitUp fitDown h).2 i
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

/-! ### The pair's spec keeps the progress laws -/

section Progress

variable (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress)

include L₁ L₂ P₁ P₂ in
/-- From below, the two machines' laws are what a `settle` needs. -/
theorem Spec.soundUp : (Sp₁.talkUp Sp₂ f g).Sound Sp₁.Inv Sp₂.Inv where
  take_inv := L₁.inv_takeBelow
  give_inv i h := by
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map h
    exact (L₁.givesUp hm).2 i
  hear_inv := L₂.inv_takeBelow
  reply_inv i h := by
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map h
    exact (L₂.givesDown hm).2 i
  back_inv := L₁.inv_takeAbove
  hear_quiet h := (P₂.quietBelow h).1
  back_quiet h := (P₁.quietAbove h).1
  hear_works := P₂.worksBelow
  back_works := P₁.worksAbove

include L₁ L₂ P₁ P₂ in
/-- The same from above. -/
theorem Spec.soundDown : (Sp₁.talkDown Sp₂ f g).Sound Sp₂.Inv Sp₁.Inv where
  take_inv := L₂.inv_takeAbove
  give_inv i h := by
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map h
    exact (L₂.givesDown hm).2 i
  hear_inv := L₁.inv_takeAbove
  reply_inv i h := by
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map h
    exact (L₁.givesUp hm).2 i
  back_inv := L₂.inv_takeBelow
  hear_quiet h := (P₁.quietAbove h).1
  back_quiet h := (P₂.quietBelow h).1
  hear_works := P₁.worksAbove
  back_works := P₂.worksBelow

variable (Sp₁ Sp₂ f g) in
/-- The two machines never wait on each other. When each holds an item for
the other and neither has room for the item it would be given, something
else can clear one of them: an output of the pair, a wake, or a machine that
is spent. Each adjacent pair owes this, as it owes a rank. -/
def Spec.Free : Prop :=
  ∀ a, Sp₁.stackInv Sp₂ f g a →
    Sp₁.up.holds a.1 → ¬ (Sp₁.up.map f).fits a.1 (Sp₂.roomBelow a.2) →
    Sp₂.down.holds a.2 → ¬ (Sp₂.down.map g).fits a.2 (Sp₁.roomAbove a.1) →
    Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨ Sp₁.wake a.1 ≠ none ∨ Sp₂.wake a.2 ≠ none ∨
      Sp₁.spent a.1 ∨ Sp₂.spent a.2

/-- A wake that is set is not `none`. -/
theorem wake_set {w : Option U64} {now : U64} (h : Due w now) : w ≠ none := by
  rintro rfl
  exact h

theorem earliest_set {a b : Option U64} (h : a ≠ none ∨ b ≠ none) : earliest a b ≠ none := by
  cases a with
  | none =>
    cases b with
    | none => simp at h
    | some y => simp [earliest]
  | some x =>
    cases b with
    | none => simp [earliest]
    | some y => by_cases k : x ≤ y <;> simp [earliest, k]

theorem Spec.stackWake_set {a : A₁ × A₂}
    (h : Sp₁.crossing Sp₂ f g a ∨ Sp₁.wake a.1 ≠ none ∨ Sp₂.wake a.2 ≠ none) :
    Sp₁.stackWake Sp₂ f g a ≠ none := by
  unfold Spec.stackWake
  by_cases c : Sp₁.crossing Sp₂ f g a
  · simp [c]
  · simp only [c, ↓reduceIte]
    rcases h with h | h | h
    · exact absurd h c
    · exact earliest_set (Or.inl h)
    · exact earliest_set (Or.inr h)

include P₁ P₂ in
/-- The pair keeps the progress laws. A step of the pair that says it did
nothing left both machines at rest, so no work was waiting: this is what
rules out an empty step while an item can cross. -/
theorem Spec.stack_progress (J : Joint Sp₁ Sp₂ f g) (free : Sp₁.Free Sp₂ f g) :
    (Spec.stack J).Progress where
  quietBelow := by
    rintro a now xs a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    obtain ⟨nil, same⟩ := P₁.quietBelow ht
    obtain ⟨rfl, -, -⟩ := hp.idle rfl
    exact ⟨nil, Spec.stack_same J (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)⟩
  quietAbove := by
    rintro a now ws a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    obtain ⟨nil, same⟩ := P₂.quietAbove ht
    obtain ⟨e', -, -⟩ := hp.idle rfl
    have e₁ : a'.1 = a.1 := congrArg Prod.snd e'
    have e₂ : a'.2 = f₁ := congrArg Prod.fst e'
    exact ⟨nil, Spec.stack_same J (by rw [e₁]; exact Spec.Same.refl Sp₁ a.1)
      (by rw [e₂]; exact same)⟩
  worksBelow := by
    rintro a now xs did a' - due ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd <;> try exact hd
    exfalso
    obtain ⟨-, same⟩ := P₁.quietBelow ht
    obtain ⟨-, hc, hr⟩ := hp.idle rfl
    refine Spec.rest_up.mp ⟨hc, hr⟩ ?_
    rw [← Spec.stackWake_congr (a := a) (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)]
    exact due
  worksAbove := by
    rintro a now ws did a' - due ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd <;> try exact hd
    exfalso
    obtain ⟨-, same⟩ := P₂.quietAbove ht
    obtain ⟨-, hc, hr⟩ := hp.idle rfl
    refine Spec.rest_down.mp ⟨hc, hr⟩ ?_
    rw [← Spec.stackWake_congr (a := a) (a' := (a.1, f₁)) (Spec.Same.refl Sp₁ a.1) same]
    exact due
  idleBelow := by
    rintro a now a' inv ⟨f₁, d, e, ht, hp, hd⟩
    show Due (Sp₁.stackWake Sp₂ f g a) now
    cases d with
    | true => exact Spec.due_stackWake.mpr (Or.inr (Or.inl (P₁.idleBelow inv.1 ht)))
    | false =>
      cases e with
      | false => cases hd
      | true =>
        obtain ⟨-, same⟩ := P₁.quietBelow ht
        have moved : (Sp₁.talkUp Sp₂ f g).crosses now (f₁, a.2) ∨
            (Sp₁.talkUp Sp₂ f g).returns now (f₁, a.2) := by
          cases hp with
          | across hc _ _ _ => exact Or.inl hc
          | back hr _ _ _ => exact Or.inr hr
        rw [Spec.stackWake_congr (a := a) (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)]
        by_contra rest
        obtain ⟨hc, hr⟩ := Spec.rest_up (a := (f₁, a.2)) |>.mpr rest
        exact moved.elim hc hr
  idleAbove := by
    rintro a now a' inv ⟨f₁, d, e, ht, hp, hd⟩
    show Due (Sp₁.stackWake Sp₂ f g a) now
    cases d with
    | true => exact Spec.due_stackWake.mpr (Or.inr (Or.inr (P₂.idleAbove inv.2.1 ht)))
    | false =>
      cases e with
      | false => cases hd
      | true =>
        obtain ⟨-, same⟩ := P₂.quietAbove ht
        have moved : (Sp₁.talkDown Sp₂ f g).crosses now (f₁, a.1) ∨
            (Sp₁.talkDown Sp₂ f g).returns now (f₁, a.1) := by
          cases hp with
          | across hc _ _ _ => exact Or.inl hc
          | back hr _ _ _ => exact Or.inr hr
        rw [Spec.stackWake_congr (a := a) (a' := (a.1, f₁)) (Spec.Same.refl Sp₁ a.1) same]
        by_contra rest
        obtain ⟨hc, hr⟩ := Spec.rest_down (a := (f₁, a.1)) |>.mpr rest
        exact moved.elim hc hr
  live := by
    rintro a ⟨i₁, i₂⟩ (s | s)
    · exact P₁.live i₁ s
    · exact P₂.live i₂ s
  blocked := by
    intro a inv full
    have i₁ := inv.1
    have i₂ := inv.2.1
    show Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨ Sp₁.stackWake Sp₂ f g a ≠ none ∨
      (Sp₁.spent a.1 ∨ Sp₂.spent a.2)
    have set := Spec.stackWake_set (Sp₁ := Sp₁) (Sp₂ := Sp₂) (f := f) (g := g) (a := a)
    -- Each holds an item for the other: it crosses, or `free` gives a cause.
    have both : Sp₁.up.holds a.1 → Sp₂.down.holds a.2 →
        Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨ Sp₁.stackWake Sp₂ f g a ≠ none ∨
          (Sp₁.spent a.1 ∨ Sp₂.spent a.2) := by
      intro hb₁ hb₂
      by_cases c₁ : (Sp₁.up.map f).fits a.1 (Sp₂.roomBelow a.2)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inl c₁)))))
      by_cases c₂ : (Sp₂.down.map g).fits a.2 (Sp₁.roomAbove a.1)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inr c₂)))))
      rcases free a inv hb₁ c₁ hb₂ c₂ with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inl (set (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    -- A cause the upper machine gives, where its downward item is handled by `k`.
    have fromUpper : Sp₂.up.holds a.2 ∨ Sp₂.down.holds a.2 ∨ Sp₂.wake a.2 ≠ none ∨
        Sp₂.spent a.2 →
        (Sp₂.down.holds a.2 → Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨
          Sp₁.stackWake Sp₂ f g a ≠ none ∨ (Sp₁.spent a.1 ∨ Sp₂.spent a.2)) →
        Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨ Sp₁.stackWake Sp₂ f g a ≠ none ∨
          (Sp₁.spent a.1 ∨ Sp₂.spent a.2) := by
      rintro (h | h | h | h) k
      · exact Or.inl h
      · exact k h
      · exact Or.inr (Or.inr (Or.inl (set (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    -- A cause the lower machine gives, where its upward item is handled by `k`.
    have fromLower : Sp₁.up.holds a.1 ∨ Sp₁.down.holds a.1 ∨ Sp₁.wake a.1 ≠ none ∨
        Sp₁.spent a.1 →
        (Sp₁.up.holds a.1 → Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨
          Sp₁.stackWake Sp₂ f g a ≠ none ∨ (Sp₁.spent a.1 ∨ Sp₂.spent a.2)) →
        Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨ Sp₁.stackWake Sp₂ f g a ≠ none ∨
          (Sp₁.spent a.1 ∨ Sp₂.spent a.2) := by
      rintro (h | h | h | h) k
      · exact k h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    -- The lower holds an item for the upper: it crosses, or the upper has
    -- no room for it and the upper's progress gives a cause.
    have upHeld : Sp₁.up.holds a.1 → Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨
        Sp₁.stackWake Sp₂ f g a ≠ none ∨ (Sp₁.spent a.1 ∨ Sp₂.spent a.2) := by
      intro hb₁
      by_cases c₁ : (Sp₁.up.map f).fits a.1 (Sp₂.roomBelow a.2)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inl c₁)))))
      obtain ⟨x, -, -, r⟩ := Outlet.not_fits (O := Sp₁.up.map f) hb₁ c₁
      exact fromUpper (P₂.blocked i₂ (Or.inl ⟨x, r⟩)) (both hb₁)
    -- The upper holds an item for the lower, the same way down.
    have downHeld : Sp₂.down.holds a.2 → Sp₂.up.holds a.2 ∨ Sp₁.down.holds a.1 ∨
        Sp₁.stackWake Sp₂ f g a ≠ none ∨ (Sp₁.spent a.1 ∨ Sp₂.spent a.2) := by
      intro hb₂
      by_cases c₂ : (Sp₂.down.map g).fits a.2 (Sp₁.roomAbove a.1)
      · exact Or.inr (Or.inr (Or.inl (set (Or.inl (Or.inr c₂)))))
      obtain ⟨y, -, -, r⟩ := Outlet.not_fits (O := Sp₂.down.map g) hb₂ c₂
      exact fromLower (P₁.blocked i₁ (Or.inr ⟨y, r⟩)) (fun hb₁ => both hb₁ hb₂)
    rcases full with fb | fa
    · exact fromLower (P₁.blocked i₁ (Or.inl fb)) upHeld
    · exact fromUpper (P₂.blocked i₂ (Or.inr fa)) downHeld

end Progress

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

/-- The passes of a step of the pair from above do not raise what the pair
can still give up. -/
theorem passes_above_up {x x' : A₂ × A₁} {now : U64} {e : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).Passes now x e x') :
    (Rank.lex c₁.rup c₂.rup).le (c₁.up x'.2, c₂.up x'.1) (c₁.up x.2, c₂.up x.1) := by
  induction h with
  | rest => exact Rank.le_refl _ _
  | @across x x' m₂ m₁ ts e _ hg hh _ ih =>
    refine Rank.le_trans ih ?_
    obtain ⟨ds, rfl, k⟩ := Outlet.gives_of_map hg
    exact Rank.lex_le (c₁.above_up hh) (fun _ => Rank.lex_le_fst (c₂.givesDown k).1)
  | @back x x' m₂ m₁ rs e _ hg hb _ ih =>
    refine Rank.le_trans ih ?_
    obtain ⟨us, rfl, k⟩ := Outlet.gives_of_map hg
    by_cases nil : us = []
    · subst nil
      exact Rank.lex_le (c₁.givesUp_up k).1 (fun _ => Rank.lex_le_fst (c₂.takeBelow hb).1)
    · exact Rank.le_of_lt (Rank.lex_lt_of_fst ((c₁.givesUp_up k).2 nil))

/-- A step of the pair from above does not raise what the pair can still
give up. -/
theorem stack_above_up {b b' : A₂ × A₁} {now : U64} {ws : List W} {did : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).settle now b ws did b') :
    (Rank.lex c₁.rup c₂.rup).le (c₁.up b'.2, c₂.up b'.1) (c₁.up b.2, c₂.up b.1) := by
  obtain ⟨m₂, d, e, ht, hp, -⟩ := h
  exact Rank.le_trans (passes_above_up c₁ c₂ hp)
    (Rank.lex_le (Rank.le_refl _ _) (fun _ => c₂.above_up ht))

variable (f g) in
/-- The pair of two calm machines, with their joint rank, is calm. -/
noncomputable def stack : Calm (Spec.stack (c₁.joint f g c₂)) where
  Kup := c₁.Kup × c₂.Kup
  Krest := c₂.Krest × c₁.Krest
  rup := Rank.lex c₁.rup c₂.rup
  rrest := Rank.lex c₂.rrest c₁.rrest
  up a := (c₁.up a.1, c₂.up a.2)
  rest a := (c₂.rest a.2, c₁.rest a.1)
  takeBelow h := (c₁.joint f g c₂).up.settle h
  takeAbove h := (c₁.joint f g c₂).down.settle h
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
