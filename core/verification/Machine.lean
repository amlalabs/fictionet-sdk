module
public import Aeneas
@[expose] public section

/-! What a two-way machine is specified to do. Spec level only: nothing
here reads a translation. -/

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

/-- A pair is lower when its first part is no higher and its second part is
lower. -/
theorem lex_lt_of_le_of_lt {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h₁ : r₁.le x.1 y.1) (h₂ : r₂.lt x.2 y.2) : (lex r₁ r₂).lt x y := by
  rcases h₁ with h₁ | e
  · exact lex_lt_of_fst h₁
  · exact lex_lt_of_snd e h₂

/-- The rank on pairs in which neither part is higher and one is lower. -/
def prod (r₁ : Rank K₁) (r₂ : Rank K₂) : Rank (K₁ × K₂) where
  lt x y := r₁.le x.1 y.1 ∧ r₂.le x.2 y.2 ∧ (r₁.lt x.1 y.1 ∨ r₂.lt x.2 y.2)
  wf := Subrelation.wf (r := (lex r₁ r₂).lt) (by
    rintro x y ⟨h₁, h₂, h⟩
    rcases h with h | h
    · exact lex_lt_of_fst h
    · exact lex_lt_of_le_of_lt h₁ h) (lex r₁ r₂).wf
  trans := by
    rintro x y z ⟨a₁, a₂, a⟩ ⟨b₁, b₂, -⟩
    refine ⟨le_trans a₁ b₁, le_trans a₂ b₂, ?_⟩
    rcases a with a | a
    · exact Or.inl (lt_of_lt_of_le a b₁)
    · exact Or.inr (lt_of_lt_of_le a b₂)

theorem prod_le_both {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h : (prod r₁ r₂).le x y) : r₁.le x.1 y.1 ∧ r₂.le x.2 y.2 := by
  rcases h with ⟨h₁, h₂, -⟩ | rfl
  · exact ⟨h₁, h₂⟩
  · exact ⟨Or.inr rfl, Or.inr rfl⟩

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

end Machines
