module
public import Machine
@[expose] public section

/-! The rank law for machines that answer.

`Calm` (`Machine.lean`) gives a pair its rank when a step from above never
raises what the lower machine can still give up. A machine that answers its
upper neighbor breaks that: IP answers a `Send` it will not carry with
`Refused`, and the TCP host answers every command. Taking the command and
pulling the answer can be repeated forever, so no rank on the answering
machine alone falls on every pull.

What ends the exchange is the upper machine. It has only so many calls to
give down, and an answer does not give it more. `Answers` says that of one
machine, in both of its roles:

- as the lower machine, what it gives up is split in two. An item it gives
  unasked lowers `news`, and no step from above raises `news`. Any other
  item is an answer to a call: it lowers `answers`, which a step from above
  may raise.
- as the upper machine, every item it gives down lowers `calls`, and a step
  from below that takes only replies raises neither `news` nor `calls`.

Two machines that meet the law have a `Joint` when the items the lower does
not give unasked are, through the join, replies for the upper
(`Answers.joint`). Their pair meets the law again (`Answers.stack`), so a
tower of any height has its ranks. Every `Calm` machine meets the law
(`Calm.answers`). `AnswersWorked.lean` works the cases. Spec level only: nothing
here reads a translation. -/

open Aeneas.Std

namespace Machines

/-! ## Orders -/

namespace Rank

variable {K₁ K₂ : Type}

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

variable {Kn Kc Ks Kr : Type}

/-- The order of a machine that answers: `news` first, then `calls` and
`answers` side by side, then `rest`. -/
abbrev four (rn : Rank Kn) (rc : Rank Kc) (rs : Rank Ks) (rr : Rank Kr) :
    Rank (Kn × ((Kc × Ks) × Kr)) :=
  lex rn (lex (prod rc rs) rr)

variable {rn : Rank Kn} {rc : Rank Kc} {rs : Rank Ks} {rr : Rank Kr}
  {x y : Kn × ((Kc × Ks) × Kr)}

theorem four_lt_news (h : rn.lt x.1 y.1) : (four rn rc rs rr).lt x y :=
  lex_lt_of_fst h

theorem four_lt_mid (e : x.1 = y.1) (hc : rc.le x.2.1.1 y.2.1.1) (hs : rs.le x.2.1.2 y.2.1.2)
    (h : rc.lt x.2.1.1 y.2.1.1 ∨ rs.lt x.2.1.2 y.2.1.2) : (four rn rc rs rr).lt x y :=
  lex_lt_of_snd e (lex_lt_of_fst ⟨hc, hs, h⟩)

theorem four_lt_rest (e : x.1 = y.1) (e' : x.2.1 = y.2.1) (h : rr.lt x.2.2 y.2.2) :
    (four rn rc rs rr).lt x y :=
  lex_lt_of_snd e (lex_lt_of_snd e' h)

/-- How a state is lower: in `news`; or with the same `news`, in `calls` or
`answers` with neither higher; or with all three the same, in `rest`. -/
theorem four_lt_cases (h : (four rn rc rs rr).lt x y) :
    rn.lt x.1 y.1 ∨ (x.1 = y.1 ∧
      ((rc.le x.2.1.1 y.2.1.1 ∧ rs.le x.2.1.2 y.2.1.2 ∧
          (rc.lt x.2.1.1 y.2.1.1 ∨ rs.lt x.2.1.2 y.2.1.2)) ∨
        (x.2.1 = y.2.1 ∧ rr.lt x.2.2 y.2.2))) := by
  rcases Prod.lex_def.mp h with h | ⟨e, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨e, ?_⟩
    rcases Prod.lex_def.mp h with h | ⟨e', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e', h⟩

/-- A state that is no higher has lower `news`, or the same `news` and
neither `calls` nor `answers` higher. -/
theorem four_le_cases (h : (four rn rc rs rr).le x y) :
    rn.lt x.1 y.1 ∨ (x.1 = y.1 ∧ rc.le x.2.1.1 y.2.1.1 ∧ rs.le x.2.1.2 y.2.1.2) := by
  rcases lex_cases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, prod_le_both (lex_le_fst h)⟩

/-- A state that is no higher is no higher in `news` then `calls`. -/
theorem four_le_calls (h : (four rn rc rs rr).le x y) :
    (lex rn rc).le (x.1, x.2.1.1) (y.1, y.2.1.1) := by
  rcases four_le_cases h with h | ⟨e, hc, -⟩
  · exact Or.inl (lex_lt_of_fst h)
  · exact lex_le (Or.inr e) (fun _ => hc)

variable {Kn₁ Kc₁ Ks₁ Kr₁ Kn₂ Kc₂ Ks₂ Kr₂ : Type}

/-- The state of a pair, from the lower machine's `x` and the upper's `y`.
`news` is the lower's then the upper's. `calls` is the upper's then the
lower's. `answers` is the upper's `calls`, then the lower's `answers`, then
the upper's. `rest` is the upper's then the lower's. -/
abbrev mix (x : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)) (y : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)) :
    (Kn₁ × Kn₂) × (((Kc₂ × Kc₁) × (Kc₂ × (Ks₁ × Ks₂))) × (Kr₂ × Kr₁)) :=
  ((x.1, y.1), (((y.2.1.1, x.2.1.1), (y.2.1.1, (x.2.1.2, y.2.1.2))), (y.2.2, x.2.2)))

/-- The order of a pair of machines that answer. It is a `four` again. -/
abbrev two (rn₁ : Rank Kn₁) (rc₁ : Rank Kc₁) (rs₁ : Rank Ks₁) (rr₁ : Rank Kr₁)
    (rn₂ : Rank Kn₂) (rc₂ : Rank Kc₂) (rs₂ : Rank Ks₂) (rr₂ : Rank Kr₂) :
    Rank ((Kn₁ × Kn₂) × (((Kc₂ × Kc₁) × (Kc₂ × (Ks₁ × Ks₂))) × (Kr₂ × Kr₁))) :=
  four (lex rn₁ rn₂) (lex rc₂ rc₁) (lex rc₂ (lex rs₁ rs₂)) (lex rr₂ rr₁)

variable {rn₁ : Rank Kn₁} {rc₁ : Rank Kc₁} {rs₁ : Rank Ks₁} {rr₁ : Rank Kr₁}
  {rn₂ : Rank Kn₂} {rc₂ : Rank Kc₂} {rs₂ : Rank Ks₂} {rr₂ : Rank Kr₂}

/-- The pair is lower when the lower machine is. -/
theorem mix_lt_left {x x' : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)} {y : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)}
    (h : (four rn₁ rc₁ rs₁ rr₁).lt x' x) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).lt (mix x' y) (mix x y) := by
  rcases four_lt_cases h with h | ⟨e, ⟨hc, hs, h⟩ | ⟨e', h⟩⟩
  · exact four_lt_news (lex_lt_of_fst h)
  · refine four_lt_mid (Prod.ext e rfl) (lex_le (le_refl _ _) (fun _ => hc))
      (lex_le (le_refl _ _) (fun _ => lex_le hs (fun _ => le_refl _ _))) ?_
    rcases h with h | h
    · exact Or.inl (lex_lt_of_snd rfl h)
    · exact Or.inr (lex_lt_of_snd rfl (lex_lt_of_fst h))
  · refine four_lt_rest (Prod.ext e rfl) ?_ (lex_lt_of_snd rfl h)
    show ((y.2.1.1, x'.2.1.1), (y.2.1.1, (x'.2.1.2, y.2.1.2))) =
      ((y.2.1.1, x.2.1.1), (y.2.1.1, (x.2.1.2, y.2.1.2)))
    rw [e']

/-- The pair is lower when the upper machine is. -/
theorem mix_lt_right {x : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)} {y y' : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)}
    (h : (four rn₂ rc₂ rs₂ rr₂).lt y' y) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).lt (mix x y') (mix x y) := by
  rcases four_lt_cases h with h | ⟨e, ⟨hc, hs, h⟩ | ⟨e', h⟩⟩
  · exact four_lt_news (lex_lt_of_snd rfl h)
  · refine four_lt_mid (Prod.ext rfl e) (lex_le hc (fun _ => le_refl _ _))
      (lex_le hc (fun _ => lex_le (le_refl _ _) (fun _ => hs))) ?_
    rcases h with h | h
    · exact Or.inl (lex_lt_of_fst h)
    · exact Or.inr (lex_lt_of_le_of_lt hc (lex_lt_of_snd rfl h))
  · refine four_lt_rest (Prod.ext rfl e) ?_ (lex_lt_of_fst h)
    show ((y'.2.1.1, x.2.1.1), (y'.2.1.1, (x.2.1.2, y'.2.1.2))) =
      ((y.2.1.1, x.2.1.1), (y.2.1.1, (x.2.1.2, y.2.1.2)))
    rw [e']

theorem mix_falls_left {p : Prop} {x x' : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)}
    {y : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)} (h : (four rn₁ rc₁ rs₁ rr₁).Falls p x' x) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).Falls p (mix x' y) (mix x y) :=
  ⟨h.1.elim (fun l => Or.inl (mix_lt_left l)) (fun e => Or.inr (by rw [e])),
    fun hp => mix_lt_left (h.2 hp)⟩

theorem mix_falls_right {p : Prop} {x : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)}
    {y y' : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)} (h : (four rn₂ rc₂ rs₂ rr₂).Falls p y' y) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).Falls p (mix x y') (mix x y) :=
  ⟨h.1.elim (fun l => Or.inl (mix_lt_right l)) (fun e => Or.inr (by rw [e])),
    fun hp => mix_lt_right (h.2 hp)⟩

end Rank

/-! ## The law -/

/-- The rank of a machine that answers, in four parts: `news`, then `calls`
and `answers` side by side, then `rest`.

`news` is what the machine can still give up unasked, with its clock.
`calls` is what it can still give down. `answers` is what it holds for its
upper neighbor in answer to what that neighbor gave it. The rank is apart
from the law so that two faces of one machine can be held to the law over
one rank. -/
structure Tiers (A : Type) where
  Knews : Type
  Kcalls : Type
  Kanswers : Type
  Krest : Type
  rnews : Rank Knews
  rcalls : Rank Kcalls
  ranswers : Rank Kanswers
  rrest : Rank Krest
  news : A → Knews
  calls : A → Kcalls
  answers : A → Kanswers
  rest : A → Krest

namespace Tiers

variable {A A₁ A₂ : Type}

/-- The machine's rank. -/
abbrev order (t : Tiers A) : Rank (t.Knews × ((t.Kcalls × t.Kanswers) × t.Krest)) :=
  Rank.four t.rnews t.rcalls t.ranswers t.rrest

abbrev size (t : Tiers A) (a : A) : t.Knews × ((t.Kcalls × t.Kanswers) × t.Krest) :=
  (t.news a, ((t.calls a, t.answers a), t.rest a))

/-- The rank of a pair, from the lower machine's and the upper's. `news` is
the lower's then the upper's. `calls` is the upper's then the lower's.
`answers` is the upper's `calls`, then the lower's `answers`, then the
upper's. `rest` is the upper's then the lower's. -/
@[reducible] def pair (t₁ : Tiers A₁) (t₂ : Tiers A₂) : Tiers (A₁ × A₂) where
  Knews := t₁.Knews × t₂.Knews
  Kcalls := t₂.Kcalls × t₁.Kcalls
  Kanswers := t₂.Kcalls × (t₁.Kanswers × t₂.Kanswers)
  Krest := t₂.Krest × t₁.Krest
  rnews := Rank.lex t₁.rnews t₂.rnews
  rcalls := Rank.lex t₂.rcalls t₁.rcalls
  ranswers := Rank.lex t₂.rcalls (Rank.lex t₁.ranswers t₂.ranswers)
  rrest := Rank.lex t₂.rrest t₁.rrest
  news a := (t₁.news a.1, t₂.news a.2)
  calls a := (t₂.calls a.2, t₁.calls a.1)
  answers a := (t₂.calls a.2, (t₁.answers a.1, t₂.answers a.2))
  rest a := (t₂.rest a.2, t₁.rest a.1)

end Tiers

/-- A machine answers, with the rank `t`.

`unasked` says which items it gives up are news; the others are answers.
`reply` says which items it takes from below answer a call of its own.

A step that takes nothing does not raise the rank, and lowers it when it
says it did something. A step from above, whatever it takes, does not raise
`news`. A step from below that takes only replies raises neither `news` nor
`calls`. A pull that gives an item up lowers `news`, or keeps it, does not
raise `calls`, and lowers `answers`; an unasked item lowers `news`. A pull
that gives an item down lowers `news`, or keeps it, does not raise
`answers`, and lowers `calls`. -/
structure Answers {A B U W D : Type} (Sp : Spec A B U W D) (t : Tiers A) where
  unasked : U → Prop
  reply : B → Prop
  takeBelow : ∀ {a now did a'}, Sp.takeBelow a now [] did a' →
    t.order.Falls (did = true) (t.size a') (t.size a)
  takeAbove : ∀ {a now did a'}, Sp.takeAbove a now [] did a' →
    t.order.Falls (did = true) (t.size a') (t.size a)
  above_news : ∀ {a now ws did a'}, Sp.takeAbove a now ws did a' →
    t.rnews.le (t.news a') (t.news a)
  below_reply : ∀ {a now xs did a'}, Sp.takeBelow a now xs did a' → xs ≠ [] →
    (∀ x ∈ xs, reply x) →
    (Rank.lex t.rnews t.rcalls).le (t.news a', t.calls a') (t.news a, t.calls a)
  giveUp : ∀ {a x a'}, Sp.up.give a (some x) a' →
    t.rnews.lt (t.news a') (t.news a) ∨
      (t.news a' = t.news a ∧ t.rcalls.le (t.calls a') (t.calls a) ∧
        t.ranswers.lt (t.answers a') (t.answers a))
  giveUp_unasked : ∀ {a x a'}, Sp.up.give a (some x) a' → unasked x →
    t.rnews.lt (t.news a') (t.news a)
  giveDown : ∀ {a y a'}, Sp.down.give a (some y) a' →
    t.rnews.lt (t.news a') (t.news a) ∨
      (t.news a' = t.news a ∧ t.ranswers.le (t.answers a') (t.answers a) ∧
        t.rcalls.lt (t.calls a') (t.calls a))

namespace Answers

section One

variable {A B U W D : Type} {Sp : Spec A B U W D} {t : Tiers A} (c : Answers Sp t)

/-- A run of pulls upward lowers `news`, or keeps it, does not raise `calls`,
and lowers `answers` when it gives an item. It lowers `news` when it gives
an unasked item. -/
theorem givesUp {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') :
    (t.rnews.lt (t.news a') (t.news a) ∨
      (t.news a' = t.news a ∧ t.rcalls.le (t.calls a') (t.calls a) ∧
        t.ranswers.Falls (xs ≠ []) (t.answers a') (t.answers a))) ∧
    ((∃ x ∈ xs, c.unasked x) → t.rnews.lt (t.news a') (t.news a)) := by
  induction h with
  | nil b =>
    exact ⟨Or.inr ⟨rfl, Or.inr rfl, Rank.Falls.same _ _ (fun h => h rfl)⟩,
      by rintro ⟨x, hx, -⟩; cases hx⟩
  | @some b b₁ b₂ x xs hg _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have tail : t.rnews.le (t.news b₂) (t.news b₁) := ih₁.elim Or.inl (fun h => Or.inr h.1)
    have head := c.giveUp hg
    have headLe : t.rnews.le (t.news b₁) (t.news b) := head.elim Or.inl (fun h => Or.inr h.1)
    refine ⟨?_, ?_⟩
    · rcases head with hl | ⟨he, hc, hs⟩
      · exact Or.inl (Rank.lt_of_le_of_lt tail hl)
      · rcases ih₁ with tl | ⟨te, tc, ts⟩
        · exact Or.inl (by rw [← he]; exact tl)
        · exact Or.inr ⟨te.trans he, Rank.le_trans tc hc,
            Rank.Falls.of_lt (Rank.lt_of_le_of_lt ts.1 hs)⟩
    · rintro ⟨y, hy, uy⟩
      rcases List.mem_cons.mp hy with e | hy
      · exact Rank.lt_of_le_of_lt tail (c.giveUp_unasked hg (e ▸ uy))
      · exact Rank.lt_of_lt_of_le (ih₂ ⟨y, hy, uy⟩) headLe
  | @none b b₁ b₂ xs hg _ ih =>
    rw [(Sp.up.none_same hg).2] at ih
    exact ih

include c in
/-- A run of pulls downward lowers `news`, or keeps it, does not raise
`answers`, and lowers `calls` when it gives an item. -/
theorem givesDown {a a' : A} {xs : List D} (h : Gives Sp.down.give a xs a') :
    t.rnews.lt (t.news a') (t.news a) ∨
      (t.news a' = t.news a ∧ t.ranswers.le (t.answers a') (t.answers a) ∧
        t.rcalls.Falls (xs ≠ []) (t.calls a') (t.calls a)) := by
  induction h with
  | nil b => exact Or.inr ⟨rfl, Or.inr rfl, Rank.Falls.same _ _ (fun h => h rfl)⟩
  | @some b b₁ b₂ x xs hg _ ih =>
    have tail : t.rnews.le (t.news b₂) (t.news b₁) := ih.elim Or.inl (fun h => Or.inr h.1)
    rcases c.giveDown hg with hl | ⟨he, hs, hc⟩
    · exact Or.inl (Rank.lt_of_le_of_lt tail hl)
    · rcases ih with tl | ⟨te, ts, tc⟩
      · exact Or.inl (by rw [← he]; exact tl)
      · exact Or.inr ⟨te.trans he, Rank.le_trans ts hs,
          Rank.Falls.of_lt (Rank.lt_of_le_of_lt tc.1 hc)⟩
  | @none b b₁ b₂ xs hg _ ih =>
    rw [(Sp.down.none_same hg).2] at ih
    exact ih

end One

section Two

variable {A₁ A₂ B X X' U W Y Y' D : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}

/-- The rank of a pair of machines that answer: `(t₁.pair t₂).order`. -/
abbrev pairOrder (t₁ : Tiers A₁) (t₂ : Tiers A₂) :
    Rank ((t₁.Knews × t₂.Knews) ×
      (((t₂.Kcalls × t₁.Kcalls) × (t₂.Kcalls × (t₁.Kanswers × t₂.Kanswers))) ×
        (t₂.Krest × t₁.Krest))) :=
  Rank.two t₁.rnews t₁.rcalls t₁.ranswers t₁.rrest t₂.rnews t₂.rcalls t₂.ranswers t₂.rrest

/-- The pair's state in that rank: `(t₁.pair t₂).size`. -/
abbrev pairSize (t₁ : Tiers A₁) (t₂ : Tiers A₂) (a : A₁ × A₂) :
    (t₁.Knews × t₂.Knews) ×
      (((t₂.Kcalls × t₁.Kcalls) × (t₂.Kcalls × (t₁.Kanswers × t₂.Kanswers))) ×
        (t₂.Krest × t₁.Krest)) :=
  Rank.mix (t₁.size a.1) (t₂.size a.2)

variable {t₁ : Tiers A₁} {t₂ : Tiers A₂} (c₁ : Answers Sp₁ t₁) (c₂ : Answers Sp₂ t₂)

variable (f) in
/-- What a boundary owes: every item the lower machine does not give
unasked is, through the join, a reply for the upper. -/
def Fits : Prop := ∀ x, ¬ c₁.unasked x → c₂.reply (f x)

variable {c₁ c₂}

/-- The upper machine steps on what the lower gives up. An unasked item
lowers the lower's `news`. A run of answers lowers the lower's `answers`,
and the upper, taking only replies, raises neither its `news` nor its
`calls`. -/
theorem carry_up (fit : Fits f c₁ c₂) {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {ts : List X'}
    {did : Bool} (hg : Gives (Sp₁.up.map f).give a₁ ts a₁')
    (h : Sp₂.takeBelow a₂ now ts did a₂') :
    (pairOrder t₁ t₂).Falls (ts ≠ [] ∨ did = true)
      (pairSize t₁ t₂ (a₁', a₂')) (pairSize t₁ t₂ (a₁, a₂)) := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  by_cases e : ms = []
  · subst e
    have same := Sp₁.up.gives_nil hm rfl
    subst same
    exact (Rank.mix_falls_right (c₂.takeBelow h)).mono (by simp)
  · refine Rank.Falls.of_lt ?_
    obtain ⟨fall, strict⟩ := c₁.givesUp hm
    by_cases asked : ∀ x ∈ ms, ¬ c₁.unasked x
    · rcases fall with l | ⟨en, hc, hs⟩
      · exact Rank.four_lt_news (Rank.lex_lt_of_fst l)
      · have replies : ∀ y ∈ ms.map f, c₂.reply y := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact fit x (asked x hx)
        have quiet := c₂.below_reply h (by simpa using e) replies
        rcases Rank.lex_cases quiet with l | ⟨en₂, hc₂⟩
        · exact Rank.four_lt_news (Rank.lex_lt_of_snd en l)
        · have low : (Rank.lex t₂.rcalls (Rank.lex t₁.ranswers t₂.ranswers)).lt
              (t₂.calls a₂', (t₁.answers a₁', t₂.answers a₂'))
              (t₂.calls a₂, (t₁.answers a₁, t₂.answers a₂)) :=
            Rank.lex_lt_of_le_of_lt hc₂ (Rank.lex_lt_of_fst (hs.2 e))
          exact Rank.four_lt_mid (Prod.ext en en₂) (Rank.lex_le hc₂ (fun _ => hc))
            (Or.inl low) (Or.inr low)
    · have l := strict (by
        simp only [not_forall, not_not] at asked
        obtain ⟨x, hx, ux⟩ := asked
        exact ⟨x, hx, ux⟩)
      exact Rank.four_lt_news (Rank.lex_lt_of_fst l)

/-- The lower machine steps on what the upper gives down. Each item lowers
the upper's `calls`, and the lower, stepping from above, does not raise its
`news`. -/
theorem carry_down (c₁ : Answers Sp₁ t₁) (c₂ : Answers Sp₂ t₂) {a₁ a₁' : A₁} {a₂ a₂' : A₂}
    {now : U64} {rs : List Y} {did : Bool}
    (hg : Gives (Sp₂.down.map g).give a₂ rs a₂') (h : Sp₁.takeAbove a₁ now rs did a₁') :
    (pairOrder t₁ t₂).Falls (rs ≠ [] ∨ did = true)
      (pairSize t₁ t₂ (a₁', a₂')) (pairSize t₁ t₂ (a₁, a₂)) := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  by_cases e : ms = []
  · subst e
    have same := Sp₂.down.gives_nil hm rfl
    subst same
    exact (Rank.mix_falls_left (c₁.takeAbove h)).mono (by simp)
  · refine Rank.Falls.of_lt ?_
    rcases c₁.above_news h with l₁ | e₁
    · exact Rank.four_lt_news (Rank.lex_lt_of_fst l₁)
    · rcases c₂.givesDown hm with l | ⟨en₂, -, hc₂⟩
      · exact Rank.four_lt_news (Rank.lex_lt_of_snd e₁ l)
      · have low := hc₂.2 e
        exact Rank.four_lt_mid (Prod.ext e₁ en₂) (Or.inl (Rank.lex_lt_of_fst low))
          (Or.inl (Rank.lex_lt_of_fst low)) (Or.inl (Rank.lex_lt_of_fst low))

variable (g) in
/-- Two machines that answer have a joint rank when the boundary fits. -/
def joint (fit : Fits f c₁ c₂) : Joint Sp₁ Sp₂ f g where
  K := (t₁.Knews × t₂.Knews) ×
    (((t₂.Kcalls × t₁.Kcalls) × (t₂.Kcalls × (t₁.Kanswers × t₂.Kanswers))) ×
      (t₂.Krest × t₁.Krest))
  rank := pairOrder t₁ t₂
  measure := pairSize t₁ t₂
  up :=
    { take := fun _ h => Rank.mix_falls_left (c₁.takeBelow h)
      hear := fun hg h => carry_up fit hg h
      back := fun hg h => carry_down c₁ c₂ hg h }
  down :=
    { take := fun _ h => Rank.mix_falls_right (c₂.takeAbove h)
      hear := fun hg h => carry_down c₁ c₂ hg h
      back := fun hg h => carry_up fit hg h }
  giveUp := by
    intro a₂ o a₂' a₁ h
    cases o with
    | none =>
      rw [(Sp₂.up.none_same h).2]
      exact Rank.Falls.same _ _ (by simp)
    | some x =>
      refine Rank.Falls.of_lt ?_
      rcases c₂.giveUp h with l | ⟨e, hc, hs⟩
      · exact Rank.four_lt_news (Rank.lex_lt_of_snd rfl l)
      · have low : (Rank.lex t₂.rcalls (Rank.lex t₁.ranswers t₂.ranswers)).lt
            (t₂.calls a₂', (t₁.answers a₁, t₂.answers a₂'))
            (t₂.calls a₂, (t₁.answers a₁, t₂.answers a₂)) :=
          Rank.lex_lt_of_le_of_lt hc (Rank.lex_lt_of_snd rfl hs)
        exact Rank.four_lt_mid (Prod.ext rfl e) (Rank.lex_le hc (fun _ => Rank.le_refl _ _))
          (Or.inl low) (Or.inr low)
  giveDown := by
    intro a₁ o a₁' a₂ h
    cases o with
    | none =>
      rw [(Sp₁.down.none_same h).2]
      exact Rank.Falls.same _ _ (by simp)
    | some y =>
      refine Rank.Falls.of_lt ?_
      rcases c₁.giveDown h with l | ⟨e, hs, hc⟩
      · exact Rank.four_lt_news (Rank.lex_lt_of_fst l)
      · exact Rank.four_lt_mid (Prod.ext e rfl) (Or.inl (Rank.lex_lt_of_snd rfl hc))
          (Rank.lex_le (Rank.le_refl _ _)
            (fun _ => Rank.lex_le hs (fun _ => Rank.le_refl _ _)))
          (Or.inl (Rank.lex_lt_of_snd rfl hc))

/-- A step of the pair from above does not raise the pair's `news`. -/
theorem stack_above_news (fit : Fits f c₁ c₂) {b b' : A₂ × A₁} {now : U64} {ws : List W}
    {did : Bool} (h : (Sp₁.talkDown Sp₂ f g).settle now b ws did b') :
    (Rank.lex t₁.rnews t₂.rnews).le (t₁.news b'.2, t₂.news b'.1) (t₁.news b.2, t₂.news b.1) := by
  obtain ⟨m₂, d, e, ht, hp, -⟩ := h
  have pass := ((joint g fit).down.passes hp).1
  exact Rank.le_trans (Rank.lex_le_fst pass)
    (Rank.lex_le (Rank.le_refl _ _) (fun _ => c₂.above_news ht))

/-- A step of the pair from below that takes only replies raises neither
the pair's `news` nor its `calls`. -/
theorem stack_below_reply (fit : Fits f c₁ c₂) {a a' : A₁ × A₂} {now : U64} {xs : List B}
    {did : Bool} (h : (Sp₁.talkUp Sp₂ f g).settle now a xs did a') (some : xs ≠ [])
    (replies : ∀ x ∈ xs, c₁.reply x) :
    (Rank.lex (Rank.lex t₁.rnews t₂.rnews) (Rank.lex t₂.rcalls t₁.rcalls)).le
      ((t₁.news a'.1, t₂.news a'.2), (t₂.calls a'.2, t₁.calls a'.1))
      ((t₁.news a.1, t₂.news a.2), (t₂.calls a.2, t₁.calls a.1)) := by
  obtain ⟨m₁, d, e, ht, hp, -⟩ := h
  have pass := Rank.four_le_calls ((joint g fit).up.passes hp).1
  refine Rank.le_trans pass ?_
  rcases Rank.lex_cases (c₁.below_reply ht some replies) with l | ⟨en, hc⟩
  · exact Or.inl (Rank.lex_lt_of_fst (Rank.lex_lt_of_fst l))
  · exact Rank.lex_le (Or.inr (Prod.ext en rfl))
      (fun _ => Rank.lex_le (Rank.le_refl _ _) (fun _ => hc))

variable (g) in
/-- The pair of two machines that answer, with their joint rank, answers.
What it gives up unasked is what the upper does; its replies are the
lower's. -/
noncomputable def stack (fit : Fits f c₁ c₂) :
    Answers (Spec.stack (joint g fit)) (t₁.pair t₂) where
  unasked := c₂.unasked
  reply := c₁.reply
  takeBelow h := (joint g fit).up.settle h
  takeAbove h := (joint g fit).down.settle h
  above_news h := stack_above_news fit h
  below_reply h some replies := stack_below_reply fit h some replies
  giveUp := by
    rintro a x _ ⟨a₂', h, rfl⟩
    rcases c₂.giveUp h with l | ⟨e, hc, hs⟩
    · exact Or.inl (Rank.lex_lt_of_snd rfl l)
    · exact Or.inr ⟨Prod.ext rfl e, Rank.lex_le hc (fun _ => Rank.le_refl _ _),
        Rank.lex_lt_of_le_of_lt hc (Rank.lex_lt_of_snd rfl hs)⟩
  giveUp_unasked := by
    rintro a x _ ⟨a₂', h, rfl⟩ u
    exact Rank.lex_lt_of_snd rfl (c₂.giveUp_unasked h u)
  giveDown := by
    rintro a y _ ⟨a₁', h, rfl⟩
    rcases c₁.giveDown h with l | ⟨e, hs, hc⟩
    · exact Or.inl (Rank.lex_lt_of_fst l)
    · exact Or.inr ⟨Prod.ext e rfl,
        Rank.lex_le (Rank.le_refl _ _) (fun _ => Rank.lex_le hs (fun _ => Rank.le_refl _ _)),
        Rank.lex_lt_of_snd rfl hc⟩

end Two

end Answers

#print axioms Answers.joint
#print axioms Answers.stack

/-! ## Specs built from transitions

A spec built with `Spec.ofTransitions` steps by taking its inputs one at a
time and then doing its timer work. A measure that no single input raises,
and that the timer work does not raise, is not raised by the step. With `P`
true of every input and the measure `news`, this is `above_news`. With `P`
the replies and the measure `news` then `calls`, it is `below_reply`. -/

/-- A step on no input is the timer work alone. -/
theorem Spec.Takes.ticks {A In Out B : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop} {now : U64}
    {a a' : A} {did : Bool} (h : Spec.Takes T input room tick now a [] did a') :
    tick a now did a' := by
  cases h with
  | done t => exact t

theorem Spec.Takes.le {A In Out B K : Type} {T : A → In → List Out → A → Prop}
    {input : U64 → B → In} {room : A → B → Prop} {tick : A → U64 → Bool → A → Prop} {now : U64}
    {r : Rank K} {μ : A → K} (P : B → Prop)
    (step : ∀ {a x a₁}, room a x → P x → T a (input now x) [] a₁ → r.le (μ a₁) (μ a))
    (rest : ∀ {a did a'}, tick a now did a' → r.le (μ a') (μ a))
    {a a' : A} {xs : List B} {did : Bool} (h : Spec.Takes T input room tick now a xs did a')
    (all : ∀ x ∈ xs, P x) : r.le (μ a') (μ a) := by
  induction h with
  | done t => exact rest t
  | @take a a₁ a' x xs did room one _ ih =>
    exact Rank.le_trans (ih (fun y hy => all y (List.mem_cons.mpr (Or.inr hy))))
      (step room (all x (List.mem_cons.mpr (Or.inl rfl))) one)

#print axioms Spec.Takes.le

/-! ## Every calm machine answers

A calm machine gives everything up unasked and takes no replies. Its `up` is
`news` and its `rest` is `calls`. -/

/-- The rank with one value. -/
def Rank.unit : Rank Unit where
  lt _ _ := False
  wf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  trans h _ := h.elim

/-- A fall in a calm machine's rank is a fall in the rank of a machine that
answers nothing. -/
theorem Calm.falls {Ku Kr : Type} {ru : Rank Ku} {rr : Rank Kr} {p : Prop} {u u' : Ku}
    {r r' : Kr} (h : (Rank.lex ru rr).Falls p (u', r') (u, r)) :
    (Rank.four ru rr Rank.unit Rank.unit).Falls p (u', ((r', ()), ())) (u, ((r, ()), ())) := by
  have lower : (Rank.lex ru rr).lt (u', r') (u, r) →
      (Rank.four ru rr Rank.unit Rank.unit).lt (u', ((r', ()), ())) (u, ((r, ()), ())) := by
    intro l
    rcases Prod.lex_def.mp l with l | ⟨e, l⟩
    · exact Rank.four_lt_news l
    · exact Rank.four_lt_mid e (Or.inl l) (Or.inr rfl) (Or.inl l)
  refine ⟨?_, fun hp => lower (h.2 hp)⟩
  rcases h.1 with l | e
  · exact Or.inl (lower l)
  · cases e
    exact Or.inr rfl

/-- A calm machine's rank, as the rank of a machine that answers nothing. -/
def Calm.tiers {A B U W D : Type} {Sp : Spec A B U W D} (c : Calm Sp) : Tiers A where
  Knews := c.Kup
  Kcalls := c.Krest
  Kanswers := Unit
  Krest := Unit
  rnews := c.rup
  rcalls := c.rrest
  ranswers := Rank.unit
  rrest := Rank.unit
  news := c.up
  calls := c.rest
  answers _ := ()
  rest _ := ()

/-- Every calm machine meets the law. -/
def Calm.answers {A B U W D : Type} {Sp : Spec A B U W D} (c : Calm Sp) :
    Answers Sp c.tiers where
  unasked _ := True
  reply _ := False
  takeBelow h := Calm.falls (c.takeBelow h)
  takeAbove h := Calm.falls (c.takeAbove h)
  above_news h := c.above_up h
  below_reply := by
    intro a now xs did a' _ some replies
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs some
    exact (replies x hx).elim
  giveUp h := Or.inl (c.giveUp_up h)
  giveUp_unasked h _ := c.giveUp_up h
  giveDown := by
    intro a y a' h
    rcases Prod.lex_def.mp ((c.giveDown h).2 rfl) with l | ⟨e, l⟩
    · exact Or.inl l
    · exact Or.inr ⟨e, Or.inr rfl, l⟩

#print axioms Calm.answers

end Machines
