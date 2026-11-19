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
(`Calm.answers`). Spec level only: nothing here reads a translation. -/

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
abbrev tier (rn : Rank Kn) (rc : Rank Kc) (rs : Rank Ks) (rr : Rank Kr) :
    Rank (Kn × ((Kc × Ks) × Kr)) :=
  lex rn (lex (prod rc rs) rr)

variable {rn : Rank Kn} {rc : Rank Kc} {rs : Rank Ks} {rr : Rank Kr}
  {x y : Kn × ((Kc × Ks) × Kr)}

theorem tier_lt_news (h : rn.lt x.1 y.1) : (tier rn rc rs rr).lt x y :=
  lex_lt_of_fst h

theorem tier_lt_mid (e : x.1 = y.1) (hc : rc.le x.2.1.1 y.2.1.1) (hs : rs.le x.2.1.2 y.2.1.2)
    (h : rc.lt x.2.1.1 y.2.1.1 ∨ rs.lt x.2.1.2 y.2.1.2) : (tier rn rc rs rr).lt x y :=
  lex_lt_of_snd e (lex_lt_of_fst ⟨hc, hs, h⟩)

theorem tier_lt_rest (e : x.1 = y.1) (e' : x.2.1 = y.2.1) (h : rr.lt x.2.2 y.2.2) :
    (tier rn rc rs rr).lt x y :=
  lex_lt_of_snd e (lex_lt_of_snd e' h)

/-- How a state is lower: in `news`; or with the same `news`, in `calls` or
`answers` with neither higher; or with all three the same, in `rest`. -/
theorem tier_lt_cases (h : (tier rn rc rs rr).lt x y) :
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
theorem tier_le_cases (h : (tier rn rc rs rr).le x y) :
    rn.lt x.1 y.1 ∨ (x.1 = y.1 ∧ rc.le x.2.1.1 y.2.1.1 ∧ rs.le x.2.1.2 y.2.1.2) := by
  rcases lex_cases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, prod_le_both (lex_le_fst h)⟩

/-- A state that is no higher is no higher in `news` then `calls`. -/
theorem tier_le_calls (h : (tier rn rc rs rr).le x y) :
    (lex rn rc).le (x.1, x.2.1.1) (y.1, y.2.1.1) := by
  rcases tier_le_cases h with h | ⟨e, hc, -⟩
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

/-- The order of a pair of machines that answer. It is a `tier` again. -/
abbrev two (rn₁ : Rank Kn₁) (rc₁ : Rank Kc₁) (rs₁ : Rank Ks₁) (rr₁ : Rank Kr₁)
    (rn₂ : Rank Kn₂) (rc₂ : Rank Kc₂) (rs₂ : Rank Ks₂) (rr₂ : Rank Kr₂) :
    Rank ((Kn₁ × Kn₂) × (((Kc₂ × Kc₁) × (Kc₂ × (Ks₁ × Ks₂))) × (Kr₂ × Kr₁))) :=
  tier (lex rn₁ rn₂) (lex rc₂ rc₁) (lex rc₂ (lex rs₁ rs₂)) (lex rr₂ rr₁)

variable {rn₁ : Rank Kn₁} {rc₁ : Rank Kc₁} {rs₁ : Rank Ks₁} {rr₁ : Rank Kr₁}
  {rn₂ : Rank Kn₂} {rc₂ : Rank Kc₂} {rs₂ : Rank Ks₂} {rr₂ : Rank Kr₂}

/-- The pair is lower when the lower machine is. -/
theorem mix_lt_left {x x' : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)} {y : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)}
    (h : (tier rn₁ rc₁ rs₁ rr₁).lt x' x) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).lt (mix x' y) (mix x y) := by
  rcases tier_lt_cases h with h | ⟨e, ⟨hc, hs, h⟩ | ⟨e', h⟩⟩
  · exact tier_lt_news (lex_lt_of_fst h)
  · refine tier_lt_mid (Prod.ext e rfl) (lex_le (le_refl _ _) (fun _ => hc))
      (lex_le (le_refl _ _) (fun _ => lex_le hs (fun _ => le_refl _ _))) ?_
    rcases h with h | h
    · exact Or.inl (lex_lt_of_snd rfl h)
    · exact Or.inr (lex_lt_of_snd rfl (lex_lt_of_fst h))
  · refine tier_lt_rest (Prod.ext e rfl) ?_ (lex_lt_of_snd rfl h)
    show ((y.2.1.1, x'.2.1.1), (y.2.1.1, (x'.2.1.2, y.2.1.2))) =
      ((y.2.1.1, x.2.1.1), (y.2.1.1, (x.2.1.2, y.2.1.2)))
    rw [e']

/-- The pair is lower when the upper machine is. -/
theorem mix_lt_right {x : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)} {y y' : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)}
    (h : (tier rn₂ rc₂ rs₂ rr₂).lt y' y) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).lt (mix x y') (mix x y) := by
  rcases tier_lt_cases h with h | ⟨e, ⟨hc, hs, h⟩ | ⟨e', h⟩⟩
  · exact tier_lt_news (lex_lt_of_snd rfl h)
  · refine tier_lt_mid (Prod.ext rfl e) (lex_le hc (fun _ => le_refl _ _))
      (lex_le hc (fun _ => lex_le (le_refl _ _) (fun _ => hs))) ?_
    rcases h with h | h
    · exact Or.inl (lex_lt_of_fst h)
    · exact Or.inr (lex_lt_of_le_of_lt hc (lex_lt_of_snd rfl h))
  · refine tier_lt_rest (Prod.ext rfl e) ?_ (lex_lt_of_fst h)
    show ((y'.2.1.1, x.2.1.1), (y'.2.1.1, (x.2.1.2, y'.2.1.2))) =
      ((y.2.1.1, x.2.1.1), (y.2.1.1, (x.2.1.2, y.2.1.2)))
    rw [e']

theorem mix_falls_left {p : Prop} {x x' : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)}
    {y : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)} (h : (tier rn₁ rc₁ rs₁ rr₁).Falls p x' x) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).Falls p (mix x' y) (mix x y) :=
  ⟨h.1.elim (fun l => Or.inl (mix_lt_left l)) (fun e => Or.inr (by rw [e])),
    fun hp => mix_lt_left (h.2 hp)⟩

theorem mix_falls_right {p : Prop} {x : Kn₁ × ((Kc₁ × Ks₁) × Kr₁)}
    {y y' : Kn₂ × ((Kc₂ × Ks₂) × Kr₂)} (h : (tier rn₂ rc₂ rs₂ rr₂).Falls p y' y) :
    (two rn₁ rc₁ rs₁ rr₁ rn₂ rc₂ rs₂ rr₂).Falls p (mix x y') (mix x y) :=
  ⟨h.1.elim (fun l => Or.inl (mix_lt_right l)) (fun e => Or.inr (by rw [e])),
    fun hp => mix_lt_right (h.2 hp)⟩

end Rank

/-! ## The law -/

/-- A machine that answers has a rank in four parts: `news`, then `calls`
and `answers` side by side, then `rest`.

`news` is what it can still give up unasked, with its clock. `calls` is
what it can still give down. `answers` is what it holds for its upper
neighbor in answer to what that neighbor gave it. `unasked` says which
items it gives up are news; the others are answers. `reply` says which
items it takes from below answer a call of its own.

A step that takes nothing does not raise the rank, and lowers it when it
says it did something. A step from above, whatever it takes, does not raise
`news`. A step from below that takes only replies raises neither `news` nor
`calls`. A pull that gives an item up lowers `news`, or keeps it, does not
raise `calls`, and lowers `answers`; an unasked item lowers `news`. A pull
that gives an item down lowers `news`, or keeps it, does not raise
`answers`, and lowers `calls`. -/
structure Answers {A B U W D : Type} (Sp : Spec A B U W D) where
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
  unasked : U → Prop
  reply : B → Prop
  takeBelow : ∀ {a now did a'}, Sp.takeBelow a now [] did a' →
    (Rank.tier rnews rcalls ranswers rrest).Falls (did = true)
      (news a', ((calls a', answers a'), rest a')) (news a, ((calls a, answers a), rest a))
  takeAbove : ∀ {a now did a'}, Sp.takeAbove a now [] did a' →
    (Rank.tier rnews rcalls ranswers rrest).Falls (did = true)
      (news a', ((calls a', answers a'), rest a')) (news a, ((calls a, answers a), rest a))
  above_news : ∀ {a now ws did a'}, Sp.takeAbove a now ws did a' → rnews.le (news a') (news a)
  below_reply : ∀ {a now xs did a'}, Sp.takeBelow a now xs did a' → xs ≠ [] →
    (∀ x ∈ xs, reply x) → (Rank.lex rnews rcalls).le (news a', calls a') (news a, calls a)
  giveUp : ∀ {a x a'}, Sp.up.give a (some x) a' →
    rnews.lt (news a') (news a) ∨
      (news a' = news a ∧ rcalls.le (calls a') (calls a) ∧ ranswers.lt (answers a') (answers a))
  giveUp_unasked : ∀ {a x a'}, Sp.up.give a (some x) a' → unasked x → rnews.lt (news a') (news a)
  giveDown : ∀ {a y a'}, Sp.down.give a (some y) a' →
    rnews.lt (news a') (news a) ∨
      (news a' = news a ∧ ranswers.le (answers a') (answers a) ∧ rcalls.lt (calls a') (calls a))

namespace Answers

section One

variable {A B U W D : Type} {Sp : Spec A B U W D} (c : Answers Sp)

/-- The machine's rank. -/
abbrev order : Rank (c.Knews × ((c.Kcalls × c.Kanswers) × c.Krest)) :=
  Rank.tier c.rnews c.rcalls c.ranswers c.rrest

abbrev size (a : A) : c.Knews × ((c.Kcalls × c.Kanswers) × c.Krest) :=
  (c.news a, ((c.calls a, c.answers a), c.rest a))

/-- A run of pulls upward lowers `news`, or keeps it, does not raise `calls`,
and lowers `answers` when it gives an item. It lowers `news` when it gives
an unasked item. -/
theorem givesUp {a a' : A} {xs : List U} (h : Gives Sp.up.give a xs a') :
    (c.rnews.lt (c.news a') (c.news a) ∨
      (c.news a' = c.news a ∧ c.rcalls.le (c.calls a') (c.calls a) ∧
        c.ranswers.Falls (xs ≠ []) (c.answers a') (c.answers a))) ∧
    ((∃ x ∈ xs, c.unasked x) → c.rnews.lt (c.news a') (c.news a)) := by
  induction h with
  | nil b =>
    exact ⟨Or.inr ⟨rfl, Or.inr rfl, Rank.Falls.same _ _ (fun h => h rfl)⟩,
      by rintro ⟨x, hx, -⟩; cases hx⟩
  | @some b b₁ b₂ x xs hg _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have tail : c.rnews.le (c.news b₂) (c.news b₁) := ih₁.elim Or.inl (fun h => Or.inr h.1)
    have head := c.giveUp hg
    have headLe : c.rnews.le (c.news b₁) (c.news b) := head.elim Or.inl (fun h => Or.inr h.1)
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

/-- A run of pulls downward lowers `news`, or keeps it, does not raise
`answers`, and lowers `calls` when it gives an item. -/
theorem givesDown {a a' : A} {xs : List D} (h : Gives Sp.down.give a xs a') :
    c.rnews.lt (c.news a') (c.news a) ∨
      (c.news a' = c.news a ∧ c.ranswers.le (c.answers a') (c.answers a) ∧
        c.rcalls.Falls (xs ≠ []) (c.calls a') (c.calls a)) := by
  induction h with
  | nil b => exact Or.inr ⟨rfl, Or.inr rfl, Rank.Falls.same _ _ (fun h => h rfl)⟩
  | @some b b₁ b₂ x xs hg _ ih =>
    have tail : c.rnews.le (c.news b₂) (c.news b₁) := ih.elim Or.inl (fun h => Or.inr h.1)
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
  (c₁ : Answers Sp₁) (c₂ : Answers Sp₂)

/-- The rank of a pair of machines that answer. -/
abbrev pairOrder :
    Rank ((c₁.Knews × c₂.Knews) ×
      (((c₂.Kcalls × c₁.Kcalls) × (c₂.Kcalls × (c₁.Kanswers × c₂.Kanswers))) ×
        (c₂.Krest × c₁.Krest))) :=
  Rank.two c₁.rnews c₁.rcalls c₁.ranswers c₁.rrest c₂.rnews c₂.rcalls c₂.ranswers c₂.rrest

abbrev pairSize (a : A₁ × A₂) :
    (c₁.Knews × c₂.Knews) ×
      (((c₂.Kcalls × c₁.Kcalls) × (c₂.Kcalls × (c₁.Kanswers × c₂.Kanswers))) ×
        (c₂.Krest × c₁.Krest)) :=
  Rank.mix (c₁.size a.1) (c₂.size a.2)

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
    (pairOrder c₁ c₂).Falls (ts ≠ [] ∨ did = true)
      (pairSize c₁ c₂ (a₁', a₂')) (pairSize c₁ c₂ (a₁, a₂)) := by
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
      · exact Rank.tier_lt_news (Rank.lex_lt_of_fst l)
      · have replies : ∀ y ∈ ms.map f, c₂.reply y := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact fit x (asked x hx)
        have quiet := c₂.below_reply h (by simpa using e) replies
        rcases Rank.lex_cases quiet with l | ⟨en₂, hc₂⟩
        · exact Rank.tier_lt_news (Rank.lex_lt_of_snd en l)
        · have low : (Rank.lex c₂.rcalls (Rank.lex c₁.ranswers c₂.ranswers)).lt
              (c₂.calls a₂', (c₁.answers a₁', c₂.answers a₂'))
              (c₂.calls a₂, (c₁.answers a₁, c₂.answers a₂)) :=
            Rank.lex_lt_of_le_of_lt hc₂ (Rank.lex_lt_of_fst (hs.2 e))
          exact Rank.tier_lt_mid (Prod.ext en en₂) (Rank.lex_le hc₂ (fun _ => hc))
            (Or.inl low) (Or.inr low)
    · have l := strict (by
        simp only [not_forall, not_not] at asked
        obtain ⟨x, hx, ux⟩ := asked
        exact ⟨x, hx, ux⟩)
      exact Rank.tier_lt_news (Rank.lex_lt_of_fst l)

/-- The lower machine steps on what the upper gives down. Each item lowers
the upper's `calls`, and the lower, stepping from above, does not raise its
`news`. -/
theorem carry_down {a₁ a₁' : A₁} {a₂ a₂' : A₂} {now : U64} {rs : List Y} {did : Bool}
    (hg : Gives (Sp₂.down.map g).give a₂ rs a₂') (h : Sp₁.takeAbove a₁ now rs did a₁') :
    (pairOrder c₁ c₂).Falls (rs ≠ [] ∨ did = true)
      (pairSize c₁ c₂ (a₁', a₂')) (pairSize c₁ c₂ (a₁, a₂)) := by
  obtain ⟨ms, rfl, hm⟩ := Outlet.gives_of_map hg
  by_cases e : ms = []
  · subst e
    have same := Sp₂.down.gives_nil hm rfl
    subst same
    exact (Rank.mix_falls_left (c₁.takeAbove h)).mono (by simp)
  · refine Rank.Falls.of_lt ?_
    rcases c₁.above_news h with l₁ | e₁
    · exact Rank.tier_lt_news (Rank.lex_lt_of_fst l₁)
    · rcases c₂.givesDown hm with l | ⟨en₂, -, hc₂⟩
      · exact Rank.tier_lt_news (Rank.lex_lt_of_snd e₁ l)
      · have low := hc₂.2 e
        exact Rank.tier_lt_mid (Prod.ext e₁ en₂) (Or.inl (Rank.lex_lt_of_fst low))
          (Or.inl (Rank.lex_lt_of_fst low)) (Or.inl (Rank.lex_lt_of_fst low))

variable (g) in
/-- Two machines that answer have a joint rank when the boundary fits. -/
def joint (fit : Fits f c₁ c₂) : Joint Sp₁ Sp₂ f g where
  K := (c₁.Knews × c₂.Knews) ×
    (((c₂.Kcalls × c₁.Kcalls) × (c₂.Kcalls × (c₁.Kanswers × c₂.Kanswers))) ×
      (c₂.Krest × c₁.Krest))
  rank := pairOrder c₁ c₂
  measure := pairSize c₁ c₂
  up :=
    { take := fun _ h => Rank.mix_falls_left (c₁.takeBelow h)
      hear := fun hg h => carry_up fit hg h
      back := fun hg h => carry_down hg h }
  down :=
    { take := fun _ h => Rank.mix_falls_right (c₂.takeAbove h)
      hear := fun hg h => carry_down hg h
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
      · exact Rank.tier_lt_news (Rank.lex_lt_of_snd rfl l)
      · have low : (Rank.lex c₂.rcalls (Rank.lex c₁.ranswers c₂.ranswers)).lt
            (c₂.calls a₂', (c₁.answers a₁, c₂.answers a₂'))
            (c₂.calls a₂, (c₁.answers a₁, c₂.answers a₂)) :=
          Rank.lex_lt_of_le_of_lt hc (Rank.lex_lt_of_snd rfl hs)
        exact Rank.tier_lt_mid (Prod.ext rfl e) (Rank.lex_le hc (fun _ => Rank.le_refl _ _))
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
      · exact Rank.tier_lt_news (Rank.lex_lt_of_fst l)
      · exact Rank.tier_lt_mid (Prod.ext e rfl) (Or.inl (Rank.lex_lt_of_snd rfl hc))
          (Rank.lex_le (Rank.le_refl _ _)
            (fun _ => Rank.lex_le hs (fun _ => Rank.le_refl _ _)))
          (Or.inl (Rank.lex_lt_of_snd rfl hc))

/-- A step of the pair from above does not raise the pair's `news`. -/
theorem stack_above_news (fit : Fits f c₁ c₂) {b b' : A₂ × A₁} {now : U64} {ws : List W}
    {did : Bool} (h : (Sp₁.talkDown Sp₂ f g).settle now b ws did b') :
    (Rank.lex c₁.rnews c₂.rnews).le (c₁.news b'.2, c₂.news b'.1) (c₁.news b.2, c₂.news b.1) := by
  obtain ⟨m₂, d, e, ht, hp, -⟩ := h
  have pass := ((joint g fit).down.passes hp).1
  exact Rank.le_trans (Rank.lex_le_fst pass)
    (Rank.lex_le (Rank.le_refl _ _) (fun _ => c₂.above_news ht))

/-- A step of the pair from below that takes only replies raises neither
the pair's `news` nor its `calls`. -/
theorem stack_below_reply (fit : Fits f c₁ c₂) {a a' : A₁ × A₂} {now : U64} {xs : List B}
    {did : Bool} (h : (Sp₁.talkUp Sp₂ f g).settle now a xs did a') (some : xs ≠ [])
    (replies : ∀ x ∈ xs, c₁.reply x) :
    (Rank.lex (Rank.lex c₁.rnews c₂.rnews) (Rank.lex c₂.rcalls c₁.rcalls)).le
      ((c₁.news a'.1, c₂.news a'.2), (c₂.calls a'.2, c₁.calls a'.1))
      ((c₁.news a.1, c₂.news a.2), (c₂.calls a.2, c₁.calls a.1)) := by
  obtain ⟨m₁, d, e, ht, hp, -⟩ := h
  have pass := Rank.tier_le_calls ((joint g fit).up.passes hp).1
  refine Rank.le_trans pass ?_
  rcases Rank.lex_cases (c₁.below_reply ht some replies) with l | ⟨en, hc⟩
  · exact Or.inl (Rank.lex_lt_of_fst (Rank.lex_lt_of_fst l))
  · exact Rank.lex_le (Or.inr (Prod.ext en rfl))
      (fun _ => Rank.lex_le (Rank.le_refl _ _) (fun _ => hc))

variable (g) in
/-- The pair of two machines that answer, with their joint rank, answers.
What it gives up unasked is what the upper does; its replies are the
lower's. -/
noncomputable def stack (fit : Fits f c₁ c₂) : Answers (Spec.stack (joint g fit)) where
  Knews := c₁.Knews × c₂.Knews
  Kcalls := c₂.Kcalls × c₁.Kcalls
  Kanswers := c₂.Kcalls × (c₁.Kanswers × c₂.Kanswers)
  Krest := c₂.Krest × c₁.Krest
  rnews := Rank.lex c₁.rnews c₂.rnews
  rcalls := Rank.lex c₂.rcalls c₁.rcalls
  ranswers := Rank.lex c₂.rcalls (Rank.lex c₁.ranswers c₂.ranswers)
  rrest := Rank.lex c₂.rrest c₁.rrest
  news a := (c₁.news a.1, c₂.news a.2)
  calls a := (c₂.calls a.2, c₁.calls a.1)
  answers a := (c₂.calls a.2, (c₁.answers a.1, c₂.answers a.2))
  rest a := (c₂.rest a.2, c₁.rest a.1)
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
    (Rank.tier ru rr Rank.unit Rank.unit).Falls p (u', ((r', ()), ())) (u, ((r, ()), ())) := by
  have lower : (Rank.lex ru rr).lt (u', r') (u, r) →
      (Rank.tier ru rr Rank.unit Rank.unit).lt (u', ((r', ()), ())) (u, ((r, ()), ())) := by
    intro l
    rcases Prod.lex_def.mp l with l | ⟨e, l⟩
    · exact Rank.tier_lt_news l
    · exact Rank.tier_lt_mid e (Or.inl l) (Or.inr rfl) (Or.inl l)
  refine ⟨?_, fun hp => lower (h.2 hp)⟩
  rcases h.1 with l | e
  · exact Or.inl (lower l)
  · cases e
    exact Or.inr rfl

/-- Every calm machine meets the law. -/
def Calm.answers {A B U W D : Type} {Sp : Spec A B U W D} (c : Calm Sp) : Answers Sp where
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

/-! ## The two cases worked

A `Desk` is a machine of two queues. Each input queues items upward and
downward as two functions say. `post` has IP's shape: a packet from below
goes up unasked, and a `Send` from above goes down as a frame when it fits
and comes back up as a refusal when it does not. `host` has the TCP host's
shape: every command from above is answered, and goes down; a delivery from
below goes up and is released with a call down; a refusal from below goes
up as an answer and causes no call.

Neither is calm (`desk_not_calm`). Both meet `Answers`, so `post` under
`host` has a joint rank, the pair answers, and the pair under another
`host` has a joint rank again. -/

namespace Answers.Worked

def nat : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- Two queues and the ghost trace. -/
structure Desk (B U W D : Type) where
  up : List U
  down : List D
  trace : Trace B U W D

variable {B U W D X : Type}

/-- Queue what `h` says for each input. -/
def Desk.feed (h : X → List U × List D) (a : Desk B U W D) (xs : List X) : Desk B U W D :=
  { a with up := a.up ++ xs.flatMap (fun x => (h x).1)
           down := a.down ++ xs.flatMap (fun x => (h x).2) }

/-- A pull upward gives the oldest item queued upward. -/
def upOut : Outlet (Desk B U W D) U where
  K := Nat
  rank := nat
  measure a := a.up.length
  give a o a' := o = a.up.head? ∧
    a' = { a with up := a.up.drop 1, trace := { a.trace with up := a.trace.up ++ o.toList } }
  holds a := a.up ≠ []
  some_lt := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, rfl⟩
    cases up with
    | nil => simp at h
    | cons y ys =>
      show ys.length < ys.length + 1
      omega
  some_holds := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, -⟩
    cases up with
    | nil => simp at h
    | cons y ys => simp
  none_same := by
    rintro ⟨up, down, tr⟩ _ ⟨h, rfl⟩
    cases up with
    | nil => simp
    | cons y ys => simp at h

/-- A pull downward gives the oldest item queued downward. -/
def downOut : Outlet (Desk B U W D) D where
  K := Nat
  rank := nat
  measure a := a.down.length
  give a o a' := o = a.down.head? ∧
    a' = { a with down := a.down.drop 1
                  trace := { a.trace with down := a.trace.down ++ o.toList } }
  holds a := a.down ≠ []
  some_lt := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, rfl⟩
    cases down with
    | nil => simp at h
    | cons y ys =>
      show ys.length < ys.length + 1
      omega
  some_holds := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, -⟩
    cases down with
    | nil => simp at h
    | cons y ys => simp
  none_same := by
    rintro ⟨up, down, tr⟩ _ ⟨h, rfl⟩
    cases down with
    | nil => simp
    | cons y ys => simp at h

/-- The machine of two queues. It always has room and has no timer. A step
says it did something when it took an input. -/
def desk (below : B → List U × List D) (above : W → List U × List D) :
    Spec (Desk B U W D) B U W D where
  init a := a = ⟨[], [], ⟨[], [], [], []⟩⟩
  Inv _ := True
  takeBelow a _ xs did a' := did = !xs.isEmpty ∧
    a' = { a.feed below xs with trace := { a.trace with below := a.trace.below ++ xs } }
  takeAbove a _ ws did a' := did = !ws.isEmpty ∧
    a' = { a.feed above ws with trace := { a.trace with above := a.trace.above ++ ws } }
  roomBelow _ := True
  roomAbove _ := True
  wake _ := none
  spent _ := False
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- Inputs that queue no item of a kind upward leave its count as it was. -/
theorem count_feed (p : U → Bool) (h : X → List U × List D) (xs : List X)
    (none : ∀ x ∈ xs, ∀ u ∈ (h x).1, p u = false) :
    (xs.flatMap (fun x => (h x).1)).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro u hu
  obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp hu
  simp [none x hx u hux]

/-- Inputs that queue nothing downward queue nothing downward. -/
theorem down_feed (h : X → List U × List D) (xs : List X) (none : ∀ x ∈ xs, (h x).2 = []) :
    xs.flatMap (fun x => (h x).2) = [] :=
  List.flatMap_eq_nil_iff.mpr none

/-- A machine of two queues answers when a command from above queues no
news upward, and a reply from below queues no news upward and nothing
downward. `news` counts the news queued upward, `answers` the other items
queued upward, and `calls` the items queued downward. -/
def deskAnswers (below : B → List U × List D) (above : W → List U × List D)
    (isNews : U → Bool) (reply : B → Prop)
    (asked : ∀ w, ∀ u ∈ (above w).1, isNews u = false)
    (quiet : ∀ b, reply b → (∀ u ∈ (below b).1, isNews u = false) ∧ (below b).2 = []) :
    Answers (desk below above) where
  Knews := Nat
  Kcalls := Nat
  Kanswers := Nat
  Krest := Unit
  rnews := nat
  rcalls := nat
  ranswers := nat
  rrest := Rank.unit
  news a := a.up.countP isNews
  calls a := a.down.length
  answers a := a.up.countP (fun u => !isNews u)
  rest _ := ()
  unasked u := isNews u = true
  reply := reply
  takeBelow := by
    rintro a now did a' ⟨rfl, rfl⟩
    exact ⟨Or.inr (by simp [Desk.feed]), fun h => by simp at h⟩
  takeAbove := by
    rintro a now did a' ⟨rfl, rfl⟩
    exact ⟨Or.inr (by simp [Desk.feed]), fun h => by simp at h⟩
  above_news := by
    rintro a now ws did a' ⟨-, rfl⟩
    refine Or.inr ?_
    show (a.up ++ ws.flatMap (fun x => (above x).1)).countP isNews = a.up.countP isNews
    rw [List.countP_append, count_feed isNews above ws (fun w _ => asked w)]
    rfl
  below_reply := by
    rintro a now xs did a' ⟨-, rfl⟩ - replies
    refine Or.inr ?_
    show ((a.up ++ xs.flatMap (fun x => (below x).1)).countP isNews,
        (a.down ++ xs.flatMap (fun x => (below x).2)).length) =
      (a.up.countP isNews, a.down.length)
    rw [List.countP_append,
      count_feed isNews below xs (fun x hx => (quiet x (replies x hx)).1),
      down_feed below xs (fun x hx => (quiet x (replies x hx)).2)]
    simp
  giveUp := by
    rintro ⟨up, down, tr⟩ x _ ⟨h, rfl⟩
    cases up with
    | nil => simp at h
    | cons y ys =>
      by_cases n : isNews y = true
      · refine Or.inl ?_
        show ys.countP isNews < (y :: ys).countP isNews
        simp [n]
      · refine Or.inr ⟨?_, Or.inr rfl, ?_⟩
        · show ys.countP isNews = (y :: ys).countP isNews
          simp [n]
        · show ys.countP (fun u => !isNews u) < (y :: ys).countP (fun u => !isNews u)
          simp [n]
  giveUp_unasked := by
    rintro ⟨up, down, tr⟩ x _ ⟨h, rfl⟩ u
    cases up with
    | nil => simp at h
    | cons y ys =>
      have e : x = y := by simpa using h
      subst e
      show ys.countP isNews < (x :: ys).countP isNews
      have n : isNews x = true := u
      simp [n]
  giveDown := by
    rintro ⟨up, down, tr⟩ y _ ⟨h, rfl⟩
    cases down with
    | nil => simp at h
    | cons z zs =>
      refine Or.inr ⟨rfl, Or.inr rfl, ?_⟩
      show zs.length < zs.length + 1
      omega

/-- A machine of two queues that answers some command is not calm: the
command can be taken and its answer pulled forever. -/
theorem desk_not_calm (below : B → List U × List D) (above : W → List U × List D) (w : W)
    (answers : (above w).1 ≠ []) (c : Calm (desk below above)) : False := by
  have step : ∀ a : Desk B U W D, ∃ a', c.rup.lt (c.up a') (c.up a) := by
    intro a
    let a₁ : Desk B U W D :=
      { a.feed above [w] with trace := { a.trace with above := a.trace.above ++ [w] } }
    have took : (desk below above).takeAbove a 0#u64 [w] true a₁ := ⟨rfl, rfl⟩
    cases q : a₁.up with
    | nil =>
      have : a.up ++ ((above w).1 ++ []) = [] := by simpa [a₁, Desk.feed] using q
      simp [answers] at this
    | cons u us =>
      let a₂ : Desk B U W D :=
        { a₁ with up := a₁.up.drop 1, trace := { a₁.trace with up := a₁.trace.up ++ [u] } }
      have gave : (desk below above).up.give a₁ (some u) a₂ := ⟨by rw [q]; rfl, rfl⟩
      exact ⟨a₂, Rank.lt_of_lt_of_le (c.giveUp_up gave) (c.above_up took)⟩
  have ends : ∀ k, ∀ a : Desk B U W D, c.up a = k → False := fun k =>
    c.rup.wf.induction (C := fun k => ∀ a : Desk B U W D, c.up a = k → False) k (fun k ih a e => by
      obtain ⟨a', h⟩ := step a
      exact ih (c.up a') (e ▸ h) a' rfl)
  exact ends _ ⟨[], [], ⟨[], [], [], []⟩⟩ rfl

/-! ### IP's `Send` and `Refused`, the TCP host's command and answer -/

/-- What crosses upward: news the lower machine gives unasked, or its answer
to a call. -/
inductive Up where
  | news (x : Nat)
  | answer (x : Nat)

def Up.isNews : Up → Bool
  | .news _ => true
  | .answer _ => false

/-- IP's shape. A packet from below goes up unasked. A send from above goes
down as a frame when it is no larger than `limit`, and is refused upward
when it is larger. -/
def post (limit : Nat) : Spec (Desk Nat Up Nat Nat) Nat Up Nat Nat :=
  desk (fun x => ([Up.news x], []))
    (fun x => if x ≤ limit then ([], [x]) else ([Up.answer x], []))

/-- The TCP host's shape. Every command from above is answered and goes
down. A delivery from below goes up unasked and is released with a call
down. A refusal from below goes up as an answer and causes no call. -/
def host : Spec (Desk Up Up Nat Nat) Up Up Nat Nat :=
  desk (fun b => match b with
      | .news x => ([Up.news x], [x])
      | .answer x => ([Up.answer x], []))
    (fun x => ([Up.answer x], [x]))

/-- `post` refuses a send larger than its limit, so it is not calm. -/
theorem post_not_calm (limit : Nat) (c : Calm (post limit)) : False :=
  desk_not_calm _ _ (limit + 1) (by simp) c

/-- `host` answers every command, so it is not calm. -/
theorem host_not_calm (c : Calm host) : False :=
  desk_not_calm _ _ 0 (by simp) c

/-- `post` answers: a refusal is not news. It takes no replies. -/
def postAnswers (limit : Nat) : Answers (post limit) :=
  deskAnswers _ _ Up.isNews (fun _ => False)
    (by
      intro w u hu
      split at hu
      · simp at hu
      · simp only [List.mem_singleton] at hu
        subst hu
        rfl)
    (fun _ h => h.elim)

/-- `host` answers: its answer to a command is not news, and a refusal from
below is a reply that causes no call. -/
def hostAnswers : Answers host :=
  deskAnswers _ _ Up.isNews (fun b => b.isNews = false)
    (by
      intro w u hu
      simp only [List.mem_singleton] at hu
      subst hu
      rfl)
    (by
      rintro (x | x) h
      · cases h
      · refine ⟨?_, rfl⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        rfl)

/-- What a lower machine of these does not give unasked is a reply for a
`host`. -/
theorem fits {A B W D : Type} {Sp : Spec A B Up W D} (c : Answers Sp)
    (same : ∀ u, c.unasked u ↔ u.isNews = true) : Fits id c hostAnswers := by
  intro x h
  show x.isNews = false
  cases e : x.isNews with
  | false => rfl
  | true => exact absurd ((same x).mpr e) h

/-- `post` under `host` has a joint rank. -/
def twoJoint (limit : Nat) : Joint (post limit) host id id :=
  joint id (fits (postAnswers limit) (fun _ => Iff.rfl))

/-- The pair answers. -/
noncomputable def twoAnswers (limit : Nat) : Answers (Spec.stack (twoJoint limit)) :=
  stack id (fits (postAnswers limit) (fun _ => Iff.rfl))

/-- The pair under another `host` has a joint rank. -/
noncomputable def threeJoint (limit : Nat) : Joint (Spec.stack (twoJoint limit)) host id id :=
  joint id (fits (twoAnswers limit) (fun _ => Iff.rfl))

/-- The tower of three answers. -/
noncomputable def threeAnswers (limit : Nat) : Answers (Spec.stack (threeJoint limit)) :=
  stack id (fits (twoAnswers limit) (fun _ => Iff.rfl))

/-! The tower's spec keeps `Laws` and `Progress`, with the joints the law
gave. -/

theorem desk_laws (below : B → List U × List D) (above : W → List U × List D) :
    (desk below above).Laws where
  init_trace h := by subst h; rfl
  takeBelow := by rintro a now xs did a' ⟨-, rfl⟩; rfl
  takeAbove := by rintro a now ws did a' ⟨-, rfl⟩; rfl
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

/-- A step of a `Desk` on no input changes nothing. -/
theorem Desk.feed_nil (h : X → List U × List D) (a : Desk B U W D) : a.feed h [] = a := by
  cases a
  simp [Desk.feed]

theorem desk_progress (below : B → List U × List D) (above : W → List U × List D) :
    (desk below above).Progress where
  quietBelow := by
    rintro a now xs a' ⟨e, rfl⟩
    have nil : xs = [] := by cases xs <;> simp at e ⊢
    subst nil
    refine ⟨rfl, ?_⟩
    have same : ({ a.feed below [] with
        trace := { a.trace with below := a.trace.below ++ [] } } : Desk B U W D) = a := by
      rw [Desk.feed_nil]
      cases a
      simp
    rw [same]
    exact Spec.Same.refl _ _
  quietAbove := by
    rintro a now ws a' ⟨e, rfl⟩
    have nil : ws = [] := by cases ws <;> simp at e ⊢
    subst nil
    refine ⟨rfl, ?_⟩
    have same : ({ a.feed above [] with
        trace := { a.trace with above := a.trace.above ++ [] } } : Desk B U W D) = a := by
      rw [Desk.feed_nil]
      cases a
      simp
    rw [same]
    exact Spec.Same.refl _ _
  worksBelow := by
    intro a now xs did a' _ due _
    exact False.elim due
  worksAbove := by
    intro a now ws did a' _ due _
    exact False.elim due
  idleBelow := by
    rintro a now a' _ ⟨e, -⟩
    simp at e
  idleAbove := by
    rintro a now a' _ ⟨e, -⟩
    simp at e
  blocked := by
    intro a _ full
    rcases full with full | full <;> exact absurd trivial full
  live _ h := h

/-- A `host` on top always has room below, so the pair never waits on
itself. -/
theorem host_free {A B X Y D : Type} (Sp : Spec A B X Y D) (f : X → Up) (g : Nat → Y) :
    Sp.Free host f g := by
  intro a _ _ full _ _
  exact absurd trivial full

theorem two_laws (limit : Nat) : (Spec.stack (twoJoint limit)).Laws :=
  Spec.stack_laws (desk_laws _ _) (desk_laws _ _) (fun _ _ => trivial) (fun _ _ => trivial) _

theorem two_progress (limit : Nat) : (Spec.stack (twoJoint limit)).Progress :=
  Spec.stack_progress (desk_progress _ _) (desk_progress _ _) _ (host_free _ id id)

theorem three_laws (limit : Nat) : (Spec.stack (threeJoint limit)).Laws :=
  Spec.stack_laws (two_laws limit) (desk_laws _ _) (fun _ _ => trivial) (fun _ _ => trivial) _

theorem three_progress (limit : Nat) : (Spec.stack (threeJoint limit)).Progress :=
  Spec.stack_progress (two_progress limit) (desk_progress _ _) _ (host_free _ id id)

/-- Both machines fresh. -/
def fresh : Desk Nat Up Nat Nat × Desk Up Up Nat Nat :=
  (⟨[], [], ⟨[], [], [], []⟩⟩, ⟨[], [], ⟨[], [], [], []⟩⟩)

/-- A refused send, as one step of the pair. The limit is 100 and the
command is a send of 200. `host` answers the command and calls `post`.
`post` refuses, the refusal crosses up, `host` passes it up as an answer and
calls nothing more, and the step ends at rest: `post` has sent no frame and
the pair holds the two answers for its upper neighbor. -/
theorem refused_returns :
    ∃ a', (Spec.stack (twoJoint 100)).takeAbove fresh 0#u64 [200] true a' ∧
      a'.1.down = [] ∧ a'.1.up = [] ∧ a'.2.down = [] ∧
      a'.2.up = [Up.answer 200, Up.answer 200] := by
  let h₁ : Desk Up Up Nat Nat := ⟨[.answer 200], [200], ⟨[], [], [200], []⟩⟩
  let h₂ : Desk Up Up Nat Nat := ⟨[.answer 200], [], ⟨[], [], [200], [200]⟩⟩
  let h₃ : Desk Up Up Nat Nat :=
    ⟨[.answer 200, .answer 200], [], ⟨[.answer 200], [], [200], [200]⟩⟩
  let p₁ : Desk Nat Up Nat Nat := ⟨[.answer 200], [], ⟨[], [], [200], []⟩⟩
  let p₂ : Desk Nat Up Nat Nat := ⟨[], [], ⟨[], [.answer 200], [200], []⟩⟩
  refine ⟨(p₂, h₃), ⟨h₁, true, true, ⟨rfl, rfl⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Talk.Passes.across (ts := [200]) (f := h₂) (g := p₁) (e := true)
    (Or.inr ⟨by simp [Spec.talkDown, Outlet.map, host, desk, downOut, h₁], trivial⟩)
    (Gives.some ⟨some 200, ⟨rfl, rfl⟩, rfl⟩ (Gives.nil _)) ⟨rfl, rfl⟩ ?_
  refine Talk.Passes.back (rs := [.answer 200]) (f := h₃) (g := p₂) (e := false)
    (Or.inr ⟨by simp [Spec.talkDown, Outlet.map, post, desk, upOut, p₁], trivial⟩)
    (Gives.some ⟨some (.answer 200), ⟨rfl, rfl⟩, rfl⟩ (Gives.nil _)) ⟨rfl, rfl⟩ ?_
  refine Talk.Passes.rest ?_ ?_
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl

#print axioms desk_not_calm
#print axioms threeJoint
#print axioms threeAnswers
#print axioms refused_returns

end Answers.Worked

end Machines
