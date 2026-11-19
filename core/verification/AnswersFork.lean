module
public import Answers
public import Fork
@[expose] public section

/-! The rank law for machines that answer, on a fork.

A lower machine with two faces (`Fork.lean`) answers on both when each face
meets `Answers` over one rank. Nothing more is asked across the faces: a
step from above on one face does not raise the other face's `news`, because
both faces read the same `news`.

A pair on one face of such a machine, seen from the other face
(`Spec.aside`), answers over the pair's rank (`Answers.aside`), which is the
rank its own face answers over (`Answers.stack`). So the pair has two faces
that answer over one rank again, and the fork's two joints and both of its
faces follow (`Answers.forkJoint`, `Answers.forkFirst`,
`Answers.forkSecond`). Spec level only: nothing here reads a translation. -/

open Aeneas.Std

namespace Machines

namespace Answers

section Aside

variable {A₁ A₂ B X X' U W Y Y' D Xo Yo : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}
  {So : Spec A₁ B Xo Yo D} {t₁ : Tiers A₁} {t₂ : Tiers A₂}
  {c₁ : Answers Sp₁ t₁} {c₂ : Answers Sp₂ t₂}

variable (g) in
/-- A pair seen from its lower machine's other face answers, over the
pair's rank, when the other face answers over the lower machine's rank.
What it gives up unasked is what the lower gives unasked on that face; its
replies are the lower's. -/
noncomputable def aside (fit : Fits f c₁ c₂) (cₒ : Answers So t₁) :
    Answers (Sp₁.aside Sp₂ f g So) (t₁.pair t₂) where
  unasked := cₒ.unasked
  reply := c₁.reply
  takeBelow h := (joint g fit).up.settle h
  takeAbove := by
    rintro a now did a' ⟨m₁, d, e, ht, hp, rfl⟩
    have first : (pairOrder t₁ t₂).Falls (d = true) (pairSize t₁ t₂ (m₁, a.2))
        (pairSize t₁ t₂ a) := Rank.mix_falls_left (cₒ.takeAbove ht)
    have rest := (joint g fit).up.passes (Spec.passes_aside.mp hp)
    exact (rest.trans first).mono (by cases d <;> cases e <;> simp)
  above_news := by
    rintro a now ws did a' ⟨m₁, d, e, ht, hp, -⟩
    have pass := ((joint g fit).up.passes (Spec.passes_aside.mp hp)).1
    exact Rank.le_trans (Rank.lex_le_fst pass)
      (Rank.lex_le (cₒ.above_news ht) (fun _ => Rank.le_refl _ _))
  below_reply h some replies := stack_below_reply fit h some replies
  giveUp := by
    rintro a x _ ⟨a₁', h, rfl⟩
    rcases cₒ.giveUp h with l | ⟨e, hc, hs⟩
    · exact Or.inl (Rank.lex_lt_of_fst l)
    · exact Or.inr ⟨Prod.ext e rfl, Rank.lex_le (Rank.le_refl _ _) (fun _ => hc),
        Rank.lex_lt_of_snd rfl (Rank.lex_lt_of_fst hs)⟩
  giveUp_unasked := by
    rintro a x _ ⟨a₁', h, rfl⟩ u
    exact Rank.lex_lt_of_fst (cₒ.giveUp_unasked h u)
  giveDown := by
    rintro a y _ ⟨a₁', h, rfl⟩
    rcases cₒ.giveDown h with l | ⟨e, hs, hc⟩
    · exact Or.inl (Rank.lex_lt_of_fst l)
    · exact Or.inr ⟨Prod.ext e rfl,
        Rank.lex_le (Rank.le_refl _ _) (fun _ => Rank.lex_le hs (fun _ => Rank.le_refl _ _)),
        Rank.lex_lt_of_snd rfl hc⟩

end Aside

#print axioms Answers.aside

/-! ## The fork

One lower machine with two faces `Sp₁` and `Sp₂`, both answering over the
rank `t`; the first upper machine `SpP` on the first face and the second
`SpQ` on the second. The first joint is `joint g₁ fit₁`. -/

section Fork

variable {A Ap Aq B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}
  {Sp₁ : Spec A B X₁ Y₁ D} {Sp₂ : Spec A B X₂ Y₂ D}
  {SpP : Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Spec Aq X₂' U₂ W₂ Y₂'}
  {f₁ : X₁ → X₁'} {g₁ : Y₁' → Y₁} {f₂ : X₂ → X₂'} {g₂ : Y₂' → Y₂}
  {t : Tiers A} {tP : Tiers Ap} {tQ : Tiers Aq}
  {c₁ : Answers Sp₁ t} {c₂ : Answers Sp₂ t} {cP : Answers SpP tP} {cQ : Answers SpQ tQ}

variable (g₁ g₂) in
/-- The fork's second joint: the pair of the lower machine and the first
upper, seen from the lower's second face, with the second upper. It asks
of the second boundary what a plain pair asks: what the lower does not give
unasked on its second face is a reply for the second upper. -/
noncomputable def forkJoint (fit₁ : Fits f₁ c₁ cP) (fit₂ : Fits f₂ c₂ cQ) :
    Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂ :=
  joint g₂ (c₁ := aside g₁ fit₁ c₂) (c₂ := cQ) fit₂

variable (g₁ g₂) in
/-- The fork seen from above its second upper machine answers. What it
gives up unasked is what the second upper does. -/
noncomputable def forkSecond (fit₁ : Fits f₁ c₁ cP) (fit₂ : Fits f₂ c₂ cQ) :
    Answers (Spec.forkSecond (forkJoint g₁ g₂ fit₁ fit₂)) ((t.pair tP).pair tQ) :=
  stack g₂ (c₁ := aside g₁ fit₁ c₂) (c₂ := cQ) fit₂

variable (g₁ g₂) in
/-- The fork seen from above its first upper machine answers, over the same
rank. What it gives up unasked is what the first upper does. So a `Stack`
or another fork on either face of the fork has its joint from the law. -/
noncomputable def forkFirst (fit₁ : Fits f₁ c₁ cP) (fit₂ : Fits f₂ c₂ cQ) :
    Answers (Spec.forkFirst (joint g₁ fit₁) Sp₂ SpQ f₂ g₂) ((t.pair tP).pair tQ) :=
  aside g₂ (c₁ := aside g₁ fit₁ c₂) (c₂ := cQ) fit₂ (stack g₁ fit₁)

end Fork

#print axioms Answers.forkJoint
#print axioms Answers.forkSecond
#print axioms Answers.forkFirst

/-! ## A fork whose lower machine is a stack

The tower's fork: a lower machine `Sp` (IP), an upper machine with two faces
`Su` and `So` on it (the seam), and an upper machine on each face (`SpP` on
`Su`, `SpQ` on `So`). `Spec.stack_faces` makes the two stacks the two faces
of the fork's lower machine. They answer over one rank, `t.pair tS`, when
the two faces `Su` and `So` answer over one rank `tS`
(`Answers.stack g fit`, `Answers.stack g fito`). So the fork asks four fits
and nothing else: the lower machine with each face, and each face with the
machine on it. -/

section StackFork

variable {A₁ A₂ Ap Aq B D X Y X' Y' U₁ W₁ U₂ W₂ X₁' Y₁' X₂' Y₂' Up Wp Uq Wq : Type}
  {Sp : Spec A₁ B X Y D} {Su : Spec A₂ X' U₁ W₁ Y'} {So : Spec A₂ X' U₂ W₂ Y'}
  {SpP : Spec Ap X₁' Up Wp Y₁'} {SpQ : Spec Aq X₂' Uq Wq Y₂'}
  {f : X → X'} {g : Y' → Y} {f₁ : U₁ → X₁'} {g₁ : Y₁' → W₁} {f₂ : U₂ → X₂'} {g₂ : Y₂' → W₂}
  {t : Tiers A₁} {tS : Tiers A₂} {tP : Tiers Ap} {tQ : Tiers Aq}
  {c : Answers Sp t} {cu : Answers Su tS} {co : Answers So tS}
  {cP : Answers SpP tP} {cQ : Answers SpQ tQ}

variable (g g₁ g₂) in
/-- The second joint of a fork whose lower machine is a stack under a
two-faced upper: the stack on the first face with the first upper machine,
seen from the stack on the second face, with the second upper machine. The
first joint is `joint g₁ fit₁` over `stack g fit`. -/
noncomputable def stackForkJoint (fit : Fits f c cu) (fito : Fits f c co)
    (fit₁ : Fits f₁ cu cP) (fit₂ : Fits f₂ co cQ) :
    Joint ((Spec.stack (joint g fit)).aside SpP f₁ g₁ (Spec.stack (joint g fito))) SpQ f₂ g₂ :=
  forkJoint g₁ g₂ (c₁ := stack g fit) (c₂ := stack g fito) fit₁ fit₂

variable (g g₁ g₂) in
/-- That fork seen from above its second upper machine answers. -/
noncomputable def stackForkSecond (fit : Fits f c cu) (fito : Fits f c co)
    (fit₁ : Fits f₁ cu cP) (fit₂ : Fits f₂ co cQ) :
    Answers (Spec.forkSecond (stackForkJoint g g₁ g₂ fit fito fit₁ fit₂))
      (((t.pair tS).pair tP).pair tQ) :=
  forkSecond g₁ g₂ (c₁ := stack g fit) (c₂ := stack g fito) fit₁ fit₂

variable (g g₁ g₂) in
/-- That fork seen from above its first upper machine answers, over the
same rank. -/
noncomputable def stackForkFirst (fit : Fits f c cu) (fito : Fits f c co)
    (fit₁ : Fits f₁ cu cP) (fit₂ : Fits f₂ co cQ) :
    Answers
      (Spec.forkFirst (joint g₁ (c₁ := stack g fit) (c₂ := cP) fit₁)
        (Spec.stack (joint g fito)) SpQ f₂ g₂)
      (((t.pair tS).pair tP).pair tQ) :=
  forkFirst g₁ g₂ (c₁ := stack g fit) (c₂ := stack g fito) fit₁ fit₂

end StackFork

#print axioms Answers.stackForkJoint
#print axioms Answers.stackForkSecond
#print axioms Answers.stackForkFirst

end Answers

end Machines
