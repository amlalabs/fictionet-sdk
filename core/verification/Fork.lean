module
public import FictionetCore
public import Machine
public import Stack
@[expose] public section

/-! A lower machine with two faces, and an upper machine on each.

A machine has two faces when two specs over one state describe it: they
share its lower sides and differ in what it gives up and takes from above
(`Faces`). A `Stack` on one face of such a machine has two faces again: the
pair's own (`Spec.stack`) and the lower machine's other face, seen through
the pair (`Spec.aside`). A fork is that step taken twice: the first upper
machine is stacked on the first face, and the second upper machine on the
other face of that pair. So the fork's refinement (`fork_refines`) is
`stack_refines` and `aside_refines`, each used twice, and the fork is a
machine with two faces like its lower machine. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-! ## Two faces -/

/-- Two specs over one state are two faces of one machine. They agree on
its lower sides: how it starts, its invariant, its step from below, its
room below, its wake, when it is spent, what it gives down, and what it
assumes below and guarantees down. Each face
has its own upper sides. A step from above or a pull upward on one face
leaves the other face's trace, and a step from above on one face that says
it did nothing leaves a state the other face's neighbor cannot tell from
the one before. -/
structure Faces {A B X Y Xo Yo D : Type} (Sp : Spec A B X Y D) (So : Spec A B Xo Yo D) :
    Prop where
  init : ∀ {a}, Sp.init a ↔ So.init a
  inv : ∀ {a}, Sp.Inv a ↔ So.Inv a
  takeBelow : ∀ {a now xs did a'}, Sp.takeBelow a now xs did a' ↔ So.takeBelow a now xs did a'
  roomBelow : ∀ {a}, Sp.roomBelow a ↔ So.roomBelow a
  wake : ∀ a, Sp.wake a = So.wake a
  spent : ∀ {a}, Sp.spent a ↔ So.spent a
  giveDown : ∀ {a o a'}, Sp.down.give a o a' ↔ So.down.give a o a'
  holdsDown : ∀ {a}, Sp.down.holds a ↔ So.down.holds a
  below : ∀ a, (Sp.trace a).below = (So.trace a).below
  down : ∀ a, (Sp.trace a).down = (So.trace a).down
  assumesBelow : ∀ {xs}, Sp.AssumesBelow xs ↔ So.AssumesBelow xs
  guaranteesDown : ∀ {xs}, Sp.GuaranteesDown xs ↔ So.GuaranteesDown xs
  aboveFirst : ∀ {a now ws did a'}, Sp.takeAbove a now ws did a' → So.trace a' = So.trace a
  upFirst : ∀ {a o a'}, Sp.up.give a o a' → So.trace a' = So.trace a
  aboveSecond : ∀ {a now ws did a'}, So.takeAbove a now ws did a' → Sp.trace a' = Sp.trace a
  upSecond : ∀ {a o a'}, So.up.give a o a' → Sp.trace a' = Sp.trace a
  quietFirst : ∀ {a now ws a'}, Sp.takeAbove a now ws false a' → So.Same a a'
  quietSecond : ∀ {a now ws a'}, So.takeAbove a now ws false a' → Sp.Same a a'

namespace Faces

variable {A B X Y Xo Yo D : Type} {Sp : Spec A B X Y D} {So : Spec A B Xo Yo D}

/-- The two faces in the other order. -/
theorem symm (h : Faces Sp So) : Faces So Sp where
  init := h.init.symm
  inv := h.inv.symm
  takeBelow := h.takeBelow.symm
  roomBelow := h.roomBelow.symm
  wake a := (h.wake a).symm
  spent := h.spent.symm
  giveDown := h.giveDown.symm
  holdsDown := h.holdsDown.symm
  below a := (h.below a).symm
  down a := (h.down a).symm
  assumesBelow := h.assumesBelow.symm
  guaranteesDown := h.guaranteesDown.symm
  aboveFirst := h.aboveSecond
  upFirst := h.upSecond
  aboveSecond := h.aboveFirst
  upSecond := h.upFirst
  quietFirst := h.quietSecond
  quietSecond := h.quietFirst

/-- Pulls upward on one face leave the other face's trace. -/
theorem givesUp (h : Faces Sp So) {a a' : A} {xs : List X} (k : Gives Sp.up.give a xs a') :
    So.trace a' = So.trace a := by
  induction k with
  | nil => rfl
  | some hg _ ih => rw [ih, h.upFirst hg]
  | none hg _ ih => rw [ih, h.upFirst hg]

end Faces

/-- An outlet of the first of two machines, as an outlet of the pair. -/
def Outlet.first {A₁ A₂ T : Type} (O : Outlet A₁ T) : Outlet (A₁ × A₂) T where
  K := O.K
  rank := O.rank
  measure a := O.measure a.1
  give a o a' := ∃ a₁', O.give a.1 o a₁' ∧ a' = (a₁', a.2)
  holds a := O.holds a.1
  some_lt := by
    rintro a _ x ⟨a₁', h, rfl⟩
    exact O.some_lt h
  some_holds := by
    rintro a _ x ⟨a₁', h, rfl⟩
    exact O.some_holds h
  none_same := by
    rintro a _ ⟨a₁', h, rfl⟩
    exact ⟨(O.none_same h).1, by rw [(O.none_same h).2]⟩

/-! ## A pair seen from its lower machine's other face -/

section Aside

variable {A₁ A₂ B X X' U W Y Y' D Xo Yo : Type}
variable (Sp₁ : Spec A₁ B X Y D) (Sp₂ : Spec A₂ X' U W Y') (f : X → X') (g : Y' → Y)
  (So : Spec A₁ B Xo Yo D)

/-- A step of the pair from above the lower machine's other face. The lower
machine is first and takes the inputs on that face. The rest is the pair's
own talk, as in a step from below. -/
def Spec.talkAside : Talk A₁ A₂ Yo X' Y where
  take := So.takeAbove
  give := Sp₁.up.map f
  hear := Sp₂.takeBelow
  hearRoom := Sp₂.roomBelow
  reply := Sp₂.down.map g
  back := Sp₁.takeAbove
  backRoom := Sp₁.roomAbove
  firstWake := Sp₁.wake
  secondWake := Sp₂.wake

/-- The spec of a lower and an upper machine as one machine, seen from the
lower machine's other face `So`. From below it is the pair. From above it
takes what the lower takes on its other face, and then the pair settles. It
gives up what the lower gives on its other face. Its state, invariant, wake
and step from below are those of `Spec.stack`. -/
noncomputable def Spec.aside : Spec (A₁ × A₂) B Xo Yo D where
  init a := Sp₁.init a.1 ∧ Sp₂.init a.2
  Inv := Sp₁.stackInv Sp₂ f g
  takeBelow a now xs did a' := (Sp₁.talkUp Sp₂ f g).settle now a xs did a'
  takeAbove a now ws did a' := (Sp₁.talkAside Sp₂ f g So).settle now a ws did a'
  roomBelow a := Sp₁.roomBelow a.1
  roomAbove a := So.roomAbove a.1
  wake := Sp₁.stackWake Sp₂
  spent a := Sp₁.spent a.1 ∨ Sp₂.spent a.2
  up := So.up.first
  down := So.down.first
  trace a := So.trace a.1
  AssumesBelow := So.AssumesBelow
  AssumesAbove := So.AssumesAbove
  GuaranteesUp := So.GuaranteesUp
  GuaranteesDown := So.GuaranteesDown

variable {Sp₁ Sp₂ f g So}

/-- The passes of a step from the other face are the pair's own. -/
theorem Spec.passes_aside {now : U64} {a a' : A₁ × A₂} {e : Bool} :
    (Sp₁.talkAside Sp₂ f g So).Passes now a e a' ↔ (Sp₁.talkUp Sp₂ f g).Passes now a e a' := by
  constructor
  · intro h
    induction h with
    | rest hc hr => exact Talk.Passes.rest hc hr
    | across hc hg hh _ ih => exact Talk.Passes.across hc hg hh ih
    | back hr hg hb _ ih => exact Talk.Passes.back hr hg hb ih
  · intro h
    induction h with
    | rest hc hr => exact Talk.Passes.rest hc hr
    | across hc hg hh _ ih => exact Talk.Passes.across hc hg hh ih
    | back hr hg hb _ ih => exact Talk.Passes.back hr hg hb ih

/-- The lower machine moved, its trace on the pair's face did not, and it
kept its invariant: the pair keeps its invariant. -/
theorem Spec.stackInv_of_trace {a₁ a₁' : A₁} {a₂ : A₂} (e : Sp₁.trace a₁' = Sp₁.trace a₁)
    (j : Sp₁.Inv a₁') (i : Sp₁.stackInv Sp₂ f g (a₁, a₂)) : Sp₁.stackInv Sp₂ f g (a₁', a₂) := by
  obtain ⟨-, i₂, lu, ld, au, ad⟩ := i
  refine ⟨j, i₂, ?_, ?_, au, ?_⟩
  · show (Sp₂.trace a₂).below = (Sp₁.trace a₁').up.map f
    rw [e]
    exact lu
  · show (Sp₁.trace a₁').above = (Sp₂.trace a₂).down.map g
    rw [e]
    exact ld
  · show Sp₁.AssumesAbove (Sp₁.trace a₁').above
    rw [e]
    exact ad

section Other

variable (Fc : Faces Sp₁ So)

include Fc in
/-- The passes of a step of the pair from below leave the other face's
trace. -/
theorem other_passesUp {a a' : A₁ × A₂} {now : U64} {e : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).Passes now a e a') : So.trace a'.1 = So.trace a.1 := by
  induction h with
  | rest => rfl
  | across _ hg hh _ ih =>
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map hg
    exact ih.trans (Fc.givesUp hm)
  | back _ hg hb _ ih => exact ih.trans (Fc.aboveFirst hb)

include Fc in
/-- The same for a step of the pair from above. -/
theorem other_passesDown {a a' : A₂ × A₁} {now : U64} {e : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).Passes now a e a') : So.trace a'.2 = So.trace a.2 := by
  induction h with
  | rest => rfl
  | across _ hg hh _ ih => exact ih.trans (Fc.aboveFirst hh)
  | back _ hg hb _ ih =>
    obtain ⟨ms, -, hm⟩ := Outlet.gives_of_map hg
    exact ih.trans (Fc.givesUp hm)

end Other

section Laws

variable (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (Lo : So.Laws) (Fc : Faces Sp₁ So)
  (fitUp : ∀ tr, Sp₁.GuaranteesUp tr → Sp₂.AssumesBelow (tr.map f))
  (fitDown : ∀ tr, Sp₂.GuaranteesDown tr → Sp₁.AssumesAbove (tr.map g))

include L₁ L₂ Lo Fc fitUp fitDown in
/-- The pair seen from the other face keeps the laws. -/
theorem Spec.aside_laws : (Sp₁.aside Sp₂ f g So).Laws where
  init_trace := by
    rintro a ⟨h₁, -⟩
    exact Lo.init_trace (Fc.init.mp h₁)
  takeBelow := by
    rintro a now xs did a' ⟨f₁, d, e, ht, hp, -⟩
    show So.trace a'.1 = { So.trace a.1 with below := (So.trace a.1).below ++ xs }
    rw [other_passesUp Fc hp]
    exact Lo.takeBelow (Fc.takeBelow.mp ht)
  takeAbove := by
    rintro a now ws did a' ⟨f₁, d, e, ht, hp, -⟩
    show So.trace a'.1 = { So.trace a.1 with above := (So.trace a.1).above ++ ws }
    rw [other_passesUp Fc (Spec.passes_aside.mp hp)]
    exact Lo.takeAbove ht
  giveUp := by
    rintro a o _ ⟨a₁', h, rfl⟩
    exact Lo.giveUp h
  giveDown := by
    rintro a o _ ⟨a₁', h, rfl⟩
    exact Lo.giveDown h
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
  inv_takeAbove := by
    rintro ⟨a₁, a₂⟩ now ws did a' i ⟨f₁, d, e, ht, hp, -⟩
    refine (keeps_passesUp L₁ L₂ fitUp fitDown (Spec.passes_aside.mp hp)).2 ?_
    exact Spec.stackInv_of_trace (Fc.aboveSecond ht)
      (Fc.inv.mpr (Lo.inv_takeAbove (Fc.inv.mp i.1) ht)) i
  inv_giveUp := by
    rintro ⟨a₁, a₂⟩ o _ i ⟨a₁', h, rfl⟩
    exact Spec.stackInv_of_trace (Fc.upSecond h) (Fc.inv.mpr (Lo.inv_giveUp (Fc.inv.mp i.1) h)) i
  inv_giveDown := by
    rintro ⟨a₁, a₂⟩ o _ ⟨i₁, i₂, lu, ld, au, ad⟩ ⟨a₁', h, rfl⟩
    have h' : Sp₁.down.give a₁ o a₁' := Fc.giveDown.mpr h
    have e := L₁.giveDown h'
    refine ⟨L₁.inv_giveDown i₁ h', i₂, ?_, ?_, au, ?_⟩
    · show (Sp₂.trace a₂).below = (Sp₁.trace a₁').up.map f
      rw [e]
      exact lu
    · show (Sp₁.trace a₁').above = (Sp₂.trace a₂).down.map g
      rw [e]
      exact ld
    · show Sp₁.AssumesAbove (Sp₁.trace a₁').above
      rw [e]
      exact ad
  guarantees := by
    rintro a ⟨i₁, -⟩
    exact Lo.guarantees (Fc.inv.mp i₁)

include L₁ L₂ Fc fitUp fitDown in
/-- A stack on one face of a machine with two faces has two faces: the
pair's own and the lower machine's other face. -/
theorem Spec.aside_faces (P₂ : Sp₂.Progress) (J : Joint Sp₁ Sp₂ f g) :
    Faces (Spec.stack J) (Sp₁.aside Sp₂ f g So) where
  init := Iff.rfl
  inv := Iff.rfl
  takeBelow := Iff.rfl
  roomBelow := Iff.rfl
  wake _ := rfl
  spent := Iff.rfl
  giveDown := by
    intro a o a'
    exact ⟨fun ⟨x, h, e⟩ => ⟨x, Fc.giveDown.mp h, e⟩, fun ⟨x, h, e⟩ => ⟨x, Fc.giveDown.mpr h, e⟩⟩
  holdsDown := Fc.holdsDown
  below a := Fc.below a.1
  down a := Fc.down a.1
  assumesBelow := Fc.assumesBelow
  guaranteesDown := Fc.guaranteesDown
  aboveFirst := by
    rintro a now ws did a' ⟨f₁, d, e, ht, hp, -⟩
    exact other_passesDown Fc hp
  upFirst := by
    rintro a o _ ⟨a₂', h, rfl⟩
    rfl
  aboveSecond := by
    rintro a now ws did a' ⟨f₁, d, e, ht, hp, -⟩
    have k := (keeps_passesUp L₁ L₂ fitUp fitDown (Spec.passes_aside.mp hp)).1
    have e₁ : Sp₁.trace f₁ = Sp₁.trace a.1 := Fc.aboveSecond ht
    refine k.trans ?_
    show _ = Sp₁.stackTrace Sp₂ a
    simp [Spec.stackTrace, e₁]
  upSecond := by
    rintro ⟨a₁, a₂⟩ o _ ⟨a₁', h, rfl⟩
    have e₁ : Sp₁.trace a₁' = Sp₁.trace a₁ := Fc.upSecond h
    show Sp₁.stackTrace Sp₂ (a₁', a₂) = Sp₁.stackTrace Sp₂ (a₁, a₂)
    simp [Spec.stackTrace, e₁]
  quietFirst := by
    rintro a now ws a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    obtain ⟨-, same⟩ := P₂.quietAbove ht
    obtain ⟨e', -, -⟩ := hp.idle rfl
    have e₁ : a'.1 = a.1 := congrArg Prod.snd e'
    have e₂ : a'.2 = f₁ := congrArg Prod.fst e'
    refine ⟨by show Sp₁.roomBelow a.1 ↔ Sp₁.roomBelow a'.1; rw [e₁],
      by show So.roomAbove a.1 ↔ So.roomAbove a'.1; rw [e₁],
      by show So.up.holds a.1 ↔ So.up.holds a'.1; rw [e₁],
      by show So.down.holds a.1 ↔ So.down.holds a'.1; rw [e₁], ?_, ?_⟩
    · exact Spec.stackWake_congr (by rw [e₁]; exact Spec.Same.refl Sp₁ a.1)
        (by rw [e₂]; exact same)
    · show Sp₁.spent a.1 ∨ Sp₂.spent a.2 ↔ Sp₁.spent a'.1 ∨ Sp₂.spent a'.2
      rw [e₁, e₂, same.spent]
  quietSecond := by
    rintro a now ws a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    have same : Sp₁.Same a.1 f₁ := Fc.quietSecond ht
    obtain ⟨rfl, -, -⟩ := hp.idle rfl
    refine ⟨same.roomBelow, Iff.rfl, Iff.rfl, same.down, ?_, ?_⟩
    · exact Spec.stackWake_congr (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)
    · show Sp₁.spent a.1 ∨ Sp₂.spent a.2 ↔ Sp₁.spent f₁ ∨ Sp₂.spent a.2
      rw [same.spent]

end Laws

section Progress

variable (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (Po : So.Progress) (Fc : Faces Sp₁ So)

include P₁ P₂ Po Fc in
/-- The pair seen from the other face keeps the progress laws. It owes no
`Spec.Free`: the other face is the lower machine's own, so when it has no
room there the lower machine's own law names the cause. -/
theorem Spec.aside_progress : (Sp₁.aside Sp₂ f g So).Progress where
  quietBelow := by
    rintro a now xs a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    obtain ⟨nil, same⟩ := P₁.quietBelow ht
    obtain ⟨-, sameo⟩ := Po.quietBelow (Fc.takeBelow.mp ht)
    obtain ⟨rfl, -, -⟩ := hp.idle rfl
    refine ⟨nil, same.roomBelow, sameo.roomAbove, sameo.up, sameo.down, ?_, ?_⟩
    · exact Spec.stackWake_congr (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)
    · show Sp₁.spent a.1 ∨ Sp₂.spent a.2 ↔ Sp₁.spent f₁ ∨ Sp₂.spent a.2
      rw [same.spent]
  quietAbove := by
    rintro a now ws a' ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd
    obtain ⟨nil, sameo⟩ := Po.quietAbove ht
    have same : Sp₁.Same a.1 f₁ := Fc.quietSecond ht
    obtain ⟨rfl, -, -⟩ := hp.idle rfl
    refine ⟨nil, same.roomBelow, sameo.roomAbove, sameo.up, sameo.down, ?_, ?_⟩
    · exact Spec.stackWake_congr (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)
    · show Sp₁.spent a.1 ∨ Sp₂.spent a.2 ↔ Sp₁.spent f₁ ∨ Sp₂.spent a.2
      rw [same.spent]
  worksBelow := by
    rintro a now xs did a' - due ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd <;> try exact hd
    exfalso
    obtain ⟨-, same⟩ := P₁.quietBelow ht
    obtain ⟨-, hc, hr⟩ := hp.idle rfl
    refine (Spec.rest_up (Sp₁ := Sp₁) (Sp₂ := Sp₂) (f := f) (g := g) (a := (f₁, a.2))
      (now := now)).mp ⟨hc, hr⟩ ?_
    rw [← Spec.stackWake_congr (a := a) (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)]
    exact due
  worksAbove := by
    rintro a now ws did a' - due ⟨f₁, d, e, ht, hp, hd⟩
    cases d <;> cases e <;> simp at hd <;> try exact hd
    exfalso
    have same : Sp₁.Same a.1 f₁ := Fc.quietSecond ht
    obtain ⟨-, hc, hr⟩ := hp.idle rfl
    refine (Spec.rest_up (Sp₁ := Sp₁) (Sp₂ := Sp₂) (f := f) (g := g) (a := (f₁, a.2))
      (now := now)).mp ⟨hc, hr⟩ ?_
    rw [← Spec.stackWake_congr (a := a) (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)]
    exact due
  idleBelow := by
    rintro a now a' inv ⟨f₁, d, e, ht, hp, hd⟩
    show Due (Sp₁.stackWake Sp₂ a) now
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
        obtain ⟨hc, hr⟩ := (Spec.rest_up (Sp₁ := Sp₁) (Sp₂ := Sp₂) (f := f) (g := g)
          (a := (f₁, a.2)) (now := now)).mpr rest
        exact moved.elim hc hr
  idleAbove := by
    rintro a now a' inv ⟨f₁, d, e, ht, hp, hd⟩
    show Due (Sp₁.stackWake Sp₂ a) now
    cases d with
    | true =>
      have due : Due (So.wake a.1) now := Po.idleAbove (Fc.inv.mp inv.1) ht
      rw [← Fc.wake] at due
      exact Spec.due_stackWake.mpr (Or.inr (Or.inl due))
    | false =>
      cases e with
      | false => cases hd
      | true =>
        have same : Sp₁.Same a.1 f₁ := Fc.quietSecond ht
        have moved : (Sp₁.talkUp Sp₂ f g).crosses now (f₁, a.2) ∨
            (Sp₁.talkUp Sp₂ f g).returns now (f₁, a.2) := by
          cases hp with
          | across hc _ _ _ => exact Or.inl hc
          | back hr _ _ _ => exact Or.inr hr
        rw [Spec.stackWake_congr (a := a) (a' := (f₁, a.2)) same (Spec.Same.refl Sp₂ a.2)]
        by_contra rest
        obtain ⟨hc, hr⟩ := (Spec.rest_up (Sp₁ := Sp₁) (Sp₂ := Sp₂) (f := f) (g := g)
          (a := (f₁, a.2)) (now := now)).mpr rest
        exact moved.elim hc hr
  live := by
    rintro a ⟨i₁, i₂⟩ (s | s)
    · exact P₁.live i₁ s
    · exact P₂.live i₂ s
  blocked := by
    intro a inv full
    show So.up.holds a.1 ∨ So.down.holds a.1 ∨ Sp₁.stackWake Sp₂ a ≠ none ∨
      (Sp₁.spent a.1 ∨ Sp₂.spent a.2)
    have full' : ¬ So.roomBelow a.1 ∨ ¬ So.roomAbove a.1 :=
      full.imp (fun h k => h (Fc.roomBelow.mpr k)) id
    rcases Po.blocked (Fc.inv.mp inv.1) full' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Spec.stackWake_set
        (Or.inr (Or.inl (by rw [Fc.wake]; exact h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fc.spent.mpr h))))

end Progress

end Aside

/-! ## A stack under an upper machine with two faces

The two pairs, one for each face of the upper machine, are two faces of the
stack. So a stack whose upper machine has two faces can be the lower
machine of a fork. -/

/-- Pulls that one relation allows are pulls of any relation that allows
each of them. -/
theorem Gives.imp {B T : Type} {give give' : B → Option T → B → Prop}
    (h : ∀ {b o b'}, give b o b' → give' b o b') {b b' : B} {xs : List T}
    (k : Gives give b xs b') : Gives give' b xs b' := by
  induction k with
  | nil => exact Gives.nil _
  | some hg _ ih => exact Gives.some (h hg) ih
  | none hg _ ih => exact Gives.none (h hg) ih

section Under

variable {A₁ A₂ B X X' U W Uo Wo Y Y' D : Type}
  {Sp : Spec A₁ B X Y D} {Su : Spec A₂ X' U W Y'} {So : Spec A₂ X' Uo Wo Y'}
  {f : X → X'} {g : Y' → Y}

section Other

variable (Fc : Faces Su So)

include Fc in
/-- The passes of a step from below are the same on either face of the
upper machine. -/
theorem Faces.passes_up {a a' : A₁ × A₂} {now : U64} {e : Bool}
    (h : (Sp.talkUp Su f g).Passes now a e a') : (Sp.talkUp So f g).Passes now a e a' := by
  induction h with
  | rest hc hr =>
    refine Talk.Passes.rest (fun c => hc ?_) (fun r => hr ?_)
    · rcases c with d | ⟨h, r⟩
      · refine Or.inl ?_
        show Due (Su.wake _) now
        rw [Fc.wake]
        exact d
      · exact Or.inr ⟨h, Fc.roomBelow.mpr r⟩
    · rcases r with d | ⟨h, r⟩
      · exact Or.inl d
      · exact Or.inr ⟨Fc.holdsDown.mpr h, r⟩
  | across hc hg hh _ ih =>
    refine Talk.Passes.across ?_ hg (Fc.takeBelow.mp hh) ih
    rcases hc with d | ⟨h, r⟩
    · refine Or.inl ?_
      show Due (So.wake _) now
      rw [← Fc.wake]
      exact d
    · exact Or.inr ⟨h, Fc.roomBelow.mp r⟩
  | back hr hg hb _ ih =>
    refine Talk.Passes.back ?_
      (Gives.imp (give' := (So.down.map g).give) (fun ⟨o₀, h, e⟩ => ⟨o₀, Fc.giveDown.mp h, e⟩) hg)
      hb ih
    rcases hr with d | ⟨h, r⟩
    · exact Or.inl d
    · exact Or.inr ⟨Fc.holdsDown.mp h, r⟩

include Fc in
/-- The same for a step from above. -/
theorem Faces.passes_down {a a' : A₂ × A₁} {now : U64} {e : Bool}
    (h : (Sp.talkDown Su f g).Passes now a e a') : (Sp.talkDown So f g).Passes now a e a' := by
  induction h with
  | rest hc hr =>
    refine Talk.Passes.rest (fun c => hc ?_) (fun r => hr ?_)
    · rcases c with d | ⟨h, r⟩
      · exact Or.inl d
      · exact Or.inr ⟨Fc.holdsDown.mpr h, r⟩
    · rcases r with d | ⟨h, r⟩
      · refine Or.inl ?_
        show Due (Su.wake _) now
        rw [Fc.wake]
        exact d
      · exact Or.inr ⟨h, Fc.roomBelow.mpr r⟩
  | across hc hg hh _ ih =>
    refine Talk.Passes.across ?_
      (Gives.imp (give' := (So.down.map g).give) (fun ⟨o₀, h, e⟩ => ⟨o₀, Fc.giveDown.mp h, e⟩) hg)
      hh ih
    rcases hc with d | ⟨h, r⟩
    · exact Or.inl d
    · exact Or.inr ⟨Fc.holdsDown.mp h, r⟩
  | back hr hg hb _ ih =>
    refine Talk.Passes.back ?_ hg (Fc.takeBelow.mp hb) ih
    rcases hr with d | ⟨h, r⟩
    · refine Or.inl ?_
      show Due (So.wake _) now
      rw [← Fc.wake]
      exact d
    · exact Or.inr ⟨h, Fc.roomBelow.mp r⟩

include Fc in
/-- The pair's wake is the same on either face of the upper machine. -/
theorem Faces.wake_stack (a : A₁ × A₂) : Sp.stackWake Su a = Sp.stackWake So a := by
  have cross : Sp.crossing Su a = Sp.crossing So a := by
    unfold Spec.crossing
    rw [propext Fc.roomBelow, propext Fc.holdsDown]
  unfold Spec.stackWake
  rw [cross, Fc.wake]

include Fc in
/-- The pair's invariant is the same on either face of the upper machine. -/
theorem Faces.inv_stack {a : A₁ × A₂} (i : Sp.stackInv Su f g a) : Sp.stackInv So f g a := by
  obtain ⟨i₁, i₂, lu, ld, au, ad⟩ := i
  refine ⟨i₁, Fc.inv.mp i₂, ?_, ?_, ?_, ad⟩
  · show (So.trace a.2).below = (Sp.trace a.1).up.map f
    rw [← Fc.below]
    exact lu
  · show (Sp.trace a.1).above = (So.trace a.2).down.map g
    rw [← Fc.down]
    exact ld
  · show So.AssumesBelow (So.trace a.2).below
    rw [← Fc.below]
    exact Fc.assumesBelow.mp au

include Fc in
/-- A step of the pair from above one face of the upper machine leaves the
pair's trace on the other face. -/
theorem Faces.above_stack (L : Sp.Laws) (Lo : So.Laws)
    (fitUp : ∀ tr, Sp.GuaranteesUp tr → So.AssumesBelow (tr.map f))
    (fitDown : ∀ tr, So.GuaranteesDown tr → Sp.AssumesAbove (tr.map g))
    {a a' : A₁ × A₂} {now : U64} {ws : List W} {did : Bool}
    (h : (Sp.talkDown Su f g).settle now (a.2, a.1) ws did (a'.2, a'.1)) :
    Sp.stackTrace So a' = Sp.stackTrace So a := by
  obtain ⟨f₁, d, e, ht, hp, -⟩ := h
  have k := (keeps_passesDown L Lo fitUp fitDown (Fc.passes_down hp)).1
  have e₁ : So.trace f₁ = So.trace a.2 := Fc.aboveFirst ht
  refine k.trans ?_
  simp [Spec.stackTrace, e₁]

include Fc in
/-- A step of the pair from above one face of the upper machine that says
it did nothing leaves a state the other face's neighbor cannot tell from
the one before. -/
theorem Faces.quiet_stack (Jo : Joint Sp So f g)
    {a a' : A₁ × A₂} {now : U64} {ws : List W}
    (h : (Sp.talkDown Su f g).settle now (a.2, a.1) ws false (a'.2, a'.1)) :
    (Spec.stack Jo).Same a a' := by
  obtain ⟨f₁, d, e, ht, hp, hd⟩ := h
  cases d <;> cases e <;> simp at hd
  have same : So.Same a.2 f₁ := Fc.quietFirst ht
  obtain ⟨e', -, -⟩ := hp.idle rfl
  have e₁ : a'.1 = a.1 := congrArg Prod.snd e'
  have e₂ : a'.2 = f₁ := congrArg Prod.fst e'
  refine ⟨by show Sp.roomBelow a.1 ↔ Sp.roomBelow a'.1; rw [e₁],
    by show So.roomAbove a.2 ↔ So.roomAbove a'.2; rw [e₂]; exact same.roomAbove,
    by show So.up.holds a.2 ↔ So.up.holds a'.2; rw [e₂]; exact same.up,
    by show Sp.down.holds a.1 ↔ Sp.down.holds a'.1; rw [e₁], ?_, ?_⟩
  · exact Spec.stackWake_congr (by rw [e₁]; exact Spec.Same.refl Sp a.1)
      (by rw [e₂]; exact same)
  · show Sp.spent a.1 ∨ So.spent a.2 ↔ Sp.spent a'.1 ∨ So.spent a'.2
    rw [e₁, e₂, same.spent]

end Other

/-- A stack under an upper machine with two faces has two faces: the pair
with each. -/
theorem Spec.stack_faces (L : Sp.Laws) (Lu : Su.Laws) (Lo : So.Laws) (Fc : Faces Su So)
    (fitUp : ∀ tr, Sp.GuaranteesUp tr → Su.AssumesBelow (tr.map f))
    (fitDown : ∀ tr, Su.GuaranteesDown tr → Sp.AssumesAbove (tr.map g))
    (J : Joint Sp Su f g) (Jo : Joint Sp So f g) : Faces (Spec.stack J) (Spec.stack Jo) where
  init := ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, Fc.init.mp h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, Fc.init.mpr h₂⟩⟩
  inv := ⟨Fc.inv_stack, Fc.symm.inv_stack⟩
  takeBelow := ⟨fun ⟨f₁, d, e, ht, hp, hd⟩ => ⟨f₁, d, e, ht, Fc.passes_up hp, hd⟩,
    fun ⟨f₁, d, e, ht, hp, hd⟩ => ⟨f₁, d, e, ht, Fc.symm.passes_up hp, hd⟩⟩
  roomBelow := Iff.rfl
  wake a := Fc.wake_stack a
  spent := ⟨Or.imp id Fc.spent.mp, Or.imp id Fc.spent.mpr⟩
  giveDown := Iff.rfl
  holdsDown := Iff.rfl
  below _ := rfl
  down _ := rfl
  assumesBelow := Iff.rfl
  guaranteesDown := Iff.rfl
  aboveFirst h := Fc.above_stack L Lo (fun tr k => Fc.assumesBelow.mp (fitUp tr k))
    (fun tr k => fitDown tr (Fc.guaranteesDown.mpr k)) h
  upFirst := by
    rintro ⟨a₁, a₂⟩ o _ ⟨a₂', h, rfl⟩
    have e₁ : So.trace a₂' = So.trace a₂ := Fc.upFirst h
    show Sp.stackTrace So (a₁, a₂') = Sp.stackTrace So (a₁, a₂)
    simp [Spec.stackTrace, e₁]
  aboveSecond h := Fc.symm.above_stack L Lu fitUp fitDown h
  upSecond := by
    rintro ⟨a₁, a₂⟩ o _ ⟨a₂', h, rfl⟩
    have e₁ : Su.trace a₂' = Su.trace a₂ := Fc.upSecond h
    show Sp.stackTrace Su (a₁, a₂') = Sp.stackTrace Su (a₁, a₂)
    simp [Spec.stackTrace, e₁]
  quietFirst h := Fc.quiet_stack Jo h
  quietSecond h := Fc.symm.quiet_stack J h

end Under

/-! ## The fork's spec

One lower machine with two faces, `Sp₁` and `Sp₂`, the first upper machine
`SpP` on the first face, and the second upper machine `SpQ` on the second.
The lower machine and the first upper form a pair. The second upper is
stacked on that pair's other face. -/

section ForkSpec

variable {A Ap Aq B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}
  {Sp₁ : Spec A B X₁ Y₁ D} {Sp₂ : Spec A B X₂ Y₂ D}
  {SpP : Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Spec Aq X₂' U₂ W₂ Y₂'}
  {f₁ : X₁ → X₁'} {g₁ : Y₁' → Y₁} {f₂ : X₂ → X₂'} {g₂ : Y₂' → Y₂}

/-- The fork seen from above its second upper machine. -/
noncomputable def Spec.forkSecond (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) :
    Spec ((A × Ap) × Aq) B U₂ W₂ D :=
  Spec.stack J₂

/-- The fork seen from above its first upper machine. -/
noncomputable def Spec.forkFirst (J₁ : Joint Sp₁ SpP f₁ g₁) (Sp₂ : Spec A B X₂ Y₂ D)
    (SpQ : Spec Aq X₂' U₂ W₂ Y₂') (f₂ : X₂ → X₂') (g₂ : Y₂' → Y₂) :
    Spec ((A × Ap) × Aq) B U₁ W₁ D :=
  (Sp₁.aside SpP f₁ g₁ Sp₂).aside SpQ f₂ g₂ (Spec.stack J₁)

variable (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (LP : SpP.Laws) (LQ : SpQ.Laws)
  (Fc : Faces Sp₁ Sp₂)
  (fitUp₁ : ∀ tr, Sp₁.GuaranteesUp tr → SpP.AssumesBelow (tr.map f₁))
  (fitDown₁ : ∀ tr, SpP.GuaranteesDown tr → Sp₁.AssumesAbove (tr.map g₁))
  (fitUp₂ : ∀ tr, Sp₂.GuaranteesUp tr → SpQ.AssumesBelow (tr.map f₂))
  (fitDown₂ : ∀ tr, SpQ.GuaranteesDown tr → Sp₂.AssumesAbove (tr.map g₂))

include L₁ L₂ LP LQ Fc fitUp₁ fitDown₁ fitUp₂ fitDown₂ in
/-- The fork's second face keeps the laws. -/
theorem Spec.forkSecond_laws (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) :
    (Spec.forkSecond J₂).Laws :=
  Spec.stack_laws (Spec.aside_laws L₁ LP L₂ Fc fitUp₁ fitDown₁) LQ fitUp₂ fitDown₂ J₂

include L₁ L₂ LP LQ Fc fitUp₁ fitDown₁ fitUp₂ fitDown₂ in
/-- The fork's first face keeps the laws. -/
theorem Spec.forkFirst_laws (PP : SpP.Progress) (J₁ : Joint Sp₁ SpP f₁ g₁) :
    (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).Laws :=
  Spec.aside_laws (Spec.aside_laws L₁ LP L₂ Fc fitUp₁ fitDown₁) LQ
    (Spec.stack_laws L₁ LP fitUp₁ fitDown₁ J₁)
    (Spec.aside_faces L₁ LP Fc fitUp₁ fitDown₁ PP J₁).symm fitUp₂ fitDown₂

include L₁ L₂ LP LQ Fc fitUp₁ fitDown₁ fitUp₂ fitDown₂ in
/-- The fork has two faces, like its lower machine. -/
theorem Spec.fork_faces (PP : SpP.Progress) (PQ : SpQ.Progress) (J₁ : Joint Sp₁ SpP f₁ g₁)
    (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) :
    Faces (Spec.forkSecond J₂) (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂) :=
  Spec.aside_faces (Spec.aside_laws L₁ LP L₂ Fc fitUp₁ fitDown₁) LQ
    (Spec.aside_faces L₁ LP Fc fitUp₁ fitDown₁ PP J₁).symm fitUp₂ fitDown₂ PQ J₂

variable (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (PP : SpP.Progress) (PQ : SpQ.Progress)

include P₁ P₂ PP PQ Fc in
/-- The fork's second face keeps the progress laws, when the lower machine
and the second upper never wait on each other. -/
theorem Spec.forkSecond_progress (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂)
    (free₂ : (Sp₁.aside SpP f₁ g₁ Sp₂).Free SpQ f₂ g₂) : (Spec.forkSecond J₂).Progress :=
  Spec.stack_progress (Spec.aside_progress P₁ PP P₂ Fc) PQ J₂ free₂

include L₁ LP P₁ P₂ PP PQ Fc fitUp₁ fitDown₁ in
/-- The fork's first face keeps the progress laws, when the lower machine
and the first upper never wait on each other. -/
theorem Spec.forkFirst_progress (J₁ : Joint Sp₁ SpP f₁ g₁) (free₁ : Sp₁.Free SpP f₁ g₁) :
    (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).Progress :=
  Spec.aside_progress (Spec.aside_progress P₁ PP P₂ Fc) PQ (Spec.stack_progress P₁ PP J₁ free₁)
    (Spec.aside_faces L₁ LP Fc fitUp₁ fitDown₁ PP J₁).symm

end ForkSpec

/-! ## The rank of a pair seen from the other face

A fork owes two joint ranks: one for the lower machine with the first upper,
and one for that pair, seen from the other face, with the second upper. For
calm machines both come from `Calm`, as a stack's do: the pair seen from the
other face is calm when the lower machine's rank is also a rank for its
other face. -/

namespace Calm

section Aside

variable {A₁ A₂ B X X' U W Y Y' D Xo Yo : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}
  {So : Spec A₁ B Xo Yo D}

/-- A calm machine's rank is also a rank for its other face `So`: a step
from above there that takes nothing does not raise the rank, and lowers it
when it says it did something; a step from above there, whatever it takes,
does not raise `up`; and a pull that gives an item up there lowers `up`. -/
structure Beside (c : Calm Sp₁) (So : Spec A₁ B Xo Yo D) : Prop where
  takeAbove : ∀ {a now did a'}, So.takeAbove a now [] did a' →
    (Rank.lex c.rup c.rrest).Falls (did = true) (c.up a', c.rest a') (c.up a, c.rest a)
  above_up : ∀ {a now ws did a'}, So.takeAbove a now ws did a' → c.rup.le (c.up a') (c.up a)
  giveUp : ∀ {a o a'}, So.up.give a o a' →
    (Rank.lex c.rup c.rrest).Falls (o.isSome = true) (c.up a', c.rest a') (c.up a, c.rest a)
  giveUp_up : ∀ {a x a'}, So.up.give a (some x) a' → c.rup.lt (c.up a') (c.up a)

/-- The passes of a step of the pair from below do not raise what the two
machines can still give up. -/
theorem passes_below_up (c₁ : Calm Sp₁) (c₂ : Calm Sp₂) {x x' : A₁ × A₂} {now : U64} {e : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).Passes now x e x') :
    (Rank.lex c₁.rup c₂.rup).le (c₁.up x'.1, c₂.up x'.2) (c₁.up x.1, c₂.up x.2) := by
  induction h with
  | rest => exact Rank.le_refl _ _
  | @across x x' m₁ m₂ ts e _ hg hh _ ih =>
    refine Rank.le_trans ih ?_
    obtain ⟨us, rfl, k⟩ := Outlet.gives_of_map hg
    by_cases nil : us = []
    · subst nil
      exact Rank.lex_le (c₁.givesUp_up k).1 (fun _ => Rank.lex_le_fst (c₂.takeBelow hh).1)
    · exact Rank.le_of_lt (Rank.lex_lt_of_fst ((c₁.givesUp_up k).2 nil))
  | @back x x' m₁ m₂ rs e _ hg hb _ ih =>
    refine Rank.le_trans ih ?_
    obtain ⟨ds, rfl, k⟩ := Outlet.gives_of_map hg
    exact Rank.lex_le (c₁.above_up hb) (fun _ => Rank.lex_le_fst (c₂.givesDown k).1)

variable (f g) in
/-- The pair of two calm machines, seen from the lower machine's other
face, is calm with the pair's own rank. -/
noncomputable def aside (c₁ : Calm Sp₁) (c₂ : Calm Sp₂) (b : c₁.Beside So)
    (Fc : Faces Sp₁ So) : Calm (Sp₁.aside Sp₂ f g So) where
  Kup := c₁.Kup × c₂.Kup
  Krest := c₂.Krest × c₁.Krest
  rup := Rank.lex c₁.rup c₂.rup
  rrest := Rank.lex c₂.rrest c₁.rrest
  up a := (c₁.up a.1, c₂.up a.2)
  rest a := (c₂.rest a.2, c₁.rest a.1)
  takeBelow h := (c₁.joint f g c₂).up.settle h
  takeAbove := by
    rintro a now did a' ⟨f₁, d, e, ht, hp, rfl⟩
    have first : (order c₁ c₂).Falls (d = true) (size c₁ c₂ (f₁, a.2)) (size c₁ c₂ a) :=
      (order_falls (b.takeAbove ht) (Rank.Falls.same _ (c₂.up a.2, c₂.rest a.2) id)).mono Or.inl
    refine (((c₁.joint f g c₂).up.passes (Spec.passes_aside.mp hp)).trans first).mono ?_
    cases d <;> cases e <;> simp
  above_up := by
    rintro a now ws did a' ⟨f₁, d, e, ht, hp, -⟩
    exact Rank.le_trans (passes_below_up c₁ c₂ (Spec.passes_aside.mp hp))
      (Rank.lex_le (b.above_up ht) (fun _ => Rank.le_refl _ _))
  giveUp := by
    rintro a o _ ⟨a₁', h, rfl⟩
    exact (order_falls (b.giveUp h) (Rank.Falls.same _ (c₂.up a.2, c₂.rest a.2) id)).mono Or.inl
  giveUp_up := by
    rintro a x _ ⟨a₁', h, rfl⟩
    exact Rank.lex_lt_of_fst (b.giveUp_up h)
  giveDown := by
    rintro a o _ ⟨a₁', h, rfl⟩
    exact (c₁.joint f g c₂).giveDown a.2 (Fc.giveDown.mpr h)

end Aside

end Calm

/-! ## The translated side -/

/-- A step that refines a spec's step refines it under an equal wake and an
invariant that gives the spec's. -/
theorem StepRefines.congr {S A In : Type} {sm : SM S In}
    {take : A → U64 → List In → Bool → A → Prop} {room : A → Prop}
    {wake wake' : A → Option U64} {Inv Inv' : A → Prop} {R : S → A → Prop}
    (h : StepRefines sm take room wake Inv R) (hw : ∀ a, wake' a = wake a)
    (hi : ∀ a, Inv' a → Inv a) : StepRefines sm take room wake' Inv' R := by
  intro I B src O Rs hs now s a i b r inv ri
  obtain ⟨w, s', i', xs, a', b', e, gv, rs', tk, r', takes, wk⟩ :=
    h src O Rs hs now s a i b r (hi a inv) ri
  exact ⟨w, s', i', xs, a', b', e, gv, rs', tk, r', takes, fun ne => by rw [hw]; exact wk ne⟩

/-- A source that meets an outlet meets any outlet that allows its pulls. -/
theorem SourceRefines.weaken {S B T : Type} {src : Source S T} {O O' : Outlet B T}
    {R : S → B → Prop} (h : SourceRefines src O R)
    (hg : ∀ {b o b'}, O.give b o b' → O'.give b o b') : SourceRefines src O' R where
  next s b r := by
    obtain ⟨o, s', b', e, k, r'⟩ := h.next s b r
    exact ⟨o, s', b', e, hg k, r'⟩
  ready := h.ready

/-- A step that is another's on every call refines what the other does. -/
theorem StepRefines.of_eq {S A In : Type} {sm sm' : SM S In}
    {take : A → U64 → List In → Bool → A → Prop} {room : A → Prop}
    {wake : A → Option U64} {Inv : A → Prop} {R : S → A → Prop}
    (h : StepRefines sm take room wake Inv R)
    (he : ∀ {I : Type} (src : Source I In) (s : S) (now : Time) (i : I),
      sm'.step src s now i = sm.step src s now i) : StepRefines sm' take room wake Inv R := by
  intro I B src O Rs hs now s a i b r inv ri
  obtain ⟨w, s', i', rest⟩ := h src O Rs hs now s a i b r inv ri
  exact ⟨w, s', i', by rw [he]; exact rest⟩

/-- Binding a triple and giving it back is the computation. -/
theorem bind_ok_triple {α β γ : Type} (r : Result (α × β × γ)) :
    (do
      let (a, b, c) ← r
      ok (a, b, c)) = r := by
  have h : (fun x : α × β × γ => (match x with
      | (a, b, c) => ok (a, b, c) : Result (α × β × γ))) = pure := by
    funext ⟨a, b, c⟩
    rfl
  exact (congrArg (r >>= ·) h).trans (_root_.bind_pure r)

/-! ### A first step, then `rest` -/

section First

variable {F G Ad I I₀ T Bk SI Bs Af Ag K : Type}
  {smI : SM F I} {smB : SM F Bk} {rmB : Room F Bk} {wkF : Wake F}
  {srcT : Source (stack.Side F Ad) T} {hdT : Holds (stack.Side F Ad) T}
  {smT : SM G T} {rmT : Room G T} {wkG : Wake G}
  {srcB : Source (stack.Side G Ad) Bk} {hdB : Holds (stack.Side G Ad) Bk}
  {smO : SM F I₀} {src : Source SI I₀}
  {t : Talk Af Ag I T Bk} {takeRoom : Af → Prop} {If : Af → Prop} {Ig : Ag → Prop}
  {Rf : F → Af → Prop} {Rg : G → Ag → Prop}
  {take₀ : Af → U64 → List I₀ → Bool → Af → Prop} {room₀ : Af → Prop}
  {O : Outlet Bs I₀} {Rs : SI → Bs → Prop} {rank : Rank K} {μ : Af × Ag → K}

/-- A step of the first machine that is another of its steps, `take₀`, than
the talk's own, and then `rest`. Both return, the first machine takes `xs`
by `take₀`, and the talk's passes then run to rest. -/
theorem first_rest_spec (S : t.Sound If Ig)
    (H : TalkRefines smI smB rmB wkF srcT hdT smT rmT wkG srcB hdB t takeRoom If Ig Rf Rg)
    (E : t.Ends rank μ) (h₀ : StepRefines smO take₀ room₀ t.firstWake If Rf)
    (inv₀ : ∀ {a now xs d a'}, If a → take₀ a now xs d a' → If a')
    (hs : SourceRefines src O Rs) (now : Time)
    (i : SI) (b : Bs) (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hi : Rs i b) (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) (jf : If af) (jg : Ig ag) :
    ∃ w₁ m₁ w i' v₁' v₂' xs b' af' ag',
      smO.step src v₁.machine now i = ok (w₁, m₁, i') ∧
      stack.rest smB rmB wkF srcT hdT smT rmT wkG srcB hdB now w₁ { v₁ with machine := m₁ } v₂ =
        ok (w, v₁', v₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      (∃ a₁ d e, take₀ af now xs d a₁ ∧ t.Passes now (a₁, ag) e (af', ag') ∧
        decide (w = some now) = (d || e)) ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' ∧
      (room₀ af → O.holds b → xs ≠ []) ∧
      (w ≠ some now → w = earliest (t.firstWake af') (t.secondWake ag') ∧
        ¬ t.crosses now (af', ag') ∧ ¬ t.returns now (af', ag')) := by
  obtain ⟨w₁, m₁, i', xs, af₁, b', e₁, gv, hi', tk, rf₁, takes, wake₁⟩ :=
    h₀ src O Rs hs now v₁.machine af i b rf jf hi
  obtain ⟨w, v₁', v₂', af', ag', e, er, run, hd, rf', rg', wake⟩ :=
    rest_spec S H E now w₁ { v₁ with machine := m₁ } af₁ v₂ ag wake₁ rf₁ rg (inv₀ jf tk) jg
  exact ⟨w₁, m₁, w, i', v₁', v₂', xs, b', af', ag', e₁, er, gv, hi', ⟨af₁, _, e, tk, run, hd⟩,
    rf', rg', takes, wake⟩

end First

/-! ### A stack seen from its lower machine's other face -/

section AsideLayer

variable {L U Ad A₁ A₂ B X X' Uo W Y Y' D Xo Yo : Type}

/-- The instances of a stack seen from its lower machine's other face `lo`:
those of `Trunk` in `core/src/stack/fork.rs`. `l` is the face the upper
machine stands on. -/
def Layer.aside (l : Layer L B X Y D) (lo : Layer L B Xo Yo D) (u : Layer U X' Uo W Y')
    (ad : stack.Adapter Ad X X' Y' Y) : Layer (stack.fork.Trunk L U Ad) B Xo Yo D where
  below := stack.fork.Trunk.Insts.Fictionet_coreSMUp ad l.below l.up l.holdsUp l.above
    l.roomAbove l.wake u.below u.roomBelow u.down u.holdsDown u.wake
  above := stack.fork.Trunk.Insts.Fictionet_coreSMDown ad lo.above l.up l.holdsUp l.above
    l.roomAbove l.wake u.below u.roomBelow u.down u.holdsDown u.wake
  up := stack.fork.Trunk.Insts.Fictionet_coreSourceUp U Ad lo.up
  down := stack.fork.Trunk.Insts.Fictionet_coreSourceDown U Ad l.down
  roomBelow := stack.fork.Trunk.Insts.Fictionet_coreRoomUp U Ad l.roomBelow
  roomAbove := stack.fork.Trunk.Insts.Fictionet_coreRoomDown U Ad lo.roomAbove
  holdsUp := stack.fork.Trunk.Insts.Fictionet_coreHoldsUp U Ad lo.holdsUp
  holdsDown := stack.fork.Trunk.Insts.Fictionet_coreHoldsDown U Ad l.holdsDown
  wake := stack.fork.Trunk.Insts.Fictionet_coreWake ad l.holdsUp l.roomAbove l.wake u.roomBelow
    u.holdsDown u.wake

variable {l : Layer L B X Y D} {lo : Layer L B Xo Yo D} {u : Layer U X' Uo W Y'}
  {ad : stack.Adapter Ad X X' Y' Y}
  {Sp₁ : Spec A₁ B X Y D} {So : Spec A₁ B Xo Yo D} {Sp₂ : Spec A₂ X' Uo W Y'}
  {f : X → X'} {g : Y' → Y} {R₁ : L → A₁ → Prop} {R₂ : U → A₂ → Prop}

/-- Pulls of the lower machine's other face are pulls of the stack's. -/
theorem pulls_aside_up {m m' : L} {xs : List (stack.Up Xo)} (p : Pulls lo.up m xs m')
    (s : stack.Stack L U Ad) (hm : s.lower.machine = m) :
    Pulls (stack.fork.Trunk.Insts.Fictionet_coreSourceUp U Ad lo.up) s xs
      { s with lower := { s.lower with machine := m' } } := by
  induction p generalizing s with
  | nil => subst hm; exact Pulls.nil _
  | @cons m m₁ m₂ x xs e _ ih =>
    subst hm
    exact Pulls.cons (by simp [stack.fork.Trunk.Insts.Fictionet_coreSourceUp.next, e])
      (ih { s with lower := { s.lower with machine := m₁ } } rfl)

/-- What the stack gives up on the other face is what its lower machine
gives there. -/
theorem aside_up_refines (ho : SourceRefines lo.up So.up R₁) :
    SourceRefines (stack.fork.Trunk.Insts.Fictionet_coreSourceUp U Ad lo.up)
      (So.up.first (A₂ := A₂)) (stackR (Ad := Ad) R₁ R₂) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', a₁', e, k, r₁'⟩ := ho.next s.lower.machine a₁ r₁
    exact ⟨o, { s with lower := { s.lower with machine := m' } }, (a₁', a₂),
      by simp [stack.fork.Trunk.Insts.Fictionet_coreSourceUp.next, e], ⟨a₁', k, rfl⟩, r₁', r₂⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := ho.ready s.lower.machine a₁ r₁
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨m', e', p⟩ := k n hn
    exact ⟨{ s with lower := { s.lower with machine := m' } },
      by simp [stack.fork.Trunk.Insts.Fictionet_coreSourceUp.skip, e'], pulls_aside_up p s rfl⟩

/-- A stack on one face of a machine with two faces refines, from the other
face, the pair's spec seen from that face. With `stack_refines` this gives
both faces of the stack, over one relation. -/
theorem aside_refines (h₁ : Refines l Sp₁ R₁) (ho : Refines lo So R₁) (h₂ : Refines u Sp₂ R₂)
    (ha : AdapterRefines ad f g) (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (Lo : So.Laws)
    (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (Fc : Faces Sp₁ So) (J : Joint Sp₁ Sp₂ f g) :
    Refines (l.aside lo u ad) (Sp₁.aside Sp₂ f g So) (stackR R₁ R₂) where
  below := StepRefines.of_eq (step_below_spec h₁ h₂ ha L₁ L₂ P₁ P₂ J)
    (fun _ _ _ _ => bind_ok_triple _)
  above := by
    intro SI Bs src O Rs hs now s a i b r inv hi
    obtain ⟨w₁, m₁, w, i', v₁', v₂', xs, b', af', ag', e₁, er, k, hi',
        ⟨a₁, d, e', tk, run, hd⟩, q₁, q₂, takes, wake⟩ :=
      first_rest_spec (Spec.soundUp L₁ L₂ P₁ P₂) (talk_up_refines h₁ h₂ ha) J.up
        (StepRefines.congr (wake' := Sp₁.wake) (Inv' := Sp₁.Inv) ho.above Fc.wake
          (fun _ => Fc.inv.mp))
        (fun j tk => Fc.inv.mpr (Lo.inv_takeAbove (Fc.inv.mp j) tk)) hs now i b
        s.lower a.1 s.upper a.2 hi r.1 r.2 inv.1 inv.2.1
    refine ⟨w, { lower := v₁', upper := v₂' }, i', xs, (af', ag'), b', ?_, k, hi',
      ⟨a₁, d, e', tk, Spec.passes_aside.mpr run, hd⟩, ⟨q₁, q₂⟩, takes, fun ne => ?_⟩
    · simp [Layer.aside, stack.fork.Trunk.Insts.Fictionet_coreSMDown.step, stack.settle, e₁, er]
    · obtain ⟨ew, hc, hr⟩ := wake ne
      rw [ew]
      exact (Spec.wake_rest_up hc hr).symm
  up := aside_up_refines ho.up
  down := (down_refines (u := u) (ad := ad) h₁.down J).weaken
    (fun ⟨x, h, e⟩ => ⟨x, Fc.giveDown.mp h, e⟩)
  roomBelow := fun s a r => h₁.roomBelow s.lower.machine a.1 r.1
  roomAbove := fun s a r => ho.roomAbove s.lower.machine a.1 r.1
  holdsUp := fun s a r => ho.holdsUp s.lower.machine a.1 r.1
  holdsDown := fun s a r => by
    obtain ⟨x, e, k⟩ := h₁.holdsDown s.lower.machine a.1 r.1
    exact ⟨x, e, k.trans Fc.holdsDown⟩
  wake := wake_refines h₁ h₂ J

end AsideLayer

/-! ### The fork -/

section Fork

variable {L P Q Ad₁ Ad₂ A Ap Aq B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}

/-- The instances of the fork seen from above its second upper machine.
`l₁` and `l₂` are the lower machine's two faces. -/
def Layer.forkSecond (l₁ : Layer L B X₁ Y₁ D) (l₂ : Layer L B X₂ Y₂ D)
    (p : Layer P X₁' U₁ W₁ Y₁') (q : Layer Q X₂' U₂ W₂ Y₂')
    (ad₁ : stack.Adapter Ad₁ X₁ X₁' Y₁' Y₁) (ad₂ : stack.Adapter Ad₂ X₂ X₂' Y₂' Y₂) :
    Layer (stack.fork.Fork L P Q Ad₁ Ad₂) B U₂ W₂ D :=
  (l₁.aside l₂ p ad₁).stack q ad₂

/-- The instances of the fork seen from above its first upper machine. -/
def Layer.forkFirst (l₁ : Layer L B X₁ Y₁ D) (l₂ : Layer L B X₂ Y₂ D)
    (p : Layer P X₁' U₁ W₁ Y₁') (q : Layer Q X₂' U₂ W₂ Y₂')
    (ad₁ : stack.Adapter Ad₁ X₁ X₁' Y₁' Y₁) (ad₂ : stack.Adapter Ad₂ X₂ X₂' Y₂' Y₂) :
    Layer (stack.fork.Fork L P Q Ad₁ Ad₂) B U₁ W₁ D :=
  (l₁.aside l₂ p ad₁).aside (l₁.stack p ad₁) q ad₂

variable {l₁ : Layer L B X₁ Y₁ D} {l₂ : Layer L B X₂ Y₂ D}
  {p : Layer P X₁' U₁ W₁ Y₁'} {q : Layer Q X₂' U₂ W₂ Y₂'}
  {ad₁ : stack.Adapter Ad₁ X₁ X₁' Y₁' Y₁} {ad₂ : stack.Adapter Ad₂ X₂ X₂' Y₂' Y₂}
  {Sp₁ : Spec A B X₁ Y₁ D} {Sp₂ : Spec A B X₂ Y₂ D}
  {SpP : Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Spec Aq X₂' U₂ W₂ Y₂'}
  {f₁ : X₁ → X₁'} {g₁ : Y₁' → Y₁} {f₂ : X₂ → X₂'} {g₂ : Y₂' → Y₂}
  {R : L → A → Prop} {Rp : P → Ap → Prop} {Rq : Q → Aq → Prop}

/-- A fork's state against the three specs': each machine against its own. -/
abbrev forkR (R : L → A → Prop) (Rp : P → Ap → Prop) (Rq : Q → Aq → Prop) :
    stack.fork.Fork L P Q Ad₁ Ad₂ → (A × Ap) × Aq → Prop :=
  stackR (stackR R Rp) Rq

/-- Composition for a fork. The lower machine refines a spec on each of its
two faces, over one relation, and the two specs are faces of one machine.
Each upper machine refines its spec, and each adapter is its two functions.
Then, for any joint rank of the lower machine with the first upper, and any
joint rank of that pair with the second upper, the fork refines its spec on
both of its faces, over one relation. So the fork is a machine with two
faces like its lower machine (`Spec.fork_faces`). -/
theorem fork_refines (h₁ : Refines l₁ Sp₁ R) (h₂ : Refines l₂ Sp₂ R)
    (hp : Refines p SpP Rp) (hq : Refines q SpQ Rq)
    (ha₁ : AdapterRefines ad₁ f₁ g₁) (ha₂ : AdapterRefines ad₂ f₂ g₂)
    (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (LP : SpP.Laws) (LQ : SpQ.Laws)
    (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (PP : SpP.Progress) (PQ : SpQ.Progress)
    (Fc : Faces Sp₁ Sp₂)
    (fitUp₁ : ∀ tr, Sp₁.GuaranteesUp tr → SpP.AssumesBelow (tr.map f₁))
    (fitDown₁ : ∀ tr, SpP.GuaranteesDown tr → Sp₁.AssumesAbove (tr.map g₁))
    (J₁ : Joint Sp₁ SpP f₁ g₁) (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) :
    Refines (l₁.forkFirst l₂ p q ad₁ ad₂) (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂) (forkR R Rp Rq) ∧
    Refines (l₁.forkSecond l₂ p q ad₁ ad₂) (Spec.forkSecond J₂) (forkR R Rp Rq) := by
  have trunk₂ : Refines (l₁.aside l₂ p ad₁) (Sp₁.aside SpP f₁ g₁ Sp₂) (stackR R Rp) :=
    aside_refines h₁ h₂ hp ha₁ L₁ LP L₂ P₁ PP Fc J₁
  have trunk₁ : Refines (l₁.stack p ad₁) (Spec.stack J₁) (stackR R Rp) :=
    stack_refines h₁ hp ha₁ L₁ LP P₁ PP J₁
  have laws₂ : (Sp₁.aside SpP f₁ g₁ Sp₂).Laws := Spec.aside_laws L₁ LP L₂ Fc fitUp₁ fitDown₁
  have progress₂ : (Sp₁.aside SpP f₁ g₁ Sp₂).Progress := Spec.aside_progress P₁ PP P₂ Fc
  exact ⟨aside_refines trunk₂ trunk₁ hq ha₂ laws₂ LQ (Spec.stack_laws L₁ LP fitUp₁ fitDown₁ J₁)
      progress₂ PQ (Spec.aside_faces L₁ LP Fc fitUp₁ fitDown₁ PP J₁).symm J₂,
    stack_refines trunk₂ hq ha₂ laws₂ LQ progress₂ PQ J₂⟩

/-- Composition for a fork of calm machines: both joint ranks come from
`Calm`, when the lower machine's rank is also a rank for its second face. -/
theorem fork_refines_calm (h₁ : Refines l₁ Sp₁ R) (h₂ : Refines l₂ Sp₂ R)
    (hp : Refines p SpP Rp) (hq : Refines q SpQ Rq)
    (ha₁ : AdapterRefines ad₁ f₁ g₁) (ha₂ : AdapterRefines ad₂ f₂ g₂)
    (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (LP : SpP.Laws) (LQ : SpQ.Laws)
    (P₁ : Sp₁.Progress) (P₂ : Sp₂.Progress) (PP : SpP.Progress) (PQ : SpQ.Progress)
    (Fc : Faces Sp₁ Sp₂)
    (fitUp₁ : ∀ tr, Sp₁.GuaranteesUp tr → SpP.AssumesBelow (tr.map f₁))
    (fitDown₁ : ∀ tr, SpP.GuaranteesDown tr → Sp₁.AssumesAbove (tr.map g₁))
    (c₁ : Calm Sp₁) (cP : Calm SpP) (cQ : Calm SpQ) (b : c₁.Beside Sp₂) :
    Refines (l₁.forkFirst l₂ p q ad₁ ad₂)
        (Spec.forkFirst (c₁.joint f₁ g₁ cP) Sp₂ SpQ f₂ g₂) (forkR R Rp Rq) ∧
      Refines (l₁.forkSecond l₂ p q ad₁ ad₂)
        (Spec.forkSecond ((c₁.aside f₁ g₁ cP b Fc).joint f₂ g₂ cQ)) (forkR R Rp Rq) :=
  fork_refines h₁ h₂ hp hq ha₁ ha₂ L₁ L₂ LP LQ P₁ P₂ PP PQ Fc fitUp₁ fitDown₁
    (c₁.joint f₁ g₁ cP) ((c₁.aside f₁ g₁ cP b Fc).joint f₂ g₂ cQ)

/-- Builds the three machines and joins them. Refuses when any is refused. -/
def forkNew {Cfg₀ Cfg₁ Cfg₂ : Type} (new₀ : Cfg₀ → Result (Option L))
    (new₁ : Cfg₁ → Result (Option P)) (new₂ : Cfg₂ → Result (Option Q))
    (toFirst : Ad₁) (toSecond : Ad₂) (cfg : (Cfg₀ × Cfg₁) × Cfg₂) :
    Result (Option (stack.fork.Fork L P Q Ad₁ Ad₂)) := do
  let lower ← new₀ cfg.1.1
  let first ← new₁ cfg.1.2
  let second ← new₂ cfg.2
  match lower, first, second with
  | some lower, some first, some second => do
    let s ← stack.fork.Fork.with_adapters lower first second toFirst toSecond
    ok (some s)
  | _, _, _ => ok none

/-- Three machines that start in their specs start, joined, in the fork's,
on both of its faces. The fork is refused only when one of its machines
is. -/
theorem fork_starts {Cfg₀ Cfg₁ Cfg₂ : Type} {new₀ : Cfg₀ → Result (Option L)}
    {new₁ : Cfg₁ → Result (Option P)} {new₂ : Cfg₂ → Result (Option Q)}
    {Sp₁ : Cfg₀ → Spec A B X₁ Y₁ D} {Sp₂ : Cfg₀ → Spec A B X₂ Y₂ D}
    {SpP : Cfg₁ → Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Cfg₂ → Spec Aq X₂' U₂ W₂ Y₂'}
    {V₀ : Cfg₀ → Prop} {V₁ : Cfg₁ → Prop} {V₂ : Cfg₂ → Prop}
    (h₀ : Starts new₀ Sp₁ R V₀) (hp : Starts new₁ SpP Rp V₁) (hq : Starts new₂ SpQ Rq V₂)
    (toFirst : Ad₁) (toSecond : Ad₂)
    (J₁ : ∀ cfg : (Cfg₀ × Cfg₁) × Cfg₂, Joint (Sp₁ cfg.1.1) (SpP cfg.1.2) f₁ g₁)
    (J₂ : ∀ cfg : (Cfg₀ × Cfg₁) × Cfg₂,
      Joint ((Sp₁ cfg.1.1).aside (SpP cfg.1.2) f₁ g₁ (Sp₂ cfg.1.1)) (SpQ cfg.2) f₂ g₂) :
    Starts (forkNew new₀ new₁ new₂ toFirst toSecond)
        (fun cfg => Spec.forkFirst (J₁ cfg) (Sp₂ cfg.1.1) (SpQ cfg.2) f₂ g₂)
        (forkR (Ad₁ := Ad₁) (Ad₂ := Ad₂) R Rp Rq) (fun cfg => (V₀ cfg.1.1 ∧ V₁ cfg.1.2) ∧ V₂ cfg.2) ∧
      Starts (forkNew new₀ new₁ new₂ toFirst toSecond) (fun cfg => Spec.forkSecond (J₂ cfg))
        (forkR (Ad₁ := Ad₁) (Ad₂ := Ad₂) R Rp Rq) (fun cfg => (V₀ cfg.1.1 ∧ V₁ cfg.1.2) ∧ V₂ cfg.2) := by
  have both : ∀ cfg : (Cfg₀ × Cfg₁) × Cfg₂, ∃ result,
      forkNew new₀ new₁ new₂ toFirst toSecond cfg = ok result ∧ match result with
        | some s => ∃ a : (A × Ap) × Aq, ((Sp₁ cfg.1.1).init a.1.1 ∧ (SpP cfg.1.2).init a.1.2) ∧
            (SpQ cfg.2).init a.2 ∧ forkR (Ad₁ := Ad₁) (Ad₂ := Ad₂) R Rp Rq s a
        | none => ¬ ((V₀ cfg.1.1 ∧ V₁ cfg.1.2) ∧ V₂ cfg.2) := by
    intro cfg
    obtain ⟨r₀, e₀, s₀⟩ := h₀ cfg.1.1
    obtain ⟨r₁, e₁, s₁⟩ := hp cfg.1.2
    obtain ⟨r₂, e₂, s₂⟩ := hq cfg.2
    cases r₀ with
    | none =>
      exact ⟨none, by cases r₁ <;> cases r₂ <;> simp [forkNew, e₀, e₁, e₂], fun v => s₀ v.1.1⟩
    | some lower =>
      cases r₁ with
      | none => exact ⟨none, by cases r₂ <;> simp [forkNew, e₀, e₁, e₂], fun v => s₁ v.1.2⟩
      | some first =>
        cases r₂ with
        | none => exact ⟨none, by simp [forkNew, e₀, e₁, e₂], fun v => s₂ v.2⟩
        | some second =>
          obtain ⟨a₀, i₀, q₀⟩ := s₀
          obtain ⟨a₁, i₁, q₁⟩ := s₁
          obtain ⟨a₂, i₂, q₂⟩ := s₂
          obtain ⟨t, et, hl, hu⟩ := with_adapter_spec lower first toFirst
          obtain ⟨s, es, hl', hu'⟩ := with_adapter_spec t second toSecond
          refine ⟨some s, by simp [forkNew, e₀, e₁, e₂, stack.fork.Fork.with_adapters, et, es],
            ((a₀, a₁), a₂), ⟨i₀, i₁⟩, i₂, ?_⟩
          show (R s.lower.machine.lower.machine a₀ ∧ Rp s.lower.machine.upper.machine a₁) ∧
            Rq s.upper.machine a₂
          rw [hl', hu', hl, hu]
          exact ⟨⟨q₀, q₁⟩, q₂⟩
  refine ⟨fun cfg => ?_, fun cfg => ?_⟩
  · obtain ⟨result, e, k⟩ := both cfg
    refine ⟨result, e, ?_⟩
    cases result with
    | none => exact k
    | some s =>
      obtain ⟨a, i, iq, r⟩ := k
      exact ⟨a, ⟨i, iq⟩, r⟩
  · obtain ⟨result, e, k⟩ := both cfg
    refine ⟨result, e, ?_⟩
    cases result with
    | none => exact k
    | some s =>
      obtain ⟨a, i, iq, r⟩ := k
      exact ⟨a, ⟨i, iq⟩, r⟩

end Fork

/-! ### The `Fork` struct

`Layer.forkFirst` and `Layer.forkSecond` are built from the instances of
`Stack` and `Trunk`. The functions of `Fork` in `core/src/stack/fork.rs` are
those layers' functions, call for call. -/

section Struct

variable {L P Q Ad₁ Ad₂ B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}
  (l₁ : Layer L B X₁ Y₁ D) (l₂ : Layer L B X₂ Y₂ D)
  (p : Layer P X₁' U₁ W₁ Y₁') (q : Layer Q X₂' U₂ W₂ Y₂')
  (ad₁ : stack.Adapter Ad₁ X₁ X₁' Y₁' Y₁) (ad₂ : stack.Adapter Ad₂ X₂ X₂' Y₂' Y₂)

/-- `step_first` is the first face's step from above. -/
theorem fork_step_first {S : Type} (src : Source S (stack.Down W₁))
    (s : stack.fork.Fork L P Q Ad₁ Ad₂) (now : Time) (i : S) :
    stack.fork.Fork.step_first ad₁ ad₂ l₁.up l₁.holdsUp l₁.above l₁.roomAbove l₂.up l₂.holdsUp
        l₂.above l₂.roomAbove l₁.wake p.below p.roomBelow p.down p.holdsDown p.wake q.below
        q.roomBelow q.down q.holdsDown q.wake src p.above s now i =
      (l₁.forkFirst l₂ p q ad₁ ad₂).above.step src s now i := by
  simp only [stack.fork.Fork.step_first, Layer.forkFirst, Layer.aside, Layer.stack,
    stack.fork.Trunk.Insts.Fictionet_coreSMDown, stack.fork.Trunk.Insts.Fictionet_coreSMDown.step,
    stack.Stack.Insts.Fictionet_coreSMDown, stack.settle, Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)
  obtain ⟨ahead, t, i'⟩ := v
  suffices h : ∀ r : Result (Option Time × stack.Side (stack.fork.Trunk L P Ad₁) Ad₂ ×
      stack.Side Q Ad₂),
      (do
        let (o, s2, s3) ← r
        ok (o, ({ lower := s2, upper := s3 } : stack.fork.Fork L P Q Ad₁ Ad₂), i')) =
      (do
        let (o, inputs1, s, s1) ← (do
          let (o, first1, second1) ← r
          ok (o, i', first1, second1))
        ok (o, ({ lower := s, upper := s1 } : stack.fork.Fork L P Q Ad₁ Ad₂), inputs1)) from h _
  intro r
  simp only [Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind r) (funext fun v => ?_)
  obtain ⟨o, f₁, s₁⟩ := v
  simp

/-- `step_second` is the second face's step from above. -/
theorem fork_step_second {S : Type} (src : Source S (stack.Down W₂))
    (s : stack.fork.Fork L P Q Ad₁ Ad₂) (now : Time) (i : S) :
    stack.fork.Fork.step_second ad₁ ad₂ l₁.up l₁.holdsUp l₁.above l₁.roomAbove l₂.up l₂.holdsUp
        l₂.above l₂.roomAbove l₁.wake p.below p.roomBelow p.down p.holdsDown p.wake q.below
        q.roomBelow q.down q.holdsDown q.wake src q.above s now i =
      (l₁.forkSecond l₂ p q ad₁ ad₂).above.step src s now i :=
  bind_ok_triple _

/-- `next_first` is a pull of what the first face gives up. -/
theorem fork_next_first (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    stack.fork.Fork.next_first (A := Ad₁) (C := Ad₂) (Q := Q) (L := L) p.up s =
      (l₁.forkFirst l₂ p q ad₁ ad₂).up.next s := by
  simp only [stack.fork.Fork.next_first, Layer.forkFirst, Layer.aside, Layer.stack,
    stack.fork.Trunk.Insts.Fictionet_coreSourceUp.next,
    stack.Stack.Insts.Fictionet_coreSourceUp.next, stack.fork.Trunk.Insts.Fictionet_coreSourceUp,
    stack.Stack.Insts.Fictionet_coreSourceUp, Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)
  obtain ⟨o, t⟩ := v
  simp

/-- `next_second` is a pull of what the second face gives up. -/
theorem fork_next_second (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    stack.fork.Fork.next_second (A := Ad₁) (C := Ad₂) (P := P) (L := L) q.up s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).up.next s :=
  rfl

/-- The fork's step from below is the step from below of both faces. -/
theorem fork_step_below {S : Type} (src : Source S (stack.Up B))
    (s : stack.fork.Fork L P Q Ad₁ Ad₂) (now : Time) (i : S) :
    (stack.fork.Fork.Insts.Fictionet_coreSMUp ad₁ ad₂ l₁.below l₁.up l₁.holdsUp l₁.above
        l₁.roomAbove l₂.up l₂.holdsUp l₂.above l₂.roomAbove l₁.wake p.below p.roomBelow p.down
        p.holdsDown p.wake q.below q.roomBelow q.down q.holdsDown q.wake).step src s now i =
      (l₁.forkSecond l₂ p q ad₁ ad₂).below.step src s now i :=
  bind_ok_triple _

/-- The fork's wake is the wake of both faces. -/
theorem fork_wake (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    (stack.fork.Fork.Insts.Fictionet_coreWake ad₁ ad₂ l₁.holdsUp l₁.roomAbove l₂.holdsUp
        l₂.roomAbove l₁.wake p.roomBelow p.holdsDown p.wake q.roomBelow q.holdsDown q.wake).wake
        s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).wake.wake s :=
  rfl

/-- The fork's room below is the lower machine's. -/
theorem fork_room_below (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    (stack.fork.Fork.Insts.Fictionet_coreRoomUp P Q Ad₁ Ad₂ l₁.roomBelow).room s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).roomBelow.room s :=
  rfl

/-- What the fork holds to give down is what the lower machine holds. -/
theorem fork_holds_down (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    (stack.fork.Fork.Insts.Fictionet_coreHoldsDown P Q Ad₁ Ad₂ l₁.holdsDown).holds s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).holdsDown.holds s :=
  rfl

/-- A pull of what the fork gives down is a pull of the lower machine's. -/
theorem fork_next_down (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    (stack.fork.Fork.Insts.Fictionet_coreSourceDown P Q Ad₁ Ad₂ l₁.down).next s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).down.next s := by
  simp only [stack.fork.Fork.Insts.Fictionet_coreSourceDown.next, Layer.forkSecond, Layer.aside,
    Layer.stack, stack.fork.Trunk.Insts.Fictionet_coreSourceDown.next,
    stack.Stack.Insts.Fictionet_coreSourceDown.next,
    stack.fork.Trunk.Insts.Fictionet_coreSourceDown, stack.Stack.Insts.Fictionet_coreSourceDown,
    Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)
  obtain ⟨o, t⟩ := v
  simp

/-- What the fork shows ready to give down is what the lower machine shows. -/
theorem fork_ready_down (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    (stack.fork.Fork.Insts.Fictionet_coreSourceDown P Q Ad₁ Ad₂ l₁.down).ready s =
      (l₁.forkSecond l₂ p q ad₁ ad₂).down.ready s :=
  rfl

/-- A skip of what the fork gives down is a skip of the lower machine's. -/
theorem fork_skip_down (s : stack.fork.Fork L P Q Ad₁ Ad₂) (n : Usize) :
    (stack.fork.Fork.Insts.Fictionet_coreSourceDown P Q Ad₁ Ad₂ l₁.down).skip s n =
      (l₁.forkSecond l₂ p q ad₁ ad₂).down.skip s n := by
  simp only [stack.fork.Fork.Insts.Fictionet_coreSourceDown.skip, Layer.forkSecond, Layer.aside,
    Layer.stack, stack.fork.Trunk.Insts.Fictionet_coreSourceDown.skip,
    stack.Stack.Insts.Fictionet_coreSourceDown.skip,
    stack.fork.Trunk.Insts.Fictionet_coreSourceDown, stack.Stack.Insts.Fictionet_coreSourceDown,
    Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind _) (funext fun t => ?_)
  simp

/-- The fork's three machines. -/
theorem fork_base_spec (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    stack.fork.Fork.base s = ok s.lower.machine.lower.machine :=
  rfl

theorem fork_first_spec (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    stack.fork.Fork.first s = ok s.lower.machine.upper.machine :=
  rfl

theorem fork_second_spec (s : stack.fork.Fork L P Q Ad₁ Ad₂) :
    stack.fork.Fork.second s = ok s.upper.machine :=
  rfl

end Struct

/-! ## Runs on both faces -/

/-- The states a machine with two faces reaches by moves on either face. -/
inductive Reach₂ {S B X Y Xo Yo D : Type} (m : Layer S B X Y D) (mo : Layer S B Xo Yo D) :
    S → S → Prop
  | start (s : S) : Reach₂ m mo s s
  | first {s s₁ s₂ : S} : Reach₂ m mo s s₁ → Reach m s₁ s₂ → Reach₂ m mo s s₂
  | second {s s₁ s₂ : S} : Reach₂ m mo s s₁ → Reach mo s₁ s₂ → Reach₂ m mo s s₂

/-- Every state a machine that refines two faces reaches, by any moves on
either face in any order, is related to a spec state in which the
invariant holds. -/
theorem Faces.reach {S A B X Y Xo Yo D : Type} {m : Layer S B X Y D} {mo : Layer S B Xo Yo D}
    {Sp : Spec A B X Y D} {So : Spec A B Xo Yo D} {R : S → A → Prop} (Fc : Faces Sp So)
    (h : Refines m Sp R) (ho : Refines mo So R) (L : Sp.Laws) (Lo : So.Laws) {s s' : S} {a : A}
    (r : R s a) (inv : Sp.Inv a) (run : Reach₂ m mo s s') : ∃ a', R s' a' ∧ Sp.Inv a' := by
  induction run with
  | start => exact ⟨a, r, inv⟩
  | first _ step ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    exact h.reach L r₁ i₁ step
  | second _ step ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨a₂, r₂, i₂⟩ := ho.reach Lo r₁ (Fc.inv.mp i₁) step
    exact ⟨a₂, r₂, Fc.inv.mpr i₂⟩

#print axioms fork_refines
#print axioms Spec.fork_faces
#print axioms Spec.forkFirst_progress
#print axioms Spec.forkSecond_progress
#print axioms Faces.reach
#print axioms Spec.stack_faces
#print axioms fork_refines_calm
#print axioms fork_starts
#print axioms fork_step_first
#print axioms fork_step_second

end Machines
