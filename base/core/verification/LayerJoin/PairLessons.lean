module
public import LayerJoin.Pair
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerHoldsEither_release
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLearns_learned
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held_refused
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_refused
@[expose] public section

/-! # The lessons of a join with a pair above

A join whose upper layer is a `Pair` of two transports reads the pair's
lesson (`Pair::learned`: the first transport's, else the second's) and
answers refusals and held units through the layer they name. The pair's
part of `JoinLessons` (`learned`, `held`, `compat`) follows from each
transport's lesson being *quiet*: `learned` answers a lesson read off the
state and moves the state by a function `g` that every call a join makes
of a held or refused unit commutes with, keeping the transport's relation
and its lesson (`LearnsQuiet`). A quiet layer gives the upper part of a
join's lessons by itself (`LearnsQuiet.upper`), a pair of quiet layers is
quiet (`LearnsQuiet.pair`), and `JoinLessons.of_upper` adds the lower
layer's `told` and `release`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Quiet

variable {U Ab Ab' Ur Ur' Rq' Rq N KU Lesson H : Type}

/-- **A quiet lesson.** `learned` answers `lesson u` and leaves `g u`; the
relation, the held unit, the answer to a held unit's refusal, the release of
a held unit and the answer to a refusal from above all commute with `g`;
those calls keep the lesson; and every lesson read from a related state is
valid. -/
structure LearnsQuiet (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (learns : layer.Learns U Lesson) (I : U → H → Prop) (valid : Lesson → Prop)
    (lesson : U → Option Lesson) (g : U → U) : Prop where
  learned : ∀ u, learns.learned u = ok (lesson u, g u)
  keeps : ∀ {u h}, I u h → I (g u) h
  valid_of : ∀ {u h x}, I u h → lesson u = some x → valid x
  held : ∀ u, up.held (g u) = up.held u
  held_refused : ∀ u w, up.held_refused (g u) w = up.held_refused u w
  release : ∀ {u now k r}, up.HoldsInst.release u now k = ok r →
    up.HoldsInst.release (g u) now k = ok (g r) ∧ lesson r = lesson u
  refused : ∀ {u now why r}, up.refused u now why = ok r →
    up.refused (g u) now why = ok (g r) ∧ lesson r = lesson u

variable {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {learns : layer.Learns U Lesson}
  {I : U → H → Prop} {valid : Lesson → Prop} {lesson : U → Option Lesson} {g : U → U}

/-- A quiet layer keeps `HeldOn` across `learned`. -/
theorem LearnsQuiet.heldOn {Bl Rd Rf Q A : Type}
    {up : layer.Takes U Bl Ab Rf Ur Rq Rd N KU}
    {I : U → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {backU : Ur → Ab → Prop}
    (q : LearnsQuiet up learns I valid lesson g) {u h now}
    (held : HeldOn up backU I u h now) : HeldOn up backU I (g u) h now where
  drop := by
    obtain ⟨s', rel, i⟩ := held.drop
    exact ⟨g s', (q.release rel).1, q.keeps i⟩
  held := by
    obtain ⟨o, eo, ko⟩ := held.held
    refine ⟨o, by rw [q.held]; exact eo, fun x hx => ?_⟩
    obtain ⟨⟨s', rel, i⟩, refuse⟩ := ko x hx
    refine ⟨⟨g s', (q.release rel).1, q.keeps i⟩, fun why hb => ?_⟩
    obtain ⟨k, ek, s'', rel', i'⟩ := refuse why hb
    exact ⟨k, by rw [q.held_refused]; exact ek, g s'', (q.release rel').1, q.keeps i'⟩

/-- **The upper part of a join's lessons from a quiet layer**: `learned`
keeps the relation and reads a valid lesson; it keeps `HeldOn`; and a
refusal answered before it is answered after it. -/
theorem LearnsQuiet.upper {Bl Rd Rf Q A : Type}
    {up : layer.Takes U Bl Ab Rf Ur Rq Rd N KU}
    {I : U → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {backU : Ur → Ab → Prop}
    {okT : U64 → Prop} (q : LearnsQuiet up learns I valid lesson g) :
    (∀ {u h}, I u h → ∃ o u', learns.learned u = ok (o, u') ∧ I u' h ∧
      ∀ x, o = some x → valid x) ∧
    (∀ {u h now}, okT now → HeldOn up backU I u h now →
      ∃ o u', learns.learned u = ok (o, u') ∧ HeldOn up backU I u' h now ∧
        ∀ x, o = some x → valid x) ∧
    (∀ {u u' v o h now why}, okT now → learns.learned u = ok (o, u') →
      up.refused u now why = ok v → I v h → ∃ v', up.refused u' now why = ok v' ∧ I v' h) := by
  refine ⟨fun {u h} i => ⟨lesson u, g u, q.learned u, q.keeps i, fun x hx => q.valid_of i hx⟩,
    fun {u h now} _ held => ?_, fun {u u' v o h now why} _ learned answer i => ?_⟩
  · obtain ⟨s', rel, i⟩ := held.drop
    refine ⟨lesson u, g u, q.learned u, q.heldOn held, fun x hx => ?_⟩
    exact q.valid_of i (by rw [(q.release rel).2]; exact hx)
  · rw [q.learned u] at learned
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective learned)
    exact ⟨g v, (q.refused answer).1, q.keeps i⟩

end Quiet

section PairQuiet

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB Lesson : Type}
variable {num : layer.Routed Bl}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {learnsA : layer.Learns A Lesson} {learnsB : layer.Learns B Lesson}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
  {valid : Lesson → Prop} {lessonA : A → Option Lesson} {lessonB : B → Option Lesson}
  {gA : A → A} {gB : B → B}

/-- The pair's lesson instance: the first layer's lesson, else the second's. -/
abbrev pairLearns (num : layer.Routed Bl) (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB)
    (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA) (learnsB : layer.Learns B Lesson)
    (learnsA : layer.Learns A Lesson) :=
  layer.Pair.Insts.Fictionet_coreLayerLearns lb lb.LayerInst la num learnsB learnsA

/-- The pair's lesson: the first layer's, else the second's. -/
def pairLesson (lessonA : A → Option Lesson) (lessonB : B → Option Lesson)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) : Option Lesson :=
  match lessonA s.first with
  | none => lessonB s.second
  | some x => some x

/-- What the pair's `learned` leaves: the first layer moved by its lesson
read, and the second too when the first had no lesson. -/
def pairMove (lessonA : A → Option Lesson) (gA : A → A) (gB : B → B)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) :
    layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂ :=
  match lessonA s.first with
  | none => { s with first := gA s.first, second := gB s.second }
  | some _ => { s with first := gA s.first }

/-- **A pair of quiet layers is quiet**, for the pair's relation. -/
theorem LearnsQuiet.pair (qA : LearnsQuiet la learnsA IA valid lessonA gA)
    (qB : LearnsQuiet lb learnsB IB valid lessonB gB) :
    LearnsQuiet (pairT num lb la) (pairLearns num lb la learnsB learnsA) (PairInv num IA IB) valid
      (pairLesson lessonA lessonB) (pairMove lessonA gA gB) where
  learned s := by
    simp only [layer.Pair.Insts.Fictionet_coreLayerLearns.learned, qA.learned, qB.learned, bind_ok,
      pairLesson, pairMove]
    cases lessonA s.first <;> rfl
  keeps := by
    intro s H ⟨h₁, h₂, i₁, i₂, mg⟩
    unfold pairMove
    cases lessonA s.first with
    | none => exact ⟨h₁, h₂, qA.keeps i₁, qB.keeps i₂, mg⟩
    | some _ => exact ⟨h₁, h₂, qA.keeps i₁, i₂, mg⟩
  valid_of := by
    intro s H x ⟨h₁, h₂, i₁, i₂, _⟩ hx
    unfold pairLesson at hx
    cases e : lessonA s.first with
    | none => rw [e] at hx; exact qB.valid_of i₂ hx
    | some y => rw [e] at hx; cases hx; exact qA.valid_of i₁ e
  held s := by
    unfold pairMove
    cases lessonA s.first <;> cases ht : s.holder <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held,
        ht, qA.held, qB.held]
  held_refused s w := by
    unfold pairMove
    cases lessonA s.first <;> cases w <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused,
        qA.held_refused, qB.held_refused]
  release := by
    intro s now k r rel
    cases ht : s.holder with
    | First =>
      simp only [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht] at rel
      obtain ⟨kept, ek, rel⟩ := Library.bind_ok_inv rel
      obtain ⟨t, et, hr⟩ := Library.bind_ok_inv rel
      obtain rfl := Library.ok_inj hr
      obtain ⟨et', same⟩ := qA.release et
      unfold pairMove pairLesson
      simp only [same]
      cases lessonA s.first <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, ek, et']
    | Second =>
      simp only [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht] at rel
      obtain ⟨kept, ek, rel⟩ := Library.bind_ok_inv rel
      obtain ⟨t, et, hr⟩ := Library.bind_ok_inv rel
      obtain rfl := Library.ok_inj hr
      obtain ⟨et', same⟩ := qB.release et
      unfold pairMove pairLesson
      cases lessonA s.first with
      | none => simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, ek, et', same]
      | some _ => simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, ek, et]
  refused := by
    intro s now why r ans
    cases why with
    | First w =>
      simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused] at ans
      obtain ⟨t, et, hr⟩ := Library.bind_ok_inv ans
      obtain rfl := Library.ok_inj hr
      obtain ⟨et', same⟩ := qA.refused et
      unfold pairMove pairLesson
      simp only [same]
      cases lessonA s.first <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, et']
    | Second w =>
      simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused] at ans
      obtain ⟨t, et, hr⟩ := Library.bind_ok_inv ans
      obtain rfl := Library.ok_inj hr
      obtain ⟨et', same⟩ := qB.refused et
      unfold pairMove pairLesson
      cases lessonA s.first with
      | none => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, et', same]
      | some _ => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, et]

end PairQuiet

section Join

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU Lesson : Type}
variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop} {okT : U64 → Prop}
  {valid : Lesson → Prop} {lesson : U → Option Lesson} {g : U → U}

/-- **The lessons of a join with a quiet upper layer**: the upper part from
`LearnsQuiet.upper`, the lower layer's `told` and `release` as given. -/
theorem JoinLessons.of_quiet (q : LearnsQuiet up learns I₂ valid lesson g)
    (told : ∀ {l h now x}, okT now → I₁ l h → valid x →
      ∃ l', tells.told l now x = ok l' ∧ I₁ l' h)
    (release : ∀ {l l' h h' now x k}, okT now → HeldOn lo backM I₁ l h now →
      lo.HoldsInst.release l now k = ok l' → I₁ l' h' → valid x →
      ∃ l₁ l₂, tells.told l now x = ok l₁ ∧ lo.HoldsInst.release l₁ now k = ok l₂ ∧ I₁ l₂ h') :
    JoinLessons lo up tells learns I₁ I₂ backM backU okT valid :=
  have u := q.upper (backU := backU) (okT := okT)
  { learned := u.1
    told := told
    release := release
    held := u.2.1
    compat := u.2.2 }

end Join

end Calls
end Machines

#print axioms Machines.Calls.LearnsQuiet.heldOn
#print axioms Machines.Calls.LearnsQuiet.upper
#print axioms Machines.Calls.LearnsQuiet.pair
#print axioms Machines.Calls.JoinLessons.of_quiet
