import LayerJoin.PairLessons
import LayerJoin.FromBelow
import LayerOnTime

/-! # Generic parts of the whole-stack joins

Facts about any join, used to assemble the four-layer joins of the stack:

* `fromBelow_of_linked`: what a layer took from below is what the layer below
  it handed up (`Linked`), so a fact of every record the layer below handed up
  is one of every record the layer above took.
* `joinCalls_of_want`: the retries of a join whose upper layer keeps the
  default `deferred_for` and `lower_progress`.
* `LearnsQuiet.within`: a quiet lesson stays quiet within the calls at `T`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackJoinParts

section Linked

variable {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N : Type}

/-- **What a layer took from below the layer below handed up.** A fact of
every record the layer below handed up is one of every record the layer
above took or was offered from below. -/
theorem fromBelow_of_linked {P : Ab → Prop} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (lk : Linked h₁ h₂)
    (hand : ∀ x, Ev.up (.record x) ∈ h₁ → P x) : FromBelow P h₂ := by
  have up : ∀ b, Took.record b ∈ came h₂ → P b := by
    intro b hb
    have hu : (Told.record b : Told Ab A N) ∈ ups h₁ := by
      rw [lk.up]
      exact List.mem_map.mpr ⟨_, hb, rfl⟩
    obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp hu
    cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at ee
    subst ee
    exact hand b he
  intro e he
  cases e with
  | below b => exact up b (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
  | offered b => exact up b (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
  | _ => trivial

end Linked

section Calls

/-- **The retries of a join whose upper layer keeps the defaults**: the lower
layer's `want_retry` as given, the upper layer's `deferred_for` its
`deferred` and its `lower_progress` nothing. -/
theorem joinCalls_of_want {L U Rq Rd N Rq' H : Type}
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N} {inv : U → H → Prop}
    (want : ∀ {l l' now q w}, lower.want l now q = ok l' → lower.wake l' = ok w →
      ∃ r, lower.want_retry l now q = ok (r, l'))
    (defer : ∀ u now r, upper.deferred_for u now r = layer.Layer.deferred_for.default upper u now r)
    (progress : ∀ u, upper.lower_progress u = layer.Layer.lower_progress.default Rq' Rq N u) :
    JoinCalls lower upper inv where
  want := want
  defer := fun {u u' h now} e i r => ⟨u', by simp [defer, layer.Layer.deferred_for.default, e], i⟩
  progress := fun {u h} i => ⟨u, by simp [progress, layer.Layer.lower_progress.default], i⟩

end Calls

section Within

variable {U Ab Ab' Ur Ur' Rq' Rq N KU Lesson E B Up W D : Type}
  {Bl Rd Rf Q A : Type}

/-- **A quiet lesson stays quiet within the calls at `T`**, for a relation
the lesson's clearing keeps on every log. -/
theorem LearnsQuiet.within {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {learns : layer.Learns U Lesson} {valid : Lesson → Prop} {lesson : U → Option Lesson}
    {g : U → U} {Rel : U → List E → List (Ev Ab Ab' Rq' Ur' Rq Ur Q A N) → Prop}
    (q : LearnsQuiet up learns (fun s h => ∃ l, Rel s l h) valid lesson g)
    (keeps : ∀ {s l h}, Rel s l h → Rel (g s) l h) (r : Rfc E B Up W D) (G : List E) (T : U64) :
    LearnsQuiet up learns (Within Rel r G T) valid lesson g where
  learned := q.learned
  keeps := fun ⟨l, rel, st⟩ => ⟨l, keeps rel, st⟩
  valid_of := fun ⟨l, rel, _⟩ e => q.valid_of ⟨l, rel⟩ e
  held := q.held
  held_refused := q.held_refused
  release := q.release
  refused := q.refused

end Within

end StackJoinParts

#print axioms StackJoinParts.fromBelow_of_linked
#print axioms StackJoinParts.joinCalls_of_want
#print axioms StackJoinParts.LearnsQuiet.within
