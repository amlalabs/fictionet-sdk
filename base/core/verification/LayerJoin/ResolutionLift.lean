module
public import LayerJoin.FromBelow
@[expose] public section

/-! # A join's resolution facts under the lower layer's recorded lessons and what came from below

The lower layer of a join answers the two resolution calls
(`take_failed_v6`, `resolving_v6`) by recording an event that is neither a
lesson call or answer nor a record from below. So its `JoinResolution`
facts hold as well when the join reads the lower layer with the told
lessons taken out (`Unlessoned`, `JoinResolution.unlessoned`) and with what
came from below kept (`FromBelow`, `JoinResolution.fromBelow`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop} {okT : U64 → Prop}

@[simp] theorem unlesson_failedUps (ci : Q → Bool) (ai : A → Bool) (o : List U128) :
    unlesson ci ai (o.map fun t => (Ev.failedUp t.val : Ev Bl Ab Rq Ur Rd Rf Q A N)) =
      o.map fun t => Ev.failedUp t.val := by
  induction o <;> simp_all [lessonEv]

@[simp] theorem unlesson_resolvings (ci : Q → Bool) (ai : A → Bool) (o : List U128) :
    unlesson ci ai (o.map fun t => (Ev.resolving t.val : Ev Bl Ab Rq Ur Rd Rf Q A N)) =
      o.map fun t => Ev.resolving t.val := by
  induction o <;> simp_all [lessonEv]

/-- The lower layer's resolution facts hold of it read with its told
lessons taken out. -/
theorem JoinResolution.unlessoned (ci : Q → Bool) (ai : A → Bool)
    (res : JoinResolution lo up I₁ I₂ okT) :
    JoinResolution lo up (Unlessoned ci ai I₁) I₂ okT where
  takeFailed := by
    rintro l h ⟨h', i, rfl⟩
    obtain ⟨o, l', e, i'⟩ := res.takeFailed i
    exact ⟨o, l', e, _, i', by simp⟩
  failed := by
    rintro l l' h u k now t ⟨h', i, rfl⟩ e
    exact res.failed t i e
  resolving := by
    rintro l h q ⟨h', i, rfl⟩
    obtain ⟨o, l', e, i'⟩ := res.resolving q i
    exact ⟨o, l', e, _, i', by simp⟩
  waiting := by
    rintro l l' h u u' k now u₀ k₀ hd t ⟨h', i, rfl⟩ e
    exact res.waiting t i e

/-- The lower layer's resolution facts keep what came from below: the
events they record take no record from below. -/
theorem JoinResolution.fromBelow {P : Bl → Prop} (res : JoinResolution lo up I₁ I₂ okT) :
    JoinResolution lo up (fun s h => I₁ s h ∧ FromBelow P h) I₂ okT where
  takeFailed := by
    rintro l h ⟨i, fb⟩
    obtain ⟨o, l', e, i'⟩ := res.takeFailed i
    refine ⟨o, l', e, i', fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact fb x hx
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      trivial
  failed := by
    rintro l l' h u k now t ⟨i, -⟩ e
    exact res.failed t i e
  resolving := by
    rintro l h q ⟨i, fb⟩
    obtain ⟨o, l', e, i'⟩ := res.resolving q i
    refine ⟨o, l', e, i', fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact fb x hx
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      trivial
  waiting := fun t i e => res.waiting t i.1 e

/-- The upper layer's resolution facts keep what came from below: a lookup that failed is no record. -/
theorem JoinResolution.upperFromBelow {P : Ab → Prop} (res : JoinResolution lo up I₁ I₂ okT) :
    JoinResolution lo up I₁ (fun s h => I₂ s h ∧ FromBelow P h) okT where
  takeFailed := res.takeFailed
  failed := fun t i e hok ⟨j, fb⟩ => by
    obtain ⟨u', e', j'⟩ := res.failed t i e hok j
    exact ⟨u', e', j', (fromBelow_append _ _).mpr ⟨fb, by simp [belowOk]⟩⟩
  resolving := res.resolving
  waiting := fun t i e hok d ⟨j, _⟩ ⟨b, _⟩ pr ⟨r, fb⟩ => by
    obtain ⟨w, u', e₁, e₂, j'⟩ := res.waiting t i e hok d j b pr r
    exact ⟨w, u', e₁, e₂, j', (fromBelow_append _ _).mpr ⟨fb, by simp [belowOk]⟩⟩

end Calls
end Machines

#print axioms Machines.Calls.JoinResolution.unlessoned
#print axioms Machines.Calls.JoinResolution.fromBelow
