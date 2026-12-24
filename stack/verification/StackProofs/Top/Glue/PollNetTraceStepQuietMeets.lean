import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import LayerRfc.Form

/-! # Generic covariance helpers for `RelTailFrom` under `MeetsRfc`

Allows deriving a relation's standard `MeetsRfc` (and its step lemmas) from the
stronger `RelTailFrom P Rel l₀` version without duplicating proofs. -/

open Aeneas.Std Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section Imp

variable {S Bl Ab Rf Ur Rq Rd N K Q A E B U W D : Type}
variable {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K}
variable {r : Rfc E B U W D}
variable {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
variable {backUp : Ur → Ab → Prop}
variable {Rel₁ Rel₂ : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}

theorem DeferredThen.imp (f : ∀ {s l h}, Rel₁ s l h → Rel₂ s l h)
    {s'' : S} {l es' : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {q : Rd} {now : U64}
    (d : DeferredThen r rd Rel₁ s'' l es' h q now) :
    DeferredThen r rd Rel₂ s'' l es' h q now :=
  ⟨f d.1, d.2⟩

theorem _root_.Machines.Calls.HeldThen.imp
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (ht : HeldThen m r backUp Rel₁ s l h now)
    (f : ∀ {s l h}, Rel₁ s l h → Rel₂ s l h) :
    HeldThen m r backUp Rel₂ s l h now where
  drop := by
    obtain ⟨s', es, hr, hrel, hat, hon⟩ := ht.drop
    exact ⟨s', es, hr, f hrel, hat, hon⟩
  held := by
    obtain ⟨o, ho, hsome⟩ := ht.held
    refine ⟨o, ho, fun x hx => ?_⟩
    obtain ⟨⟨s', es, hr, hrel, hat, hon⟩, href⟩ := hsome x hx
    refine ⟨⟨s', es, hr, f hrel, hat, hon⟩, fun why hw => ?_⟩
    obtain ⟨k, hk, s'', es', hr', hrel', hat', hon'⟩ := href why hw
    exact ⟨k, hk, s'', es', hr', f hrel', hat', hon'⟩

end Imp

end StackGlue.Poll
