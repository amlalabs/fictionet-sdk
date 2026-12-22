module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLearns_learned
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `learned`

`PairLearned`: every run of `Pair::learned`. The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

variable {Lesson : Type}

/-- The runs of a pair's `learned`. -/
inductive PairLearned (learnsA : layer.Learns A Lesson) (learnsB : layer.Learns B Lesson)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) :
    Option Lesson → layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂ → Prop
  /-- The first layer has a lesson. -/
  | first {x : Lesson} {a : A} (own : learnsA.learned s.first = ok (some x, a)) :
      PairLearned learnsA learnsB s (some x) { s with first := a }
  /-- It has none: the second layer's own. -/
  | second {o : Option Lesson} {a : A} {b : B} (none_ : learnsA.learned s.first = ok (none, a))
      (own : learnsB.learned s.second = ok (o, b)) :
      PairLearned learnsA learnsB s o { s with first := a, second := b }

/-- A pair's `learned` answers its runs. -/
theorem pair_learned_effect {learnsA : layer.Learns A Lesson} {learnsB : layer.Learns B Lesson}
    {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂} {o : Option Lesson} :
    layer.Pair.Insts.Fictionet_coreLayerLearns.learned lb lb.LayerInst la num learnsB learnsA s =
        ok (o, s') ↔ PairLearned learnsA learnsB s o s' := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLearns.learned]
  constructor
  · intro run
    obtain ⟨⟨o₁, a⟩, first, run⟩ := Counted.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases o₁ with
    | some x => cases Result.ok_injective run; exact .first first
    | none =>
      obtain ⟨⟨o₂, b⟩, second, run⟩ := Counted.bind_ok_inv run
      cases Result.ok_injective run
      exact .second first second
  · intro run
    cases run with
    | first own => simp [own]
    | second none_ own => simp [none_, own]

end Calls
end Machines
