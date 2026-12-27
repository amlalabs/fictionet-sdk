module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_pull
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `pull`

`PairPull`: every run of `Pair::pull`. The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- The runs of a pair's `pull`. -/
inductive PairPull (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA)
    (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (now : U64) :
    layer.Pulled (layer.Either Ab₁ Ab₂) →
      layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂ → Prop
  /-- The first layer hands a record up. -/
  | first_up {x : Ab₁} {a : A} (pull : la.pull s.first now = ok (.Up x, a)) :
      PairPull la lb s now (.Up (.First x)) { s with first := a }
  /-- It took a step. -/
  | first_taken {a : A} (pull : la.pull s.first now = ok (.Taken, a)) :
      PairPull la lb s now .Taken { s with first := a }
  /-- It owes nothing, and the second layer hands a record up. -/
  | second_up {x : Ab₂} {a : A} {b : B} (idle : la.pull s.first now = ok (.Nothing, a))
      (pull : lb.pull s.second now = ok (.Up x, b)) :
      PairPull la lb s now (.Up (.Second x)) { s with first := a, second := b }
  /-- It owes nothing, and the second layer took a step. -/
  | second_taken {a : A} {b : B} (idle : la.pull s.first now = ok (.Nothing, a))
      (pull : lb.pull s.second now = ok (.Taken, b)) :
      PairPull la lb s now .Taken { s with first := a, second := b }
  /-- Neither owes anything. -/
  | nothing {a : A} {b : B} (first : la.pull s.first now = ok (.Nothing, a))
      (second : lb.pull s.second now = ok (.Nothing, b)) :
      PairPull la lb s now .Nothing { s with first := a, second := b }

/-- A pair's `pull` answers its runs. -/
theorem pair_pull_effect {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {p : layer.Pulled (layer.Either Ab₁ Ab₂)} :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
        lb lb.LayerInst la num s now = ok (p, s') ↔ PairPull la lb s now p s' := by
  constructor
  · intro run
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull] at run
    obtain ⟨⟨p₁, a⟩, first, run⟩ := Counted.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases p₁ with
    | Up x => cases Result.ok_injective run; exact .first_up first
    | Taken => cases Result.ok_injective run; exact .first_taken first
    | Nothing =>
      obtain ⟨⟨p₂, b⟩, second, run⟩ := Counted.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases p₂ with
      | Up x => cases Result.ok_injective run; exact .second_up first second
      | Taken => cases Result.ok_injective run; exact .second_taken first second
      | Nothing => cases Result.ok_injective run; exact .nothing first second
  · intro run
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull]
    cases run with
    | first_up pull => simp [pull]
    | first_taken pull => simp [pull]
    | second_up idle pull => simp [idle, pull]
    | second_taken idle pull => simp [idle, pull]
    | nothing first second => simp [first, second]

end Calls
end Machines
