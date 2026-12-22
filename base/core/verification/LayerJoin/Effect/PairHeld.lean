module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerHoldsEither_release
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held_refused
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_refused
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `release`, `held`, `held_refused` and `refused`

Each goes to one layer: the holder's, or the one the refusal names. The only
proofs that unfold them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- The first layer's part of an answer to a pair. -/
@[expose] def firstPart {X Y : Type} : Option (layer.Either X Y) → Option X
  | some (.First x) => some x
  | _ => none

/-- The second layer's part. -/
@[expose] def secondPart {X Y : Type} : Option (layer.Either X Y) → Option Y
  | some (.Second y) => some y
  | _ => none

/-- The first layer lets go of the unit it holds, told its part of the answer. -/
theorem pair_release_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {refused : Option (layer.Either KA KB)} (holder : s.holder = .First) :
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release lb lb.LayerInst la num s now refused = ok s' ↔
      ∃ a, la.HoldsInst.release s.first now (firstPart refused) = ok a ∧ s' = { s with first := a } := by
  have run : layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release lb lb.LayerInst la num s now refused = (do
      let a ← la.HoldsInst.release s.first now (firstPart refused)
      ok { s with first := a }) := by
    rcases refused with _ | _ | _ <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, holder, firstPart]
  rw [run]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The first layer reads the unit it holds. -/
theorem pair_held_first {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {o : Option (layer.Either Ab₁ Ab₂)} (holder : s.holder = .First) :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held
        lb lb.LayerInst la num s = ok o ↔ ∃ a, la.held s.first = ok a ∧ o = a.map .First := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, holder]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, by cases a <;> exact (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    cases a <;> simp [own]

/-- The first layer answers a refusal of the unit held that names it. -/
theorem pair_held_refused_first {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {why : Ur₁} {k : layer.Either KA KB} :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused
        lb lb.LayerInst la num s (.First why) = ok k ↔
      ∃ a, la.held_refused s.first why = ok a ∧ k = .First a := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The first layer takes a refusal that names it. -/
theorem pair_refused_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {why : Ur₁} :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused
        lb lb.LayerInst la num s now (.First why) = ok s' ↔
      ∃ a, la.refused s.first now why = ok a ∧ s' = { s with first := a } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The second layer lets go of the unit it holds, told its part of the answer. -/
theorem pair_release_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {refused : Option (layer.Either KA KB)} (holder : s.holder = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release lb lb.LayerInst la num s now refused = ok s' ↔
      ∃ b, lb.HoldsInst.release s.second now (secondPart refused) = ok b ∧ s' = { s with second := b } := by
  have run : layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release lb lb.LayerInst la num s now refused = (do
      let b ← lb.HoldsInst.release s.second now (secondPart refused)
      ok { s with second := b }) := by
    rcases refused with _ | _ | _ <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, holder, secondPart]
  rw [run]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

/-- The second layer reads the unit it holds. -/
theorem pair_held_second {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {o : Option (layer.Either Ab₁ Ab₂)} (holder : s.holder = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held
        lb lb.LayerInst la num s = ok o ↔ ∃ b, lb.held s.second = ok b ∧ o = b.map .Second := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, holder]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, by cases b <;> exact (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    cases b <;> simp [own]

/-- The second layer answers a refusal of the unit held that names it. -/
theorem pair_held_refused_second {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {why : Ur₂} {k : layer.Either KA KB} :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused
        lb lb.LayerInst la num s (.Second why) = ok k ↔
      ∃ b, lb.held_refused s.second why = ok b ∧ k = .Second b := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

/-- The second layer takes a refusal that names it. -/
theorem pair_refused_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {why : Ur₂} :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused
        lb lb.LayerInst la num s now (.Second why) = ok s' ↔
      ∃ b, lb.refused s.second now why = ok b ∧ s' = { s with second := b } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

/-- `held` reads the holder and the layers' own `held`, no more. -/
theorem pair_held_congr {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    (holder : s'.holder = s.holder) (first : la.held s'.first = la.held s.first)
    (second : lb.held s'.second = lb.held s.second) :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held
        lb lb.LayerInst la num s' =
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held
        lb lb.LayerInst la num s := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, holder, first, second]

/-- `held_refused` reads the layers' own, no more. -/
theorem pair_held_refused_congr {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    (first : ∀ w, la.held_refused s'.first w = la.held_refused s.first w)
    (second : ∀ w, lb.held_refused s'.second w = lb.held_refused s.second w)
    (why : layer.Either Ur₁ Ur₂) :
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused
        lb lb.LayerInst la num s' why =
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused
        lb lb.LayerInst la num s why := by
  cases why <;>
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused, first, second]

end Calls
end Machines
