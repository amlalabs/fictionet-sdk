module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_deferred
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_waiting_for_v6
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `deferred` and `waiting_for_v6`

Both go to the layer whose turn it is, the one whose output was offered. The
only proofs that unfold them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- In the first layer's turn `deferred` is its own; the turn passes on. -/
theorem pair_deferred_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} (turn : s.turn = .First) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
        lb lb.LayerInst la num s now = ok s' ↔
      ∃ a, la.LayerInst.deferred s.first now = ok a ∧ s' = { s with first := a, turn := .Second } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, turn, bind_ok,
    ↓reduceIte]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The same in the second layer's turn. -/
theorem pair_deferred_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} (turn : s.turn = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
        lb lb.LayerInst la num s now = ok s' ↔
      ∃ b, lb.LayerInst.deferred s.second now = ok b ∧ s' = { s with second := b, turn := .First } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, turn, bind_ok,
    Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

/-- In the first layer's turn `waiting_for_v6` is its own; the turn stays. -/
theorem pair_waiting_for_v6_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {hop : U128} (turn : s.turn = .First) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
        lb lb.LayerInst la num s hop = ok s' ↔
      ∃ a, la.LayerInst.waiting_for_v6 s.first hop = ok a ∧ s' = { s with first := a } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6, turn]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The same in the second layer's turn. -/
theorem pair_waiting_for_v6_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {hop : U128} (turn : s.turn = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
        lb lb.LayerInst la num s hop = ok s' ↔
      ∃ b, lb.LayerInst.waiting_for_v6 s.second hop = ok b ∧ s' = { s with second := b } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6, turn]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

end Calls
end Machines
