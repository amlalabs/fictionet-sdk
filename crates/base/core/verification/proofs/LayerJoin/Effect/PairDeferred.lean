module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_deferred
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_waiting_for_v6
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `deferred` and `waiting_for_v6`

Both go to the chosen layer, the one whose output was offered, and leave the
turn as it was. The only proofs that unfold them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- When the first layer was chosen `deferred` is its own. -/
theorem pair_deferred_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} (chosen : s.chosen = .First) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
        lb lb.LayerInst la num s now = ok s' ↔
      ∃ a, la.LayerInst.deferred s.first now = ok a ∧ s' = { s with first := a } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
    chosen, bind_ok]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The same when the second layer was chosen. -/
theorem pair_deferred_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} (chosen : s.chosen = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred
        lb lb.LayerInst la num s now = ok s' ↔
      ∃ b, lb.LayerInst.deferred s.second now = ok b ∧ s' = { s with second := b } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
    chosen, bind_ok]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

/-- When the first layer was chosen `waiting_for_v6` is its own. -/
theorem pair_waiting_for_v6_first {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {hop : U128} (chosen : s.chosen = .First) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
        lb lb.LayerInst la num s hop = ok s' ↔
      ∃ a, la.LayerInst.waiting_for_v6 s.first hop = ok a ∧ s' = { s with first := a } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
    chosen]
  constructor
  · intro run
    obtain ⟨a, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨a, own, (Result.ok_injective run).symm⟩
  · rintro ⟨a, own, rfl⟩
    simp [own]

/-- The same when the second layer was chosen. -/
theorem pair_waiting_for_v6_second {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {hop : U128} (chosen : s.chosen = .Second) :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6
        lb lb.LayerInst la num s hop = ok s' ↔
      ∃ b, lb.LayerInst.waiting_for_v6 s.second hop = ok b ∧ s' = { s with second := b } := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
    chosen]
  constructor
  · intro run
    obtain ⟨b, own, run⟩ := Counted.bind_ok_inv run
    exact ⟨b, own, (Result.ok_injective run).symm⟩
  · rintro ⟨b, own, rfl⟩
    simp [own]

end Calls
end Machines
