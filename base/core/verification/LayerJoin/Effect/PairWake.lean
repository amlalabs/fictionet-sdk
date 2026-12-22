module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_wake
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `wake`

The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- A pair wakes at the earlier of its layers' times. -/
theorem pair_wake_effect {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {w : U64} :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake
        lb lb.LayerInst la num s = ok w ↔
      ∃ w₁ w₂, la.LayerInst.wake s.first = ok w₁ ∧ lb.LayerInst.wake s.second = ok w₂ ∧
        w.val = min w₁.val w₂.val := by
  simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake]
  constructor
  · intro run
    obtain ⟨w₁, first, run⟩ := Counted.bind_ok_inv run
    obtain ⟨w₂, second, run⟩ := Counted.bind_ok_inv run
    refine ⟨w₁, w₂, first, second, ?_⟩
    split at run <;> cases Result.ok_injective run <;> scalar_tac
  · rintro ⟨w₁, w₂, first, second, least⟩
    simp only [first, second, bind_ok]
    split <;> exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))

end Calls
end Machines
