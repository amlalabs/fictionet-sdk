module
public import FictionetCore
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wake
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `wake`

The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' N KL KU Lesson : Type}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- A chain wakes at the earlier of its layers' times. -/
theorem chain_wake_effect {s : layer.Chain L U Rq' Rq N} {w : U64} :
    layer.Chain.Insts.Fictionet_coreLayerLayer.wake up up.LayerInst lo tells learns s = ok w ↔
      ∃ w₁ w₂, lo.LayerInst.wake s.lower = ok w₁ ∧ up.LayerInst.wake s.upper = ok w₂ ∧
        w.val = min w₁.val w₂.val := by
  simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.wake]
  constructor
  · intro run
    obtain ⟨w₁, lower, run⟩ := Counted.bind_ok_inv run
    obtain ⟨w₂, upper, run⟩ := Counted.bind_ok_inv run
    refine ⟨w₁, w₂, lower, upper, ?_⟩
    split at run <;> cases Result.ok_injective run <;> scalar_tac
  · rintro ⟨w₁, w₂, lower, upper, least⟩
    simp only [lower, upper, bind_ok]
    split <;> exact congrArg ok (UScalar.eq_of_val_eq (by scalar_tac))

end Calls
end Machines
