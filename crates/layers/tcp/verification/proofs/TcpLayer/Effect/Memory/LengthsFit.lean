import FictionetLayerTcp.Groups.memory_lengths_fit
import Library
import TcpLayer.Effect.Memory.MaxHalf

/-! # `memory::lengths_fit`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `lengths_fit` answers whether neither buffer is longer than `MAX_HALF`. -/
theorem lengths_fit_effect {receive send : Usize} {out : Bool} :
    memory.lengths_fit receive send = ok out ↔ (out = true ↔ receive ≤ maxHalf ∧ send ≤ maxHalf) := by
  unfold memory.lengths_fit
  rw [max_half_eq, bind_ok, Result.ok.injEq, eq_comm, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]

end TcpEffect
