import DhcpEngine.Effect.Returns.MessageSize
import DhcpEngine.Effect.Returns.Validate
import DhcpEngine.Effect.Returns.Waits

/-! # The builder returns both for refused settings and for usable ones -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

theorem try_returns {T U E : Type} {r : Result (core.result.Result T E)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never E) T →
      Result (core.result.Result U E)}
    (call : ∃ answer, r = ok answer)
    (proceed : ∀ x, r = ok (.Ok x) → ∃ y, next (.Continue x) = ok y)
    (stop : ∀ e, ∃ y, next (.Break (.Err e)) = ok y := by
      intro e; simp [Library.result_residual_same]) :
    ∃ out, (do
      let x ← r
      let flow ← core.result.Result.Insts.CoreOpsTry.branch x
      next flow) = ok out := by
  obtain ⟨x, h⟩ := call
  cases x with
  | Ok x => rw [h, bind_ok, Library.result_branch_ok, bind_ok]; exact proceed x h
  | Err e => rw [h, bind_ok, Library.result_branch_err, bind_ok]; exact stop e

theorem checked_returns {A : Type} (b : builder.Builder A) :
    ∃ out, b.checked = ok out := by
  rw [builder.Builder.checked]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  refine try_returns (identity_returns b.settings) ?_
  rintro ⟨⟩ valid
  refine try_returns (requests_returns b.settings) ?_
  intro _ _
  refine try_returns (fallback_returns b.settings) ?_
  intro _ _
  refine try_returns (sends_fit_returns b.settings (DhcpEffect.identity_ok valid).1) ?_
  intro _ _
  exact waits_returns b.settings

end DhcpReturns
