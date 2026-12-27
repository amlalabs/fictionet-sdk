import FictionetEngineDns

/-! # Rust's `?` on the store's results

The translation reads `r?` as `Result::branch` and, on an error, as
`Result::from_residual` with the identity conversion. -/

open Aeneas Aeneas.Std Result

namespace DnsEffect.Responder.Store

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

theorem from_residual_err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
        (core.convert.FromSame E) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  simp only [core.convert.FromSame.from, bind_tc_ok]

end DnsEffect.Responder.Store
