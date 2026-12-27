import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.SegmentOrNothing

/-! # The plan of a CLOSED row

`Conn::plan` (crates/layers/tcp/src/output.rs) sends a CLOSED row to
`segment_or_nothing(self.plan_ack())`, and `plan_ack` plans nothing before
synchronization, so a CLOSED row plans `Nothing`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersWake

section PlanClosed

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A CLOSED row plans nothing. -/
theorem planOf_closed {row : conn.Conn Bf Rn} (h : row.incarnation.state = .Closed) :
    planOf mem row = ok output.Planned.Nothing :=
  (TcpEffect.plan_effect _ _ _ _ row _).mpr
    (.ack (Or.inl h) (TcpEffect.plan_ack_before_sync _ _ _ _ (Or.inl h))
      (TcpEffect.segment_or_nothing_nothing.mpr rfl))

end PlanClosed

end TcpLayerTopTimersWake
