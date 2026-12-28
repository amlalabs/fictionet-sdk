import FictionetRouter.Groups.table_is_live
import StackProofs.Effect.Time.TotalMicros

/-! # Effect of `table::is_live`

This is the only file that unfolds `table.is_live`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Table

/-- `table::is_live` always succeeds: a route without expiry is live, and one
with expiry `end_` is live when `now.micros ≤ end_.micros`. -/
theorem is_live_eq (route : fictionet_net.iface.types.Route)
    (now : fictionet_stack.time.Instant) :
    table.is_live route now =
      ok (match route.expires_at with
        | none => true
        | some end_ => now.micros <= end_.micros) := by
  unfold table.is_live
  cases h : route.expires_at with
  | none => rfl
  | some end_ =>
    simp only [StackTime.total_micros_eq, bind_ok]

end RouterProofs.Table
