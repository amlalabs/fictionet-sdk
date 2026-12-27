module

public import FictionetLayerTcp.Groups.conn_Reports_EMPTY
import all FictionetLayerTcp.Groups.conn_Reports_EMPTY

/-! # `Reports::EMPTY`, the one place proofs read it

No pending reports.

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Reports.EMPTY`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Reports::EMPTY`. -/
theorem conn.Reports.EMPTY_eq
   :
  conn.Reports.EMPTY = (
  {
    close := conn.CloseReport.None,
    urgent := false,
    urgent_remaining := 0#u64,
    icmp := conn.IcmpReport.NONE,
    r1 := false,
    abandoned := 0#u64,
    pending := false
  }) := by
  unfold conn.Reports.EMPTY; rfl

end fictionet_layer_tcp

end
