module

public import FictionetLayerTcp.Groups.conn_IcmpReport_NONE
import all FictionetLayerTcp.Groups.conn_IcmpReport_NONE

/-! # `IcmpReport::NONE`, the one place proofs read it

No pending ICMP report.

`NONE_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.IcmpReport.NONE`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `IcmpReport::NONE`. -/
theorem conn.IcmpReport.NONE_eq
   :
  conn.IcmpReport.NONE = (
  { active := false, ipv6 := false, kind := 0#u8, code := 0#u8 }) := by
  unfold conn.IcmpReport.NONE; rfl

end fictionet_layer_tcp

end
