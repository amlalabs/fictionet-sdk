module

public import FictionetLayerTcp.Groups.conn_EcnState_OFF
import all FictionetLayerTcp.Groups.conn_EcnState_OFF

/-! # `EcnState::OFF`, the one place proofs read it

ECN disabled and clear.

`OFF_eq` states what the translation computes, exactly. It is the only proof
that unfolds `conn.EcnState.OFF`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `EcnState::OFF`. -/
theorem conn.EcnState.OFF_eq
   :
  conn.EcnState.OFF = (
  {
    enabled := conn.Ecn.Off,
    ece_owed := false,
    cwr_owed := false,
    reduced_until := 0#u64,
    timer_hold := false,
    hold_end := 0#u64
  }) := by
  unfold conn.EcnState.OFF; rfl

end fictionet_layer_tcp

end
