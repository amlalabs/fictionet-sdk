module

public import FictionetLayerTcp.Groups.conn_KarnRtt_OFF

/-! # `KarnRtt::OFF`, the one place proofs read it

No active non-Timestamp measurement.

`OFF_eq` states what the translation computes, exactly. It is the only proof
that unfolds `conn.KarnRtt.OFF`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `KarnRtt::OFF`. -/
theorem conn.KarnRtt.OFF_eq
   :
  conn.KarnRtt.OFF = (
  { seq := seq.CYCLE, sent_at := 0#u64, active := false }) := by
  unfold conn.KarnRtt.OFF; rfl

end fictionet_layer_tcp

end
