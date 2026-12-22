module

public import FictionetLayerTcp
import all FictionetLayerTcp.Groups.congestion_flight

/-! # `congestion::flight`, the one place proofs read it

`flight` returns the octets in flight between `una` and `next`, saturating at
zero via `seq::sub0`.

`flight_eq` states it as `seq.sub0 next una`, and `flight_effect` gives the
corresponding iff over `ok`. They are the only proofs that unfold
`congestion.flight`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

@[expose] public section

namespace TcpEffect.Congestion

/-- The effect equation of `congestion::flight`, the only proof that unfolds it. -/
theorem flight_eq (una next : U64) :
    congestion.flight una next = seq.sub0 next una := by
  unfold congestion.flight
  rfl

/-- `flight` answers `r` exactly when `seq.sub0 next una` answers `r`. -/
theorem flight_effect (una next r : U64) :
    congestion.flight una next = ok r ↔ seq.sub0 next una = ok r := by
  rw [flight_eq]

end TcpEffect.Congestion

end
