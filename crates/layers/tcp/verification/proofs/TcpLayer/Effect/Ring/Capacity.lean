import FictionetLayerTcp.Groups.ring_Ring_capacity

/-! # `Ring::capacity`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The capacity is the ring's size, whatever its storage is. -/
theorem capacity_eq {B : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {r : ring.Ring B} : ring.Ring.capacity iR iM r = ok r.size := by
  unfold ring.Ring.capacity
  rfl

end TcpEffect
