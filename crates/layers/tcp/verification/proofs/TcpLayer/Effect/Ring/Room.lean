import FictionetLayerTcp.Groups.ring_Ring_room

/-! # `Ring::room`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The free octets: the ring's size less the octets held (failing if more are held than fit, which a well-formed
ring never does). -/
theorem room_eq {B : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {r : ring.Ring B} : ring.Ring.room iR iM r = r.size - r.len := by
  unfold ring.Ring.room
  rfl

end TcpEffect
