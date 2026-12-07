import FictionetLayerTcp.Groups.ring_Ring_clear

/-! Clearing a ring resets its start and length and retains its storage. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem ring_clear_eq {B : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (r : ring.Ring B) :
    ring.Ring.clear bR bM r = ok { r with start := 0#usize, len := 0#usize } := by
  unfold ring.Ring.clear
  rfl

end TcpEffect
