import FictionetLayerTcp.Groups.ring_Ring_new

/-! # `Ring::new`: an empty ring on the storage given

The one place its body is opened. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem ring_new_eq {B : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (storage : B) :
    ring.Ring.new bR bM storage = ok { storage, start := 0#usize, len := 0#usize } := by
  unfold ring.Ring.new
  rfl

end TcpEffect
