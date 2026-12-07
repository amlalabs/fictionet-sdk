import FictionetLayerTcp

/-! # `Ring::new`, the one place proofs read it

`new` makes an empty ring over `storage`: it starts at zero and holds no
bytes. `new_eq` is the only proof that unfolds `ring.Ring.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Ring::new`. -/
theorem new_eq {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (storage : B) :
    ring.Ring.new iR iM storage = ok { storage, start := 0#usize, len := 0#usize } := by
  unfold ring.Ring.new; rfl

end TcpEffect
