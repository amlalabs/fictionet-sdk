import FictionetLayerTcp
import TcpLayer.Lemmas.Data.Ring.UpTo

/-! # `Ring::extend`, the one place proofs read it

`extend` marks `count` more bytes as held: bytes already written past the
end, at most the room left.

`extend_eq` is the only proof that unfolds `ring.Ring.extend`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Extend marks up to the remaining room as held. -/
theorem extend_eq {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (count : Usize) :
    ring.Ring.extend iR iM r count = (do
      let storage ← iR.as_ref r.storage
      let room ← Slice.len storage - r.len
      let len ← r.len + upTo count room
      ok { r with len := len }) := by
  unfold ring.Ring.extend
  simp only [upTo_ok, bind_ok]

end TcpEffect
