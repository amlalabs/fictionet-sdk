import FictionetLayerTcp
import TcpLayer.Lemmas.Data.Ring.UpTo

/-! # `Ring::commit`, the one place proofs read it

`commit` marks `count` bytes a caller wrote into the free room as held, at
most the room left.

`commit_eq` is the only proof that unfolds `ring.Ring.commit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Commit marks up to the remaining room as held. -/
theorem commit_eq {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (count : Usize) :
    ring.Ring.commit iR iM r count = (do
      let storage ← iR.as_ref r.storage
      let room ← Slice.len storage - r.len
      let len ← r.len + upTo count room
      ok { r with len := len }) := by
  unfold ring.Ring.commit
  simp only [upTo_ok, bind_ok]

end TcpEffect
