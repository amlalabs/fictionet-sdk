import FictionetLayerTcp
import Pool

/-! # `Ring::capacity`, the one place proofs read it

`capacity` answers the length of the ring's storage, read through `AsRef`.
`capacity_eq` is the only proof that unfolds `ring.Ring.capacity`;
`capacity_lawful` is the same answer on lawful storage. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Ring::capacity`: the length of the storage `AsRef` shows. -/
theorem capacity_eq {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {r : ring.Ring B} {s : Slice U8}
    (view : iR.as_ref r.storage = ok s) :
    ring.Ring.capacity iR iM r = ok (Slice.len s) := by
  unfold ring.Ring.capacity
  rw [view, bind_ok]

/-- `capacity` on lawful storage: the length of its view. -/
theorem capacity_lawful {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful iR iM) (r : ring.Ring B) :
    ring.Ring.capacity iR iM r = ok (Slice.len (lw.view r.storage)) :=
  capacity_eq (lw.as_ref r.storage)

end TcpEffect
