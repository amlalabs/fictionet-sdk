import FictionetLayerTcp
import Pool

/-! # `Ring::room`, the one place proofs read it

`room` answers the free bytes: the storage length `AsRef` shows less the
bytes held (failing if more are held than fit, which a well-formed ring
never does). `room_query_eq` is the only proof that unfolds `ring.Ring.room`.
`room_lawful` gives the answer on lawful storage. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem room_query_eq {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) :
    ring.Ring.room iR iM r = (do
      let storage ← iR.as_ref r.storage
      Slice.len storage - r.len) := by
  unfold ring.Ring.room
  rfl

/-- `room` on storage `AsRef` shows as `s`. -/
theorem room_eq {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {r : ring.Ring B} {s : Slice U8}
    (view : iR.as_ref r.storage = ok s) :
    ring.Ring.room iR iM r = Slice.len s - r.len := by
  rw [room_query_eq, view, bind_ok]

/-- `room` on lawful storage. -/
theorem room_lawful {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful iR iM) (r : ring.Ring B) :
    ring.Ring.room iR iM r = Slice.len (lw.view r.storage) - r.len :=
  room_eq (lw.as_ref r.storage)

end TcpEffect
