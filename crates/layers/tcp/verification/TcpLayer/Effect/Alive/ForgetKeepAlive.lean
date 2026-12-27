import FictionetLayerTcp

/-! # `Conn::forget_keep_alive`, the one place proofs read it

A segment heard with keep-alives off answers the keep-alive sent before they
were turned off: `forget_keep_alive` sets `last_keep_alive` to `FAR` and
changes nothing else. `forget_keep_alive_eq` is the only proof that unfolds
`alive.Conn.forget_keep_alive`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerForgetKeepAlive

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::forget_keep_alive`: only `last_keep_alive` changes, to `FAR`. -/
theorem forget_keep_alive_eq (row : conn.Conn B E) :
    alive.Conn.forget_keep_alive iR iM eR eM row =
      ok { row with incarnation := { row.incarnation with last_keep_alive := seq.FAR } } := by
  unfold alive.Conn.forget_keep_alive; rfl

end TcpLayerForgetKeepAlive
