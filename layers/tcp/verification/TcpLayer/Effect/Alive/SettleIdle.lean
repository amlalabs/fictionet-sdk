import FictionetLayerTcp

/-! # `Conn::settle_idle`, the one place proofs read it

`settle_idle` sets the row's `idle` from its two settings: `Off` when both the
keep-alive interval and the user timeout are `FAR` (their bitwise and is
`FAR`), else `On` (`idleOf`). Nothing else changes. `settle_idle_eq` is the
only proof that unfolds `alive.Conn.settle_idle`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSettleIdle

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The `idle` a row's settings give: `Off` when both timers are `FAR`. -/
def idleOf (settings : conn.Settings) : conn.Idle :=
  if (settings.keep_alive_ms &&& settings.user_timeout_ms) = seq.FAR then .Off else .On

/-- The effect lemma of `Conn::settle_idle`: only `idle` changes, to `idleOf`. -/
theorem settle_idle_eq (row : conn.Conn B E) :
    alive.Conn.settle_idle iR iM eR eM row =
      ok { row with incarnation := { row.incarnation with idle := idleOf row.settings } } := by
  unfold alive.Conn.settle_idle idleOf
  simp only [lift, bind_ok]
  split <;> rfl

end TcpLayerSettleIdle
