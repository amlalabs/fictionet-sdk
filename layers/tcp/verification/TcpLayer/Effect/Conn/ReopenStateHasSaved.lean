module

public import FictionetLayerTcp.Groups.conn_ReopenState_has_saved

/-! # `ReopenState::has_saved`, the one place proofs read it

`has_saved_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.ReopenState.has_saved`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `ReopenState::has_saved`. -/
theorem conn.ReopenState.has_saved_eq
  (self : conn.ReopenState) :
  conn.ReopenState.has_saved self = (do
  match self.saved with
  | none => ok false
  | some _ => ok true) := by
  unfold conn.ReopenState.has_saved; rfl

end fictionet_layer_tcp

end
