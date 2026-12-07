module

public import FictionetLayerTcp.Groups.conn_Sending_data_end

/-! # `Sending::data_end`, the one place proofs read it

`data_end_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Sending.data_end`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Sending::data_end`. -/
theorem conn.Sending.data_end_eq
  (self : conn.Sending) :
  conn.Sending.data_end self = (do
  let b ←
    match self.fin with
    | conn.Fin.None => ok false
    | conn.Fin.Queued => ok false
    | conn.Fin.Sent _ => ok true
  if b
  then ok (core.num.U64.saturating_sub self.max 1#u64)
  else ok self.max) := by
  unfold conn.Sending.data_end; rfl

end fictionet_layer_tcp

end
