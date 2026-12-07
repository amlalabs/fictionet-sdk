module

public import FictionetLayerTcp.Groups.conn_opt_u8_eq

/-! # `opt_u8_eq`, the one place proofs read it

Equality on optional octets.

`opt_u8_eq_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.opt_u8_eq`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `opt_u8_eq`. -/
theorem conn.opt_u8_eq_eq
  (a : Option Std.U8) (b : Option Std.U8) :
  conn.opt_u8_eq a b = (do
  match a with
  | none => match b with
            | none => ok true
            | some _ => ok false
  | some x => match b with
              | none => ok false
              | some y => ok (x = y)) := by
  unfold conn.opt_u8_eq; rfl

end fictionet_layer_tcp

end
