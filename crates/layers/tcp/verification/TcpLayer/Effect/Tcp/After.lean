import FictionetLayerTcp.Groups.after

/-! # `after`, the one place proofs read it

The place after `at` in a ring of `size` places.

`after_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.after`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `after` as the translation writes it. -/
theorem after_eq
    («at» : Std.Usize) (size : Std.Usize) :
    fictionet_layer_tcp.after «at» size =
      ((do
      let i ← «at» + 1#usize
      if i < size
      then ok i
      else ok 0#usize
      ) : Result Std.Usize) := rfl

end TcpEffect
