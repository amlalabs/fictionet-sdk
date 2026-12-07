import FictionetLayerTcp.Groups.bound_of

/-! # `bound_of`, the one place proofs read it

Converts a shared boundary [`TcpBound`] into the internal [`Bound`].

`bound_of_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.bound_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `bound_of` as the translation writes it. -/
theorem bound_of_eq
    (bound : fictionet_interface_streams.tcp.TcpBound) :
    fictionet_layer_tcp.bound_of bound =
      ((do
      match bound with
      | fictionet_interface_streams.tcp.TcpBound.Any => ok conn.Bound.Any
      | fictionet_interface_streams.tcp.TcpBound.V4 addr => ok (conn.Bound.V4 addr)
      | fictionet_interface_streams.tcp.TcpBound.V6 addr => ok (conn.Bound.V6 addr)
      ) : Result conn.Bound) := rfl

end TcpEffect
