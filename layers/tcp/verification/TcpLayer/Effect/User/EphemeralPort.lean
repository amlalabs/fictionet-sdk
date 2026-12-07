import FictionetLayerTcp

/-! A draw selects an offset within the ephemeral port range. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem ephemeral_port_eq (draw : U32) :
    user.ephemeral_port draw =
      (do
        let offset ← draw % 16384#u32
        user.EPHEMERAL_FIRST + UScalar.cast .U16 offset) := by
  simp only [user.ephemeral_port, lift, bind_ok]

end TcpEffect
