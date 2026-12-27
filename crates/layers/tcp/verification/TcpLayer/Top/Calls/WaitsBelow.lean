import FictionetLayerTcp.Groups.Tcp_waits_below

/-! # `Tcp::waits_below`, the one place proofs read it

Whether a row or the first owed reset waits for the layer below. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::waits_below` is true exactly when the deferred mask is not zero. -/
theorem Tcp.waits_below_eq
    {M Buffer Runs Rows Owed : Type _} (memory : memory.Memory M Buffer Runs Rows Owed)
    (self : Tcp M Buffer Runs Rows Owed) :
    fictionet_layer_tcp.Tcp.waits_below memory self = ok (self.deferred_mask != 0#u8) := rfl

end TcpEffect
