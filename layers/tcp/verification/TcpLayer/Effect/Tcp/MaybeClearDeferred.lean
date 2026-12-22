import FictionetLayerTcp.Groups.Tcp_clear_deferred_loop
import FictionetLayerTcp.Groups.Tcp_maybe_clear_deferred

/-! # `Tcp::maybe_clear_deferred`, the one place proofs read it

Clears deferred rows and resets if time has moved past `deferred_at`.

`Tcp.maybe_clear_deferred_eq` states the call as the translation writes it.
It is the only proof that unfolds
`fictionet_layer_tcp.Tcp.maybe_clear_deferred`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::maybe_clear_deferred` as the translation writes it. -/
theorem Tcp.maybe_clear_deferred_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.maybe_clear_deferred memoryMemoryInst self now =
      ((do
      if self.deferred_at != now
      then Tcp.clear_deferred memoryMemoryInst self
      else ok self
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
