import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerHoldsTuple_release

/-! # `Tcp::release`, the one place proofs read it

`Tcp.holds_release_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::release` as the translation writes it. -/
theorem Tcp.holds_release_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (_now : Std.U64) (_refused : Option Unit) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release memoryMemoryInst self _now _refused =
      ((do
      ok self
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
