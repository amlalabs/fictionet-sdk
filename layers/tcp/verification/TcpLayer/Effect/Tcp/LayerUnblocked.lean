import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_unblocked

/-! # `Tcp::unblocked`, the one place proofs read it

`Tcp.layer_unblocked_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::unblocked` as the translation writes it. -/
theorem Tcp.layer_unblocked_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked memoryMemoryInst self =
      ((do
      if self.deferred_mask != 0#u8
      then Tcp.clear_deferred memoryMemoryInst self
      else ok self
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
