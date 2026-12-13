import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_unsent

/-! # `Tcp::unsent`, the one place proofs read it

`Tcp.layer_unsent_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::unsent` as the translation writes it. -/
theorem Tcp.layer_unsent_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (why : fictionet_interface_datagrams.SendRefusal) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent memoryMemoryInst self now why =
      match why with
      | .TooLarge limit => Tcp.too_large_chosen memoryMemoryInst self now (.Segment limit)
      | .Arguments | .NoRoute | .LocalNetwork => Tcp.unsent_chosen memoryMemoryInst self now := by
  cases why <;> rfl

end TcpEffect
