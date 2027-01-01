import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wrap

/-! # `Tcp::wrap`, the one place proofs read it

`Tcp.layer_wrap_eq` states the call as the translation writes it. It is the
only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::wrap` as the translation writes it. -/
theorem Tcp.layer_wrap_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (_now : Std.U64) (_request : fictionet_core.layer.NoUnit) (_out : Slice Std.U8) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap memoryMemoryInst self _now _request _out =
      ((do
      ok (self, _out)
      ) : Result ((Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) × (Slice Std.U8))) := rfl

end TcpEffect
