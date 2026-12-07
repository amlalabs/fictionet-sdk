import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_header

/-! # `Tcp::header`, the one place proofs read it

No layer above sends a unit through TCP: there is no request.

`Tcp.layer_header_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.header`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::header` as the translation writes it. -/
theorem Tcp.layer_header_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (_request : fictionet_core.layer.NoUnit) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.header memoryMemoryInst self _request =
      ((do
      ok fictionet_core.layer.Sending.Later
      ) : Result (fictionet_core.layer.Sending (fictionet_interface_datagrams.IpSend Std.U32 Unit) fictionet_interface_datagrams.SendRefusal)) := rfl

end TcpEffect
