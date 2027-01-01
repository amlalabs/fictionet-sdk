import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_emit

/-! # `Tcp::emit`, the one place proofs read it

`Tcp.layer_emit_eq` states the call as the translation writes it. It is the
only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::emit` as the translation writes it. -/
theorem Tcp.layer_emit_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (out : Slice Std.U8) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit memoryMemoryInst self now out =
      (do
        let (written, frame) ← Tcp.write_chosen memoryMemoryInst self now out
        let grown ← Tcp.grow_sent memoryMemoryInst written self.prepared
        ok (grown, frame)) := rfl

end TcpEffect
