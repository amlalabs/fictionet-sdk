import FictionetLayerTcp.Groups.tcp_report_of
import FictionetLayerTcp.Groups.Tcp_pull_report_at
import FictionetLayerTcp.Groups.Tcp_pull_report_loop

/-! # `Tcp::pull_report_at`, the one place proofs read it

`Tcp.pull_report_at_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.pull_report_at`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::pull_report_at` as the translation writes it. -/
theorem Tcp.pull_report_at_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.pull_report_at memoryMemoryInst self now =
      ((do
      let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
      Tcp.pull_report memoryMemoryInst self1
      ) : Result ((fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
