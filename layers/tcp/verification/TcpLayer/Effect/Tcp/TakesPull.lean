import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_e7db5decdd5b5ae8

/-! # `Tcp::pull`, the one place proofs read it

Chooses the next segment and writes it into the start of `out`. Its length
and addresses, or `None` when nothing is owed or `out` is too short.

`Tcp.takes_pull_eq` states the call as the translation writes it. It is the
only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::pull` as the translation writes it. -/
theorem Tcp.takes_pull_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull memoryMemoryInst self now =
      ((do
      if self.reports_owed
      then Tcp.pull_report_at memoryMemoryInst self now
      else ok (fictionet_core.layer.Pulled.Nothing, self)
      ) : Result ((fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
