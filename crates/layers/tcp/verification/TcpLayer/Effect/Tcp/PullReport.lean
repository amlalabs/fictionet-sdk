import FictionetLayerTcp.Groups.tcp_report_of
import FictionetLayerTcp.Groups.Tcp_pull_report_loop

/-! Read the result of `Tcp.pull_report` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.pull_report_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.pull_report memoryMemoryInst self =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      let (p, t, b) ←
        Tcp.pull_report_loop memoryMemoryInst self.rows self.reports_owed count
          0#usize
      ok (p, { self with rows := t, reports_owed := b })
      ) : Result ((fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
