import FictionetLayerTcp.Groups.tcp_state_of
import FictionetLayerTcp.Groups.Tcp_host_status
import FictionetLayerTcp.Groups.tcp_status_of

/-! # `Tcp::host_status`, the one place proofs read it

`Tcp.host_status_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_status`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_status` as the translation writes it. -/
theorem Tcp.host_status_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («name» : fictionet_interface_streams.tcp.TcpName) :
    fictionet_layer_tcp.Tcp.host_status memoryMemoryInst self «name» =
      ((do
      let o ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          self.rows «name».row
      match o with
      | none =>
        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
          fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist)
      | some row =>
        let current ← conn.Conn.matches_name
          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row «name».generation
        if current then
          let o1 ←
            tcp_status_of memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row
          match o1 with
          | none =>
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
              fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist)
          | some st => ok (fictionet_interface_streams.tcp.TcpHostAnswer.Status st)
        else
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist)
      ) : Result fictionet_interface_streams.tcp.TcpHostAnswer) := rfl

end TcpEffect
