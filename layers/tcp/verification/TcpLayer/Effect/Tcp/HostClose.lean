import FictionetLayerTcp.Groups.Tcp_host_close

/-! # `Tcp::host_close`, the one place proofs read it

`Tcp.host_close_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_close`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_close` as the translation writes it. -/
theorem Tcp.host_close_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («name» : fictionet_interface_streams.tcp.TcpName) :
    fictionet_layer_tcp.Tcp.host_close memoryMemoryInst self now «name» =
      ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «name».row
      match o with
      | none =>
        let t := row_mut_back none
        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
          fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
          { self with rows := t })
      | some row =>
        let current ← conn.Conn.matches_name
          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
          memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row «name».generation
        if current then
          let i ← if now > row.now
                    then ok now
                    else ok row.now
          let (res, row1) ←
            user.Conn.close memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := i }
          let b ← if row1.reports.pending
                    then ok true
                    else ok self.reports_owed
          match res with
          | core.result.Result.Ok _ =>
            let t := row_mut_back (some row1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken,
              { self with rows := t, reports_owed := b })
          | core.result.Result.Err e =>
            let te ← tcp_error_of e
            let t := row_mut_back (some row1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
              { self with rows := t, reports_owed := b })
        else
          let t := row_mut_back o
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
            { self with rows := t })
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
