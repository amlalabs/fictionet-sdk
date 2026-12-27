import FictionetLayerTcp.Groups.ring_Ring_commit
import FictionetLayerTcp.Groups.Tcp_host_send
import FictionetLayerTcp.Groups.user_Conn_send_written_urgent

/-! # `Tcp::host_send`, the one place proofs read it

`Tcp.host_send_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_send`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_send` as the translation writes it. -/
theorem Tcp.host_send_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («name» : fictionet_interface_streams.tcp.TcpName) (count : Std.Usize) (urgent : Bool) :
    fictionet_layer_tcp.Tcp.host_send memoryMemoryInst self now «name» count urgent =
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
          let (r, c) ←
            user.Conn.send_written_urgent
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := i } count urgent
          match r with
          | core.result.Result.Ok _ =>
            let untimed ← output.Conn.text_untimed
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c
            let t := row_mut_back (some c)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken,
              { self with rows := t, text_untimed := self.text_untimed || untimed })
          | core.result.Result.Err e =>
            let te ← tcp_error_of e
            let t := row_mut_back (some c)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
              { self with rows := t })
        else
          let t := row_mut_back o
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
            { self with rows := t })
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
