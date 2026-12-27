import FictionetLayerTcp.Groups.user_Conn_receive_end
import FictionetLayerTcp.Groups.Tcp_host_receive
import FictionetLayerTcp.Groups.user_Conn_receive_refusal

/-! # `Tcp::host_receive`, the one place proofs read it

`Tcp.host_receive_eq` states the call as the translation writes it. It is
the only proof that unfolds `fictionet_layer_tcp.Tcp.host_receive`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_receive` as the translation writes it. -/
theorem Tcp.host_receive_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («name» : fictionet_interface_streams.tcp.TcpName) (count : Std.Usize) :
    fictionet_layer_tcp.Tcp.host_receive memoryMemoryInst self now «name» count =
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
        let b ←
          conn.Conn.matches_name
            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
            «name».generation
        if b
        then
          let i ← if now > row.now
                    then ok now
                    else ok row.now
          let o1 ←
            user.Conn.receive_refusal
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := i }
          match o1 with
          | none =>
            let n ←
              if count < row.recv_buffer.len
              then ok count
              else ok row.recv_buffer.len
            let row1 ←
              user.Conn.consume
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                { row with now := i } n
            let t := row_mut_back (some row1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Received n,
              { self with rows := t })
          | some e =>
            let te ← tcp_error_of e
            let t := row_mut_back (some { row with now := i })
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
              { self with rows := t })
        else
          let t := row_mut_back o
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
            { self with rows := t })
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
