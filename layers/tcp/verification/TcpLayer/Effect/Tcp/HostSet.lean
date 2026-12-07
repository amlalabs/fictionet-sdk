import FictionetLayerTcp.Groups.Tcp_host_set

/-! # `Tcp::host_set`, the one place proofs read it

`Tcp.host_set_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_set`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_set` as the translation writes it. -/
theorem Tcp.host_set_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («name» : fictionet_interface_streams.tcp.TcpName) (setting : fictionet_interface_streams.tcp.TcpSetting) :
    fictionet_layer_tcp.Tcp.host_set memoryMemoryInst self now «name» setting =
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
          match row.incarnation.state with
          | conn.State.Closed => ok true
          | conn.State.Listen => ok false
          | conn.State.SynSent => ok false
          | conn.State.SynReceived => ok false
          | conn.State.Established => ok false
          | conn.State.FinWait1 => ok false
          | conn.State.FinWait2 => ok false
          | conn.State.CloseWait => ok false
          | conn.State.Closing => ok false
          | conn.State.LastAck => ok false
          | conn.State.TimeWait => ok false
        if b || (row.generation != «name».generation)
        then
          let t := row_mut_back o
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
            { self with rows := t })
        else
          let i ← if now > row.now
                    then ok now
                    else ok row.now
          let row1 ←
            conn.Conn.apply_setting
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := i } setting
          let t := row_mut_back (some row1)
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken,
            { self with rows := t })
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
