import FictionetLayerTcp.Groups.Tcp_earliest_near_max_loop

/-! Read one iteration of `Tcp.earliest_near_max_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.earliest_near_max_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.earliest_near_max_loop memoryMemoryInst t count «at» =
      ((do
      if «at» < count
      then
        let o ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            t «at»
        match o with
        | none =>
          let at1 ← «at» + 1#usize
          Tcp.earliest_near_max_loop memoryMemoryInst t count at1
        | some row =>
          let (st, b) ←
            match row.incarnation.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, false)
            | conn.State.SynReceived => ok (conn.State.SynReceived, false)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, true)
          let (f, b1) ←
            match row.incarnation.send.fin with
            | conn.Fin.None => ok (conn.Fin.None, true)
            | conn.Fin.Queued => ok (conn.Fin.Queued, false)
            | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)
          let b2 ←
            alive.Conn.idle_on
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row
                  with
                  incarnation :=
                    {
                      row.incarnation
                        with
                        send := { row.incarnation.send with fin := f }
                    }
              }
          let b3 ←
            match st with
            | conn.State.Closed => ok true
            | conn.State.Listen => ok true
            | conn.State.SynSent => ok false
            | conn.State.SynReceived => ok false
            | conn.State.Established => ok false
            | conn.State.FinWait1 => ok false
            | conn.State.FinWait2 => ok false
            | conn.State.CloseWait => ok false
            | conn.State.Closing => ok false
            | conn.State.LastAck => ok false
            | conn.State.TimeWait => ok false
          if (¬ b3) && ((((b || (row.incarnation.send.una <
            row.incarnation.send.max)) || (row.send_buffer.len > 0#usize)) || (¬
            b1)) || b2)
          then seq.FAR - 1#u64
          else
            let at1 ← «at» + 1#usize
            Tcp.earliest_near_max_loop memoryMemoryInst t count at1
      else ok seq.FAR
      ) : Result Std.U64) := fictionet_layer_tcp.Tcp.earliest_near_max_loop.eq_def memoryMemoryInst t count «at»

end TcpEffect
