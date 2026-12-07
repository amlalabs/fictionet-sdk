import FictionetLayerTcp.Groups.Tcp_tick_loop

/-! Read one iteration of `Tcp.tick_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.tick_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (b : Bool) (b1 : Bool) (now : Std.U64) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.tick_loop memoryMemoryInst t b b1 now count «at» =
      ((do
      if «at» < count
      then
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            t «at»
        let (t1, reported, advised) ←
          match o with
          | none => let t2 := row_mut_back none
                    ok (t2, false, false)
          | some row =>
            do
            let b2 ← seq.reached row.incarnation.timers.wake now
            if b2
            then
              let row1 ←
                output.Conn.tick
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row now
              let t2 := row_mut_back (some row1)
              ok (t2, row1.reports.pending,
                row1.incarnation.retrans.negative_advice_owed)
            else
              let b3 ←
                conn.Conn.time_wait_due
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row now
              if b3
              then
                let row1 ←
                  output.Conn.tick
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row now
                let t2 := row_mut_back (some row1)
                ok (t2, row1.reports.pending,
                  row1.incarnation.retrans.negative_advice_owed)
              else let t2 := row_mut_back o
                   ok (t2, false, false)
        let b2 ← if reported
                   then ok true
                   else ok b
        let b3 ← if advised
                   then ok true
                   else ok b1
        let at1 ← «at» + 1#usize
        Tcp.tick_loop memoryMemoryInst t1 b2 b3 now count at1
      else ok (t, b, b1)
      ) : Result (Clause0_Rows × Bool × Bool)) := fictionet_layer_tcp.Tcp.tick_loop.eq_def memoryMemoryInst t b b1 now count «at»

end TcpEffect
