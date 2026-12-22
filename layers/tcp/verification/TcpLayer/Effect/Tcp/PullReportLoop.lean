import FictionetLayerTcp.Groups.tcp_report_of
import FictionetLayerTcp.Groups.Tcp_pull_report_loop

/-! Read one iteration of `Tcp.pull_report_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.pull_report_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (b : Bool) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.pull_report_loop memoryMemoryInst t b count «at» =
      ((do
      if «at» < count
      then
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            t «at»
        match o with
        | none =>
          let at1 ← «at» + 1#usize
          let t1 := row_mut_back none
          Tcp.pull_report_loop memoryMemoryInst t1 b count at1
        | some row =>
          if row.reports.pending
          then
            let (o1, c) ←
              conn.Conn.take_report
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
            match o1 with
            | none =>
              let at1 ← «at» + 1#usize
              let t1 := row_mut_back (some c)
              Tcp.pull_report_loop memoryMemoryInst t1 b count at1
            | some report =>
              let tr ← tcp_report_of report
              let t1 := row_mut_back (some c)
              ok (fictionet_core.layer.Pulled.Up
                (fictionet_interface_streams.Notice.Report
                {
                  «name» := { row := «at», generation := row.generation },
                  report := tr
                }), t1, b)
          else
            let at1 ← «at» + 1#usize
            let t1 := row_mut_back o
            Tcp.pull_report_loop memoryMemoryInst t1 b count at1
      else ok (fictionet_core.layer.Pulled.Nothing, t, false)
      ) : Result ((fictionet_core.layer.Pulled (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)) × Clause0_Rows × Bool)) := fictionet_layer_tcp.Tcp.pull_report_loop.eq_def memoryMemoryInst t b count «at»

end TcpEffect
