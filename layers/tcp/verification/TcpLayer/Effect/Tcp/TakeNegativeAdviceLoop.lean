import FictionetLayerTcp.Groups.Tcp_take_negative_advice_loop

/-! Read one iteration of `Tcp.take_negative_advice_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.take_negative_advice_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (b : Bool) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.take_negative_advice_loop memoryMemoryInst t b count «at» =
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
          Tcp.take_negative_advice_loop memoryMemoryInst t1 b count at1
        | some row =>
          if row.incarnation.retrans.negative_advice_owed
          then
            let (_, row1) ←
              conn.Conn.take_negative_advice
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
            let (local_address, remote) ←
              addresses_of row1.incarnation.ends.network
            let t1 := row_mut_back (some row1)
            ok (some (fictionet_interface_datagrams.Query.Advise false
              local_address remote row1.settings.tos), t1, b)
          else
            let at1 ← «at» + 1#usize
            let t1 := row_mut_back o
            Tcp.take_negative_advice_loop memoryMemoryInst t1 b count at1
      else ok (none, t, false)
      ) : Result ((Option (fictionet_interface_datagrams.Query fictionet_core.addresses.Address)) × Clause0_Rows × Bool)) := fictionet_layer_tcp.Tcp.take_negative_advice_loop.eq_def memoryMemoryInst t b count «at»

end TcpEffect
