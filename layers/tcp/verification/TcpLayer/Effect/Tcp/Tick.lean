import FictionetLayerTcp.Groups.Tcp_tick_loop

/-! Read the result of `Tcp.tick` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.tick_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.tick memoryMemoryInst self now =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self1.rows
      let (t, b, b1) ←
        Tcp.tick_loop memoryMemoryInst self1.rows self1.reports_owed
          self1.advice_owed now1 count 0#usize
      ok { self1 with rows := t, reports_owed := b, advice_owed := b1 }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
