import FictionetLayerTcp.Groups.Tcp_earliest_near_max_loop

/-! Read the result of `Tcp.earliest_near_max` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.earliest_near_max_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.earliest_near_max memoryMemoryInst self =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      Tcp.earliest_near_max_loop memoryMemoryInst self.rows count 0#usize
      ) : Result Std.U64) := rfl

end TcpEffect
