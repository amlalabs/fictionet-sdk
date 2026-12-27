import FictionetLayerTcp.Groups.Tcp_connect_conflicts_loop

/-! Read the result of `Tcp.connect_conflicts` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.connect_conflicts_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (skip : Std.Usize) (ends : conn.Ends) :
    fictionet_layer_tcp.Tcp.connect_conflicts memoryMemoryInst self skip ends =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      Tcp.connect_conflicts_loop memoryMemoryInst self.rows skip ends count 0#usize
      ) : Result Bool) := rfl

end TcpEffect
