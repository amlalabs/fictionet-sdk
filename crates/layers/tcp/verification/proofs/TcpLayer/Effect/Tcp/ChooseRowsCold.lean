import FictionetLayerTcp.Groups.Tcp_choose_rows_cold_loop

/-! Read the result of `Tcp.choose_rows_cold` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_rows_cold_eq
    {M : Type _} {Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (reply : Bool) :
    fictionet_layer_tcp.Tcp.choose_rows_cold memoryMemoryInst self now reply =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      let «at» ← if self.turn < count
                     then ok self.turn
                     else ok 0#usize
      Tcp.choose_rows_cold_loop memoryMemoryInst self now reply count «at» 0#usize
      ) : Result ((Option (Std.Usize × Std.Usize)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
