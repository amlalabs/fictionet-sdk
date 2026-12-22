import FictionetLayerTcp.Groups.bound_to
import FictionetLayerTcp.Groups.Tcp_connection_loop

/-! Read the result of `Tcp.connection` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.connection_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends) :
    fictionet_layer_tcp.Tcp.connection memoryMemoryInst self ends =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      Tcp.connection_loop memoryMemoryInst self.rows ends count 0#usize
      ) : Result (Option Std.Usize)) := rfl

end TcpEffect
