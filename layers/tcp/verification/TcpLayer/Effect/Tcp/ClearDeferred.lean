import FictionetLayerTcp.Groups.Tcp_clear_deferred_loop

/-! Read the result of `Tcp.clear_deferred` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.clear_deferred_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.clear_deferred memoryMemoryInst self =
      ((do
      let i ← lift (self.deferred_mask &&& DEFERRED_ROWS)
      if i != 0#u8
      then
        let count ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            self.rows
        let t ← Tcp.clear_deferred_loop memoryMemoryInst self.rows count 0#usize
        ok { self with rows := t, deferred_mask := 0#u8, deferred_at := seq.FAR }
      else ok { self with deferred_mask := 0#u8, deferred_at := seq.FAR }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
