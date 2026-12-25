import TcpWork.Loops.TcpClearDeferredLoop

/-! # Work of `Tcp.clear_deferred`

One step and, with deferred rows, one walk over the `count` rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.clear_deferred.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (n : Std.Usize) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (Tcp.clear_deferred memoryMemoryInst self) (2 + 21 * n.val) := by
  unfold Tcp.clear_deferred
  bound_done

end fictionet_layer_tcp.Counted
