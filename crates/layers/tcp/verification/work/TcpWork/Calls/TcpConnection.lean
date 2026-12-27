import TcpWork.Loops.TcpConnectionLoop

/-! # The work of `Tcp.connection`

The rows' count read, then one scan of the `n` rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.connection.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends)
    {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (Tcp.connection memoryMemoryInst self ends) (2 + n.val * (2 + matches_row.cost)) := by
  unfold Tcp.connection
  bound_done

end fictionet_layer_tcp.Counted
