import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpConnectConflicts
import TcpWork.Calls.TcpOwedMatchesEnds
import TcpWork.Calls.UserConnOpenActiveOnDevice

/-! # The work of `Tcp.host_open_active`

The row read, one scan of the `n` rows for a connection with the same ends
(`Tcp.connect_conflicts`), one scan of the owed ring's `O` places for a
reset owed to them (`Tcp.owed_matches_ends`), and the open
(`user.Conn.open_active_on_device`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.host_open_active.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64)
    (row : Std.Usize) (p p1 : fictionet_core.addresses.Address × Std.U16) (mtu : Std.U32)
    {n : Std.Usize} {O : Nat}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n)
    (hO : ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p →
      p.length ≤ O) :
    Bounded (Tcp.host_open_active memoryMemoryInst self now row p p1 mtu) 0 := by
  sorry

end fictionet_layer_tcp.Counted
