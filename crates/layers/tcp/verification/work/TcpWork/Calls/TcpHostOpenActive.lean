import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpEndsInUse
import TcpWork.Calls.TcpFlushResetsFirst
import TcpWork.Calls.TcpResetsFirst
import TcpWork.Calls.UserConnOpenActiveOnDevice
import FictionetLayerTcpCounted.Tcp_host_open_active
import FictionetLayerTcpCounted.user_Conn_open_active_on_device

/-! # The work of `Tcp.host_open_active`

The memory of the row checked (`Tcp.has_memory`), one scan of the `n` rows for a
connection with the same ends, the row read, one scan of the owed ring's `O` places for a
SYN,ACK owed to them (`Tcp.ends_in_use`), two scans of the rows for the resets
that leave first (`Tcp.resets_first`, `Tcp.flush_resets_first`), and the open
(`user.Conn.open_active_on_device`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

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
    Bounded (Tcp.host_open_active memoryMemoryInst self now row p p1 mtu)
      (124 + 19 * n.val + 4 * O) := by
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  obtain ⟨la, lp⟩ := p
  obtain ⟨ra, rp⟩ := p1
  unfold Tcp.host_open_active
  bound_walk
  bound_prep
  all_goals (try simp only [h0, Nat.sub_zero] at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
