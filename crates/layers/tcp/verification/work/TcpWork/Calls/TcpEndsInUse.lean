import FictionetLayerTcpCounted.Tcp_ends_in_use
import TcpWork.Calls.TcpConnectConflicts
import TcpWork.Calls.TcpCookieWaits

/-! # The work of `Tcp.ends_in_use`

One scan of the `n` rows (`Tcp.connect_conflicts`) and one of the owed ring's `O` places (`Tcp.cookie_waits`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.ends_in_use.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (skip : Std.Usize)
    (ends : conn.Ends) {n : Std.Usize} {O : Nat}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    (hO : ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p →
      p.length ≤ O) :
    Bounded (Tcp.ends_in_use memoryMemoryInst self skip ends)
      (5 + n.val * (2 + same_ends.cost) + O * (1 + arrive.has.cost + same_ends.cost + after.cost)) := by
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  unfold Tcp.ends_in_use
  bound_walk
  bound_prep
  all_goals (try simp only [h0, Nat.sub_zero] at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
