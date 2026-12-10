import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.TcpHostOpenActive
import TcpWork.Calls.TcpHostSet

/-! # The work of `Tcp.host_call_with_mtu`

The host's clock stepped (`Tcp.step_clock`, which keeps the rows and the
owed ring), then one request: an active open (`Tcp.host_open_active`: a
scan of the `n` rows and of the owed ring's `O` places), a setting
(`Tcp.host_set`), or one of the requests whose work is a numeral. The
premises read the rows and the owed ring of the state `step_clock` gives;
`Tcp.step_clock.keeps` gives them from the state's own. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `step_clock` changes the clock only. -/
theorem Tcp.step_clock.keeps {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _} {memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed}
    {self self1 : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed}
    {now now1 : Std.U64} {c : Nat}
    (h : (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c)) :
    self1.rows = self.rows ∧ self1.owed = self.owed := by
  unfold Tcp.step_clock at h
  run_walk h
  all_goals
    obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›
    simp only [Prod.mk.injEq] at hy
    obtain ⟨-, rfl⟩ := hy
    exact ⟨rfl, rfl⟩

end fictionet_layer_tcp.Counted

counted_work fictionet_layer_tcp.Counted.Tcp.host_call_with_mtu {n : Std.Usize} {O : Nat}
  (hc : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n)
  (hO : ∀ now1 self1 c, (fictionet_layer_tcp.Counted.Tcp.step_clock memoryMemoryInst self now).run = ok ((now1, self1), c) →
    ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self1.owed = ok p →
      p.length ≤ O)
