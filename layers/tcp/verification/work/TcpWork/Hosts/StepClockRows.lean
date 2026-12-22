import FictionetLayerTcpCounted.seq_clock_at
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.Tcp_step_clock

/-! # `Tcp.step_clock` keeps the rows

It moves the host's clock and nothing else: the row table after it is the
table before. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.step_clock_rows {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64)
    (e : Std.U64) (s1 : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (c : Nat)
    (h : (Tcp.step_clock memoryMemoryInst self now).run = ok ((e, s1), c)) :
    s1.rows = self.rows := by
  unfold Tcp.step_clock at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    simp only [Prod.mk.injEq] at he
    rw [he.2]

end fictionet_layer_tcp.Counted
