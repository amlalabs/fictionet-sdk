import FictionetLayerTcpCounted.seq_clock_at
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.Tcp_step_clock

/-! # `Tcp.step_clock` keeps the rows and the owed ring

It moves the host's clock and nothing else. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) (now e : Std.U64)
  (s1 : Tcp M Bf Rn Rw Ow) (c : Nat)

private theorem step_clock_keeps (h : (Tcp.step_clock mem self now).run = ok ((e, s1), c)) :
    s1.rows = self.rows ∧ s1.owed = self.owed := by
  unfold Tcp.step_clock at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    simp only [Prod.mk.injEq] at he
    rw [he.2]
    exact ⟨rfl, rfl⟩

theorem Tcp.step_clock_rows (h : (Tcp.step_clock mem self now).run = ok ((e, s1), c)) : s1.rows = self.rows :=
  (step_clock_keeps mem self now e s1 c h).1

theorem Tcp.step_clock_owed (h : (Tcp.step_clock mem self now).run = ok ((e, s1), c)) : s1.owed = self.owed :=
  (step_clock_keeps mem self now e s1 c h).2

end fictionet_layer_tcp.Counted
