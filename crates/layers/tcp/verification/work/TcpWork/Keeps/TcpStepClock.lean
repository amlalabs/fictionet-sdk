import Library
import FictionetLayerTcpCounted.seq_clock_at
import TcpLayer.Effect.Tcp.StepClock
import TcpWork.Explore.Rows
import FictionetLayerTcpCounted.Tcp_step_clock

/-! # What `Tcp.step_clock` keeps of the host

It moves the clock only (`TcpLayerStepClock.step_clock_ite`): the rows and the
owed ring stay. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem keeps_step_clock {self : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    {p : Std.U64 × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.step_clock mem self now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (obtain rfl := Library.ok_inj h; exact TableKeeps.refl _)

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
