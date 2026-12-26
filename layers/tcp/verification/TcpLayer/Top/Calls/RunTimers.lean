import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::run_timers` leaves what TCP learned of a path -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- The lesson about the path that TCP holds for IP stays. -/
theorem run_timers_lesson {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow}
    {now : U64} (run : Tcp.run_timers mem s now = ok after) : after.too_big = s.too_big := by
  obtain ⟨_, clocked, ready, _, clock, clear, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have start : ready.too_big = s.too_big := by
    have first : clocked.too_big = s.too_big := by rw [(TcpLayerStepClock.step_clock_ok mem clock).2]
    split at clear
    · rw [TcpEffect.Tcp.maybe_clear_deferred_eq, TcpEffect.Tcp.clear_deferred_eq] at clear
      simp only [lift, bind_ok] at clear
      split at clear
      · split at clear
        · obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          cases Library.ok_inj clear; exact first
        · cases Library.ok_inj clear; exact first
      · cases Library.ok_inj clear; exact first
    · cases Library.ok_inj clear; exact first
  refine walk (·.too_big = s.too_big) start fun _ _ _ _ step held => ?_
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, _⟩, _, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none => cases Library.ok_inj step; exact held
  | some =>
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step; exact held

end TcpTop
