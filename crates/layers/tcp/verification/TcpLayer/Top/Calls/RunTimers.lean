import TcpLayer.Effect.Tcp.Aside
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.StepClock

/-! # `Tcp::run_timers` leaves what TCP learned of a path, and the mark of untimed text -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect.PathLesson

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow} {now : U64}

/-- The lesson about the path that TCP holds for IP stays, and so does the mark of text that no timer runs for. -/
theorem run_timers_keeps_aside (run : Tcp.run_timers mem s now = ok after) : aside after = aside s := by
  obtain ⟨_, clocked, ready, _, clock, clear, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have start : aside ready = aside s := by
    have first : aside clocked = aside s := by rw [(TcpLayerStepClock.step_clock_ok mem clock).2]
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
  refine walk (aside · = aside s) start fun _ _ _ _ step held => ?_
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, _⟩, _, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none => cases Library.ok_inj step; exact held
  | some =>
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step; exact held

theorem run_timers_lesson (run : Tcp.run_timers mem s now = ok after) : after.too_big = s.too_big :=
  congrArg Prod.fst (run_timers_keeps_aside run)

end TcpTop
