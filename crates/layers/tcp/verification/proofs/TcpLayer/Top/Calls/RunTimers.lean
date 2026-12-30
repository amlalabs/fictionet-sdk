import TcpLayer.Effect.Tcp.LowerLesson
import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Lemmas.Queue.PrepareLesson

/-! # `Tcp::run_timers` leaves what TCP learned of a path, and the mark of untimed text -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect.PathLesson

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow} {now : U64}

theorem put_off_firsts_keeps_aside (run : Tcp.put_off_firsts mem s now = ok after) : aside after = aside s :=
  TcpEffect.put_off_firsts_ran mem (P := (aside · = aside s)) run rfl (fun _ same => same)
    (fun same offered put => (deferred_keeps_aside mem put).trans ((prepare_keeps_aside mem offered).trans same))
    fun same offered => (prepare_keeps_aside mem offered).trans same

/-- The lesson about the path that TCP holds for IP stays, and so does the mark of text that no timer runs for. -/
theorem run_timers_keeps_aside (run : Tcp.run_timers mem s now = ok after) : aside after = aside s := by
  obtain ⟨_, _, _, _, _, _, free, putOff, told, clock, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have drained := (put_off_firsts_keeps_aside putOff).trans (unblocked_keeps_aside mem free)
  have start := (step_clock_keeps_aside mem clock).trans ((unblocked_keeps_aside mem told).trans drained)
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
