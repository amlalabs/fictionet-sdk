import TcpLayer.Effect.Tcp.Aside
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TickRowForTake

/-! # The clock and a reply leave the pending path lesson

Both keep the pending path lesson and the mark of text that no poll has seen (`aside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem queueOwed_keeps_aside {s : Tcp M Bf Rn Rw Ow} {o : Owed} {r : Bool × Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.QueueOwedRun mem s o r) : aside r.2 = aside s := by
  cases run <;> rfl

theorem owe_with_ts_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok t) :
    aside t = aside s := by
  cases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsp tsv tse t).mp h with
  | none => rfl
  | advise => rfl
  | reset _ q => exact queueOwed_keeps_aside mem q
  | resetAck _ q => exact queueOwed_keeps_aside mem q

/-- The timers of the row a segment is for keep the pending path lesson. -/
theorem tick_row_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) : aside t = aside s := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h <;> rfl

theorem step_clock_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {now eff : U64}
    (run : Tcp.step_clock mem s now = ok (eff, t)) : aside t = aside s := by
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  rfl

/-- The step of the clock preserves the pending path lesson. -/
theorem step_clock_keeps_lesson {s t : Tcp M Bf Rn Rw Ow} {now eff : U64}
    (run : Tcp.step_clock mem s now = ok (eff, t)) : t.too_big = s.too_big :=
  congrArg Prod.fst (step_clock_keeps_aside mem run)

end TcpEffect.PathLesson
