import TcpLayer.Effect.Tcp.ArriveSlow
import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakeLesson
import TcpLayer.Effect.Tcp.TakesArrive

/-! # What arrives keeps the mark of text that no poll has seen, and a segment the pending path lesson too -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}

private theorem report_keeps_mark {error} (run : Tcp.report mem s error = ok t) : t.text_untimed = s.text_untimed := by
  rw [Tcp.report_eq] at run
  walk_lesson with_reducible (obtain rfl := Library.ok_inj run; rfl)

private theorem resets_before_answer_keeps_aside {endpoints bytes ready}
    (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) : aside t = aside s :=
  resets_before_answer_keeps (P := fun t => aside t = aside s) rfl
    (fun kept step => (step_clock_keeps_aside mem step).trans kept)
    (fun kept tick => (tick_row_keeps_aside mem tick).trans kept)
    (fun kept flush => (flush_resets_first_keeps_aside mem flush).trans kept) run

/-- The typed TCP arrival preserves the pending lesson for a segment. -/
theorem arrives_transport_keeps_lesson {protocol packet answer}
    (run : (TcpLayerTopInv.tcpTakes mem).arrive s now (.Upward (.Transport protocol packet)) = ok (answer, t)) :
    t.too_big = s.too_big := by
  refine congrArg Prod.fst (?_ : aside t = aside s)
  cases arrives_of_takes run with
  | plain run => exact arrive_ready_transport_keeps_aside mem run
  | after _ before run =>
    exact (arrive_ready_transport_keeps_aside mem run).trans (resets_before_answer_keeps_aside mem before)
  | left _ before => exact resets_before_answer_keeps_aside mem before

private theorem arrive_ready_keeps_mark {b answer} (run : Tcp.arrive_ready mem s now b = ok (answer, t)) :
    t.text_untimed = s.text_untimed := by
  match b with
  | .Upward (.Transport _ _) => exact congrArg Prod.snd (arrive_ready_transport_keeps_aside mem run)
  | .Upward (.Error protocol error) =>
    replace run := (Tcp.arrive_ready_eq mem s now (.Upward (.Error protocol error))).symm.trans run
    rw [Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (report_keeps_mark mem report).trans (congrArg Prod.snd (step_clock_keeps_aside mem clock))
  | .ProbeDue from_ to_ =>
    replace run := (Tcp.arrive_ready_eq mem s now (.ProbeDue from_ to_)).symm.trans run
    rw [Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact congrArg Prod.snd (step_clock_keeps_aside mem clock)

theorem arrive_keeps_mark {b answer} (run : (TcpLayerTopInv.tcpTakes mem).arrive s now b = ok (answer, t)) :
    t.text_untimed = s.text_untimed := by
  cases arrives_of_takes run with
  | plain run => exact arrive_ready_keeps_mark mem run
  | after _ before run =>
    exact (arrive_ready_keeps_mark mem run).trans (congrArg Prod.snd (resets_before_answer_keeps_aside mem before))
  | left _ before => exact congrArg Prod.snd (resets_before_answer_keeps_aside mem before)

end TcpEffect.PathLesson
