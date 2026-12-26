import TcpLayer.Effect.Tcp.ArriveSlow
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.TakeLesson

/-! # What arrives keeps the mark of text that no poll has seen -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}

private theorem report_keeps_mark {error} (run : Tcp.report mem s error = ok t) : t.text_untimed = s.text_untimed := by
  rw [Tcp.report_eq] at run
  walk_lesson with_reducible (obtain rfl := Library.ok_inj run; rfl)

theorem arrive_keeps_mark {b answer} (run : (TcpLayerTopInv.tcpTakes mem).arrive s now b = ok (answer, t)) :
    t.text_untimed = s.text_untimed := by
  match b with
  | .Upward (.Transport _ _) => exact congrArg Prod.snd (arrives_transport_keeps_aside mem run)
  | .Upward (.Error protocol error) =>
    replace run := (Tcp.takes_arrive_eq mem s now (.Upward (.Error protocol error))).symm.trans run
    rw [Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (report_keeps_mark mem report).trans (congrArg Prod.snd (step_clock_keeps_aside mem clock))
  | .ProbeDue from_ to_ =>
    replace run := (Tcp.takes_arrive_eq mem s now (.ProbeDue from_ to_)).symm.trans run
    rw [Tcp.arrive_slow_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact congrArg Prod.snd (step_clock_keeps_aside mem clock)

end TcpEffect.PathLesson
