import StackProofs.Effect.Sockets.TableKept
import StackProofs.Effect.Sockets.TcpPullReports
import TcpLayer.Top.Wake.Rests

/-! # What a table keeps when it takes the reports of its host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

open Kept

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {s b : sockets.tcp.TcpSockets TM TE B G C O}

/-- The reports a table takes from its host at `time`, for a fact that a pull keeps. -/
theorem reports_taken_keep {time : U64}
    {I : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    (pull : ∀ {a next up}, I a →
      TcpTop.pull tcp.fictionet_layer_tcpmemoryMemoryInst a time = ok (up, next) → I next)
    (taken : ReportsTaken tcp time s b) (held : I s.host) :
    I b.host ∧ b.due_at = s.due_at ∧ MarksKept s b := by
  have one {s b : sockets.tcp.TcpSockets TM TE B G C O} {more : Bool} (held : I s.host)
      (run : sockets.tcp.TcpSockets.pull_one tcp s time = ok (more, b)) :
      I b.host ∧ b.due_at = s.due_at ∧ MarksKept s b := by
    obtain ⟨up, host, pulled, told⟩ := tcpSockets_pull_one_iff.mp run
    have held := pull held pulled
    rcases up with (_ | _ | _) | _ | _
    case Up.Report =>
      obtain ⟨_, _, _, rfl⟩ := tcpSockets_keep_report_iff.mp told.2
      exact ⟨held, rfl, .refl _⟩
    all_goals obtain ⟨-, rfl⟩ := told; exact ⟨held, rfl, .refl _⟩
  induction taken with
  | last run => exact one held run
  | more run _ ih =>
    obtain ⟨held, due, marks⟩ := one held run
    obtain ⟨held, due', marks'⟩ := ih held
    exact ⟨held, due'.trans due, marks.trans marks'⟩

end StackEffect
