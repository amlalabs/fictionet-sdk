import StackProofs.Effect.Sockets.TableKept
import StackProofs.Effect.Sockets.TcpPullReports
import TcpLayer.Top.Wake.Rests

/-! # What a table keeps when it takes the reports of its host -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

open Kept

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {s b : sockets.tcp.TcpSockets TM TE B G C O}

/-- A table asks its host for one report, and writes the answer to its entries. -/
private theorem pull_one_asked {time : U64} {more : Bool}
    (run : sockets.tcp.TcpSockets.pull_one tcp s time = ok (more, b)) :
    b = { s with host := b.host, entries := b.entries } ∧
      ∃ up, TcpTop.pull tcp.fictionet_layer_tcpmemoryMemoryInst s.host time = ok (up, b.host) ∧
        (more = false → up = .Nothing) := by
  obtain ⟨up, host, pulled, told⟩ := tcpSockets_pull_one_iff.mp run
  rcases up with (_ | _ | _) | _ | _
  case Up.Report =>
    obtain ⟨_, _, _, rfl⟩ := tcpSockets_keep_report_iff.mp told.2
    exact ⟨rfl, _, pulled, fun no => by cases told.1.symm.trans no⟩
  all_goals obtain ⟨rfl, rfl⟩ := told; exact ⟨rfl, _, pulled, by simp⟩

/-- Taking the reports of its host, a table changes its host and its entries alone. -/
theorem reports_taken_frame {time : U64} (taken : ReportsTaken tcp time s b) :
    b = { s with host := b.host, entries := b.entries } := by
  induction taken with
  | last run => exact (pull_one_asked run).1
  | more run _ ih => rw [ih, (pull_one_asked run).1]

/-- It stops where the host answers that there is none. -/
theorem reports_taken_last {time : U64} (taken : ReportsTaken tcp time s b) :
    ∃ last, TcpTop.pull tcp.fictionet_layer_tcpmemoryMemoryInst last time = ok (.Nothing, b.host) := by
  induction taken with
  | last run => obtain ⟨-, _, pulled, none_⟩ := pull_one_asked run; exact ⟨_, none_ rfl ▸ pulled⟩
  | more _ _ ih => exact ih

/-- The reports a table takes from its host at `time`, for a fact that a pull keeps. -/
theorem reports_taken_keep {time : U64}
    {I : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    (pull : ∀ {a next up}, I a →
      TcpTop.pull tcp.fictionet_layer_tcpmemoryMemoryInst a time = ok (up, next) → I next)
    (taken : ReportsTaken tcp time s b) (held : I s.host) :
    I b.host ∧ b.due_at = s.due_at ∧ MarksKept s b := by
  have same := reports_taken_frame taken
  refine ⟨?_, congrArg (·.due_at) same, congrArg (·.now) same, (congrArg (·.touched) same).symm.trans,
    (congrArg (·.pending) same).symm.trans⟩
  clear same
  induction taken with
  | last run => obtain ⟨-, _, pulled, -⟩ := pull_one_asked run; exact pull held pulled
  | more run _ ih => obtain ⟨-, _, pulled, -⟩ := pull_one_asked run; exact ih (pull held pulled)

end StackEffect
