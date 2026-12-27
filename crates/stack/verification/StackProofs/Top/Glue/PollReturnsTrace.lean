import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollReturnsEvery

/-! # After any finite sequence of public calls, the next one that moves no frame returns

From the network the constructors made. The premises are what the caller owes for this call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {initial final : p.State}

/-- The facts of the tables, with the reached state, go through any sequence of calls. -/
theorem PublicTrace.tablesKept (calls : PublicTrace p initial final) {m : PublicModel p}
    (reached : PublicReached p initial m) (kept : PublicTablesKept p initial) :
    ∃ last, PublicReached p final last ∧ PublicTablesKept p final := by
  induction calls generalizing m with
  | nil => exact ⟨_, reached, kept⟩
  | cons call rest ih =>
    obtain ⟨_, _, _, next⟩ := public_call_steps call reached
    exact ih next (reached.tablesKept kept call)

theorem public_net_other_calls_return (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    (ask : PublicAsk p) (still : ask.movesFrames = false) (needs : ask.Needs final) : ask.Returns final := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, kept⟩ := calls.tablesKept reached (start.tablesKept reached)
  exact reached.other_calls_return kept ask still needs

#print axioms public_net_other_calls_return

end StackGlue.Poll
