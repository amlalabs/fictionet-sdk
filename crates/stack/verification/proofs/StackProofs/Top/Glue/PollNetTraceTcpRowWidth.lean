import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # What every call keeps of the TCP table stands after any sequence of calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {initial final : p.State}

/-- What every public call keeps of the TCP table stands after any sequence of them. -/
theorem PublicTrace.tcpTableKept (calls : PublicTrace p initial final) {m : PublicModel p}
    (reached : PublicReached p initial m) (kept : PublicTcpTableKept p initial.sockets.tcp) :
    PublicTcpTableKept p final.sockets.tcp := by
  induction calls generalizing m with
  | nil => exact kept
  | cons call _ ih =>
    obtain ⟨_, _, _, there⟩ := public_call_steps call reached
    exact ih there (reached.tcpTableKept kept call)

end StackGlue.Poll
