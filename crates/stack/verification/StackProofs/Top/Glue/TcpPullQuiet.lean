import StackProofs.Effect.Sockets.TcpPullReports
import TcpLayer.Top.Calls.Pull

/-! # A pull of TCP's reports that finds none -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O} {now : U64}

/-- With no report owed, and nothing put off at a time that has passed, the table stays as it is. -/
theorem tcp_pull_reports_quiet (reports : ts.host.reports_owed = false)
    (still : ts.host.deferred_mask = 0#u8 ∨ Machines.callTime now ≤ ts.host.clock.val) :
    sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (false, ts) :=
  StackEffect.tcpSockets_pull_reports_iff.mpr (.inl ⟨rfl,
    StackEffect.tcpSockets_pull_one_iff.mpr ⟨_, _, TcpTop.pull_nothing_same _ reports still, rfl, rfl⟩⟩)

#print axioms tcp_pull_reports_quiet

end StackGlue.Poll
