import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Effect.Sockets.EndEgressPoll
import TcpLayer.Top.Calls.Pull

/-! # A pull of TCP's reports that finds none, in a poll's pull and at the end of a poll that sends -/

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

/-- Then the end of a poll that sends is its sweep alone. -/
theorem end_egress_poll_quiet {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (reports : ss.tcp.host.reports_owed = false)
    (still : ss.tcp.host.deferred_mask = 0#u8 ∨ Machines.callTime now ≤ ss.tcp.host.clock.val) :
    sockets.upper.SocketSet.end_egress_poll tcp udp ss now = sockets.upper.SocketSet.finish_egress_poll tcp udp ss :=
  StackEffect.socketSet_end_egress_poll_same
    (StackEffect.socketSet_pull_tcp_iff.mpr ⟨false, ss.tcp, tcp_pull_reports_quiet reports still, by simp⟩)

#print axioms tcp_pull_reports_quiet
#print axioms end_egress_poll_quiet

end StackGlue.Poll
