import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Wake.TextWaited

/-! # Text waits since the program's polls

A poll of the program at `t` that left the text of a connection waiting starts its wait at `t` or before. As long as the
text waits, TCP counts from no later time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The text of every connection that waited after a poll of the program, and all the time since, counts its wait from
that poll at the latest. No poll was later than the clock of the stack. -/
def TextSincePolls {p : PublicProfile} (state : p.State) (m : PublicModel p) (g : Program) : Prop :=
  ∀ t before, (t, before) ∈ g.polledAt → t ≤ state.ifaceState.stack.last_now.val ∧ ∃ since, m.tcpLog = before.tcpLog ++ since ∧ ∀ nm,
    TcpTop.WaitedOn m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu before.tcpLog since nm →
    TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu) nm t

end StackAccept
