import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Wake.TextTimed
import TcpLayer.Top.Wake.TextWaited

/-! # Text waits since the program's polls

A poll of the program at `t` that left the text of a connection waiting starts its wait at `t` or before. As long as the
text waits, TCP counts from no later time. Beside it stands what TCP's own mark of untimed text means
(`TcpTop.TextTimed`): with it off, text that waits counts from TCP's clock at the latest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Since when text waits, between two calls. -/
structure TextSincePolls {p : PublicProfile} (state : p.State) (m : PublicModel p) (g : Program) : Prop where
  timed : TcpTop.TextTimed p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
  /-- The text of every connection that waited after a poll of the program, and all the time since, counts its wait from
  that poll at the latest. No poll was later than the clock of the stack, and TCP's log at the poll was a host's. -/
  polls : ∀ t before, (t, before) ∈ g.polledAt → t ≤ state.ifaceState.stack.last_now.val ∧
    (∃ host events, TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
      m.base.tcpKey m.base.cookieKey m.base.mtu host before.tcpLog events) ∧
    ∃ since, m.tcpLog = before.tcpLog ++ since ∧ ∀ nm,
      TcpTop.WaitedOn m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu before.tcpLog since nm →
      TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu) nm t

end StackAccept
