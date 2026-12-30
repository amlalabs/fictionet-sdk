import StackProofs.Top.Accept.PollRests
import TcpLayer.Top.Wake.TextRest

/-! # After a poll that sends, text that waits counts from that poll at the latest

The poll leaves TCP at rest, or with a time on the text that it holds back (`TcpDueKept.polled_rests`). In both, text that
waits counts from the clock of the poll (`TcpDueKept.text_polled`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p} {nm : Nat}

/-- **A poll that sends** leaves no text waiting that counts from later than the poll. -/
theorem TcpDueKept.text_polled (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (sending : sends (shownBy call) = true)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val)
    (timed : TcpTop.TextTimed p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host n.base.mtu))
    (waited : TcpTop.WaitedOn n.base.tcpCfg n.base.tcpKey n.base.cookieKey n.base.mtu n.tcpLog [] nm) :
    TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host n.base.mtu) nm
      after.ifaceState.stack.last_now.val := by
  rcases kept.polled_rests reached there call sending with ⟨_, rests⟩ | off
  · exact (TcpTop.TextSince.of_rest there.tcp.1 rests waited).later early
  · exact (TcpTop.TextSince.of_timed there.tcp.1 timed off waited).later early

#print axioms TcpDueKept.text_polled

end StackAccept
