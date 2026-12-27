import StackProofs.Top.Accept.SettledPollDue
import TcpLayer.Top.Wake.TextRest
import TcpLayer.Top.Wake.TextRunTimers

/-! # After a poll that sends, text that waits counts from that poll at the latest

The poll ends with TCP at rest, or with the device full and the text TCP holds back given its time
(`egress_loop_tcp_ends`). In both, text that waits counts from the clock of the poll (`TcpDueKept.text_polled`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p} {nm : Nat}

/-- The loop of a sending poll and its sweep. -/
private theorem loop_text_polled {start mid : p.State} {next : p.Sockets} {now : time.Instant}
    {isIp udpEmpty received changed swept noFull : Bool} {clock : U64}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed noFull)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (at_ : mid.ifaceState.stack.last_now = clock) (time : next.tcp.now = clock) (there : PublicTcpReached p next.tcp n)
    (early : next.tcp.host.clock.val ≤ clock.val)
    (timed : TcpTop.TextTimed p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu next.tcp.host n.base.mtu))
    (waited : TcpTop.WaitedOn n.base.tcpCfg n.base.tcpKey n.base.cookieKey n.base.mtu n.tcpLog [] nm) :
    TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu next.tcp.host n.base.mtu) nm clock.val := by
  subst at_
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  have swept_ {I} := end_egress_poll_keeps (tcp := p.tcp) (udp := p.udp) (I := I) (ss := mid.sockets) (after := next)
    (swept := swept) (now := mid.ifaceState.stack.last_now)
  have kept := (swept_ (I := fun _ => True) (fun _ _ _ => trivial) (fun _ _ => trivial) sweep trivial).2.2
  rcases egress_loop_tcp_ends laws loop here covers (kept.symm.trans time) with rests | ⟨_, _, -, waits, timers⟩
  · obtain ⟨⟨_, public_, synced, _⟩, -⟩ := loop.keeps laws here .nothing fun _ _ => trivial
    obtain ⟨_, _, _, rests⟩ := sweep_tcp_rests public_ synced rests sweep
    have rests := rests.frame (next := tcpAtMtu next.tcp.host n.base.mtu)
      { rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩ } fun _ => rfl
    exact (TcpTop.TextSince.of_rest there.1 rests waited).later early
  · have off := (swept_ (I := fun host => host.text_untimed = false) (fun _ off run => (TcpTop.pull_keeps_timed run).trans off)
      (fun off run => (TcpTop.settle_keeps_timed run).trans off) sweep
      ((TcpTop.run_timers_keeps_timed timers).trans (TcpTop.held_text_waits_timed waits))).1
    exact (TcpTop.TextSince.of_timed there.1 timed off waited).later early

/-- **A poll that sends** leaves no text waiting that counts from later than the poll. -/
theorem TcpDueKept.text_polled (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (sending : sends (shownBy call) = true)
    (early : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val)
    (timed : TcpTop.TextTimed p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host n.base.mtu))
    (waited : TcpTop.WaitedOn n.base.tcpCfg n.base.tcpKey n.base.cookieKey n.base.mtu n.tcpLog [] nm) :
    TcpTop.TextSince p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host n.base.mtu) nm
      after.ifaceState.stack.last_now.val := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, entry, loop, answered, sweep, _, same, _⟩ := poll_answered ran 0#usize
    exact loop_text_polled answered sweep (kept.at_loop reached there ran entry loop same) (congrArg
      (·.ifaceState.stack.last_now) same) (reached.poll_sets_tcp_clock ran) there.tcp early timed waited
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, run, answered, _⟩ := poll_egress_answered ran
    exact loop_text_polled answered run.sweep (kept.at_egress_loop reached there run) (congrArg
      (·.ifaceState.stack.last_now) run.final).symm (reached.poll_egress_sets_tcp_clock ran) there.tcp early timed
      waited
  | _ => cases sending

#print axioms TcpDueKept.text_polled

end StackAccept
