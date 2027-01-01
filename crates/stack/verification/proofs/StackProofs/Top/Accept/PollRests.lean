import StackProofs.Top.Accept.SettledPollDue
import TcpLayer.Top.Wake.TextQuiet
import TcpLayer.Top.Wake.TextRunTimers

/-! # How a poll leaves TCP

A poll that sends ends with TCP at rest, or with the device full and the text TCP holds back given its time
(`egress_loop_tcp_ends`). The sweep after the loop leaves both (`TcpDueKept.polled_rests`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p}

/-- The loop of a poll that sends and its sweep. -/
private theorem loop_rests {start mid : p.State} {next : p.Sockets} {now : fictionet_core.Time}
    {isIp udpEmpty received changed swept noFull : Bool} {clock : U64}
    (loop : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start mid received changed noFull)
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (at_ : mid.ifaceState.stack.last_now = clock) (time : next.tcp.now = clock) :
    (∃ t, TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu next.tcp.host n.base.mtu) t) ∨
      next.tcp.host.text_untimed = false := by
  subst at_
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  have swept_ {I} := end_egress_poll_keeps p.storage.tcpMemory (tcp := p.tcp) (udp := p.udp) (I := I) (ss := mid.sockets) (after := next)
    (swept := swept) (now := mid.ifaceState.stack.last_now)
  have kept := (swept_ (I := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) sweep trivial).2.2
  rcases egress_loop_tcp_ends laws loop here covers (kept.symm.trans time) with rests | ⟨_, _, -, waits, timers⟩
  · obtain ⟨⟨_, public_, synced, _⟩, -⟩ := loop.keeps laws here .nothing fun _ _ => trivial
    obtain ⟨_, _, _, rests⟩ := sweep_tcp_rests public_ synced rests sweep
    exact .inl ⟨_, rests.frame (next := tcpAtMtu next.tcp.host n.base.mtu)
      { rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩ } fun _ => rfl⟩
  · exact .inr (swept_ (I := fun host => host.text_untimed = false) (fun _ off run => (TcpTop.pull_keeps_timed run).trans off)
      (fun off _ run => (TcpTop.settle_keeps_timed p.storage.tcpLayer run).trans off) sweep
      ((TcpTop.run_timers_keeps_timed timers).trans (TcpTop.held_text_waits_timed waits))).1

/-- **A poll that sends** leaves TCP at rest, or with a time on all text that it holds back. -/
theorem TcpDueKept.polled_rests (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (sending : sends (shownBy call) = true) :
    (∃ t, TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host n.base.mtu) t) ∨
      after.sockets.tcp.host.text_untimed = false := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, entry, loop, answered, sweep, _, same, _⟩ := poll_answered ran 0#usize
    exact loop_rests answered sweep (kept.at_loop reached there ran entry loop same) (congrArg
      (·.ifaceState.stack.last_now) same) (reached.poll_sets_tcp_clock ran)
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, run, answered, _⟩ := poll_egress_answered ran
    exact loop_rests answered run.sweep (kept.at_egress_loop reached there run) (congrArg
      (·.ifaceState.stack.last_now) run.final).symm (reached.poll_egress_sets_tcp_clock ran)
  | _ => cases sending

#print axioms TcpDueKept.polled_rests

end StackAccept
