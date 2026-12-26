import StackProofs.Top.Accept.SettledKept
import StackProofs.Top.Accept.SettledPollDue
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollLowerCrossed
import TcpLayer.Top.Wake.PutOffSince

/-! # A poll that sends leaves nothing put off from before

TCP is at rest where the loop ends, or its timers ran at the time of the poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (PutOffSince)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p}

local notation "tcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem loop_put_off_since {start mid : p.State} {next : p.Sockets} {now : time.Instant}
    {isIp udpEmpty received changed swept : Bool}
    (loop : EgressLoopRun p.driver now p.tcp p.udp isIp udpEmpty start mid received changed)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp mid.sockets = ok (swept, next))
    (start_ : PublicLoopState p isIp start ∧ TcpDueCovers p start.sockets.tcp start.ifaceState.stack.last_now)
    (time : next.tcp.now = mid.ifaceState.stack.last_now) :
    PutOffSince tcpMem mid.ifaceState.stack.last_now.val next.tcp.host := by
  have laws := public_poll_step_laws p
  obtain ⟨here, covers⟩ := start_
  have clock := (finish_egress_poll_keeps (I := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) sweep trivial).2.2
  refine (finish_egress_poll_keeps (fun put run => put.pull p.storage.tcpLayer run)
    (fun put run => put.settle p.storage.tcpLayer run) sweep ?_).1
  obtain ⟨_, answered, _⟩ := egress_loop_answered loop
  rcases egress_loop_tcp_ends laws answered here covers (clock.symm.trans time) with
    ⟨-, _, late, rests⟩ | ⟨_, _, ⟨_, at_, synced, _⟩, waits, timers⟩
  · obtain ⟨_, at_, synced, medium⟩ := here
    obtain ⟨_, _, _, _, seen, synced, _⟩ :=
      public_egress_loop_ran laws (by rw [at_.lower.medium]; exact medium) loop at_ synced
    exact .of_rests (seen.there.tcp_rel synced) rests late
  · obtain ⟨_, start_, _⟩ := here
    have small := stack_time_half start_.lower.maxTime
    rw [← (egress_loop_keeps_ready loop start_.lower.ready).2.2] at small
    exact callTime_eq_val_of_lt_max (small.trans_le (Nat.div_le_self _ _)) ▸ .timers_ran (at_.tcp_rel synced) waits timers

/-- **What TCP has put off after a poll that sends**, it put off at the time of that poll. -/
theorem put_off_since_poll {call : PublicCall p before after} (due : TcpDueKept before)
    (reached : PublicReached p before m) (there : PublicReached p after n) (sending : PublicCall.isSendingPoll call = true) :
    PutOffSince tcpMem after.ifaceState.stack.last_now.val after.sockets.tcp.host := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, entry, loop, _, sweep, _, same, _⟩ := poll_answered ran 0#usize
    have iface := congrArg (·.ifaceState) same
    have clock := reached.poll_sets_tcp_clock ran
    rw [← iface] at clock ⊢
    exact (loop_put_off_since loop sweep (due.at_loop reached there ran entry loop same) clock :)
  | pollEgress _ _ _ ran =>
    obtain ⟨_, _, _, _, _, _, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).mp ran
    have clock := reached.poll_egress_sets_tcp_clock ran
    have iface := congrArg (·.ifaceState) run.final
    rw [iface] at clock ⊢
    exact (loop_put_off_since run.loop run.sweep (due.at_egress_loop reached there run) clock :)
  | _ => cases sending

#print axioms put_off_since_poll

end StackAccept
