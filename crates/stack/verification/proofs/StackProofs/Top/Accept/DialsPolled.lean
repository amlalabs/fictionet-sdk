import StackProofs.Top.Accept.PollRests
import TcpLayer.Top.Calls.FirstPollNumbers

/-! # After a poll no dial is without its number

A poll that sends leaves TCP at rest, or with a time on the text that it holds back (`TcpDueKept.polled_rests`). A poll of
one frame always ends with the walk that gives that time. No dial is without a number then
(`TcpDueKept.dials_polled`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m n : PublicModel p}

/-- A poll of one frame leaves a time on all text that TCP holds back. -/
private theorem single_timed {timestamp : fictionet_core.Time} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : after.sockets.tcp.host.text_untimed = false := by
  have ends {set next : p.Sockets} {now : U64} {swept : Bool}
      (finish : sockets.upper.SocketSet.finish_poll p.tcp p.udp set now = ok (swept, next)) :
      next.tcp.host.text_untimed = false := by
    obtain ⟨_, waits, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp finish
    exact (finish_egress_poll_keeps (I := fun host => host.text_untimed = false) p.storage.tcpMemory
      (fun off run => (TcpTop.pull_keeps_timed run).trans off)
      (fun off _ run => (TcpTop.settle_keeps_timed p.storage.tcpLayer run).trans off)
      sweep (TcpTop.held_text_waits_timed waits)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, receive⟩ := ingress_single_run_iff.1 ran
  cases receive with
  | empty _ _ finish _ => have ended := ends finish; exact ended
  | frame _ _ _ _ _ _ _ finish _ => exact ends finish

/-- **A poll** leaves no open dial without a number. -/
theorem TcpDueKept.dials_polled (kept : TcpDueKept before) (reached : PublicReached p before m)
    (there : PublicReached p after n) (call : PublicCall p before after) (polling : polls (shownBy call) = true)
    {i : Usize} {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (slot : TcpLayerTopInv.SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host i row)
    (open_ : row.state ≠ .Closed) : ¬ TcpTop.DialRow none row := by
  have ends : (∃ t, TcpTop.RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu after.sockets.tcp.host n.base.mtu) t) ∨ after.sockets.tcp.host.text_untimed = false := by
    cases call with
    | poll _ _ _ ran => exact kept.polled_rests reached there (.poll _ _ _ ran) rfl
    | pollEgress _ _ _ ran => exact kept.polled_rests reached there (.pollEgress _ _ _ ran) rfl
    | pollIngressSingle _ _ _ ran => exact .inr (single_timed ran)
    | _ => cases polling
  obtain ⟨rel, -, -, dials⟩ := there.tcp
  rcases ends with ⟨_, rests⟩ | timed
  · exact TcpTop.numbered_of_rest rel dials.marked rests slot open_
  · exact TcpTop.numbered_of_timed rel dials.marked timed slot open_

#print axioms TcpDueKept.dials_polled

end StackAccept
