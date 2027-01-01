import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.LateIp
import StackProofs.Top.Accept.LateLink
import StackProofs.Top.Accept.LateLookup
import StackProofs.Top.Accept.LateSolicitation
import StackProofs.Top.Accept.LateTcpAck
import StackProofs.Top.Accept.LateTcpAgain
import StackProofs.Top.Accept.LateTcpEnded
import StackProofs.Top.Accept.LateTcpExpired
import StackProofs.Top.Accept.LateTcpOverride
import StackProofs.Top.Accept.LateTcpProbe
import TcpLayer.Top.Wake.PutOffWakes

/-! # At rest, nothing is late

`not_late_at_rest`: in a stack that stands and rests at `t`, nothing that the records owe is late at `t`. The
polls that may have left data waiting are those the program made, and one more, not before the clock of the stack, with
the records as they are: a question for the next poll counts as one. From it come `PollDoes.late` for a poll in which the
device took every frame (`Stood.late`) and `WakesFor.late` (`CallRan.wakeLate`). Each arm of `Late` has a file of its own;
what TCP has to send and is late was put off, and what was put off is held. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {t : Nat}

/-- What TCP put off is held at the time of the rest: a stack whose TCP put something off has a wake, so that time is one
of the clock. -/
private theorem held_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    {nm : fictionet_interface_streams.tcp.TcpName} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm)) : Held s r False t (connectionPath r nm c) := by
  obtain ⟨w, run, past⟩ := rest.tcp_wake stood.with_.reached stood.with_.table.ready
  have some_ := TcpTop.wake_set_by_put_off stood.with_.reached.tcp.1 run put
  have most : w.val ≤ U64.max := by scalar_tac
  have same : msOf ((t * 1000 : Nat) : Int) = t := by unfold msOf; omega
  rw [← same] at rest ⊢
  exact put_off_held stood rest current put

theorem not_late_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {polled : List (Nat × Records)}
    (seen : ∀ x ∈ polled, x ∈ g.polledAt ∨ (state.ifaceState.stack.last_now.val ≤ x.1 ∧ x.2 = r)) :
    ¬ Late codeOffsets s r polled False False t := by
  rintro (late | late | ⟨ether, -, late⟩ | late | ⟨nm, cs, c, log, named, reads, now_, took, live, late, free⟩ | ⟨nm, late⟩)
  · exact link_not_late_at_rest stood (stood.lower rest) late
  · exact solicitation_not_late_at_rest stood (stood.lower rest) late
  · exact lookup_not_late_at_rest stood (stood.lower rest) ether late
  · exact ip_not_late_at_rest stood (stood.lower rest) late
  · rw [or_self] at free
    refine free (held_at_rest stood rest ⟨cs, c, log, named, reads, now_, took, rfl⟩ ?_)
    cases late with
    | ack i x more came owes over none_ =>
      exact late_ack_put_off stood rest
        ⟨cs, c, log, named, reads, now_, took, live, i, x, more, came, owes, over, none_⟩
    | again y waits over =>
      exact late_again_put_off stood rest ⟨cs, c, log, named, reads, now_, took, live, y, waits, over⟩
    | expired not_ y waits may =>
      exact late_expired_put_off stood rest ⟨cs, c, log, named, reads, now_, took, live, not_, y, waits, may⟩
    | probe since stands over spaced may free =>
      exact late_probe_put_off stood rest
        ⟨cs, c, log, named, reads, now_, took, live, since, stands, over, spaced, may, free⟩
    | override since k long stands from_ over free =>
      refine late_override_put_off stood rest
        ⟨cs, c, log, named, reads, now_, took, live, since, k, long, stands, ?_, over, free⟩
      rcases from_ with ⟨before, there, then_⟩ | came
      · exact (seen _ there).symm.imp And.left fun polled => .inl ⟨before, polled, then_⟩
      · exact .inr (.inr came)
    | keepAlive on up idle ends first over =>
      exact late_keep_alive_put_off stood rest
        ⟨cs, c, log, named, reads, now_, took, live, on, up, idle, ends, first, over⟩
  · exact not_should_end_at_rest stood rest late

end StackAccept.FinalOpen
