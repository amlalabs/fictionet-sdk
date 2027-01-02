import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollEndRest
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollNativeFragment6
import IpLayer.Top.Routed.PrepareWaits
import StackProofs.Top.Glue.InsideRest
import StackProofs.Top.Glue.TransportStepFullLink

/-! # IP's wake is past the clock where the egress loop ends

`egress_loop_ip_later`: when no step of the loop answered Full, IP's wake is after the clock of the stack at the
state the loop left. The last preparation of IP in a drain leaves IP at rest (`IpRest`), and what the transports send
after it, over the link or inside the host, keeps it so. The loop stops only when IP has no message ready. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp udpEmpty : Bool}

/-- After a step below the transports that had nothing to send. -/
theorem PublicLoopState.lower_nothing_ip {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip}
    (here : PublicLoopState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Nothing, stack, dev')) : IpRest
        stack := by
  have laws := StackDriven.ipMem_laws (im := p.ip)
  obtain ⟨⟨_, at_, _⟩, _⟩ := here
  obtain ⟨_, _, _, _, _, _, live⟩ := at_.ipRel.1
  have clock : s.stack.ip.host.now.val ≤ s.stack.last_now.val := at_.lower.ready.ipClock
  have half : s.stack.last_now.val < U64.max / 2 := at_.clock_early
  have most : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have small : s.stack.last_now.val < U64.max := by omega
  have asked {o ip} (ran : (ipTakes p.ip).LayerInst.prepare s.stack.ip s.stack.last_now = ok (o, ip)) :
      IpLayerTop.RestAt (ipMem p.ip) ip s.stack.last_now :=
    ⟨by omega, IpLayerTop.prepare_clock_le laws at_.lower.ready.ipClock small ran,
      live.routedAt.prepare_waits (by rw [Machines.callNow_val]; dsimp only; omega) ran,
      .prepare laws at_.lower.ready.ipClock small ran⟩
  obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run at_.lower.ready (lower_step_nothing_prepared run)
  unfold IpRest
  rw [show stack.last_now = s.stack.last_now by rw [same]]
  generalize none_ : (none : Option tx.LowerStep) = plan at prepared
  cases prepared with
  | idle _ ran => exact asked ran
  | link | ip => cases none_
  | @refused _ _ _ _ why _ _ ran _ dropped _ => exact (asked ran).unsent laws (why := why) dropped
  | deferred _ ran _ _ _ kept => exact (asked ran).deferred_for laws kept

theorem ip_rest_kept : RestKept p isIp now IpRest where
  lookups := fun rest => rest
  lower here := here.1.lower_nothing_ip
  tcp := fun rest on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := tcp_step_full_link step; exact rest.same clock ip
    obtain ⟨stayed, -⟩ | ⟨clock, ip | ⟨_, _, _, wrapped⟩⟩ := tcp_step_sent_ip_step step
    · exact stayed.rest rest
    · exact rest.same clock ip
    · exact IpRest.wrap rest clock wrapped
  udp := fun rest on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := udp_step_full_link step; exact rest.same clock ip
    obtain ⟨stayed, -⟩ | ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    · exact stayed.rest rest
    cases ops <;> first | exact rest.same clock ‹_› | exact IpRest.wrap rest clock ‹_›

/-- **IP's wake is past the clock where the loop ends**, when no step of it answered Full. -/
theorem egress_loop_ip_later (laws : PublicPollStepLaws p) {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) {wake : U64}
    (woke : (ipTakes p.ip).LayerInst.wake out.ifaceState.stack.ip = ok wake) :
    out.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨-, quiet, rest⟩ := run.rests ip_rest_kept laws none here
  have early := rest.early
  have behind : out.ifaceState.stack.ip.host.now.val ≤ _ := rest.clock
  have later := rest.waits.wake_later (StackEffect.of_owes_nothing quiet).1 (by rw [Machines.callNow_val]; omega) woke
  rw [Machines.callNow_val] at later
  omega

end StackGlue.Poll
