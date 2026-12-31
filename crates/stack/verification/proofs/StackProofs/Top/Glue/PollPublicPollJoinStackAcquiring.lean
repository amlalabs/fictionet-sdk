import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTime
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.StaysInsideGrown

/-! # The acquisition mark of a public poll

`set_acquiring4` writes one field of the IP host. IP hears it as a call from above, which
the transports do not see. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private theorem ip_set_acquiring4_host {im : IpMemory} {ip after : StackDriven.IpState im} {enabled : Bool}
    (ran : fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem im) ip enabled = ok after) :
    ∃ mode, after.host = { ip.host with acquiring4 := mode } := by
  unfold fictionet_layer_ip.Ip.set_acquiring4 at ran
  cases enabled <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;>
    (obtain rfl := Library.ok_inj ran; exact ⟨_, rfl⟩)

theorem public_acquiring_law (p : PublicProfile) : PublicAcquiringLaw p := by
  intro before active next run m at_ synced
  obtain ⟨ready, _⟩ := set_acquiring4_keeps_ready run at_.lower.ready
  have routes := set_acquiring4_keeps_installed_routes run
  obtain ⟨ip, native, _, reached⟩ := at_.lower.lower.ip.set_acquiring4_step
    (match before.ifaceState.stack.link.medium with | .Ethernet => active | .Ip => false)
  have written : next = { before.ifaceState.stack with ip } := by
    unfold Stack.set_acquiring4 at run
    cases medium : before.ifaceState.stack.link.medium <;>
      simp only [medium, Bool.and_true, Bool.and_false] at native run <;>
      rw [native, Std.bind_ok] at run <;> exact (Library.ok_inj run).symm
  subst written
  have clock : ip.host.now = before.ifaceState.stack.ip.host.now := ip_set_acquiring4_keeps_now native
  obtain ⟨mode, fields⟩ := ip_set_acquiring4_host (ip := before.ifaceState.stack.ip) native
  generalize (match before.ifaceState.stack.link.medium with | .Ethernet => active | .Ip => false) = mark at reached
  have alone : LowerAlone [] [.above (.call (.acquiring mark))] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine .lower_alone (owed := ⟨ip⟩) (applied := m.applied) (target := m.linkTarget) (le := [])
    (ie := [.evolved (.normal (.setAcquiring4 mark))]) at_ ?_ (StaysInside.quiet · (List.forall_mem_singleton.mpr rfl)) alone rfl
        rfl rfl rfl
    (fun e he => by obtain rfl := List.mem_singleton.mp he; exact (ipEvQuiet_of_normal (apart := True) _).1)
    (fun _ h => nomatch h) (by rw [List.append_nil]; exact .refl _ _)
    (have at_time := ipNativeRouted_at_untimed rfl _
     .call at_time (IpLayerTop.ipOwnClock_onTime.1 (at_.lower.lower.ip.calledInTime reached at_time).onTime)) (fun _ h => nomatch h)
    ⟨synced, ⟨(ipOwedOutputs_append _ _).trans (List.append_nil _), alone.unasked rfl⟩, rfl, .same (List.append_nil _)⟩
  refine { at_.lower with
    lower := ?_, ready, sources := { at_.lower.sources with }, anyIpCopied := at_.lower.anyIpCopied.trans (by rw [fields])
    installed := at_.lower.installed.of_same routes, owed := ⟨rfl⟩
    held := at_.lower.held.same_link rfl (by simp only [liveAddrs4, fields]) (by simp only [givenGateways, fields])
      (configured6 := by simp only [ipConfiguredCidrs6, fields])
    arp := at_.lower.arp.frame rfl (List.append_nil _) rfl }
  simp only [PublicModel.lowerWent, List.append_nil]
  rcases at_.lower.lower with staged | aligned
  · exact .inl ⟨staged.link, staged.targetTime, reached, by change ip.host.now.val ≤ _; rw [clock]; exact staged.clock⟩
  · exact .inr ⟨aligned.link, reached, by change ip.host.now.val ≤ _; rw [clock]; exact aligned.clock⟩

#print axioms public_acquiring_law

end StackGlue.Poll
