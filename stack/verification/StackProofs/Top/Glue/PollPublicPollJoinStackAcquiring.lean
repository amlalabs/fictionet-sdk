import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # The acquisition mark of a public poll

`set_acquiring4` writes one field of the IP host. IP hears it as a call from above, which
the transports do not see. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private theorem ip_set_acquiring4_host {R MB : Usize} {ip after : StackDriven.IpState R MB} {enabled : Bool}
    (ran : fictionet_layer_ip.Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) ip enabled = ok after) :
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
  have called : IpNativeCall (.acquiring (match before.ifaceState.stack.link.medium with | .Ethernet => active | .Ip => false))
      before.ifaceState.stack.last_now before.ifaceState.stack.ip ip := .acquiring native
  obtain ⟨mode, fields⟩ := ip_set_acquiring4_host (ip := before.ifaceState.stack.ip) native
  generalize (match before.ifaceState.stack.link.medium with | .Ethernet => active | .Ip => false) = mark at reached
  have alone : LowerAlone [] [.above (.call (.acquiring mark))] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨point, goesOn, owed⟩ := at_.lower.owed.quiet (more := [.evolved (.normal (.setAcquiring4 mark))])
    (by exact trivial) called
    (by rw [fields]; exact fun family => .refl family _) (.inl (by rw [fields])) (.inl (by rw [fields]; rfl))
    (by rw [fields]) (by rw [fields]) (by rw [fields]) rfl
  refine .lower_alone (owed := point) goesOn (applied := m.applied) (target := m.linkTarget) (le := [])
    (ie := [.evolved (.normal (.setAcquiring4 mark))]) at_ ?_ alone rfl rfl ⟨synced, (ipOwedOutputs_append _ _).trans (List.append_nil _), alone.units rfl⟩
  refine ⟨?_, ready, ⟨at_.lower.sources.1, at_.lower.sources.2, at_.lower.sources.3, at_.lower.sources.4⟩,
    at_.lower.anyIpCopied.trans (by rw [fields]), at_.lower.medium, at_.lower.marked, at_.lower.deviceMtu, at_.lower.maxTime,
    at_.lower.timeRead, at_.lower.installed.of_same routes, owed⟩
  simp only [PublicModel.lowerWent, List.append_nil]
  rcases at_.lower.lower with staged | aligned
  · exact .inl ⟨staged.link, staged.targetTime, reached, by change ip.host.now.val ≤ _; rw [clock]; exact staged.clock⟩
  · exact .inr ⟨aligned.link, reached, by change ip.host.now.val ≤ _; rw [clock]; exact aligned.clock⟩

#print axioms public_acquiring_law

end StackGlue.Poll
