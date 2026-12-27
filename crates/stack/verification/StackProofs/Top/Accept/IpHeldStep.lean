import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollNetTraceStepLowerShown
import StackProofs.Top.Glue.PollPublicRoutesInstalled

/-! # IP's addresses are the interface's, after every public call

A configuration on IP's log has only addresses of the interface's addressing after the call
(`PublicCall.commits_held`). So IP holds no other (`HeldIn.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- After an accepted `set_ip_addrs` IP has only addresses the interface shows. When the interface held the addressing
already, IP had only those before (`held`). -/
private theorem set_ip_addrs_held {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs before.ifaceState cidrs = ok (true, next))
    (held : InterfaceHolds before.ifaceState next.cx.addressing →
      HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.addressing)) :
    HeldIn next.stack.ip (heldBy next.cx.addressing) := by
  rcases set_ip_addrs_run ran with ⟨no, -⟩ | ⟨no, -⟩ | ⟨-, a, mid, _, configured, addressing, rfl⟩ |
    ⟨-, clear, _, rfl⟩
  · cases no
  · cases no
  rotate_left
  · exact held ⟨clear, rfl⟩
  obtain ⟨bounds, _, frames⟩ := ipNativeUnifiedRel_commitReadback (reached_ip reached)
  have held := HeldIn.installed (p := p) (public_configure_accepted bounds frames configured)
  rw [← addressing] at held
  exact held

/-- **A configuration on IP's log has only addresses of the interface's addressing after the call.** -/
theorem PublicCall.commits_held {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) {seen : List (PublicObservation p)} (shown : call.LowerShown seen) :
    ∀ change, .evolved (.commit change) ∈ PublicObservation.ipSteps seen →
      RulesHeldIn (heldBy after.ifaceState.cx.addressing) change.addrs4 change.six := by
  intro change here
  have polled (quiet : ∃ prior, PublicPollQuiet before after seen prior call.Tells) :
      RulesHeldIn (heldBy after.ifaceState.cx.addressing) change.addrs4 change.six := by
    obtain ⟨_, quiet⟩ := quiet
    obtain ⟨_, _, _, _, timed, due, same, -, rfl⟩ := quiet.commitOfRoutes change here
    have held := HeldIn.installed (timed.routes_due_installed due)
    rw [same, ← quiet.addressing] at held
    exact held.commit
  cases call with
  | poll | pollEgress | pollIngressSingle | pollMaintenance => exact polled shown
  | setIpAddrs _ answer _ _ ran =>
    obtain ⟨-, -, refused, accepted⟩ := shown
    cases answer with
    | false => rw [(refused rfl).2] at here; cases here
    | true =>
      rcases accepted rfl with ⟨-, -, none_⟩ | ⟨other, one⟩
      · rw [none_] at here; cases here
      rw [one] at here
      have is := IpEvolvedEv.commit.inj (IpNativeRoutedEv.evolved.inj (List.mem_singleton.mp here))
      subst is
      exact (set_ip_addrs_held reached (StackEffect.set_ip_addrs_ran ran).1 fun holds => absurd holds other).commit
  | setHardwareAddr | learnNeighbour4 => obtain ⟨ip, -⟩ := shown; rw [ip] at here; cases here
  | _ => obtain ⟨-, ip⟩ := shown; rw [ip] at here; simp at here

/-- **After every public call** IP has only addresses the interface shows. -/
theorem HeldIn.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)}
    (held : HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.addressing))
    (reached : PublicReached p before m) (addresses : AddressesHeld before.ifaceState.cx)
    (valid : call.Valid p m next seen) (there : PublicReached p after next) (shown : call.LowerShown seen) :
    HeldIn after.ifaceState.stack.ip (heldBy after.ifaceState.cx.addressing) := by
  by_cases gave : ∃ asked, shownBy call = .addresses asked true
  · obtain ⟨asked, gave⟩ := gave
    cases call <;> simp only [shownBy, ProgramCall.addresses.injEq, reduceCtorEq] at gave
    case setIpAddrs answer next _ ran =>
      obtain ⟨-, rfl⟩ := gave
      exact set_ip_addrs_held reached (StackEffect.set_ip_addrs_ran ran).1 fun _ => held
  · have same : heldBy after.ifaceState.cx.addressing = heldBy before.ifaceState.cx.addressing := by
      funext v6
      rw [call.addresses_after addresses v6]
      split
      · exact absurd ⟨_, ‹_›⟩ gave
      · rfl
    have commits := PublicCall.commits_held call reached shown
    rw [same] at commits ⊢
    exact held.carried reached there valid.follows.base valid.follows.ipLog commits

#print axioms PublicCall.commits_held
#print axioms HeldIn.step

end StackAccept
