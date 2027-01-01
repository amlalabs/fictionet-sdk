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

/-- When the interface has taken a list of addresses, IP has only addresses the interface shows. When the interface held the addressing
already, IP had only those before (`held`). -/
theorem set_ip_addrs_held {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {cidrs : Slice fictionet_core.addresses.Cidr} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (true, next))
    (held : InterfaceHolds before.ifaceState next.cx.asked →
      HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.asked)) :
    HeldIn next.stack.ip (heldBy next.cx.asked) := by
  rcases set_ip_addrs_run ran with ⟨no, -⟩ | ⟨no, -⟩ | ⟨-, a, mid, _, configured, rfl, addressing⟩ |
    ⟨-, clear, _, rfl, same⟩
  · cases no
  · cases no
  rotate_left
  · rw [same]; exact held ⟨clear, same⟩
  obtain ⟨bounds, _, frames⟩ := ipNativeUnifiedRel_commitReadback (reached_ip reached)
  have held := HeldIn.installed (p := p) (public_configure_accepted bounds frames configured)
  rw [← addressing] at held
  exact held

/-- **A configuration on IP's log has only addresses of the interface's addressing after the call.** -/
theorem PublicCall.commits_held {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) {seen : List (PublicObservation p)} (shown : call.LowerShown seen) :
    ∀ change, .evolved (.commit change) ∈ PublicObservation.ipSteps seen →
      RulesHeldIn (heldBy after.ifaceState.cx.asked) change.addrs4 change.six := by
  intro change here
  have polled (quiet : ∃ prior, PublicPollQuiet before after seen prior call.Tells) :
      RulesHeldIn (heldBy after.ifaceState.cx.asked) change.addrs4 change.six := by
    obtain ⟨_, quiet⟩ := quiet
    obtain ⟨_, _, _, _, timed, due, same, -, rfl⟩ := quiet.commitOfRoutes change here
    have held := HeldIn.installed (timed.routes_due_installed due)
    rw [same, ← quiet.addressing] at held
    exact held.commit
  cases call with
  | poll | pollEgress | pollIngressSingle | applyRoutes => exact polled shown
  | setIpAddrs =>
    obtain ⟨_, gives, context, other, rfl⟩ := PublicCall.commit_given shown here
    have held := (set_ip_addrs_held reached gives fun holds => absurd holds other).commit
      (before := clocked before.ifaceState.stack)
    rw [← context] at held
    exact held
  | setHardwareAddr | learnNeighbour4 => obtain ⟨ip, -⟩ := shown; rw [ip] at here; cases here
  | setAnyIp | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 =>
    obtain ⟨-, _, -, ip⟩ := shown; rw [ip] at here; simp at here
  | _ => obtain ⟨-, ip⟩ := shown; rw [ip] at here; simp at here

/-- **After every public call** IP has only addresses the interface shows. -/
theorem HeldIn.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)}
    (held : HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.asked))
    (reached : PublicReached p before m)
    (valid : call.Valid p m next seen) (there : PublicReached p after next) (saw : call.Saw m next seen) :
    HeldIn after.ifaceState.stack.ip (heldBy after.ifaceState.cx.asked) := by
  by_cases gave : ∃ asked, shownBy call = .addresses asked true
  · obtain ⟨asked, gave⟩ := gave
    cases call <;> simp only [shownBy, ProgramCall.addresses.injEq, reduceCtorEq] at gave
    case setIpAddrs =>
      obtain ⟨-, rfl⟩ := gave
      obtain ⟨_, _, _, _, gives, -, -, ⟨no, -⟩ | ⟨-, told⟩⟩ := saw.addresses
      · cases no
      rw [told.kept.addressing]
      exact (set_ip_addrs_held reached gives fun _ => held).carried told.reached there told.follows.base told.follows.ipLog
        fun change here => nomatch (give_ip_addrs_applies gives).symm.trans (told.kept.commitOfRoutes change here).1
  · have same : heldBy after.ifaceState.cx.asked = heldBy before.ifaceState.cx.asked := by
      funext v6
      rw [call.addresses_after v6]
      split
      · exact absurd ⟨_, ‹_›⟩ gave
      · rfl
    have commits := PublicCall.commits_held call reached saw.lowerShown
    rw [same] at commits ⊢
    exact held.carried reached there valid.follows.base valid.follows.ipLog commits

#print axioms PublicCall.commits_held
#print axioms HeldIn.step

end StackAccept
