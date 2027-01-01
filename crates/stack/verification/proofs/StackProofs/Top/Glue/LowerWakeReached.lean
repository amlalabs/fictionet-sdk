import StackProofs.Effect.Stack.LowerWake
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollReturnsInsideSearch
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollWake

/-! # The wake of the layers below the transports, in a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- **`Stack::lower_wake` is now while IP owes the host itself a message**, and else the lesser of Link's and IP's wakes. -/
theorem PublicReached.lower_wake (reached : PublicReached p state m) {link ip : U64}
    (linkRun : p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok link)
    (ipRun : (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok ip) :
    ∃ place lower, tx.Stack.first_owed_inside p.link.mem p.ip.mem state.ifaceState.stack = ok place ∧
      place ≤ state.ifaceState.stack.ip.host.icmp.len ∧ Stack.lower_wake p.link.mem p.ip.mem state.ifaceState.stack = ok lower ∧
      lower.val = if place < state.ifaceState.stack.ip.host.icmp.len then 0 else min link.val ip.val := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := reached.lower.lower.ip
  obtain ⟨place, first, most⟩ := first_owed_inside_returns atSt.routedAt
  replace first := (StackEffect.Tx.first_owed_inside_link (s := state.ifaceState.stack)
    (t := unlimitedStack state.ifaceState.stack) rfl (LinkLayerTop.limited_medium ..) 0#usize).symm.trans first
  refine ⟨place, _, first, most, StackEffect.lower_wake_eq linkRun ipRun first, ?_⟩
  split
  · rfl
  · exact wake_min_val link ip

#print axioms PublicReached.lower_wake

end StackGlue.Poll
