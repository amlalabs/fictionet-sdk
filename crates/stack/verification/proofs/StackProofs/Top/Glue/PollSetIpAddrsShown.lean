import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! # What an accepted `set_ip_addrs` configures is what the interface shows after it

It configures nothing when the interface holds the addressing already. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem set_ip_addrs_shown {im : IpMemory} {before next : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (true, next)) {addrs v4 n4 v6 n6 routing}
    (listed : given.GivenAddrs.of cidrs = ok (some addrs))
    (split : given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (routed : given.GivenRoutes.routing before.cx.given_routes addrs = ok routing) :
    next.cx.asked = ⟨v4, n4, v6, n6, routing⟩ ∧
      (¬ InterfaceHolds before ⟨v4, n4, v6, n6, routing⟩ →
        Stack.configure lm.mem im.mem before.stack v4 n4 v6 n6 routing = ok (true, next.stack)) := by
  rcases set_ip_addrs_made ran with ⟨-, no, -⟩ | ⟨_, _, _, _, _, _, mid, listed', split', -, routed', taken, rfl⟩
  · cases no
  cases Library.ok_inj (listed.symm.trans listed')
  cases Library.ok_inj (split.symm.trans split')
  cases Library.ok_inj (routed.symm.trans routed')
  rcases taken with ⟨holds, -, rfl⟩ | ⟨-, configured⟩
  · exact ⟨StackEffect.addressingOf_iff.mpr ⟨split, routed⟩, fun other => absurd holds other⟩
  have run := native_interface_configure_of_run configured
  have routes : mid.cx.given_routes = before.cx.given_routes := congrArg (·.cx.given_routes) run.returned
  exact ⟨StackEffect.addressingOf_iff.mpr ⟨split, routes ▸ routed⟩, fun _ => run.native⟩

/-- A list that is taken leaves no routes that wait for a poll. -/
theorem give_ip_addrs_applies {im : IpMemory} {before next : ifaceOn! lm im}
    {cidrs : Slice fictionet_core.addresses.Cidr}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (true, next)) : next.changed = false := by
  rcases set_ip_addrs_made ran with ⟨-, no, -⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨⟨clear, -⟩, -, rfl⟩ | ⟨-, configured⟩, rfl⟩
  · cases no
  · exact clear
  · exact congrArg (·.changed) (native_interface_configure_of_run configured).returned

#print axioms set_ip_addrs_shown
#print axioms give_ip_addrs_applies

end StackGlue.Poll
