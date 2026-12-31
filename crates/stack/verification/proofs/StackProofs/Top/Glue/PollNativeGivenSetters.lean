import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.AddressingSame
import Library
import LinkLayer.Effect.Decide
import IpLayer.Top.Given.Lists
import StackProofs.Acceptance.Wire

/-! # The native runs of the interface's address and route setters

`set_ip_addrs` refuses a list with nothing changed (`RefusedList`), or is one `configure`, left out when
the interface holds the addressing already, with the given list kept when accepted. `set_routes` keeps the stack, the
clock, the device MTU and the ports: it writes the route list, which the next poll installs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The lists `set_ip_addrs` refuses with nothing changed: one past the cap, one with more than four
addresses of a family, all that IP and the link hold, and one with an IPv6 address on a link whose MTU
is under 1280, which carries no IPv6 (RFC 8200 section 5). -/
def RefusedList (s : ifaceOn! lm im) (cidrs : Slice fictionet_core.addresses.Cidr) : Prop :=
  fictionet_layer_ip.given.GivenAddrs.of cidrs = ok none ∨
  ∃ addrs v4 n4 v6 n6, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
    fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
    (4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ s.stack.link.device_mtu.val < 1280))

/-- A list with at most four addresses of a family, its IPv6 addresses, if any, for a link of MTU
1280 or more, is not refused. -/
theorem RefusedList.not_taken {s : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    (refused : RefusedList s cidrs) {addrs v4 n4 v6 n6}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val)) : False := by
  rcases refused with none | ⟨_, _, _, _, _, listed', split', past⟩
  · cases Library.ok_inj (none.symm.trans listed)
  · cases Library.ok_inj (listed'.symm.trans listed)
    cases Library.ok_inj (split'.symm.trans split)
    omega

private theorem set_ip_addrs_refusal_iff (s : ifaceOn! lm im) (n4 n6 : Usize) :
    ((decide (n4 > fictionet_layer_ip.ADDRESSES) || decide (n6 > fictionet_layer_ip.ADDRESSES)) ||
      (decide (n6 > 0#usize) && decide (s.stack.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true ↔
      (4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ s.stack.link.device_mtu.val < 1280)) := by
  have least : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
    simp [fictionet_layer_link.nd.MIN_LINK_MTU]
  have places : fictionet_layer_ip.ADDRESSES.val = 4 := by simp [fictionet_layer_ip.ADDRESSES]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]
  change (fictionet_layer_ip.ADDRESSES.val < n4.val ∨ fictionet_layer_ip.ADDRESSES.val < n6.val ∨
    (0 < n6.val ∧ s.stack.link.device_mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val)) ↔ _
  rw [least, places]

/-- The interface holds the addressing `a`, and none waits for its next poll. -/
def InterfaceHolds (s : ifaceOn! lm im) (a : iface.Addressing) : Prop := s.changed = false ∧ a = s.cx.asked

/-- What a setter's addressing `a` does to the interface: nothing when it holds `a`, else one `configure`. -/
def TakesAddressing (s : ifaceOn! lm im) (a : iface.Addressing) (answer : Bool) (mid : ifaceOn! lm im) :
    Prop :=
  (InterfaceHolds s a ∧ answer = true ∧ mid = s) ∨
    (¬ InterfaceHolds s a ∧ iface.InterfaceOf.configure lm.mem im.mem s a = ok (answer, mid))

/-- The test `set_ip_addrs` makes, once the addressings are compared. -/
private theorem holds_iff {s : ifaceOn! lm im} {a : iface.Addressing} {same : Bool}
    (compared : same = true ↔ a = s.cx.asked) :
    (decide (¬ s.changed = true) && same) = true ↔ InterfaceHolds s a := by
  simp [InterfaceHolds, compared]

/-- `set_ip_addrs` answers `false` with the interface as it was when the list is refused
(`RefusedList`). Otherwise it splits the list and routes the routes kept over it, and the interface
takes that addressing (`TakesAddressing`), with the list kept beside it when accepted. -/
theorem set_ip_addrs_made {s next : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (answer, next)) :
    (RefusedList s cidrs ∧ answer = false ∧ next = s) ∨
    ∃ addrs v4 n4 v6 n6 routing mid, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
      fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
      (n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val)) ∧
      fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes addrs = ok routing ∧
      TakesAddressing s { v4, n4, v6, n6, routing } answer mid ∧
      next = if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid := by
  unfold iface.InterfaceOf.give_ip_addrs iface.context.Context.addressing at ran
  obtain ⟨given, listed, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨.inl listed, rfl, rfl⟩
  | some addrs =>
    obtain ⟨split, routed⟩ := StackEffect.addressingOf_iff.mp (rfl : StackEffect.addressingOf addrs s.cx.given_routes = _)
    simp only [StackEffect.addressing_of_eq, LinkEffect.ipv6_disabled_eq, Std.bind_ok] at ran
    generalize StackEffect.addressingOf addrs s.cx.given_routes = a at split routed ran
    have refusal := set_ip_addrs_refusal_iff s a.n4 a.n6
    split at ran
    next past =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inl ⟨.inr ⟨addrs, _, _, _, _, listed, split, refusal.mp past⟩, rfl, rfl⟩
    next fit =>
      have fits : a.n4.val ≤ 4 ∧ a.n6.val ≤ 4 ∧ (0 < a.n6.val → 1280 ≤ s.stack.link.device_mtu.val) := by
        rw [refusal] at fit
        omega
      obtain ⟨_, compares, compared⟩ := StackEffect.addressing_same a s.cx.asked
      rw [compares, Std.bind_ok] at ran
      split at ran
      next held =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact .inr ⟨addrs, _, _, _, _, _, s, listed, split, fits, routed,
          .inl ⟨(holds_iff compared).mp held, rfl, rfl⟩, rfl⟩
      next other =>
        obtain ⟨⟨accepted, mid⟩, configured, ran⟩ := Library.bind_ok_inv ran
        refine .inr ⟨addrs, _, _, _, _, _, mid, listed, split, fits, routed, ?_⟩
        cases accepted <;>
          (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
           exact ⟨.inr ⟨fun holds => other ((holds_iff compared).mpr holds), configured⟩, rfl⟩)

/-- `set_ip_addrs` answers `false` with the interface as it was when the list is past the cap. -/
theorem set_ip_addrs_of_none {s : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    (none : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok none) :
    iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (false, s) := by
  unfold iface.InterfaceOf.give_ip_addrs
  rw [none, Std.bind_ok]

/-- `set_ip_addrs` answers `false` with the interface as it was when a split list exceeds four
addresses of a family or carries an IPv6 address on a link whose MTU is under 1280. -/
theorem set_ip_addrs_of_refused {s : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {addrs v4 n4 v6 n6}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (past : 4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ s.stack.link.device_mtu.val < 1280)) :
    iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (false, s) := by
  unfold iface.InterfaceOf.give_ip_addrs
  rw [listed, Std.bind_ok]
  cases Library.ok_inj (split.symm.trans
    (StackEffect.addressingOf_iff.mp (rfl : StackEffect.addressingOf addrs s.cx.given_routes = _)).1)
  have flag := (set_ip_addrs_refusal_iff s _ _).mpr past
  simp only [StackEffect.addressing_of_eq, LinkEffect.ipv6_disabled_eq, Std.bind_ok, flag, ↓reduceIte]

/-- When a list fits within four addresses per family and any IPv6 addresses are for a link of MTU
1280 or more, the interface takes the split addressing and keeps the list beside it when accepted. -/
theorem set_ip_addrs_of_takes {s mid : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {addrs v4 n4 v6 n6 routing} {answer : Bool}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val))
    (routed : fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes addrs = ok routing)
    (takes : TakesAddressing s { v4, n4, v6, n6, routing } answer mid) :
    iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs =
      ok (answer, if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid) := by
  unfold iface.InterfaceOf.give_ip_addrs iface.context.Context.addressing
  have made : StackEffect.addressingOf addrs s.cx.given_routes = { v4, n4, v6, n6, routing } :=
    StackEffect.addressingOf_iff.mpr ⟨split, routed⟩
  rw [listed, Std.bind_ok]
  have flag : ((decide (n4 > fictionet_layer_ip.ADDRESSES) || decide (n6 > fictionet_layer_ip.ADDRESSES)) ||
      (decide (n6 > 0#usize) && decide (s.stack.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (set_ip_addrs_refusal_iff s n4 n6).mp h
    omega
  obtain ⟨_, compares, compared⟩ := StackEffect.addressing_same { v4, n4, v6, n6, routing } s.cx.asked
  simp only [StackEffect.addressing_of_eq, made, LinkEffect.ipv6_disabled_eq, Std.bind_ok, flag, Bool.false_eq_true,
    ↓reduceIte, compares]
  rcases takes with ⟨holds, rfl, rfl⟩ | ⟨other, configured⟩
  · rw [ite_eq_left ((holds_iff compared).mpr holds)]; rfl
  · rw [ite_eq_right fun held => other ((holds_iff compared).mp held), configured, Std.bind_ok]
    cases answer <;> rfl

/-- `set_ip_addrs` answers `false` with the interface as it was (a refused list), or with
what a refused `configure` returned; or `true`, as an accepted `configure` with the list kept, or
with the list kept alone when the interface held its addressing. -/
theorem set_ip_addrs_run {s next : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (answer, next)) :
    (answer = false ∧ next = s) ∨
    (answer = false ∧ ∃ addressing, iface.InterfaceOf.configure lm.mem im.mem s addressing = ok (false, next)) ∨
    (answer = true ∧ ∃ addressing mid addrs, iface.InterfaceOf.configure lm.mem im.mem s addressing = ok (true, mid) ∧
      next = { mid with cx := { mid.cx with given_addrs := addrs } } ∧ next.cx.asked = addressing) ∨
    (answer = true ∧ s.changed = false ∧ ∃ addrs, next = { s with cx := { s.cx with given_addrs := addrs } } ∧
      next.cx.asked = s.cx.asked) := by
  rcases set_ip_addrs_made ran with ⟨-, refused, same⟩ | ⟨addrs, _, _, _, _, _, mid, -, split, -, routed, taken, rfl⟩
  · exact .inl ⟨refused, same⟩
  rcases taken with ⟨⟨clear, holds⟩, rfl, rfl⟩ | ⟨-, configured⟩
  · exact .inr (.inr (.inr ⟨rfl, clear, addrs, rfl, (StackEffect.addressingOf_iff.mpr ⟨split, routed⟩).trans holds⟩))
  cases answer with
  | false => exact .inr (.inl ⟨rfl, _, configured⟩)
  | true =>
    obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
    refine .inr (.inr (.inl ⟨rfl, _, mid, addrs, configured, rfl, ?_⟩))
    exact StackEffect.addressingOf_iff.mpr ⟨split, by rw [context]; exact routed⟩

/-- Taking a list of addresses keeps the device MTU, whatever it answers. -/
theorem set_ip_addrs_keeps_device_mtu {s next : ifaceOn! lm im}
    {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (answer, next)) : next.cx.device_ip_mtu = s.cx.device_ip_mtu := by
  rcases set_ip_addrs_made ran with
    ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, rfl, rfl⟩ | ⟨-, configured⟩, rfl⟩
  · rfl
  · rfl
  · obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
    cases answer <;> exact congrArg (·.device_ip_mtu) context

/-- `set_routes` keeps the stack, the clock, the device MTU and the stream of ports, whatever it answers. -/
theorem set_routes_frame {s next : ifaceOn! lm im} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {answer : Bool} (ran : iface.InterfaceOf.set_routes lm.mem im.mem s routes = ok (answer, next)) :
    next.stack = s.stack ∧ next.now = s.now ∧ next.cx.device_ip_mtu = s.cx.device_ip_mtu ∧ next.cx.ports = s.cx.ports := by
  rcases StackEffect.iface_set_routes_made ran with ⟨-, -, rfl⟩ | ⟨-, _, _, -, -, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `set_routes` leaves the given addresses. A call that answers false leaves the given routes; one that
answers true holds the list `GivenRoutes::of` made of the routes asked. -/
theorem set_routes_given {s next : ifaceOn! lm im} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {answer : Bool} (ran : iface.InterfaceOf.set_routes lm.mem im.mem s routes = ok (answer, next)) :
    next.cx.given_addrs = s.cx.given_addrs ∧
      (answer = false → next.cx.given_routes = s.cx.given_routes) ∧
      (answer = true → fictionet_layer_ip.given.GivenRoutes.of routes = ok (some next.cx.given_routes)) := by
  rcases StackEffect.iface_set_routes_made ran with ⟨rfl, -, rfl⟩ | ⟨rfl, _, _, made, -, rfl⟩
  · exact ⟨rfl, fun _ => rfl, fun no => Bool.noConfusion no⟩
  · exact ⟨rfl, fun no => Bool.noConfusion no, fun _ => made⟩

/-- `set_routes` answers no only when the list is one `GivenRoutes::of` does not take. -/
theorem set_routes_refused {s next : ifaceOn! lm im} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    (ran : iface.InterfaceOf.set_routes lm.mem im.mem s routes = ok (false, next)) :
    fictionet_layer_ip.given.GivenRoutes.of routes = ok none := by
  rcases StackEffect.iface_set_routes_made ran with ⟨-, refused, -⟩ | ⟨yes, -⟩
  · exact refused
  · cases yes

/-- The gateways IP refuses are the addresses no router has. -/
theorem refusedGateway_iff (a : fictionet_core.addresses.Address) :
    IpGiven.RefusedGateway a ↔ StackAccept.NotForRouters a := by
  cases a with
  | V4 _ => simp [IpGiven.RefusedGateway, StackAccept.NotForRouters,
      StackAccept.isV6, StackAccept.valueOf]
  | V6 _ =>
    simp [IpGiven.RefusedGateway, StackAccept.NotForRouters, StackAccept.isV6, StackAccept.valueOf]
    omega

/-- `GivenRoutes::of` refuses a list for the two reasons of `SettingsAsked.noRoutes`, and for no other. -/
theorem given_routes_of_refused {routes : Slice fictionet_layer_ip.given.GivenRoute} :
    fictionet_layer_ip.given.GivenRoutes.of routes = ok none ↔
      8 < routes.length ∨ ∃ route ∈ routes.val, StackAccept.NotForRouters route.via_router := by
  simpa only [refusedGateway_iff] using (IpGiven.given_routes_of_spec routes).1

#print axioms set_ip_addrs_made
#print axioms set_ip_addrs_run
#print axioms set_routes_frame
#print axioms set_routes_given
#print axioms given_routes_of_refused

end StackGlue.Poll
