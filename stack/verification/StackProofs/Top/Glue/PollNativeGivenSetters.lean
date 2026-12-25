import FictionetStack
import Library
import LinkLayer.Effect.Decide
import IpLayer.Top.Given.Lists
import StackProofs.Acceptance.Wire

/-! # The native runs of the interface's address and route setters

`set_ip_addrs` refuses a list with nothing changed (`RefusedList`), or is one `configure` with the
given list kept beside it when accepted. `set_routes` keeps the stack, the clock, the device MTU and the ports: it writes the
route list and the addressing the next poll installs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The lists `set_ip_addrs` refuses with nothing changed: one past the cap, one with more than four
addresses of a family, all that IP and the link hold, and one with an IPv6 address on a link whose MTU
is under 1280, which carries no IPv6 (RFC 8200 section 5). -/
def RefusedList (s : iface.InterfaceOf R MB) (cidrs : Slice fictionet_layer_ip.given.GivenCidr) : Prop :=
  fictionet_layer_ip.given.GivenAddrs.of cidrs = ok none ∨
  ∃ addrs v4 n4 v6 n6, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
    fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
    (4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ s.stack.link.device_mtu.val < 1280))

/-- A list with at most four addresses of a family, its IPv6 addresses, if any, for a link of MTU
1280 or more, is not refused. -/
theorem RefusedList.not_taken {s : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    (refused : RefusedList s cidrs) {addrs v4 n4 v6 n6}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val)) : False := by
  rcases refused with none | ⟨_, _, _, _, _, listed', split', past⟩
  · cases Library.ok_inj (none.symm.trans listed)
  · cases Library.ok_inj (listed'.symm.trans listed)
    cases Library.ok_inj (split'.symm.trans split)
    omega

private theorem set_ip_addrs_refusal_iff (s : iface.InterfaceOf R MB) (n4 n6 : Usize) :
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

/-- `set_ip_addrs` answers `false` with the interface as it was when the list is refused
(`RefusedList`). Otherwise it splits the list and routes the routes kept over it, then answers what
`configure` answered: as `configure` left the interface, with the list kept beside it when accepted. -/
theorem set_ip_addrs_made {s next : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {answer : Bool} (ran : iface.InterfaceOf.set_ip_addrs s cidrs = ok (answer, next)) :
    (RefusedList s cidrs ∧ answer = false ∧ next = s) ∨
    ∃ addrs v4 n4 v6 n6 routing mid, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
      fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
      (n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val)) ∧
      fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes addrs = ok routing ∧
      iface.InterfaceOf.configure s { v4, n4, v6, n6, routing } = ok (answer, mid) ∧
      next = if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid := by
  unfold iface.InterfaceOf.set_ip_addrs at ran
  obtain ⟨given, listed, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨.inl listed, rfl, rfl⟩
  | some addrs =>
    obtain ⟨⟨v4, n4, v6, n6⟩, split, ran⟩ := Library.bind_ok_inv ran
    simp only [LinkEffect.ipv6_disabled_eq, Std.bind_ok, uncurry_apply_pair] at ran
    have refusal := set_ip_addrs_refusal_iff s n4 n6
    split at ran
    next past =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inl ⟨.inr ⟨addrs, v4, n4, v6, n6, listed, split, refusal.mp past⟩, rfl, rfl⟩
    next fit =>
      have fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val) := by
        rw [refusal] at fit
        omega
      obtain ⟨routing, routed, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨accepted, mid⟩, configured, ran⟩ := Library.bind_ok_inv ran
      refine .inr ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, fits, routed, ?_⟩
      cases accepted <;>
        (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨configured, rfl⟩)

/-- `set_ip_addrs` answers `false` with the interface as it was when the list is past the cap. -/
theorem set_ip_addrs_of_none {s : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    (none : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok none) :
    iface.InterfaceOf.set_ip_addrs s cidrs = ok (false, s) := by
  unfold iface.InterfaceOf.set_ip_addrs
  rw [none, Std.bind_ok]

/-- `set_ip_addrs` answers `false` with the interface as it was when a split list exceeds four
addresses of a family or carries an IPv6 address on a link whose MTU is under 1280. -/
theorem set_ip_addrs_of_refused {s : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {addrs v4 n4 v6 n6}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (past : 4 < n4.val ∨ 4 < n6.val ∨ (0 < n6.val ∧ s.stack.link.device_mtu.val < 1280)) :
    iface.InterfaceOf.set_ip_addrs s cidrs = ok (false, s) := by
  unfold iface.InterfaceOf.set_ip_addrs
  rw [listed, Std.bind_ok]
  have flag := (set_ip_addrs_refusal_iff s n4 n6).mpr past
  simp only [split, LinkEffect.ipv6_disabled_eq, Std.bind_ok, uncurry_apply_pair, flag, ↓reduceIte]

/-- When a list fits within four addresses per family and any IPv6 addresses are for a link of MTU
1280 or more, `set_ip_addrs` runs `configure` on the split addressing and keeps the list beside
the interface when accepted. -/
theorem set_ip_addrs_of_configure {s mid : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {addrs v4 n4 v6 n6 routing} {answer : Bool}
    (listed : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs))
    (split : fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6))
    (fits : n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ s.stack.link.device_mtu.val))
    (routed : fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes addrs = ok routing)
    (configured : iface.InterfaceOf.configure s { v4, n4, v6, n6, routing } = ok (answer, mid)) :
    iface.InterfaceOf.set_ip_addrs s cidrs =
      ok (answer, if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid) := by
  unfold iface.InterfaceOf.set_ip_addrs
  rw [listed, Std.bind_ok]
  have flag : ((decide (n4 > fictionet_layer_ip.ADDRESSES) || decide (n6 > fictionet_layer_ip.ADDRESSES)) ||
      (decide (n6 > 0#usize) && decide (s.stack.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (set_ip_addrs_refusal_iff s n4 n6).mp h
    omega
  simp only [split, LinkEffect.ipv6_disabled_eq, Std.bind_ok, uncurry_apply_pair, flag, Bool.false_eq_true, ↓reduceIte,
    routed, configured]
  cases answer <;> rfl

/-- `set_ip_addrs` answers `false` with the interface as it was (a refused list), or with
what a refused `configure` returned; or `true`, as an accepted `configure` with the list kept. -/
theorem set_ip_addrs_run {s next : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {answer : Bool} (ran : iface.InterfaceOf.set_ip_addrs s cidrs = ok (answer, next)) :
    (answer = false ∧ next = s) ∨
    (answer = false ∧ ∃ addressing, iface.InterfaceOf.configure s addressing = ok (false, next)) ∨
    (answer = true ∧ ∃ addressing mid addrs, iface.InterfaceOf.configure s addressing = ok (true, mid) ∧
      mid.cx.addressing = addressing ∧ next = { mid with cx := { mid.cx with given_addrs := addrs } }) := by
  rcases set_ip_addrs_made ran with ⟨-, refused, same⟩ | ⟨addrs, _, _, _, _, _, mid, -, -, -, -, configured, rfl⟩
  · exact .inl ⟨refused, same⟩
  cases answer with
  | false => exact .inr (.inl ⟨rfl, _, configured⟩)
  | true =>
    refine .inr (.inr ⟨rfl, _, mid, addrs, configured, ?_, rfl⟩)
    unfold iface.InterfaceOf.configure at configured
    obtain ⟨⟨installed, stack⟩, -, configured⟩ := Library.bind_ok_inv configured
    cases installed with
    | false => cases Library.ok_pair_inj configured |>.1
    | true => obtain ⟨-, rfl⟩ := Library.ok_pair_inj configured; rfl

/-- `set_routes` keeps the stack, the clock, the device MTU and the stream of ports, whatever it answers. -/
theorem set_routes_frame {s next : iface.InterfaceOf R MB} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {answer : Bool} (ran : iface.InterfaceOf.set_routes s routes = ok (answer, next)) :
    next.stack = s.stack ∧ next.now = s.now ∧ next.cx.device_ip_mtu = s.cx.device_ip_mtu ∧ next.cx.ports = s.cx.ports := by
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing at ran
  obtain ⟨given, -, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some list =>
    obtain ⟨⟨v4, n4, v6, n6⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, -, ran⟩ := Library.bind_ok_inv ran
    rw [Std.bind_ok] at ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `set_routes` leaves the given addresses. A call that answers false leaves the given routes; one that
answers true holds the list `GivenRoutes::of` made of the routes asked. -/
theorem set_routes_given {s next : iface.InterfaceOf R MB} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {answer : Bool} (ran : iface.InterfaceOf.set_routes s routes = ok (answer, next)) :
    next.cx.given_addrs = s.cx.given_addrs ∧
      (answer = false → next.cx.given_routes = s.cx.given_routes) ∧
      (answer = true → fictionet_layer_ip.given.GivenRoutes.of routes = ok (some next.cx.given_routes)) := by
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing at ran
  obtain ⟨given, made, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, fun _ => rfl, fun no => Bool.noConfusion no⟩
  | some list =>
    obtain ⟨⟨v4, n4, v6, n6⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, -, ran⟩ := Library.bind_ok_inv ran
    rw [Std.bind_ok] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, fun no => Bool.noConfusion no, fun _ => made⟩

/-- `set_routes` answers no only when the list is one `GivenRoutes::of` does not take. -/
theorem set_routes_refused {s next : iface.InterfaceOf R MB} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    (ran : iface.InterfaceOf.set_routes s routes = ok (false, next)) :
    fictionet_layer_ip.given.GivenRoutes.of routes = ok none := by
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing at ran
  obtain ⟨given, made, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none => exact made
  | some list =>
    obtain ⟨⟨v4, n4, v6, n6⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, -, ran⟩ := Library.bind_ok_inv ran
    rw [Std.bind_ok] at ran
    cases (Library.ok_pair_inj ran).1

/-- A list `GivenRoutes::of` does not take has more than eight routes, or a router that is an IPv4 group: the two
reasons of `SettingsAsked.noRoutes`. -/
theorem given_routes_of_refused {routes : Slice fictionet_layer_ip.given.GivenRoute}
    (refused : fictionet_layer_ip.given.GivenRoutes.of routes = ok none) :
    8 < routes.length ∨ ∃ route ∈ routes.val,
      StackAccept.isV6 route.via_router = false ∧ StackAccept.valueOf route.via_router / 2 ^ 28 = 14 := by
  by_contra why
  rw [not_or] at why
  obtain ⟨_, taken, -⟩ := (IpGiven.given_routes_of_spec routes).2 (Nat.not_lt.mp why.1) fun r inside group => by
    cases router : r.via_router with
    | V4 octets => rw [router] at group; exact why.2 ⟨r, inside, by rw [router]; exact ⟨rfl, group⟩⟩
    | V6 octets => rw [router] at group; exact group
  cases Library.ok_inj (refused.symm.trans taken)

#print axioms set_ip_addrs_made
#print axioms set_ip_addrs_run
#print axioms set_routes_frame
#print axioms set_routes_given
#print axioms given_routes_of_refused

end StackGlue.Poll
