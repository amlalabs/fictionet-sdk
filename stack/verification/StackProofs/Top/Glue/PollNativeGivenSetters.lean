import FictionetStack
import Library

/-! # The native runs of the interface's address and route setters

`set_ip_addrs` refuses a list past the cap with nothing changed, or is one `configure` with the
given list kept beside it when accepted. `set_routes` keeps the stack, the clock and the device MTU: it writes the
route list and the addressing the next poll installs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `set_ip_addrs` answers `false` with the interface as it was when `of` refuses the list (past
the cap). Otherwise it splits the list and routes the routes kept over it, then answers what
`configure` answered: as `configure` left the interface, with the list kept beside it when accepted. -/
theorem set_ip_addrs_made {s next : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {answer : Bool} (ran : iface.InterfaceOf.set_ip_addrs s cidrs = ok (answer, next)) :
    (fictionet_layer_ip.given.GivenAddrs.of cidrs = ok none ∧ answer = false ∧ next = s) ∨
    ∃ addrs v4 n4 v6 n6 routing mid, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
      fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
      fictionet_layer_ip.given.GivenRoutes.routing s.cx.given_routes addrs = ok routing ∧
      iface.InterfaceOf.configure s { v4, n4, v6, n6, routing } = ok (answer, mid) ∧
      next = if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid := by
  unfold iface.InterfaceOf.set_ip_addrs at ran
  obtain ⟨given, listed, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨listed, rfl, rfl⟩
  | some addrs =>
    obtain ⟨⟨v4, n4, v6, n6⟩, split, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, routed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨accepted, mid⟩, configured, ran⟩ := Library.bind_ok_inv ran
    refine .inr ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, routed, ?_⟩
    cases accepted with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨configured, rfl⟩
    | true =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨configured, rfl⟩

/-- `set_ip_addrs` answers `false` with the interface as it was (a list past the cap), or with
what a refused `configure` returned; or `true`, as an accepted `configure` with the list kept. -/
theorem set_ip_addrs_run {s next : iface.InterfaceOf R MB} {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {answer : Bool} (ran : iface.InterfaceOf.set_ip_addrs s cidrs = ok (answer, next)) :
    (answer = false ∧ next = s) ∨
    (answer = false ∧ ∃ addressing, iface.InterfaceOf.configure s addressing = ok (false, next)) ∨
    (answer = true ∧ ∃ addressing mid addrs, iface.InterfaceOf.configure s addressing = ok (true, mid) ∧
      mid.cx.addressing = addressing ∧ next = { mid with cx := { mid.cx with given_addrs := addrs } }) := by
  unfold iface.InterfaceOf.set_ip_addrs at ran
  obtain ⟨given, -, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, rfl⟩
  | some addrs =>
    obtain ⟨⟨v4, n4, v6, n6⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨accepted, mid⟩, configured, ran⟩ := Library.bind_ok_inv ran
    cases accepted with
    | false =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr (.inl ⟨rfl, _, configured⟩)
    | true =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      refine .inr (.inr ⟨rfl, _, mid, addrs, configured, ?_, rfl⟩)
      unfold iface.InterfaceOf.configure at configured
      obtain ⟨⟨installed, stack⟩, -, configured⟩ := Library.bind_ok_inv configured
      cases installed with
      | false => cases Library.ok_pair_inj configured |>.1
      | true => obtain ⟨-, rfl⟩ := Library.ok_pair_inj configured; rfl

/-- `set_routes` keeps the stack, the clock and the device MTU, whatever it answers. -/
theorem set_routes_frame {s next : iface.InterfaceOf R MB} {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {answer : Bool} (ran : iface.InterfaceOf.set_routes s routes = ok (answer, next)) :
    next.stack = s.stack ∧ next.now = s.now ∧ next.cx.device_ip_mtu = s.cx.device_ip_mtu := by
  unfold iface.InterfaceOf.set_routes iface.InterfaceOf.set_addressing at ran
  obtain ⟨given, -, ran⟩ := Library.bind_ok_inv ran
  cases given with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, rfl, rfl⟩
  | some list =>
    obtain ⟨⟨v4, n4, v6, n6⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routing, -, ran⟩ := Library.bind_ok_inv ran
    rw [Std.bind_ok] at ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨rfl, rfl, rfl⟩

#print axioms set_ip_addrs_made
#print axioms set_ip_addrs_run
#print axioms set_routes_frame

end StackGlue.Poll
