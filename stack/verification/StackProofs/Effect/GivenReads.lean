import FictionetStack.Groups.iface_InterfaceOf_addressing
import FictionetStack.Groups.iface_InterfaceOf_ip_addrs
import FictionetStack.Groups.iface_InterfaceOf_routes
import FictionetStack.Groups.iface_context_Context_draw_port
import FictionetStack.Groups.Stack_has_group4
import FictionetStack.Groups.Stack_has_group6
import IpLayer.Top.Given.Lists
import IpLayer.Top.Multicast.HostHasGroup
import Library

/-! # What the reads of the given addresses, routes and groups depend on

`InterfaceOf::ip_addrs` reads the given addresses of the context, `InterfaceOf::routes` its given
routes, and `Stack::has_group4` and `Stack::has_group6` read IP alone. `Context::draw_port` leaves both
lists. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize} {on on' : iface.InterfaceOf R MB}

/-- `InterfaceOf::addressing` answers the addressing the context holds. -/
theorem interface_addressing_eq (on : iface.InterfaceOf R MB) :
    iface.InterfaceOf.addressing on = ok on.cx.addressing := rfl

/-- `InterfaceOf::ip_addrs` reads the given addresses alone. -/
theorem interface_ip_addrs_of_given (same : on'.cx.given_addrs = on.cx.given_addrs) :
    iface.InterfaceOf.ip_addrs on' = iface.InterfaceOf.ip_addrs on := by
  unfold iface.InterfaceOf.ip_addrs
  rw [same]

/-- `InterfaceOf::ip_addrs` answers the given addresses the context holds. -/
theorem interface_ip_addrs_reads (on : iface.InterfaceOf R MB) :
    ∃ s, iface.InterfaceOf.ip_addrs on = ok s ∧ s.val = on.cx.given_addrs.list := by
  unfold iface.InterfaceOf.ip_addrs
  exact IpGiven.given_addrs_as_slice on.cx.given_addrs

/-- The list `GivenAddrs::of` makes holds the addresses it was given. -/
theorem given_addrs_of_taken {cidrs : Slice fictionet_layer_ip.given.GivenCidr}
    {list : fictionet_layer_ip.given.GivenAddrs}
    (made : fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some list)) : list.list = cidrs.val := by
  rcases Nat.lt_or_ge 8 cidrs.length with long | short
  · rw [(IpGiven.given_addrs_of_spec cidrs).1 long] at made
    have no : (none : Option fictionet_layer_ip.given.GivenAddrs) = some list := Library.ok_inj made
    cases no
  · obtain ⟨a, made', _, held⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
    obtain rfl : a = list := Option.some.inj (Library.ok_inj (made'.symm.trans made))
    exact held

/-- `InterfaceOf::routes` reads the given routes alone. -/
theorem interface_routes_of_given (same : on'.cx.given_routes = on.cx.given_routes) :
    iface.InterfaceOf.routes on' = iface.InterfaceOf.routes on := by
  unfold iface.InterfaceOf.routes
  rw [same]

/-- `InterfaceOf::routes` answers the given routes the context holds. -/
theorem interface_routes_reads (on : iface.InterfaceOf R MB) :
    ∃ s, iface.InterfaceOf.routes on = ok s ∧ s.val = on.cx.given_routes.list := by
  unfold iface.InterfaceOf.routes
  exact IpGiven.given_routes_as_slice on.cx.given_routes

/-- The list `GivenRoutes::of` makes holds the routes it was given. -/
theorem given_routes_of_taken {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {list : fictionet_layer_ip.given.GivenRoutes}
    (made : fictionet_layer_ip.given.GivenRoutes.of routes = ok (some list)) : list.list = routes.val := by
  rcases Nat.lt_or_ge 8 routes.length with long | short
  · rw [(IpGiven.given_routes_of_spec routes).1 long] at made
    have no : (none : Option fictionet_layer_ip.given.GivenRoutes) = some list := Library.ok_inj made
    cases no
  · obtain ⟨r, made', _, held⟩ := (IpGiven.given_routes_of_spec routes).2 short
    obtain rfl : r = list := Option.some.inj (Library.ok_inj (made'.symm.trans made))
    exact held

/-- `Stack::has_group4` reads IP alone. -/
theorem has_group4_of_host {s s' : Stack R MB} (same : s'.ip.host = s.ip.host) (group : U32) :
    Stack.has_group4 s' group = Stack.has_group4 s group := by
  unfold Stack.has_group4
  rw [same]

/-- `Stack::has_group6` reads IP alone. -/
theorem has_group6_of_host {s s' : Stack R MB} (same : s'.ip.host = s.ip.host) (group : U128) :
    Stack.has_group6 s' group = Stack.has_group6 s group := by
  unfold Stack.has_group6
  rw [same]

/-- `Stack::has_group4` reads the IPv4 group table and its length alone. -/
theorem has_group4_of_groups {s s' : Stack R MB}
    (groups : s'.ip.host.groups4 = s.ip.host.groups4)
    (len : s'.ip.host.groups4_len = s.ip.host.groups4_len) (group : U32) :
    Stack.has_group4 s' group = Stack.has_group4 s group := by
  unfold Stack.has_group4
  exact IpLayerTop.host_has_group4_reads _ groups len group

/-- `Stack::has_group6` reads the IPv6 group table and its length alone. -/
theorem has_group6_of_groups {s s' : Stack R MB}
    (groups : s'.ip.host.groups6 = s.ip.host.groups6)
    (len : s'.ip.host.groups6_len = s.ip.host.groups6_len) (group : U128) :
    Stack.has_group6 s' group = Stack.has_group6 s group := by
  unfold Stack.has_group6
  exact IpLayerTop.host_has_group6_reads _ groups len group

/-- `Stack::has_group4` answers whether `group` is in `groups4Of s.ip.host`. -/
theorem has_group4_iff (s : Stack R MB) (group : U32) (fit : s.ip.host.groups4_len.val ≤ 8) :
    ∃ b, Stack.has_group4 s group = ok b ∧ (b = true ↔ group ∈ IpLayerTop.groups4Of s.ip.host) := by
  unfold Stack.has_group4
  exact IpLayerTop.host_has_group4_iff _ s.ip.host group fit

/-- `Stack::has_group6` answers whether `group` is in `groups6Of s.ip.host`. -/
theorem has_group6_iff (s : Stack R MB) (group : U128) (fit : s.ip.host.groups6_len.val ≤ 8) :
    ∃ b, Stack.has_group6 s group = ok b ∧ (b = true ↔ group ∈ IpLayerTop.groups6Of s.ip.host) := by
  unfold Stack.has_group6
  exact IpLayerTop.host_has_group6_iff _ s.ip.host group fit

/-- `Context::draw_port` leaves the given addresses and the given routes. -/
theorem draw_port_keeps_given {cx next : iface.context.Context} {port : U16}
    (ran : iface.context.Context.draw_port cx = ok (port, next)) :
    next.given_addrs = cx.given_addrs ∧ next.given_routes = cx.given_routes := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl⟩

end StackEffect
