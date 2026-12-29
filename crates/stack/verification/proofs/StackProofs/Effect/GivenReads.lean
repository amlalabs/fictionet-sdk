import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_ip_addrs
import FictionetStack.Groups.iface_InterfaceOf_routes
import FictionetStack.Groups.iface_context_Context_draw_port
import FictionetStack.Groups.Stack_has_group4
import FictionetStack.Groups.Stack_has_group6
import IpLayer.Top.Given.Lists
import Library

/-! # What the reads of the given addresses, routes and groups depend on

`InterfaceOf::ip_addrs` reads the given addresses of the context, `InterfaceOf::routes` its given
routes, and `Stack::has_group4` and `Stack::has_group6` read IP alone. `Context::draw_port` leaves both
lists. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {on on' : ifaceOn! lm im}

/-- `InterfaceOf::ip_addrs` reads the given addresses alone. -/
theorem interface_ip_addrs_of_given (same : on'.cx.given_addrs = on.cx.given_addrs) :
    iface.InterfaceOf.ip_addrs lm.mem im.mem on' = iface.InterfaceOf.ip_addrs lm.mem im.mem on := by
  unfold iface.InterfaceOf.ip_addrs
  rw [same]

/-- `InterfaceOf::routes` reads the given routes alone. -/
theorem interface_routes_of_given (same : on'.cx.given_routes = on.cx.given_routes) :
    iface.InterfaceOf.routes lm.mem im.mem on' = iface.InterfaceOf.routes lm.mem im.mem on := by
  unfold iface.InterfaceOf.routes
  rw [same]

/-- `InterfaceOf::ip_addrs` answers the given addresses the context holds. -/
theorem interface_ip_addrs_reads (on : ifaceOn! lm im) :
    ∃ s, iface.InterfaceOf.ip_addrs lm.mem im.mem on = ok s ∧ s.val = on.cx.given_addrs.list := by
  unfold iface.InterfaceOf.ip_addrs
  exact IpGiven.given_addrs_as_slice on.cx.given_addrs

/-- `InterfaceOf::routes` answers the given routes the context holds. -/
theorem interface_routes_reads (on : ifaceOn! lm im) :
    ∃ s, iface.InterfaceOf.routes lm.mem im.mem on = ok s ∧ s.val = on.cx.given_routes.list := by
  unfold iface.InterfaceOf.routes
  exact IpGiven.given_routes_as_slice on.cx.given_routes

/-- A retained route list is the list given, and each gateway is permitted. -/
theorem given_routes_of_taken {routes : Slice fictionet_layer_ip.given.GivenRoute}
    {list : fictionet_layer_ip.given.GivenRoutes}
    (made : fictionet_layer_ip.given.GivenRoutes.of routes = ok (some list)) :
    list.list = routes.val ∧ ∀ r ∈ routes.val, ¬ IpGiven.RefusedGateway r.via_router := by
  obtain ⟨refused, kept⟩ := IpGiven.given_routes_of_spec routes
  have allowed : ¬ (8 < routes.length ∨ ∃ r ∈ routes.val, IpGiven.RefusedGateway r.via_router) :=
    fun why => by cases Library.ok_inj ((refused.mpr why).symm.trans made)
  rw [not_or] at allowed
  have valid (r) (inside : r ∈ routes.val) : ¬ IpGiven.RefusedGateway r.via_router :=
    fun invalid => allowed.2 ⟨r, inside, invalid⟩
  obtain ⟨r, made', _, held⟩ := kept (Nat.not_lt.mp allowed.1) valid
  obtain rfl : r = list := Option.some.inj (Library.ok_inj (made'.symm.trans made))
  exact ⟨held, valid⟩

/-- `Stack::has_group4` reads IP alone. -/
theorem has_group4_of_host {s s' : stackOn! lm im} (same : s'.ip.host = s.ip.host) (group : U32) :
    Stack.has_group4 lm.mem im.mem s' group = Stack.has_group4 lm.mem im.mem s group := by
  unfold Stack.has_group4
  rw [same]

/-- `Stack::has_group6` reads IP alone. -/
theorem has_group6_of_host {s s' : stackOn! lm im} (same : s'.ip.host = s.ip.host) (group : U128) :
    Stack.has_group6 lm.mem im.mem s' group = Stack.has_group6 lm.mem im.mem s group := by
  unfold Stack.has_group6
  rw [same]

/-- `Context::draw_port` leaves the given addresses and the given routes. -/
theorem draw_port_keeps_given {cx next : iface.context.Context} {port : U16}
    (ran : iface.context.Context.draw_port cx = ok (port, next)) :
    next.given_addrs = cx.given_addrs ∧ next.given_routes = cx.given_routes := by
  unfold iface.context.Context.draw_port at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl⟩

end StackEffect
