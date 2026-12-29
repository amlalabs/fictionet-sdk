import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_ip_addrs
import FictionetStack.Groups.iface_InterfaceOf_routes
import IpLayer.Top.Given.Lists
import Library

/-! # The addresses and the routes an interface answers with -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {on : ifaceOn! lm im}

/-- `InterfaceOf::ip_addrs` answers with at most 8 addresses. -/
theorem interface_ip_addrs_within {s} (ran : iface.InterfaceOf.ip_addrs lm.mem im.mem on = ok s) : s.val.length ≤ 8 := by
  unfold iface.InterfaceOf.ip_addrs at ran
  obtain ⟨_, read, held⟩ := IpGiven.given_addrs_as_slice on.cx.given_addrs
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  rw [held, fictionet_layer_ip.given.GivenAddrs.list, List.length_take, on.cx.given_addrs.view.property]
  exact Nat.min_le_right _ _

/-- `InterfaceOf::routes` answers with at most 8 routes. -/
theorem interface_routes_within {s} (ran : iface.InterfaceOf.routes lm.mem im.mem on = ok s) : s.val.length ≤ 8 := by
  unfold iface.InterfaceOf.routes at ran
  obtain ⟨_, read, held⟩ := IpGiven.given_routes_as_slice on.cx.given_routes
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  rw [held, fictionet_layer_ip.given.GivenRoutes.list, List.length_take, on.cx.given_routes.view.property]
  exact Nat.min_le_right _ _

/-- `InterfaceOf::ip_addrs` reads the context alone. -/
theorem interface_ip_addrs_of_context {on' : ifaceOn! lm im} (same : on'.cx = on.cx) :
    iface.InterfaceOf.ip_addrs lm.mem im.mem on' = iface.InterfaceOf.ip_addrs lm.mem im.mem on := by
  unfold iface.InterfaceOf.ip_addrs
  rw [same]

/-- `InterfaceOf::routes` reads the context alone. -/
theorem interface_routes_of_context {on' : ifaceOn! lm im} (same : on'.cx = on.cx) :
    iface.InterfaceOf.routes lm.mem im.mem on' = iface.InterfaceOf.routes lm.mem im.mem on := by
  unfold iface.InterfaceOf.routes
  rw [same]

end StackEffect
