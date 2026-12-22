import FictionetStack.Groups.iface_InterfaceOf_ip_addrs
import FictionetStack.Groups.iface_InterfaceOf_routes
import IpLayer.Top.Given.Lists
import Library

/-! # The addresses and the routes an interface answers with -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize} {on : iface.InterfaceOf R MB}

/-- `InterfaceOf::ip_addrs` answers with at most 8 addresses. -/
theorem interface_ip_addrs_within {s} (ran : iface.InterfaceOf.ip_addrs on = ok s) : s.val.length ≤ 8 := by
  unfold iface.InterfaceOf.ip_addrs at ran
  obtain ⟨_, read, held⟩ := IpGiven.given_addrs_as_slice on.cx.given_addrs
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  rw [held, fictionet_layer_ip.given.GivenAddrs.list, List.length_take, on.cx.given_addrs.view.property]
  exact Nat.min_le_right _ _

/-- `InterfaceOf::routes` answers with at most 8 routes. -/
theorem interface_routes_within {s} (ran : iface.InterfaceOf.routes on = ok s) : s.val.length ≤ 8 := by
  unfold iface.InterfaceOf.routes at ran
  obtain ⟨_, read, held⟩ := IpGiven.given_routes_as_slice on.cx.given_routes
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  rw [held, fictionet_layer_ip.given.GivenRoutes.list, List.length_take, on.cx.given_routes.view.property]
  exact Nat.min_le_right _ _

end StackEffect
