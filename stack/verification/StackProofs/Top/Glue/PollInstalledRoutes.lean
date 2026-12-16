import FictionetStack.Groups.iface_InterfaceOf_configure

/-! Exact static routes for the last applied addressing, independently of the pending request. -/

open Aeneas Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact effective length of an installed static route list, capped by both
the requested length and the host's native route-table capacity. -/
def effectiveRouteCount (reqLen limit : Usize) : Nat :=
  min reqLen.val (min 8 limit.val)

/-- Exact alignment between the interface context's configured routing table
and the live static IPv4/IPv6 route tables installed on `s.stack.ip`. -/
def InstalledContextRoutes (s : iface.InterfaceOf R MB) : Prop :=
  s.stack.ip.host.routes4_len.val =
    effectiveRouteCount s.cx.addressing.routing.routes4_len s.stack.ip.host.route_limits.1 ∧
  s.stack.ip.host.routes6_len.val =
    effectiveRouteCount s.cx.addressing.routing.routes6_len s.stack.ip.host.route_limits.2 ∧
  s.stack.ip.host.routes4.val.take s.stack.ip.host.routes4_len.val =
    s.cx.addressing.routing.routes4.val.take s.stack.ip.host.routes4_len.val ∧
  s.stack.ip.host.routes6.val.take s.stack.ip.host.routes6_len.val =
    s.cx.addressing.routing.routes6.val.take s.stack.ip.host.routes6_len.val

/-- The live route table has the entries and effective lengths of the last
applied addressing. The interface context may already contain another request. -/
def InstalledRoutesFrom (s : iface.InterfaceOf R MB) (applied : iface.Addressing) : Prop :=
  InstalledContextRoutes { s with cx := { s.cx with addressing := applied } }

theorem InstalledRoutesFrom.of_context {s : iface.InterfaceOf R MB}
    (h : InstalledContextRoutes s) : InstalledRoutesFrom s s.cx.addressing := by
  simpa [InstalledRoutesFrom] using h

end StackGlue.Poll
