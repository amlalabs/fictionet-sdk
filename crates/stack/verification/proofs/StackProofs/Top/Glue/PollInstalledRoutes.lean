import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_configure

/-! Exact static routes for the last applied addressing, independently of the pending request. -/

open Aeneas Aeneas.Std fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Exact effective length of an installed static route list, capped by both
the requested length and the host's native route-table capacity. -/
def effectiveRouteCount (reqLen limit : Usize) : Nat :=
  min reqLen.val (min 8 limit.val)

/-- Exact alignment between the interface context's configured routing table
and the live static IPv4/IPv6 route tables installed on `s.stack.ip`. -/
def InstalledContextRoutes (s : ifaceOn! lm im) : Prop :=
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
def InstalledRoutesFrom (s : ifaceOn! lm im) (applied : iface.Addressing) : Prop :=
  InstalledContextRoutes { s with cx := { s.cx with addressing := applied } }

theorem InstalledRoutesFrom.of_context {s : ifaceOn! lm im}
    (h : InstalledContextRoutes s) : InstalledRoutesFrom s s.cx.addressing := by
  simpa [InstalledRoutesFrom] using h

/-- At full capacity, the installed rows are the requested prefixes. -/
theorem InstalledContextRoutes.requested {s : ifaceOn! lm im}
    (installed : InstalledContextRoutes s) (limits : s.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    s.stack.ip.host.routes4.val.take s.stack.ip.host.routes4_len.val =
      s.cx.addressing.routing.routes4.val.take s.cx.addressing.routing.routes4_len.val ∧
    s.stack.ip.host.routes6.val.take s.stack.ip.host.routes6_len.val =
      s.cx.addressing.routing.routes6.val.take s.cx.addressing.routing.routes6_len.val := by
  obtain ⟨len4, len6, rows4, rows6⟩ := installed
  have full_prefix {α : Type} (rows : Array α 8#usize) (n : Usize) :
      rows.val.take (effectiveRouteCount n 8#usize) = rows.val.take n.val := by
    have size : rows.val.length = 8 := rows.property
    exact List.take_eq_take_iff.mpr (by simp [effectiveRouteCount, size])
  rw [limits] at len4 len6
  exact ⟨rows4.trans (by rw [len4]; exact full_prefix _ _), rows6.trans (by rw [len6]; exact full_prefix _ _)⟩

#print axioms InstalledContextRoutes.requested

end StackGlue.Poll
