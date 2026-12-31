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

/-- The live static IPv4 and IPv6 route tables of `s.stack.ip` are the routing of `applied`, each list cut to its
places. The interface may already be asked for another. -/
def InstalledRoutesFrom (s : ifaceOn! lm im) (applied : iface.Addressing) : Prop :=
  s.stack.ip.host.routes4_len.val =
    effectiveRouteCount applied.routing.routes4_len s.stack.ip.host.route_limits.1 ∧
  s.stack.ip.host.routes6_len.val =
    effectiveRouteCount applied.routing.routes6_len s.stack.ip.host.route_limits.2 ∧
  s.stack.ip.host.routes4.val.take s.stack.ip.host.routes4_len.val =
    applied.routing.routes4.val.take s.stack.ip.host.routes4_len.val ∧
  s.stack.ip.host.routes6.val.take s.stack.ip.host.routes6_len.val =
    applied.routing.routes6.val.take s.stack.ip.host.routes6_len.val

/-- At full capacity, the installed rows are the requested prefixes. -/
theorem InstalledRoutesFrom.requested {s : ifaceOn! lm im} {applied : iface.Addressing}
    (installed : InstalledRoutesFrom s applied) (limits : s.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    s.stack.ip.host.routes4.val.take s.stack.ip.host.routes4_len.val =
      applied.routing.routes4.val.take applied.routing.routes4_len.val ∧
    s.stack.ip.host.routes6.val.take s.stack.ip.host.routes6_len.val =
      applied.routing.routes6.val.take applied.routing.routes6_len.val := by
  obtain ⟨len4, len6, rows4, rows6⟩ := installed
  have full_prefix {α : Type} (rows : Array α 8#usize) (n : Usize) :
      rows.val.take (effectiveRouteCount n 8#usize) = rows.val.take n.val := by
    have size : rows.val.length = 8 := rows.property
    exact List.take_eq_take_iff.mpr (by simp [effectiveRouteCount, size])
  rw [limits] at len4 len6
  exact ⟨rows4.trans (by rw [len4]; exact full_prefix _ _), rows6.trans (by rw [len6]; exact full_prefix _ _)⟩

#print axioms InstalledRoutesFrom.requested

end StackGlue.Poll
