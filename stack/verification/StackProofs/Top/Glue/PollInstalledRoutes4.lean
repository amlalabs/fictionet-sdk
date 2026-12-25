import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollInstalledRoutes

/-! # IP holds every IPv4 route last applied

`InstalledRoutesFrom` counts the routes up to the limit of IP's table. With room for eight, none is left out. -/

open Aeneas Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem InstalledRoutesFrom.routes4 {R MB : Usize} {s : iface.InterfaceOf R MB} {applied : iface.Addressing}
    (installed : InstalledRoutesFrom s applied) (room : s.stack.ip.host.route_limits.1 = 8#usize) :
    liveRoutes4 s.stack.ip = applied.routing.routes4.val.take applied.routing.routes4_len.val := by
  obtain ⟨count, -, same, -⟩ := installed
  refine same.trans ?_
  rw [count, room]
  exact List.take_eq_take_iff.mpr (by simp [effectiveRouteCount])

#print axioms InstalledRoutesFrom.routes4

end StackGlue.Poll
