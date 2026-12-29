import IpLayer.Top.Given.Routing
import StackProofs.Top.Accept.StationsNextHop
import StackProofs.Top.Glue.PollDeferredRouteConfig
import StackProofs.Top.Glue.PollNetTraceReached

/-! # IP routes by the lists the interface keeps, when no routes wait for a poll -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The table that `GivenRoutes::routing` makes of the lists. -/
abbrev routingOf (cx : iface.context.Context) : given.Routing :=
  cx.given_routes.list.foldl (IpGiven.routeStep cx.given_addrs.list cx.given_routes.list) given.Routing.NONE

theorem _root_.StackGlue.Poll.PublicLowerReached.routes_in_force {p : PublicProfile} {i : p.Iface} {m : PublicModel p}
    (lower : PublicLowerReached p i m) (clear : i.changed = false) :
    liveAddrs4 i.stack.ip = requested4 i.cx.addressing ∧ liveRoutes4 i.stack.ip = rowsOf (routingOf i.cx) ∧
      liveGateway4 i.stack.ip = (routingOf i.cx).gateway4 := by
  have held := lower.held
  have rows := (InstalledContextRoutes.requested lower.installed (congrArg Prod.snd lower.table_limits)).1
  have table : i.cx.addressing.routing = routingOf i.cx :=
    Library.ok_inj (held.context.routed.symm.trans (IpGiven.given_routes_routing_spec _ _))
  rw [← table, held.addressing_of_clear clear]
  exact ⟨held.addrs4, rows, held.gateway4⟩

end StackAccept
