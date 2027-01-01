import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.SocketsTold
import StackProofs.Top.Accept.GivenAsked
import StackProofs.Top.Accept.RoutesApplied
import StackProofs.Top.Accept.RoutesByList
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollPublicRoutesInstalled
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.WaitsEntered

/-! # The network once the routes given last are in force

`set_routes` puts them in force. The network is then one the program could have by its own calls, with the same sockets,
addresses and routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n asked : NetOf p} {dev : p.D}

theorem routed_applied (ran : routed n = ok asked) :
    RoutesApplied (stateOf n dev) (stateOf asked dev) := by
  obtain ⟨⟨_, _⟩, applied, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact routes_applied applied

/-- With no routes that wait nothing changes. -/
theorem routed_still (still : n.iface.core.changed = false) : routed n = ok n := by
  rw [routed, iface.InterfaceOf.apply_routes, ite_eq_right (still ▸ Bool.false_ne_true), Std.bind_ok]
  rfl

theorem Live.routed_returns (live : Live (stateOf n dev)) (set : AddressesSet p) : ∃ asked, routed n = ok asked := by
  obtain ⟨_, live, _⟩ := live
  obtain ⟨_, _, applied⟩ := live.applyRoutes_returns set
  have applied : iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets = _ := applied
  exact ⟨_, by rw [routed, applied, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- The sockets are in step with the stack before, and the stack counts a new configuration: so they are told. -/
theorem routes_put {dev : p.D} {m : PublicModel p} {Waits} (reached : PublicReached p (stateOf n dev) m)
    (stands : WaitsStand Waits n.iface.core.stack n.sockets) (ran : routed n = ok asked) : RoutesPut n asked := by
  obtain ⟨⟨core, told⟩, applied, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  by_cases waits : n.iface.core.changed = true
  · obtain ⟨due, syncs⟩ := apply_routes_ran waits applied
    have configures := reached.routes_due_configures due
    obtain ⟨⟨accepted, stack⟩, taken, configures⟩ := Library.bind_ok_inv configures
    cases accepted with
    | false => cases Library.ok_inj configures
    | true =>
      cases Library.ok_inj configures
      obtain ⟨-, -, ip, -, clock⟩ := stack_configure_factor taken
      obtain ⟨_, read, held⟩ := heldBy_asked n.iface.core
      obtain ⟨_, list, is⟩ := IpGiven.given_routes_as_slice n.iface.core.cx.given_routes
      have changed := stack_configure_config_gen_changes taken
      have marked := stack_configure_preserves_config_gen_marked stands.marked taken
      have needs := stands.inStep.elim (needs_config_sync_of_changed · changed) (cold_config_gen_needs_sync · marked |>.2.2)
      obtain ⟨_, asks, syncs⟩ := public_sync_sockets_of_run syncs
      cases Library.ok_inj (asks.symm.trans needs)
      obtain ⟨_, made, right⟩ := routing_right n.iface.core.cx.given_routes n.iface.core.cx.given_addrs
      cases Library.ok_inj ((iface.context.Context.asked_routed _).symm.trans made)
      exact ⟨fun still => (nomatch still.symm.trans waits),
        fun _ => ⟨_, _, _, addressing_of_eq _ _, read, held, made, list, is ▸ right, taken⟩, rfl, clock, ip.reasm,
        fun _ => sockets_told syncs⟩
  · have still := Bool.eq_false_iff.mpr waits
    rw [iface.InterfaceOf.apply_routes, ite_eq_right waits] at applied
    cases Library.ok_inj applied
    exact ⟨fun _ => rfl, fun is => (waits is).elim, by rw [← still], rfl, rfl, fun is => (waits is).elim⟩

#print axioms routes_put

end NetAccept
