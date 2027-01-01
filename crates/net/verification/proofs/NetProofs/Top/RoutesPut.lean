import NetProofs.Lemmas.Calls.Routed
import NetProofs.Top.Calls.SetRoutes
import StackProofs.Effect.GivenReads
import StackProofs.Top.Accept.ChangedHeld
import StackProofs.Top.Accept.DatagramsWaitStand

/-! # `set_routes` puts the routes in force

The clauses `setRoutes`, `routesPut`, `noneWait` and `routesReturn` of `ListsMeet`, each with the clause's own text, for the call that
runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

theorem set_routes_runs (p : PublicProfile) (n : NetOf p) (routes : Slice Route)
    (list : Slice fictionet_layer_ip.given.GivenRoute) (fits : routes.length ≤ 8) (is : list.val = routes.val.map givenRoute) :
    nativeNetwork.setRoutes p n routes = (do
      let (taken, core) ← iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core list
      let next ← if taken then routed (withInterface n core) else ok (withInterface n core)
      ok (routesAccepted routes.length taken, next)) := by
  obtain rfl : givenRoutes routes = list := Slice.ext _ _ ((givenRoutes_whole fits).trans is.symm)
  exact set_routes_eq n routes

theorem set_routes_puts {p : PublicProfile} {n next : NetOf p} {routes : Slice Route} (reached : Reached n)
    (ran : nativeNetwork.setRoutes p n routes = ok (.Ok (), next)) :
    (∃ list core, list.val = routes.val.map givenRoute ∧ iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core list = ok (true, core) ∧
      RoutesPut (withInterface n core) next) ∧ routed next = ok next := by
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨_, _, begins⟩ := public_net_constructed_reached start
  obtain ⟨_, first, -⟩ := calls.tablesKept begins (start.tablesKept begins)
  have stands := StackAccept.DatagramsWait.trace calls begins (StackAccept.DatagramsWait.start start)
  obtain ⟨took, core, below, answered, -, routes_⟩ := set_routes (dev := dev) ran
  cases took with
  | false => cases answered
  | true =>
    have fits : routes.length ≤ 8 := by
      refine Nat.not_lt.mp fun long => ?_
      cases Library.ok_inj ((given_routes_of_refused.mpr (.inl ((givenRoutes_too_long routes).mpr long))).symm.trans
        ((set_routes_given below).2.2 rfl))
    have call : PublicCall p (stateOf n dev) (stateOf (withInterface n core) dev) := .setRoutes (givenRoutes routes) true core below
    obtain ⟨_, _, _, set⟩ := public_call_steps call first
    exact ⟨⟨_, core, givenRoutes_whole fits, below, routes_put set (StackAccept.DatagramsWait.step call first stands) routes_⟩,
      routed_still (routed_applied (dev := dev) routes_).clear⟩

private theorem MadeByNet.clear {p : PublicProfile} {state : p.State} (made : MadeByNet nativeNetwork state) :
    state.ifaceState.changed = false := by
  induction made with
  | start first =>
    rw [first.iface]
    exact (iface_new_initial_facts _ _ _ _ _ _ _ _ _ first.ifaceNew).changedFalse
  | @setRoutes n _ dev _ _ _ ran before =>
    obtain ⟨took, core, below, -, -, put⟩ := set_routes (dev := dev) ran
    cases took with
    | true => exact (routed_applied (dev := dev) put).clear
    | false =>
      cases Library.ok_inj put
      exact (StackAccept.PublicCall.changed_after (.setRoutes _ false core below : PublicCall p (stateOf n dev) _)).trans before
  | other _ call noRoutes before =>
    have mark := StackAccept.PublicCall.changed_after call
    split at mark
    all_goals first | exact mark | exact mark.trans before | exact absurd ‹_› (noRoutes _)

theorem none_wait {p : PublicProfile} {n : NetOf p} {dev : p.D} (made : MadeByNet nativeNetwork (stateOf n dev)) :
    routed n = ok n :=
  routed_still made.clear

theorem set_routes_returns {p : PublicProfile} {n : NetOf p} {routes : Slice Route} (addresses : AddressesSet p)
    (reached : Reached n) : ∃ answer, nativeNetwork.setRoutes p n routes = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  obtain ⟨took, core, run⟩ := live.returns (.setRoutes (givenRoutes routes)) rfl trivial
  have run : iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core (givenRoutes routes) = ok (took, core) := run
  have set : Live (stateOf (withInterface n core) dev) := live.step (.setRoutes (givenRoutes routes) took core run)
  obtain ⟨_, put⟩ := set.routed_returns addresses
  rw [show nativeNetwork.setRoutes p n routes = _ from set_routes_eq n routes, run, Std.bind_ok, Std.uncurry_apply_pair, put]
  cases took <;> simp

#print axioms set_routes_runs
#print axioms set_routes_puts
#print axioms none_wait
#print axioms set_routes_returns

end NetAccept
