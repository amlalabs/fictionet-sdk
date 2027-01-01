import IpLayer.Top.Given.Lists
import NetProofs.Acceptance.NetworkCalls
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `Net::set_routes` is the stack's `set_routes` on the user's list -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- `net` keeps one place more than the stack holds. -/
theorem one_more_routes : (9#usize).val = fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val + 1 := by
  rw [IpGiven.route_count]; rfl

/-- What the stack is given: the user's routes, each converted, in order, cut
after nine, one more than the stack holds. -/
def givenRoutes (routes : Slice fictionet_net.iface.types.Route) : Slice fictionet_layer_ip.given.GivenRoute :=
  firstOf 9#usize givenRoute routes

/-- As lists: the first nine entries, converted. -/
theorem givenRoutes_val (routes : Slice fictionet_net.iface.types.Route) :
    (givenRoutes routes).val = (routes.val.take 9).map givenRoute :=
  firstOf_val _ _ _

/-- A list the stack can hold is given whole. -/
theorem givenRoutes_whole {routes : Slice fictionet_net.iface.types.Route} (fits : routes.length ≤ 8) :
    (givenRoutes routes).val = routes.val.map givenRoute :=
  firstOf_whole _ (Nat.le_succ_of_le fits)

/-- The stack sees more than it holds exactly when the user gave more. -/
theorem givenRoutes_too_long (routes : Slice fictionet_net.iface.types.Route) :
    8 < (givenRoutes routes).length ↔ 8 < routes.length :=
  firstOf_too_long _ _ rfl

/-- The loop returns for every list, with its first `count` entries converted
in order. -/
theorem set_routes_loop_returns (routes : Slice fictionet_net.iface.types.Route)
    (list : Array fictionet_layer_ip.given.GivenRoute 9#usize) (count : Usize)
    (given : count.val ≤ routes.length) (room : count.val ≤ 9) :
    ∃ filled, fictionet_net.iface.InterfaceOf.set_routes_loop routes list count 0#usize = ok filled ∧
      filled.val.take count.val = (routes.val.take count.val).map givenRoute := by
  refine fill_loop routes givenRoute count
    (fun list at_ => fictionet_net.iface.InterfaceOf.set_routes_loop routes list count at_) ?_ given room list 0#usize
    (Nat.zero_le _) (by simp)
  intro list at_
  rw [fictionet_net.iface.InterfaceOf.set_routes_loop]
  simp only [given_route_of_eq, Std.bind_ok]

/-- `Net::set_routes` runs the stack's `set_routes` on that list, and puts the routes of a list that is taken in force. -/
theorem set_routes_eq {p : PublicProfile} (n : NetOf p) (routes : Slice fictionet_net.iface.types.Route) :
    fictionet_net.net.Net.set_routes p.tcp p.udp p.link.mem p.ip.mem n routes = (do
      let (taken, core) ← iface.InterfaceOf.set_routes p.link.mem p.ip.mem n.iface.core (givenRoutes routes)
      let next ← if taken then routed (withInterface n core) else ok (withInterface n core)
      ok (routesAccepted routes.length taken, next)) := by
  obtain ⟨filled, loop, holds⟩ := set_routes_loop_returns routes
    (Array.repeat 9#usize fictionet_layer_ip.given.NO_GIVEN_ROUTE)
    (core.cmp.impls.OrdUsize.min (Slice.len routes)
      (Slice.len (Array.to_slice (Array.repeat 9#usize fictionet_layer_ip.given.NO_GIVEN_ROUTE))))
    (by simp) (by simp [Array.to_slice])
  have read := read_back (by simp [Array.to_slice]) holds
  simp only [fictionet_net.net.Net.set_routes, fictionet_net.iface.InterfaceOf.set_routes, lift, Std.bind_ok, loop, read,
    core.option.Option.unwrap_or_some, Std.bind_assoc]
  congr 1
  funext ⟨took, next⟩
  cases took with
  | false =>
    by_cases many : 8 < routes.length <;>
      simp [routesAccepted, withInterface, fictionet_net.iface.types.IFACE_MAX_ROUTE_COUNT, IpGiven.route_count, many]
  | true =>
    simp only [routesAccepted, routed, withInterface, Std.uncurry_apply_pair, Std.bind_assoc, ↓reduceIte]
    exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => by simp)

/-- So it is one public `set_routes` with that list, whose answer the user gets, and for a list that is taken the call that
puts the routes in force. -/
theorem set_routes {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {routes : Slice fictionet_net.iface.types.Route} {answer}
    (ran : fictionet_net.net.Net.set_routes p.tcp p.udp p.link.mem p.ip.mem n routes = ok (answer, n')) :
    ∃ took next below, answer = routesAccepted routes.length took ∧
      Leaves (before := stateOf n dev) (one (.setRoutes (givenRoutes routes) took next below))
        (stateOf (withInterface n next) dev) ∧
      (if took then routed (withInterface n next) else ok (withInterface n next)) = ok n' := by
  rw [set_routes_eq] at ran
  obtain ⟨⟨took, next⟩, below, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨_, put, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨took, next, below, rfl, rfl, put⟩

/-- A refused list of routes was too long or named a router that the text excludes, as the answer says. -/
theorem set_routes_refused {p : PublicProfile} {n n' : NetOf p} {routes : Slice fictionet_net.iface.types.Route}
    {why : RoutesRefused} :
    fictionet_net.net.Net.set_routes p.tcp p.udp p.link.mem p.ip.mem n routes = ok (.Err why, n') → match why with
      | .TooMany => 8 < routes.length
      | .Router => ∃ route ∈ routes.val, StackAccept.NotForRouters route.via_router := by
  intro ran
  rw [set_routes_eq] at ran
  obtain ⟨⟨took, _⟩, below, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Counted.bind_ok_inv ran
  cases took with
  | true => cases (Library.ok_pair_inj ran).1
  | false =>
    obtain ⟨is, -⟩ := Library.ok_pair_inj ran
    replace is := core.result.Result.Err.inj is
    by_cases many : 8 < routes.length
    · rw [ite_eq_left many] at is
      subst is
      exact many
    · rw [ite_eq_right many] at is
      subst is
      obtain ⟨route, inside, invalid⟩ := (given_routes_of_refused.mp (StackGlue.Poll.set_routes_refused below)).resolve_left
        (many ∘ (givenRoutes_too_long routes).mp)
      rw [givenRoutes_val] at inside
      obtain ⟨entry, present, rfl⟩ := List.mem_map.mp inside
      exact ⟨entry, List.mem_of_mem_take present, invalid⟩

end NetCalls
