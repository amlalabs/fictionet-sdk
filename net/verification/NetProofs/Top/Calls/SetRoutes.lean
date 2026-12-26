import IpLayer.Top.Given.Lists
import NetProofs.Lemmas.Calls.GivenList
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `Net::set_routes` is the stack's `set_routes` on the user's list -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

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

/-- The user's answer: `Ok` when the stack took the list. -/
def routesAnswer : Bool → core.result.Result Unit fictionet_net.net.error.Error
  | true => .Ok ()
  | false => .Err .RouteTableFull

/-- `Net::set_routes` runs the stack's `set_routes` on that list and nothing else. -/
theorem set_routes_eq {p : PublicProfile} (n : NetOf p) (routes : Slice fictionet_net.iface.types.Route) :
    fictionet_net.net.Net.set_routes p.tcp p.udp n routes = (do
      let r ← iface.InterfaceOf.set_routes n.iface.core (givenRoutes routes)
      ok (routesAnswer r.1, { n with iface := { core := r.2 } })) := by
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
  cases took <;> simp [routesAnswer, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fictionet_net.net.error.Error.Insts.CoreConvertFromRouteTableFull.from]

/-- So it is one public `set_routes` with that list, whose answer the user gets. -/
theorem set_routes {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {routes : Slice fictionet_net.iface.types.Route} {answer}
    (ran : fictionet_net.net.Net.set_routes p.tcp p.udp n routes = ok (answer, n')) :
    ∃ took next below, answer = routesAnswer took ∧
      Leaves (before := stateOf n dev) (one (.setRoutes (givenRoutes routes) took next below)) (stateOf n' dev) := by
  rw [set_routes_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-- A refused route setting was too long or included a gateway the text excludes. -/
theorem set_routes_refused {p : PublicProfile} {n n' : NetOf p} {routes : Slice fictionet_net.iface.types.Route}
    {why : fictionet_net.net.error.Error}
    (ran : fictionet_net.net.Net.set_routes p.tcp p.udp n routes = ok (.Err why, n')) :
    8 < routes.length ∨ ∃ route ∈ routes.val, StackAccept.NotForRouters (givenAddress route.via_router) := by
  rw [set_routes_eq] at ran
  obtain ⟨⟨took, _⟩, below, answered⟩ := Counted.bind_ok_inv ran
  cases took with
  | true => simp [routesAnswer, ok.injEq, Prod.mk.injEq] at answered
  | false =>
    rcases given_routes_of_refused.mp (StackGlue.Poll.set_routes_refused below) with long | ⟨route, inside, invalid⟩
    · exact .inl ((givenRoutes_too_long routes).mp long)
    · rw [givenRoutes_val] at inside
      obtain ⟨entry, present, rfl⟩ := List.mem_map.mp inside
      exact .inr ⟨entry, List.mem_of_mem_take present, invalid⟩

end NetCalls
