import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Acceptance.Program
import StackProofs.Effect.GivenReads
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicContextKept

/-! # The addresses and routes the program knows are the lists the interface keeps

The interface keeps the last list of addresses and the last list of routes it took. Only `set_ip_addrs`
and `set_routes` write them, each its own and only when it answers yes, as `Program.after` writes the
ledger.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The addresses and routes the program knows are the lists the interface keeps. -/
structure GivenHeld (cx : iface.context.Context) (g : Program) : Prop where
  addresses : cx.given_addrs.list = g.asked
  routes : cx.given_routes.list = g.routes
  /-- Each retained route has a gateway the text permits. -/
  routers : ∀ r ∈ g.routes, ¬ NotForRouters r.via_router

/-- In particular the retained IPv4 routes have no multicast gateway. -/
theorem GivenHeld.single {cx : iface.context.Context} {g : Program} (held : GivenHeld cx g) :
    ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14 := by
  intro r inside v4 group
  apply held.routers r inside
  simp only [NotForRouters, v4, Bool.false_eq_true, ↓reduceIte]
  exact .inr group

variable {p : PublicProfile}

/-- **When the stack is made**, both are empty. -/
theorem GivenHeld.start {initial : p.State} (start : PublicNetStart p initial) {g : Program} (asked : g.asked = [])
    (routes : g.routes = []) : GivenHeld initial.ifaceState.cx g := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : initial.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  constructor
  · rw [same, made.2.1, asked]; simp [given.GivenAddrs.list, given.GivenAddrs.NONE]
  · rw [same, made.2.2, routes]; simp [given.GivenRoutes.list, given.GivenRoutes.NONE]
  · simp [routes]

/-- The list `GivenAddrs::of` makes holds the addresses it was given. -/
private theorem given_addrs_of_taken {cidrs : Slice fictionet_core.addresses.Cidr} {list : given.GivenAddrs}
    (made : given.GivenAddrs.of cidrs = ok (some list)) : list.list = cidrs.val := by
  rcases Nat.lt_or_ge 8 cidrs.length with long | short
  · rw [(IpGiven.given_addrs_of_spec cidrs).1 long] at made
    have none_ : none = some list := Library.ok_inj made
    cases none_
  · obtain ⟨a, made', _, held⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
    obtain rfl : a = list := Option.some.inj (Library.ok_inj (made'.symm.trans made))
    exact held

/-- The two lists after `set_ip_addrs`: the addresses are those of the list it took. -/
theorem set_ip_addrs_lists {before next : p.Iface} {sockets told : p.Sockets} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool} (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before cidrs sockets = ok (answer, next, told)) :
    next.cx.given_addrs.list = (if answer then cidrs.val else before.cx.given_addrs.list) ∧
      next.cx.given_routes.list = before.cx.given_routes.list := by
  obtain ⟨given, gives, context⟩ := set_ip_addrs_context ran
  rw [context]
  rcases set_ip_addrs_made gives with ⟨-, rfl, same⟩ | ⟨addrs, _, _, _, _, _, mid, listed, -, -, -, taken, same⟩
  · exact ⟨congrArg (·.cx.given_addrs.list) same, congrArg (·.cx.given_routes.list) same⟩
  rcases taken with ⟨-, rfl, rfl⟩ | ⟨-, configured⟩
  · exact ⟨(congrArg (·.cx.given_addrs.list) same).trans (given_addrs_of_taken listed),
      congrArg (·.cx.given_routes.list) same⟩
  obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
  cases answer with
  | false =>
    have same : given.cx = before.cx := (congrArg (·.cx) same).trans context
    exact ⟨congrArg (·.given_addrs.list) same, congrArg (·.given_routes.list) same⟩
  | true =>
    have addresses : given.cx.given_addrs = addrs := congrArg (·.cx.given_addrs) same
    have routes : given.cx.given_routes = before.cx.given_routes :=
      (congrArg (·.cx.given_routes) same).trans (congrArg (·.given_routes) context)
    exact ⟨(congrArg (·.list) addresses).trans (given_addrs_of_taken listed), congrArg (·.list) routes⟩

/-- **The two lists after a public call.** -/
theorem PublicCall.given_after {before after : p.State} (call : PublicCall p before after) :
    after.ifaceState.cx.given_addrs.list = (match shownBy call with
        | .addresses asked true => asked
        | _ => before.ifaceState.cx.given_addrs.list) ∧
      after.ifaceState.cx.given_routes.list = (match shownBy call with
        | .routes asked true => asked
        | _ => before.ifaceState.cx.given_routes.list) := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs cidrs answer next _ ran =>
    cases answer <;> exact set_ip_addrs_lists ran
  | setRoutes routes answer next ran =>
    obtain ⟨addresses, refused, taken⟩ := set_routes_given ran
    refine ⟨congrArg (·.list) addresses, ?_⟩
    cases answer with
    | false => exact congrArg (·.list) (refused rfl)
    | true => exact (StackEffect.given_routes_of_taken (taken rfl)).1
  | connect =>
    exact ⟨congrArg (·.given_addrs.list) kept, congrArg (·.given_routes.list) kept⟩
  | _ => exact ⟨congrArg (·.given_addrs.list) kept, congrArg (·.given_routes.list) kept⟩

/-- A list of routes the stack took has only permitted gateways. -/
private theorem PublicCall.taken_routers {before after : p.State} (call : PublicCall p before after) {asked}
    (said : shownBy call = .routes asked true) : ∀ r ∈ asked, ¬ NotForRouters r.via_router := by
  cases call <;> cases said
  case setRoutes ran =>
    intro r inside invalid
    exact (StackEffect.given_routes_of_taken ((set_routes_given ran).2.2 rfl)).2 r inside
      ((refusedGateway_iff _).mpr invalid)

/-- **After every public call** each route the interface keeps has a permitted gateway, when it was so before. -/
theorem PublicCall.keeps_routers {before after : p.State} (call : PublicCall p before after)
    (permitted : ∀ r ∈ before.ifaceState.cx.given_routes.list, ¬ NotForRouters r.via_router) :
    ∀ r ∈ after.ifaceState.cx.given_routes.list, ¬ NotForRouters r.via_router := by
  rw [(PublicCall.given_after call).2]
  split
  · exact PublicCall.taken_routers call ‹_›
  · exact permitted

/-- **After every public call** the two are the same again. -/
theorem GivenHeld.step {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
    {r r' more : Records} {g told : Program} {step : Step} {tcpNow : Nat} (held : GivenHeld before.ifaceState.cx g)
    (shown : StepOf call step) (tells : TellsOne o s r more g told step) :
    GivenHeld after.ifaceState.cx (told.after o s step r' more tcpNow) := by
  obtain ⟨addresses, routes⟩ := PublicCall.given_after call
  rw [← shown.said, held.addresses, ← show told.asked = g.asked from congrArg (·.2.2.2.2.1) tells.settings] at addresses
  rw [← shown.said, held.routes, ← show told.routes = g.routes from congrArg (·.2.2.2.2.2.1) tells.settings] at routes
  have routers := PublicCall.keeps_routers call (held.routes ▸ held.routers)
  rw [routes] at routers
  exact ⟨addresses, routes, routers⟩

#print axioms GivenHeld.start
#print axioms GivenHeld.step

end StackAccept
