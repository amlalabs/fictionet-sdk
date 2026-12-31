import FictionetStack.Groups.iface_context_Context_addressing
import FictionetLayerIp.Groups.given_GivenAddrs_NONE
import FictionetLayerIp.Groups.given_GivenRoutes_NONE
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import Library

/-! # The addressing an interface was asked for

The context keeps the addresses and the routes as they were given. `Context.asked` is what
`Context::addressing` makes of the two: the addresses by family, and the routes routed over them. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `Addressing::of` answers for every list of addresses and of routes. -/
private theorem addressing_of_answers (addrs : given.GivenAddrs) (routes : given.GivenRoutes) :
    ∃ made, iface.Addressing.of addrs routes = ok made := by
  obtain ⟨_, _, _, _, split, -⟩ := IpGiven.given_addrs_split_spec addrs
  unfold iface.Addressing.of
  simp only [split, IpGiven.given_routes_routing_spec, bind_ok]
  exact ⟨_, rfl⟩

/-- The addressing `addrs` and `routes` make. -/
noncomputable def addressingOf (addrs : given.GivenAddrs) (routes : given.GivenRoutes) : iface.Addressing :=
  (addressing_of_answers addrs routes).choose

theorem addressing_of_eq (addrs : given.GivenAddrs) (routes : given.GivenRoutes) :
    iface.Addressing.of addrs routes = ok (addressingOf addrs routes) :=
  (addressing_of_answers addrs routes).choose_spec

/-- Its addresses are the ones `split` makes, and its routing the one `routing` makes. -/
theorem addressingOf_iff {addrs : given.GivenAddrs} {routes : given.GivenRoutes} {a : iface.Addressing} :
    addressingOf addrs routes = a ↔ given.GivenAddrs.split addrs = ok (a.v4, a.n4, a.v6, a.n6) ∧
      given.GivenRoutes.routing routes addrs = ok a.routing := by
  have made := addressing_of_eq addrs routes
  unfold iface.Addressing.of at made
  obtain ⟨⟨_, _, _, _⟩, split, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, routed, made⟩ := Library.bind_ok_inv made
  rw [← Library.ok_inj made, split, routed]
  cases a
  simp [and_assoc]

/-- The addressing with no address and no route. -/
def noAddressing : iface.Addressing where
  v4 := Array.repeat 8#usize NO_CIDR4
  n4 := 0#usize
  v6 := Array.repeat 8#usize NO_CIDR6
  n6 := 0#usize
  routing := given.Routing.NONE

theorem addressingOf_none : addressingOf given.GivenAddrs.NONE given.GivenRoutes.NONE = noAddressing := by
  refine addressingOf_iff.mpr ⟨?_, IpGiven.routing_none _⟩
  obtain ⟨v4, n4, v6, n6, ran, -, rest4, count4, -, rest6, count6⟩ :=
    IpGiven.given_addrs_split_spec given.GivenAddrs.NONE
  have empty : given.GivenAddrs.NONE.list = [] := by simp [given.GivenAddrs.list, given.GivenAddrs.NONE]
  have zero4 : n4 = 0#usize := UScalar.eq_of_val_eq (count4.trans (by simp [empty, IpGiven.fours]))
  have zero6 : n6 = 0#usize := UScalar.eq_of_val_eq (count6.trans (by simp [empty, IpGiven.sixes]))
  subst zero4 zero6
  have all4 : v4 = Array.repeat 8#usize NO_CIDR4 :=
    (Array.eq_iff _ _).mpr (List.eq_replicate_iff.mpr ⟨v4.property, rest4⟩)
  have all6 : v6 = Array.repeat 8#usize NO_CIDR6 :=
    (Array.eq_iff _ _).mpr (List.eq_replicate_iff.mpr ⟨v6.property, rest6⟩)
  rw [ran, all4, all6]
  rfl

end StackEffect

namespace fictionet_stack.iface.context.Context

/-- The addresses and routes the interface holds or takes at its next poll. -/
noncomputable abbrev asked (cx : iface.context.Context) : iface.Addressing :=
  StackEffect.addressingOf cx.given_addrs cx.given_routes

theorem asked_split (cx : iface.context.Context) :
    given.GivenAddrs.split cx.given_addrs = ok (cx.asked.v4, cx.asked.n4, cx.asked.v6, cx.asked.n6) :=
  (StackEffect.addressingOf_iff.mp rfl).1

theorem asked_routed (cx : iface.context.Context) :
    given.GivenRoutes.routing cx.given_routes cx.given_addrs = ok cx.asked.routing :=
  (StackEffect.addressingOf_iff.mp rfl).2

/-- Other routes change the routing alone. -/
theorem asked_routes (cx : iface.context.Context) (routes : given.GivenRoutes) :
    { cx with given_routes := routes }.asked =
      { cx.asked with routing := { cx with given_routes := routes }.asked.routing } :=
  StackEffect.addressingOf_iff.mpr ⟨cx.asked_split, asked_routed _⟩

end fictionet_stack.iface.context.Context
