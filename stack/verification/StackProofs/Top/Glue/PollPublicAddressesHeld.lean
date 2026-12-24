import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollPublicContextKept

/-! # The addresses the interface answers from are ones a host may hold

`AddressesHeld`: the addresses and the routing of the context are those of what the interface was given, and each
IPv4 address is one a host may hold (`NotForHosts4` says which are not: a prefix over 32 bits, and so on). It holds of a
new interface and every public call keeps it: `set_ip_addrs` takes no list that IP refuses, and `set_routes` makes
the addressing again from the addresses given before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

structure AddressesHeld (cx : iface.context.Context) : Prop where
  asGiven : given.GivenAddrs.split cx.given_addrs =
    ok (cx.addressing.v4, cx.addressing.n4, cx.addressing.v6, cx.addressing.n6)
  routed : given.GivenRoutes.routing cx.given_routes cx.given_addrs = ok cx.addressing.routing
  valid : ∀ c ∈ requested4 cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 cx.addressing) c

private theorem AddressesHeld.of_same {cx next : iface.context.Context} (held : AddressesHeld cx)
    (addressing : next.addressing = cx.addressing) (addrs : next.given_addrs = cx.given_addrs)
    (routes : next.given_routes = cx.given_routes) : AddressesHeld next where
  asGiven := by rw [addressing, addrs]; exact held.asGiven
  routed := by rw [addressing, addrs, routes]; exact held.routed
  valid := by rw [addressing]; exact held.valid

/-- Of no addresses `split` makes the addressing of a new interface. -/
private theorem split_none : given.GivenAddrs.split given.GivenAddrs.NONE =
    ok (iface.Addressing.NONE.v4, iface.Addressing.NONE.n4, iface.Addressing.NONE.v6, iface.Addressing.NONE.n6) := by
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
  simp [iface.Addressing.NONE]

theorem AddressesHeld.start {p : PublicProfile} {state : p.State} (start : PublicNetStart p state) :
    AddressesHeld state.ifaceState.cx := by
  have made := StackEffect.iface_new_addresses start.ifaceNew
  have same : state.ifaceState.cx = start.fresh.cx := by rw [start.iface]
  rw [same]
  refine ⟨by rw [made.1, made.2.1]; exact split_none, ?_, ?_⟩
  · rw [IpGiven.given_routes_routing_spec, made.1, made.2.2]
    simp [given.GivenRoutes.list, given.GivenRoutes.NONE, iface.Addressing.NONE]
  · rw [made.1]
    simp [requested4, iface.Addressing.NONE]

theorem AddressesHeld.step {p : PublicProfile} {before after : p.State} (held : AddressesHeld before.ifaceState.cx)
    (call : PublicCall p before after) : AddressesHeld after.ifaceState.cx := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs cidrs answer next ran =>
    rcases set_ip_addrs_made ran with
      ⟨-, -, same⟩ | ⟨addrs, _, _, _, _, routing, mid, -, split, -, routed, configured, same⟩
    · exact same ▸ held
    obtain ⟨_, installed, context⟩ := StackEffect.iface_configure_context configured
    change AddressesHeld next.cx
    cases answer with
    | false => rw [same]; exact (show mid.cx = _ from context) ▸ held
    | true =>
      have addressing : mid.cx.addressing = _ := congrArg (·.addressing) (show mid.cx = _ from context)
      rw [same]
      refine ⟨?_, ?_, ?_⟩
      · change given.GivenAddrs.split addrs =
          ok (mid.cx.addressing.v4, mid.cx.addressing.n4, mid.cx.addressing.v6, mid.cx.addressing.n6)
        rw [addressing]; exact split
      · change given.GivenRoutes.routing mid.cx.given_routes addrs = ok mid.cx.addressing.routing
        rw [show mid.cx = _ from context]; exact routed
      · change ∀ c ∈ requested4 mid.cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 mid.cx.addressing) c
        rw [addressing]; exact native_configure_held4 installed
  | setRoutes routes answer next ran =>
    change AddressesHeld next.cx
    rcases StackEffect.iface_set_routes_made ran with rfl | ⟨_, _, _, _, _, routing, split, routed, rfl⟩
    · exact held
    · cases Library.ok_inj (held.asGiven.symm.trans split)
      exact ⟨held.asGiven, routed, held.valid⟩
  | _ =>
    exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)
      (congrArg (·.given_routes) kept)

#print axioms AddressesHeld.start
#print axioms AddressesHeld.step

end StackGlue.Poll
