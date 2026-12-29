import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import StackProofs.Effect.Iface.Addresses
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext

/-! # The addresses the interface answers from are ones a host may hold

`AddressesHeld`: the addresses and the routing of the context are those of what the interface was given, and
each address is one a host may hold (`NotForHosts4` and `NotForHosts6` say which are not: a prefix over 32
bits, and so on). It holds of a new interface. `set_ip_addrs` keeps it, for it takes no list that IP refuses,
and so does `set_routes`, which makes the addressing again from the addresses given before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

structure AddressesHeld (cx : iface.context.Context) : Prop where
  asGiven : given.GivenAddrs.split cx.given_addrs =
    ok (cx.addressing.v4, cx.addressing.n4, cx.addressing.v6, cx.addressing.n6)
  routed : given.GivenRoutes.routing cx.given_routes cx.given_addrs = ok cx.addressing.routing
  valid : ∀ c ∈ requested4 cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 cx.addressing) c
  valid6 : ∀ c ∈ requested6 cx.addressing, ¬ IpLayerTop.NotForHosts6 c

theorem AddressesHeld.of_same {cx next : iface.context.Context} (held : AddressesHeld cx)
    (addressing : next.addressing = cx.addressing) (addrs : next.given_addrs = cx.given_addrs)
    (routes : next.given_routes = cx.given_routes) : AddressesHeld next where
  asGiven := by rw [addressing, addrs]; exact held.asGiven
  routed := by rw [addressing, addrs, routes]; exact held.routed
  valid := by rw [addressing]; exact held.valid
  valid6 := by rw [addressing]; exact held.valid6

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {before after : ifaceOn! lm im}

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

theorem AddressesHeld.new {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} (new : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some after, dev')) :
    AddressesHeld after.cx := by
  have made := StackEffect.iface_new_addresses new
  refine ⟨by rw [made.1, made.2.1]; exact split_none, ?_, ?_, ?_⟩
  · rw [IpGiven.given_routes_routing_spec, made.1, made.2.2]
    simp [given.GivenRoutes.list, given.GivenRoutes.NONE, iface.Addressing.NONE]
  · rw [made.1]
    simp [requested4, iface.Addressing.NONE]
  · rw [made.1]
    simp [requested6, iface.Addressing.NONE]

theorem AddressesHeld.set_ip_addrs (held : AddressesHeld before.cx) {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (answer, after)) : AddressesHeld after.cx := by
  rcases set_ip_addrs_made ran with
    ⟨-, -, same⟩ | ⟨addrs, _, _, _, _, routing, mid, -, split, -, routed, taken, same⟩
  · exact same ▸ held
  rcases taken with ⟨⟨-, holds⟩, rfl, kept⟩ | ⟨-, configured⟩
  · rw [same, kept]
    refine ⟨?_, ?_, held.valid, held.valid6⟩
    · change given.GivenAddrs.split addrs = ok (before.cx.addressing.v4, before.cx.addressing.n4,
        before.cx.addressing.v6, before.cx.addressing.n6)
      rw [← holds]; exact split
    · change given.GivenRoutes.routing before.cx.given_routes addrs = ok before.cx.addressing.routing
      rw [← holds]; exact routed
  obtain ⟨_, installed, context⟩ := StackEffect.iface_configure_context configured
  cases answer with
  | false => rw [same]; exact (show mid.cx = _ from context) ▸ held
  | true =>
    have addressing : mid.cx.addressing = _ := congrArg (·.addressing) (show mid.cx = _ from context)
    rw [same]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change given.GivenAddrs.split addrs =
        ok (mid.cx.addressing.v4, mid.cx.addressing.n4, mid.cx.addressing.v6, mid.cx.addressing.n6)
      rw [addressing]; exact split
    · change given.GivenRoutes.routing mid.cx.given_routes addrs = ok mid.cx.addressing.routing
      rw [show mid.cx = _ from context]; exact routed
    · change ∀ c ∈ requested4 mid.cx.addressing, ¬ IpLayerTop.NotForHosts4 (requested4 mid.cx.addressing) c
      rw [addressing]; exact native_configure_held4 installed
    · change ∀ c ∈ requested6 mid.cx.addressing, ¬ IpLayerTop.NotForHosts6 c
      rw [addressing]; exact native_configure_held6 installed

theorem AddressesHeld.set_routes (held : AddressesHeld before.cx) {routes : Slice given.GivenRoute} {answer : Bool}
    (ran : iface.InterfaceOf.set_routes lm.mem im.mem before routes = ok (answer, after)) : AddressesHeld after.cx := by
  rcases StackEffect.iface_set_routes_made ran with ⟨-, -, rfl⟩ | ⟨-, _, _, _, _, _, _, _, -, split, routed, -, rfl⟩
  · exact held
  · cases Library.ok_inj (held.asGiven.symm.trans split)
    exact ⟨held.asGiven, routed, held.valid, held.valid6⟩

#print axioms AddressesHeld.new
#print axioms AddressesHeld.set_ip_addrs
#print axioms AddressesHeld.set_routes

end StackGlue.Poll
