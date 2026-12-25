import StackProofs.Top.Accept.CallsLeaveIp
import StackProofs.Top.Glue.PollAppliesSettings
import StackProofs.Top.Glue.PollGivenKept
import StackProofs.Top.Glue.PollIfaceNewGiven
import StackProofs.Top.Glue.PollPublicAddressesHeld
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled
import StackProofs.Top.Glue.PollPublicReachedSettingsIpFrames

/-! # IP holds the IPv4 settings that the interface shows

`GivenInForce` holds of a new interface, and every public call keeps it: IP holds the addresses, the routes and the
default gateway of the addressing, unless `set_routes` changed them and no poll came since. No setting is cut: IP has
room for as many as the interface takes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize}

/-- IP has room for every IPv4 address and route that the interface takes. -/
structure Rooms4 (ip : StackEffect.StackIp R MB) : Prop where
  addresses : ip.host.address_limits.1 = 4#usize
  routes : ip.host.route_limits.1 = 8#usize

/-- IP holds the IPv4 addresses, the routes and the default gateway of `a`. -/
structure Holds4 (a : iface.Addressing) (ip : StackEffect.StackIp R MB) : Prop where
  addresses : liveAddrs4 ip = requested4 a
  routes : liveRoutes4 ip = a.routing.routes4.val.take a.routing.routes4_len.val
  gateway : liveGateway4 ip = a.routing.gateway4

structure GivenInForce (i : iface.InterfaceOf R MB) : Prop where
  rooms : Rooms4 i.stack.ip
  holds : i.changed = false → Holds4 i.cx.addressing i.stack.ip

section

variable {a b : StackEffect.StackIp R MB} (same : given4 b.host = given4 a.host)
include same

private theorem Rooms4.kept (rooms : Rooms4 a) : Rooms4 b := by
  simp only [given4, Prod.mk.injEq] at same
  obtain ⟨-, -, -, routes, addresses⟩ := same
  exact ⟨by rw [addresses]; exact rooms.addresses, by rw [routes]; exact rooms.routes⟩

private theorem Holds4.kept {given : iface.Addressing} (holds : Holds4 given a) : Holds4 given b := by
  simp only [given4, Prod.mk.injEq] at same
  obtain ⟨⟨v4, count⟩, ⟨rows, rowCount⟩, gateway, -⟩ := same
  exact ⟨by simpa only [liveAddrs4, v4, count] using holds.addresses,
    by simpa only [liveRoutes4, rows, rowCount] using holds.routes, by simpa only [liveGateway4, gateway] using holds.gateway⟩

end

/-- An accepted configuration cuts nothing. -/
private theorem configured {before after : Stack R MB} {given : iface.Addressing} {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip) (owed : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) before.ip.host.icmp frames)
    (rooms : Rooms4 before.ip) (few : (requested4 given).length ≤ 4)
    (ran : Stack.configure before given.v4 given.n4 given.v6 given.n6 given.routing = ok (true, after)) :
    Rooms4 after.ip ∧ Holds4 given after.ip := by
  obtain ⟨post, -⟩ := stack_configure_native_readback bounds owed ran
  have size : given.routing.routes4.val.length = 8 := given.routing.routes4.property
  refine ⟨⟨by rw [post.aux.addressLimitsEq]; exact rooms.addresses, by rw [post.aux.routeLimitsEq]; exact rooms.routes⟩,
    ?_, ?_, post.gateway4Eq⟩
  · rw [stack_configure_installs4 bounds ran, room4, rooms.addresses]
    exact List.take_of_length_le few
  · rw [post.routes4Eq, post.routes4LenEq, rooms.routes, ← List.take_take]
    exact congrArg _ (List.take_of_length_le size.le)

variable {p : PublicProfile}

theorem GivenInForce.start {state : p.State} (start : PublicNetStart p state) : GivenInForce state.ifaceState := by
  obtain ⟨addresses, routes, gateway, room, routeRoom⟩ := iface_new_given4 start.ifaceNew
  have made := iface_new_initial_facts _ _ _ _ _ _ _ _ start.ifaceNew
  have stack := Library.ok_inj ((StackEffect.set_receive_limit_eq _ _).symm.trans start.limited)
  rw [start.iface, ← stack]
  refine ⟨⟨room, routeRoom⟩, fun _ => ?_⟩
  change Holds4 start.fresh.cx.addressing start.fresh.stack.ip
  rw [made.addressingNone]
  exact ⟨by simp [liveAddrs4, addresses, requested4, iface.Addressing.NONE],
    by simp [liveRoutes4, routes, iface.Addressing.NONE, given.Routing.NONE],
    by simp [liveGateway4, gateway, iface.Addressing.NONE, given.Routing.NONE]⟩

/-- **Every public call keeps the IPv4 settings in force.** -/
theorem GivenInForce.step {before after : p.State} {m : PublicModel p} (at_ : GivenInForce before.ifaceState)
    (given : AddressesHeld before.ifaceState.cx) (reached : PublicReached p before m) (call : PublicCall p before after) :
    GivenInForce after.ifaceState := by
  obtain ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback reached.lower.lower.ip
  let Held (ip : StackEffect.StackIp p.R p.MB) := Rooms4 ip ∧ Holds4 before.ifaceState.cx.addressing ip
  have reads {a b : StackEffect.StackIp p.R p.MB} (same : given4 b.host = given4 a.host) (held : Held a) : Held b :=
    ⟨held.1.kept same, held.2.kept same⟩
  have keep := IpKeeper.of_given4 reads
  have begun (timestamp : time.Instant) : BegunWith before.ifaceState timestamp Held := fun _ timed cfg advance routes => by
    obtain ⟨context, changed, ip⟩ := advance_time_fields advance
    cases waits : timed.changed with
    | false =>
      rw [waits] at routes
      cases Library.ok_inj routes
      rw [ip]
      exact ⟨at_.rooms, at_.holds (changed.symm.trans waits)⟩
    | true =>
      rw [waits] at routes
      obtain ⟨⟨answer, _⟩, ran, routes⟩ := Library.bind_ok_inv routes
      cases Library.ok_inj routes
      rw [context] at ran
      obtain rfl := (native_configure_takes ran).mpr ⟨given.valid, given.valid6⟩
      exact configured (ip ▸ bounds) (ip ▸ owed) (ip ▸ at_.rooms) given.few ran
  have polled (context : after.ifaceState.cx = before.ifaceState.cx) (held : Held after.ifaceState.stack.ip) :
      GivenInForce after.ifaceState := ⟨held.1, fun _ => context ▸ held.2⟩
  have context := call.context_kept
  have left := PublicCall.leaves_ip call reached
  cases call
  case poll ran => exact polled context (poll_keeps_ip_property keep (.of_given4 reads) ran (begun _))
  case pollIngressSingle ran => exact polled context (poll_ingress_single_keeps_ip_property keep ran (begun _))
  case pollEgress ran =>
    exact polled context (poll_egress_keeps_ip_property keep.toIpQuietKeeper (.of_given4 reads) ran (begun _))
  case pollMaintenance ran => exact polled context (poll_maintenance_keeps_ip_property keep.toIpQuietKeeper ran (begun _))
  case setIpAddrs answer next ran =>
    change GivenInForce next
    rcases set_ip_addrs_made ran with ⟨-, -, same⟩ | ⟨_, v4, n4, v6, n6, routing, mid, -, -, fits, -, set, same⟩
    · exact same ▸ at_
    cases answer with
    | false => rw [same]; exact (public_configure_refused set) ▸ at_
    | true =>
      obtain ⟨ran, made, -⟩ := iface_configure_accepted_readback bounds owed set
      obtain ⟨rooms, holds⟩ := configured (before := before.ifaceState.stack) (given := ⟨v4, n4, v6, n6, routing⟩) bounds owed at_.rooms
        ((List.length_take_le ..).trans fits.1) ran
      rw [same]
      exact ⟨rooms, fun _ => by
        change Holds4 mid.cx.addressing mid.stack.ip
        rw [show mid.cx.addressing = _ from congrArg (·.cx.addressing) made]; exact holds⟩
  case setRoutes next ran =>
    refine ⟨at_.rooms.kept (congrArg (·.2.1.1) left.1), fun applied => ?_⟩
    change next.changed = false at applied
    rcases StackEffect.iface_set_routes_made ran with ⟨-, same⟩ | ⟨-, _, _, _, _, _, _, -, -, same⟩
    · change Holds4 next.cx.addressing next.stack.ip
      rw [same] at applied ⊢; exact at_.holds applied
    · rw [same] at applied; cases applied
  all_goals
    refine ⟨at_.rooms.kept (congrArg (·.2.1.1) left.1), fun applied => ?_⟩
    have holds := at_.holds
    first
      | (rw [context]; exact (holds applied).kept (congrArg (·.2.1.1) left.1))
      | (rw [context]; exact (holds ((congrArg (·.changed) (StackEffect.poll_at_keeps_iface ‹_›)).symm.trans applied)).kept (congrArg (·.2.1.1) left.1))
      | (rw [context]; exact (holds ((congrArg (·.changed) (StackEffect.poll_delay_keeps_iface ‹_›)).symm.trans applied)).kept (congrArg (·.2.1.1) left.1))

#print axioms GivenInForce.start
#print axioms GivenInForce.step

end StackAccept
