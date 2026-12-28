import RouterProofs.Top.BridgePollExtra
import RouterProofs.Top.BridgeInvSimple
import RouterProofs.Top.BridgePlacesLink
import RouterProofs.Top.BridgePlacesNd6Core

/-! # Non-poll, non-send base invariant preservation glue

Discharges `Top.NonPollBasePreserves` from `Top/BridgeInvSimple`,
`Effect.Interface.at_mut_ok`, `Effect.Router.release_eq_free_read`,
`Top/BridgePlacesLink`, and `Top/BridgePlacesNd6Core`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-- `Link::call` preserves `PlacesLinkInv` on router `Places` across every `LinkCall` variant. -/
theorem places_call_inv (now : U64) (l : Effect.Interface.PlacesLink)
    (call : fictionet_interface_packets.LinkCall) (ans : fictionet_interface_packets.LinkAnswer)
    (l' : Effect.Interface.PlacesLink)
    (hinv : PlacesLinkInv l)
    (hrun : fictionet_layer_link.Link.call Effect.Places.placesMem l now call = ok (ans, l')) :
    PlacesLinkInv l' := by
  have hadv : PlacesLinkInv (LinkEffect.advancedLink l now) := by
    unfold LinkEffect.advancedLink
    exact { hinv with device_mtu_min := hinv.device_mtu_min }
  cases call with
  | Address4 r =>
    exact (places_call_address_inv hinv (Or.inl ⟨r, rfl⟩) hrun).1
  | Address r =>
    exact (places_call_address_inv hinv (Or.inr ⟨r, rfl⟩) hrun).1
  | Confirm _ =>
    unfold fictionet_layer_link.Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨_, hconf, hok⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    unfold fictionet_layer_link.discovery.Link.confirm6 at hconf
    obtain ⟨_, _, hconf⟩ := Library.bind_ok_inv hconf
    split at hconf
    · obtain rfl := Library.ok_inj hconf
      exact hadv
    · obtain ⟨_, _, hconf⟩ := Library.bind_ok_inv hconf
      obtain ⟨⟨_, _⟩, _, hconf⟩ := Library.bind_ok_inv hconf
      simp only [Std.uncurry_apply_pair] at hconf
      exact (places_apply6_inv hadv hconf).1
  | Report _ =>
    unfold fictionet_layer_link.Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
      exact hadv
    | some _ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
      exact hadv
  | Parameters =>
    unfold fictionet_layer_link.Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
    exact hadv

/-- Discharges all ten fields of `Top.NonPollBasePreserves`. -/
theorem nonPollBasePreserves {D R Ports Routes Slots : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (Port (Recorded D)))
    (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots)
    (rule : rules.Rule R)
    (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn) :
    NonPollBasePreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule where
  made_new hmade := by
    have hr := made_new_rinv hPorts hRoutes hSlots (places_call_inv 0#u64) hmade
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  at_mut_val sl p _ at_back hok next := by
    obtain ⟨_, _, hok0, _, hrest0⟩ := Effect.Interface.at_mut_ok sl p
    rw [(Library.ok_pair_inj (hok.symm.trans hok0)).2]
    have h := (hrest0 next).2.1
    cases hget : sl.val[p.val]? with
    | none => rw [hget] at h; exact h
    | some port =>
      rw [hget] at h
      dsimp only [Option.map] at h ⊢
      rcases port with ⟨_ | u⟩ <;> exact h
  release_eq_free_read s :=
    Effect.Router.release_eq_free_read portRoom routeRoom slotRoom rule (recording driver) s
  set_port h hmade hc := by
    have hr := set_port_rinv hPorts hRoutes hSlots (places_call_inv 0#u64)
      (RStateInv.ofBase (routesIn := routesIn) h) hmade
      (ok_of_counted (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule _ _ _ _)
        (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  set_ip_addrs h hc := by
    have hr := set_ip_addrs_rinv hPorts hRoutes hSlots places_call_inv
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule _ _ _ _)
        (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  set_routes h hc := by
    obtain ⟨hr, hcases⟩ := set_routes_rinv hPorts hRoutes hSlots
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule _ _ _)
        (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hcases⟩
  set_rule h hc := by
    have hr := set_rule_rinv hPorts hSlots
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule _ _ _)
        (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  receive h hc := by
    have hr := receive_rinv hPorts hRoutes hSlots
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase
        portRoom routeRoom slotRoom rule _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  no_room h hc := by
    have hr := no_room_rinv hPorts hRoutes hSlots
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩
  transmit h _ hc := by
    have hr := transmit_rinv hPorts hRoutes hSlots
      (RStateInv.ofBase (routesIn := routesIn) h)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hr.routes_len⟩

end RouterProofs.Top
