import RouterProofs.Top.GluePlacesDisc
import LinkLayer.Effect.Discovery.ExpireAnycastOwed

/-! # Router Solicitations accepted by the port's IPv6 packet reader -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open RouterProofs.Effect.Places (placesMem PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv places_is_router)
open LinkLayerState

set_option autoImplicit false

namespace RouterProofs.Solicitation

/-- The public discovery call takes a decoded solicitation on a listening
address or the all-routers group. The comparison starts after any timers
due at arrival. Expiring queued advertisements cannot change that cache.
No assumption on the number of spare places is needed. -/
theorem on_port {s timed : PLink} {now : U64} (from_ : Std.Array U8 6#usize)
    {packet : Slice U8} {env : ndwire.Envelope} {read : ndwire.Read}
    (inv : PlacesLinkInv s)
    (enabled : Link.ipv6_disabled placesMem s = ok false)
    (ip : ndwire.envelope packet = ok (some env))
    (tick : (if now ≥ s.due then discovery.Link.timers placesMem s now else ok s) = ok timed)
    (kind : Slice.index_usize packet env.start = ok fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION)
    (target : nd.Nd.listens placesMem timed.nd env.destination = ok true ∨ env.destination = nd.ALL_ROUTERS)
    (remote : env.source ≠ 1#u128) (unicast : nd.is_multicast env.source = ok false)
    (decoded : ∀ own, nd.Nd.owned placesMem timed.nd = ok own →
      ndwire.read_as packet env {
        role := .Router, max_mtu := timed.device_mtu, own,
        dests := timed.nd.dests.to_slice, cache := timed.nd.cache.to_slice, routers := timed.nd.routers.to_slice } =
          ok (some read))
    (rs : read.header = .RouterSolicitation) :
    ∃ after, discovery.Link.discovery placesMem s now from_ packet = ok (true, after) ∧
      PlacesLinkInv after ∧ after.now = s.now ∧
      ∃ before : PLink, before.nd.cache = timed.nd.cache ∧ Learned before env.source read.slla after := by
  obtain ⟨taken, after, called, kept, clock⟩ := Top.places_discovery_ok_inv_now s now from_ packet inv
  have run := called
  unfold discovery.Link.discovery at run
  rw [places_is_router] at run
  simp only [enabled, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ip, tick] at run
  have group : (if env.destination = nd.ALL_ROUTERS then do
      let k ← Slice.index_usize packet env.start
      match k with
      | 133#uscalar => ok true
      | 135#uscalar => ok true
      | 136#uscalar => ok true
      | _ => ok false
    else ok false) = ok (decide (env.destination = nd.ALL_ROUTERS)) := by
    split <;> rename_i eq
    · rw [kind, Std.bind_ok]; simp only [eq, decide_true]; unfold fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION; rfl
    · simp [eq]
  erw [group] at run
  rw [Std.bind_ok, Library.bind_ok_pair] at run
  obtain ⟨heard, listens, run⟩ := Library.bind_ok_inv run
  have addressed : (heard || decide (env.destination = nd.ALL_ROUTERS)) = true := by
    rcases target with yes | groupAddr
    · rw [← Library.ok_inj (yes.symm.trans listens)]; rfl
    · simp [groupAddr]
  simp only [unicast, Std.bind_ok, addressed, not_true_eq_false, decide_false, remote,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨own, owned, run⟩ := Library.bind_ok_inv run
  simp only [array_as_ref_eq, Std.bind_ok, decoded own owned, rs] at run
  obtain ⟨before, expired, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, learnedCall, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  refine ⟨_, called, kept, clock, before, ?_, learned learnedCall⟩
  split at expired
  · exact (LinkEffect.expire_anycast_owed_keeps_parts placesMem expired).nd_cache
  · rw [← Library.ok_inj expired]

end RouterProofs.Solicitation
