import RouterProofs.Effect.Places.Config
import LinkLayer.Effect.Lengths
import LinkLayer.Effect.NdNew
import LinkLayer.Effect.New
import LinkLayer.Effect.Nd.Source
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend

/-! # Router `RouterLink` link construction and length helpers

Instantiates the generic `Link` memory effect lemmas (`neighbours_len`,
`nd::Nd::new`, and `Link::new`) on the router's `RouterLink` arenas. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- Link state parameterized by `RouterLink`. -/
abbrev PlacesLink := Places.PLink

/-- Link arenas parameterized by `RouterLink`. -/
abbrev PlacesArenas :=
  memory.Arenas memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
    (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
    (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)

/-- `RouterLink::IS_ROUTER` is `true`. -/
theorem places_is_router : Places.placesMem.IS_ROUTER = ok true := by
  simp only [memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.IS_ROUTER]

/-- On `RouterLink`, `Link::neighbours_len` always returns `8`. -/
theorem places_neighbours_len_eq (s : PlacesLink) :
    Link.neighbours_len Places.placesMem s = ok 8#usize := by
  rw [LinkEffect.neighbours_len_of Places.placesMem (LinkLayerState.array_as_ref_eq _)]
  exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property]))

/-- `nd::Nd::new` on `RouterLink` arenas always succeeds with IPv6 enabled. -/
theorem nd_new_places_ok (arenas : PlacesArenas) (sources : Sources) (mtu : U32) :
    ∃ state, nd.Nd.new Places.placesMem sources.nd sources.dad arenas.own arenas.neighbours6
      arenas.routers6 arenas.destinations6 mtu = ok state := by
  obtain ⟨random, into, randOk⟩ := LinkEffect.Nd.into_stream_spec sources.nd
  obtain ⟨reachable, next, sample, _⟩ := LinkEffect.Nd.sample_from_spec random nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) randOk
  obtain ⟨nonce, dad, _⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
  obtain ⟨own, ownFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN
      (LinkLayerState.own_clone_eq _))
  obtain ⟨cache, cacheFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (LinkLayerState.nb6_clone_eq _))
  obtain ⟨routers, routersFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
      nd.NO_ROUTER6 (LinkLayerState.router6_clone_eq _))
  obtain ⟨dests, destsFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice
      nd.NO_DEST6 (LinkLayerState.dest6_clone_eq _))
  exact ⟨_, LinkEffect.nd_new_of_run Places.placesMem _ _ _ _ _ _ _
    { own := LinkLayerState.arrayMutBack arenas.own own, own_len := 0#usize
      cache := LinkLayerState.arrayMutBack arenas.neighbours6 cache
      routers := LinkLayerState.arrayMutBack arenas.routers6 routers
      base_reachable_ms := nd.REACHABLE_TIME_MS, reachable_ms := reachable
      retrans_ms := nd.RETRANS_TIMER_MS, cur_hop_limit := 0#u8, link_mtu := mtu
      dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS, solicitations := 0#u8
      solicit_at := core.num.U64.MAX, random := next, nonces := nonce, generation := 0#u64
      router_told := 0#u128, router_next := 0#usize
      dests := LinkLayerState.arrayMutBack arenas.destinations6 dests
      enabled := .Yes, enabled_at := 0#u64, rs_delay := 0#u64
      last_rs := .Never, ns_unheld := unheld.Unheld.NONE, dest_next := 0#usize }
    (w := ⟨random, reachable, next, nonce,
      arenas.own.to_slice, own, LinkLayerState.arrayMutBack arenas.own,
      arenas.neighbours6.to_slice, cache, LinkLayerState.arrayMutBack arenas.neighbours6,
      arenas.routers6.to_slice, routers, LinkLayerState.arrayMutBack arenas.routers6,
      arenas.destinations6.to_slice, dests, LinkLayerState.arrayMutBack arenas.destinations6,
      true⟩)
    ⟨into, sample, dad, LinkLayerState.array_as_mut_eq arenas.own, ownFill,
      LinkLayerState.array_as_mut_eq arenas.neighbours6, cacheFill,
      LinkLayerState.array_as_mut_eq arenas.routers6, routersFill,
      LinkLayerState.array_as_mut_eq arenas.destinations6, destsFill,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, places_is_router⟩⟩

/-- `Link::new` on `RouterLink` arenas with `places::CONFIG` always returns. -/
theorem link_new_places_ok (arenas : PlacesArenas) (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (mtu : U32) :
    ∃ made, Link.new Places.placesMem Places.routerConfig arenas medium address sources mtu = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧ LinkEffect.isInvalidEthAddress medium address = false) := by
  have hhold : 0 < Places.routerConfig.unreachable_ms.val := by
    simp [Places.routerConfig]
  have hfit := Places.places_arenas_fit arenas
  by_cases hrange : 68 ≤ mtu.val ∧ mtu.val ≤ 65535
  swap
  · exact ⟨none, LinkEffect.link_new_of_run Places.placesMem Places.routerConfig arenas medium address
      sources mtu none (.mtuOutOfRange Places.router_layout_ok hfit hhold (by omega)), by simp; omega⟩
  cases hvalid : LinkEffect.isInvalidEthAddress medium address with
  | true =>
    exact ⟨none, LinkEffect.link_new_of_run Places.placesMem Places.routerConfig arenas medium address
      sources mtu none (.badAddress Places.router_layout_ok hfit hhold hrange.1 hrange.2 hvalid), by simp⟩
  | false =>
    obtain ⟨nd, hnd⟩ := nd_new_places_ok arenas sources mtu
    obtain ⟨neighbours, hfillNb, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR
        (LinkLayerState.nb_clone_eq _))
    obtain ⟨up, hfillUp, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP
        (LinkLayerState.up_clone_eq _))
    let link := LinkEffect.newLink arenas medium address mtu nd
      (LinkLayerState.arrayMutBack arenas.neighbours neighbours)
      (LinkLayerState.arrayMutBack arenas.owed_up up)
      Places.routerConfig.addresses Places.routerConfig.upward_notices
      Places.routerConfig.unreachable_ms
    exact ⟨some link, LinkEffect.link_new_of_run Places.placesMem Places.routerConfig arenas medium
      address sources mtu (some link) (.created
        (nbSlice := arenas.neighbours.to_slice) (nbBack := LinkLayerState.arrayMutBack arenas.neighbours)
        (upSlice := arenas.owed_up.to_slice) (upBack := LinkLayerState.arrayMutBack arenas.owed_up)
        Places.router_layout_ok hfit hhold hrange.1 hrange.2 hvalid hnd
        (LinkLayerState.array_as_mut_eq arenas.neighbours) hfillNb
        (LinkLayerState.array_as_mut_eq arenas.owed_up) hfillUp (by constructor <;> rfl)),
      by simp [hrange]⟩

end RouterProofs.Effect.Interface
