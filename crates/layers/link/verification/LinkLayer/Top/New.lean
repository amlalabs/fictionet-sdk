import LinkLayer.Inv.State.NewTick.Construction

/-! # When `Link::new` makes a link

On arrays of the default sizes `Link::new` always answers, and makes a link
exactly at a link MTU of 68 to 65535 octets with a hardware address a station
may have. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-- `nd::Nd::new` on arrays always answers. -/
theorem nd_new_answers (arenas : ArrayArenas) (sources : Sources) (mtu : U32) :
    ∃ state, nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
      arenas.destinations6 mtu = ok state := by
  obtain ⟨random, into, randOk⟩ := LinkEffect.Nd.into_stream_spec sources.nd
  obtain ⟨reachable, next, sample, _⟩ := LinkEffect.Nd.sample_from_spec random nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) randOk
  obtain ⟨nonce, dad, _⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
  obtain ⟨own, ownFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
  obtain ⟨cache, cacheFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
  obtain ⟨routers, routersFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
      nd.NO_ROUTER6 (router6_clone_eq _))
  obtain ⟨dests, destsFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice
      nd.NO_DEST6 (dest6_clone_eq _))
  exact ⟨_, LinkEffect.nd_new_of_run _ _ _ _ _ _ _ _
    { own := arrayMutBack arenas.own own, own_len := 0#usize, cache := arrayMutBack arenas.neighbours6 cache
      routers := arrayMutBack arenas.routers6 routers, base_reachable_ms := nd.REACHABLE_TIME_MS
      reachable_ms := reachable, retrans_ms := nd.RETRANS_TIMER_MS, cur_hop_limit := 0#u8, link_mtu := mtu
      dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS, solicitations := 0#u8, solicit_at := core.num.U64.MAX
      random := next, nonces := nonce, generation := 0#u64, router_told := 0#u128, router_next := 0#usize
      dests := arrayMutBack arenas.destinations6 dests, enabled := .No, enabled_at := 0#u64, rs_delay := 0#u64
      last_rs := .Never, ns_unheld := unheld.Unheld.NONE, dest_next := 0#usize }
    (w := ⟨random, reachable, next, nonce, arenas.own.to_slice, own, arrayMutBack arenas.own,
      arenas.neighbours6.to_slice, cache, arrayMutBack arenas.neighbours6, arenas.routers6.to_slice, routers,
      arrayMutBack arenas.routers6, arenas.destinations6.to_slice, dests, arrayMutBack arenas.destinations6,
      false⟩)
    ⟨into, sample, dad, rfl, ownFill, rfl, cacheFill, rfl, routersFill, rfl, destsFill, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mem_is_router⟩⟩

private def defaultLayout : memory.Layout :=
  ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩

private theorem owed_places : memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
  have places : core.num.Usize.saturating_add
      (core.num.Usize.saturating_add 16#usize 8#usize) 8#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have large : 32 ≤ Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    omega
  simp only [memory.owed_up_places, lift, Std.bind_ok, places]

private theorem default_layout : memory.layout memory.Config.DEFAULT = ok defaultLayout := by
  simp only [memory.layout, memory.Config.DEFAULT, ADDRESSES, NEIGHBOURS, nd.ADDRESSES6, nd.NEIGHBOURS6,
    nd.ROUTERS6, nd.DESTS6, OWED, OWED_UP, memory.at_least_one, memory.at_least_two, ↓reduceIte,
    show (8#usize : Usize) ≠ 0#usize by decide, show ¬ (2#usize : Usize) < 2#usize by decide,
    Std.bind_ok, owed_places, defaultLayout]

private theorem arrays_fit (arenas : ArrayArenas) : memory.Arenas.fit Mem arenas defaultLayout = ok true := by
  have length {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.len = n := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, a.property]
  simp only [memory.Arenas.fit, array_as_ref_eq, Std.bind_ok, length, defaultLayout, owed_places]
  simp

/-- `Link::new` on arrays of the default sizes always answers, and makes a link exactly at an MTU of 68 to
65535 octets with a hardware address a station may have. -/
theorem link_new_answers (arenas : ArrayArenas) (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (mtu : U32) :
    ∃ made, Link.new Mem memory.Config.DEFAULT arenas medium address sources mtu = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧ LinkEffect.isInvalidEthAddress medium address = false) := by
  have hold : 0 < memory.Config.DEFAULT.unreachable_ms.val := by
    simp [memory.Config.DEFAULT, UNREACHABLE_DEFAULT_MS]
  have fit := arrays_fit arenas
  by_cases range : 68 ≤ mtu.val ∧ mtu.val ≤ 65535
  swap
  · exact ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _
      (.mtuOutOfRange default_layout fit hold (by omega)), by simp; omega⟩
  cases valid : LinkEffect.isInvalidEthAddress medium address with
  | true =>
    exact ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _
      (.badAddress default_layout fit hold range.1 range.2 valid), by simp⟩
  | false =>
    obtain ⟨nd, madeNd⟩ := nd_new_answers arenas sources mtu
    obtain ⟨neighbours, fillNeighbours, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR
        (nb_clone_eq _))
    obtain ⟨up, fillUp, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
    let link := LinkEffect.newLink arenas medium address mtu nd (arrayMutBack arenas.neighbours neighbours)
      (arrayMutBack arenas.owed_up up) memory.Config.DEFAULT.addresses memory.Config.DEFAULT.upward_notices
      memory.Config.DEFAULT.unreachable_ms
    exact ⟨some link, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.created
      (nbSlice := arenas.neighbours.to_slice) (nbBack := arrayMutBack arenas.neighbours)
      (upSlice := arenas.owed_up.to_slice) (upBack := arrayMutBack arenas.owed_up)
      default_layout fit hold range.1 range.2 valid madeNd rfl fillNeighbours rfl fillUp (by constructor <;> rfl)),
      by simp [range]⟩

end LinkLayerState
