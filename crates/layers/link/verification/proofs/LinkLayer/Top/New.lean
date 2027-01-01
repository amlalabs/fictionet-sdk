import CodecMeaning
import LinkLayer.Inv.State.NewTick.Construction

/-! # When `Link::new` makes a link

On memory that fits its configuration `Link::new` always answers, and makes a
link exactly at a link MTU of 68 to 65535 octets with a hardware address a
station may have. Memory with too few IPv6 places is refused. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `nd::Nd::new` on arrays always answers. -/
theorem nd_new_answers (arenas : lm.Arenas) (sources : Sources) (mtu : U32) :
    ∃ state, nd.Nd.new lm.mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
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
    { own := arrayMutBack arenas.own own, own_len := 0#usize, cache := arenas.neighbours6.back cache
      routers := arrayMutBack arenas.routers6 routers, base_reachable_ms := nd.REACHABLE_TIME_MS
      reachable_ms := reachable, retrans_ms := nd.RETRANS_TIMER_MS, cur_hop_limit := 0#u8, link_mtu := mtu
      dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS, solicitations := 0#u8, solicit_at := core.num.U64.MAX
      random := next, nonces := nonce, generation := 0#u64, router_told := 0#u128, router_next := 0#usize
      dests := arrayMutBack arenas.destinations6 dests, enabled := .No, enabled_at := 0#u64, rs_delay := 0#u64
      last_rs := .Never, ns_unheld := unheld.Unheld.NONE, dest_next := 0#usize }
    (w := ⟨random, reachable, next, nonce, arenas.own.to_slice, own, arrayMutBack arenas.own,
      arenas.neighbours6.to_slice, cache, arenas.neighbours6.back, arenas.routers6.to_slice, routers,
      arrayMutBack arenas.routers6, arenas.destinations6.to_slice, dests, arrayMutBack arenas.destinations6,
      false⟩)
    ⟨into, sample, dad, rfl, ownFill, mem_cache_mut _, cacheFill, rfl, routersFill, rfl, destsFill, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mem_is_router⟩⟩

/-- Every configuration has a layout. -/
theorem layout_answers (config : memory.Config) : ∃ layout, memory.layout config = ok layout := by
  unfold memory.layout memory.at_least_one memory.at_least_two memory.at_least_one_beside memory.owed_up_places
  simp only [lift, Std.bind_ok]
  repeat' first | split | simp only [Std.bind_ok]
  all_goals exact ⟨_, rfl⟩

/-- Whether memory fits a layout is always answered. -/
theorem fit_answers (arenas : lm.Arenas) (layout : memory.Layout) :
    ∃ fits, memory.Arenas.fit lm.mem arenas layout = ok fits := by
  unfold memory.Arenas.fit
  simp only [link_places, lift, Std.bind_ok]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- Memory with no IPv6 place beside those of the default routers is refused, whatever is configured. -/
theorem link_new_refuses (config : memory.Config) (arenas : lm.Arenas) (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (mtu : U32) (few : arenas.neighbours6.val.length ≤ nd.ROUTERS6.val) :
    Link.new lm.mem config arenas medium address sources mtu = ok none := by
  obtain ⟨layout, laid⟩ := layout_answers config
  obtain ⟨fits, ran⟩ := fit_answers arenas layout
  cases fits with
  | true =>
    rw [LinkEffect.routers6_eq] at few
    exact absurd (places_of_fit laid ran).2.1 (Nat.not_lt.mpr few)
  | false => exact LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.unfit laid ran)

/-- The default configuration with as many neighbours as the memory has places fits, when there is an IPv6 place
beside those of the default routers and a place for each notice. -/
theorem host_fits {neighbours neighbours6 : Usize} (arenas : lm.Arenas)
    (rows : neighbours.val = arenas.neighbours.val.length) (some4 : 0 < neighbours.val)
    (cache : neighbours6.val = arenas.neighbours6.val.length) (some6 : nd.ROUTERS6.val < neighbours6.val)
    (room : neighbours.val + neighbours6.val + memory.Config.DEFAULT.upward_notices.val ≤ arenas.owed_up.val.length) :
    ∃ layout, memory.layout { memory.Config.DEFAULT with neighbours, neighbours6 } = ok layout ∧
      memory.Arenas.fit lm.mem arenas layout = ok true := by
  simp only [LinkEffect.default_config_eq, LinkEffect.owed_up_eq] at room
  rw [LinkEffect.routers6_eq] at some6
  have most := _root_.Link.Calls.LinkMemory.up_length_le arenas.owed_up
  have one : memory.at_least_one neighbours = ok neighbours := ite_eq_right (by scalar_tac)
  have beside : memory.at_least_one_beside neighbours6 2#usize = ok neighbours6 := by
    unfold memory.at_least_one_beside
    have three := core.num.Usize.saturating_add_val_eq 2#usize 1#usize
    simp only [lift, Std.bind_ok]
    exact ite_eq_right (by scalar_tac)
  obtain ⟨owed, owedRun, owedVal⟩ : ∃ owed, memory.owed_up_places 16#usize neighbours neighbours6 = ok owed ∧
      owed.val ≤ arenas.owed_up.val.length := by
    unfold memory.owed_up_places
    simp only [lift, Std.bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Library.usize_sat_add_val, Library.usize_sat_add_val]
    scalar_tac
  refine ⟨⟨4#usize, neighbours, 4#usize, neighbours6, 2#usize, 8#usize, 8#usize, 16#usize, owed⟩, ?_, ?_⟩
  · simp only [memory.layout, LinkEffect.default_config_eq, LinkEffect.owed_up_eq, LinkEffect.routers6_eq,
      LinkEffect.addresses6_eq, LinkEffect.dests6_eq, LinkEffect.owed_eq, LinkEffect.addresses_eq, one, owedRun,
      Std.bind_ok, show memory.at_least_two 2#usize = ok 2#usize from rfl, beside,
      show memory.at_least_one 8#usize = ok 8#usize from rfl]
  · have length {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.len = n :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, a.property])
    obtain ⟨failures, sum, failuresVal⟩ := CodecMeaning.checked_add_ok arenas.neighbours.to_slice.len arenas.neighbours6.to_slice.len
      (by simp only [nb_slice_len, cache_slice_len]; omega)
    obtain ⟨needed, total, neededVal⟩ := CodecMeaning.checked_add_ok failures 16#usize
      (by simp only [nb_slice_len, cache_slice_len] at failuresVal; scalar_tac)
    simp only [nb_slice_len, cache_slice_len] at failuresVal
    unfold memory.Arenas.fit
    simp only [link_places, lift, Std.bind_ok, length, sum, total]
    rw [ite_eq_right (by decide), ite_eq_right (by scalar_tac), ite_eq_right (by decide), ite_eq_right (by scalar_tac),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [ok.injEq, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> scalar_tac

/-- `Link::new` on memory that fits always answers, and makes a link exactly at an MTU of 68 to 65535 octets with a
hardware address a station may have. -/
theorem link_new_answers {config : memory.Config} {arenas : lm.Arenas} {layout : memory.Layout}
    (laid : memory.layout config = ok layout) (fit : memory.Arenas.fit lm.mem arenas layout = ok true)
    (hold : 0 < config.unreachable_ms.val) (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) :
    ∃ made, Link.new lm.mem config arenas medium address sources mtu = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧ LinkEffect.isInvalidEthAddress medium address = false) := by
  by_cases range : 68 ≤ mtu.val ∧ mtu.val ≤ 65535
  swap
  · exact ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _
      (.mtuOutOfRange laid fit hold (by omega)), by simp; omega⟩
  cases valid : LinkEffect.isInvalidEthAddress medium address with
  | true =>
    exact ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _
      (.badAddress laid fit hold range.1 range.2 valid), by simp⟩
  | false =>
    obtain ⟨nd, madeNd⟩ := nd_new_answers arenas sources mtu
    obtain ⟨neighbours, fillNeighbours, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR
        (nb_clone_eq _))
    obtain ⟨up, fillUp, _, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
    let link := LinkEffect.newLink arenas medium address mtu nd (arenas.neighbours.back neighbours)
      (arenas.owed_up.back up) config.addresses config.upward_notices config.unreachable_ms
    exact ⟨some link, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.created
      (nbSlice := arenas.neighbours.to_slice) (nbBack := arenas.neighbours.back)
      (upSlice := arenas.owed_up.to_slice) (upBack := arenas.owed_up.back)
      laid fit hold range.1 range.2 valid madeNd (mem_nb_mut _) fillNeighbours (mem_owed_up_mut _) fillUp (by constructor <;> rfl)),
      by simp [range]⟩

/-- `Link::new` at the default sizes, with as many neighbours as the memory has places, always answers. It makes a link
exactly on memory with a place for an IPv4 neighbour, more places for IPv6 neighbours than for default routers and a
place for each notice, at an MTU of 68 to 65535 octets and with a hardware address a station may have. -/
theorem link_new_for_host (arenas : lm.Arenas) {neighbours neighbours6 : Usize}
    (rows : neighbours.val = arenas.neighbours.val.length) (cache : neighbours6.val = arenas.neighbours6.val.length)
    (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) :
    ∃ made, Link.new lm.mem { memory.Config.DEFAULT with neighbours, neighbours6 } arenas medium address sources mtu = ok made ∧
      (made.isSome ↔ (0 < arenas.neighbours.val.length ∧ nd.ROUTERS6.val < arenas.neighbours6.val.length ∧
          arenas.neighbours.val.length + arenas.neighbours6.val.length + memory.Config.DEFAULT.upward_notices.val ≤
            arenas.owed_up.val.length) ∧
        68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧ LinkEffect.isInvalidEthAddress medium address = false) := by
  obtain ⟨layout, laid⟩ := layout_answers { memory.Config.DEFAULT with neighbours, neighbours6 }
  obtain ⟨fits, ran⟩ := fit_answers arenas layout
  cases fits with
  | true =>
    have room := places_of_fit laid ran
    simpa only [LinkEffect.routers6_eq, show (2#usize : Usize).val = 2 from rfl, room, and_self, true_and] using
      link_new_answers laid ran (by simp [LinkEffect.default_config_eq, LinkEffect.unreachable_default_ms_eq])
        medium address sources mtu
  | false =>
    refine ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.unfit laid ran), by simp, fun ⟨⟨some4, some6, room⟩, _⟩ => ?_⟩
    obtain ⟨_, laid', fit⟩ := host_fits arenas rows (rows ▸ some4) cache (cache ▸ some6) (by rw [rows, cache]; exact room)
    obtain rfl := Library.ok_inj (laid.symm.trans laid')
    exact Bool.noConfusion (Library.ok_inj (ran.symm.trans fit))

end LinkLayerState
