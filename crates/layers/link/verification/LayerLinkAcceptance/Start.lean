import LinkLayer.Inv.State.Memory
import LinkLayer.Effect.New
import LinkLayer.Effect.Constants
import LinkLayer.Effect.NdNew
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Top.Nd.Bridge

/-! # The link `Link::new` builds at the default configuration

`link_starts_net_default` runs the constructor on Ethernet with the arrays of `memory::Arrays`.
`Started` is what a test reads of the link it builds. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState (Mem)

namespace LinkLayerAcceptance

/-- Default arenas sized for `memory.Config.DEFAULT` (`4, 8, 4, 8, 2, 8, 8`). -/
def defaultArenas : LinkLayerState.ArrayArenas where
  addresses := Std.Array.repeat 4#usize 0#u32
  broadcasts := Std.Array.repeat 4#usize 0#u32
  neighbours := Std.Array.repeat 8#usize NO_NEIGHBOUR
  own := Std.Array.repeat 4#usize nd.NO_OWN
  neighbours6 := Std.Array.repeat 8#usize nd.NO_NEIGHBOUR6
  routers6 := Std.Array.repeat 2#usize nd.NO_ROUTER6
  destinations6 := Std.Array.repeat 8#usize nd.NO_DEST6
  owed := Std.Array.repeat 8#usize NOTHING_OWED
  owed_up := Std.Array.repeat 32#usize NOTHING_UP

/-- Station X's Ethernet address (`02:00:00:00:00:01`). -/
def defaultMac : Std.Array U8 6#usize :=
  Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

/-- An ND source of 32 zero octets. -/
def defaultSource : fictionet_core.entropy.NdSource := ⟨Std.Array.repeat 32#usize 0#u8⟩

/-- Separate ND and DAD entropy sources for `Link.new`. -/
def defaultSources : Sources := ⟨defaultSource, ⟨Std.Array.repeat 32#usize 0#u8⟩⟩

/-- Check B2 witness: `Link.new` accepts `memory.Config.DEFAULT` on Ethernet
with default arenas and an individual MAC (closed configuration, proved on the
foundations). -/
theorem link_starts_net_default :
    ∃ s₀, Link.new Mem memory.Config.DEFAULT defaultArenas .Ethernet defaultMac defaultSources MTU =
      ok (some s₀) := by
  unfold Link.new
  have hplace16 : memory.owed_up_places OWED_UP 8#usize 8#usize = ok 32#usize := by
    unfold memory.owed_up_places
    rw [LinkEffect.owed_up_eq]
    simp only [lift, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq,
      UScalar.max_USize_eq]
    have hb : 32 < Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    omega
  have hlay : memory.layout memory.Config.DEFAULT =
      ok ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ := by
    unfold memory.layout memory.at_least_one memory.at_least_two memory.Config.DEFAULT
    simp only [LinkEffect.addresses_eq, LinkEffect.neighbours_eq, LinkEffect.addresses6_eq, LinkEffect.neighbours6_eq, LinkEffect.routers6_eq, LinkEffect.dests6_eq, LinkEffect.owed_eq,
      show ¬ (8#usize = 0#usize) by decide, show ¬ (2#usize < 2#usize) by decide,
      ↓reduceIte, Std.bind_ok, hplace16]
    simp [LinkEffect.owed_up_eq]
  have hfit : memory.Arenas.fit Mem defaultArenas
      ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩ = ok true := by
    unfold memory.Arenas.fit defaultArenas
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    have hl : ∀ {α : Type} (n : Usize) (v : α), Slice.len (Std.Array.repeat n v).to_slice = n := by
      intro α n v
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Std.Array.to_slice, Std.Array.repeat]
    rw [hl, hl, hl, hl, hl, hl, hl, hl]
    have hplace_fit : memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
      simpa [LinkEffect.owed_up_eq] using hplace16
    rw [hplace_fit, Std.bind_ok]
    simp only [show ¬ (4#usize < 4#usize) by decide, show ¬ (8#usize < 8#usize) by decide,
      show ¬ (2#usize < 2#usize) by decide, show (32#usize ≥ 32#usize) by decide,
      ↓reduceIte, decide_false, Bool.or_self, Bool.false_eq_true, decide_true, Bool.and_self]
  rw [hlay, Std.bind_ok, hfit, Std.bind_ok, LinkEffect.min_device_mtu_eq,
    LinkEffect.max_device_mtu_eq, Std.bind_ok]
  simp only [LinkEffect.default_config_eq, LinkEffect.unreachable_default_ms_eq, MTU,
    show ¬ (3000#u64 = 0#u64) by decide, show ¬ (1500#u32 < 68#u32) by decide,
    show ¬ (1500#u32 > 65535#u32) by decide,
    not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [LinkEffect.station_allowed_spec, Std.bind_ok,
    show LinkEffect.isInvalidEthAddress .Ethernet defaultMac = false by decide]
  simp only [Bool.not_false, ↓reduceIte]
  obtain ⟨r0, hinto, hr0⟩ := LinkEffect.Nd.into_stream_spec defaultSources.nd
  obtain ⟨nonces, hnonces, -⟩ := LinkEffect.Nd.dad_into_stream_spec defaultSources.dad
  obtain ⟨rm, st', hsam, -⟩ := LinkEffect.Nd.sample_from_spec r0 nd.REACHABLE_TIME_MS
    (by simp [LinkEffect.reachable_time_ms_eq, U32.max, U32.numBits, UScalarTy.numBits]) hr0
  obtain ⟨o1, ho1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone defaultArenas.own.to_slice nd.NO_OWN
      (LinkLayerState.own_clone_eq _))
  obtain ⟨c1, hc1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone defaultArenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (LinkLayerState.nb6_clone_eq _))
  obtain ⟨r1, hr1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone defaultArenas.routers6.to_slice
      nd.NO_ROUTER6 (LinkLayerState.router6_clone_eq _))
  obtain ⟨ds1, hds1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone defaultArenas.destinations6.to_slice
      nd.NO_DEST6 (LinkLayerState.dest6_clone_eq _))
  obtain ⟨nb1, hnb1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone defaultArenas.neighbours.to_slice
      NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _))
  obtain ⟨up1, hup1, -⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone defaultArenas.owed_up.to_slice
      NOTHING_UP (LinkLayerState.up_clone_eq _))
  let nd₀ : LinkLayerState.ArrayNd :=
    { own := LinkLayerState.arrayMutBack defaultArenas.own o1
      own_len := 0#usize
      cache := LinkLayerState.arrayMutBack defaultArenas.neighbours6 c1
      routers := LinkLayerState.arrayMutBack defaultArenas.routers6 r1
      base_reachable_ms := nd.REACHABLE_TIME_MS
      reachable_ms := rm
      retrans_ms := nd.RETRANS_TIMER_MS
      cur_hop_limit := 0#u8
      link_mtu := nd.MAX_ETHERNET_MTU
      dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
      solicitations := 0#u8
      solicit_at := core.num.U64.MAX
      random := st'
      nonces := nonces
      generation := 0#u64
      router_told := 0#u128
      router_next := 0#usize
      dests := LinkLayerState.arrayMutBack defaultArenas.destinations6 ds1
      enabled := .No
      enabled_at := 0#u64
      rs_delay := 0#u64
      last_rs := .Never
      ns_unheld := unheld.Unheld.NONE
      dest_next := 0#usize }
  have hnd : nd.Nd.new Mem defaultSources.nd defaultSources.dad defaultArenas.own defaultArenas.neighbours6
      defaultArenas.routers6 defaultArenas.destinations6 1500#u32 = ok nd₀ := by
    unfold nd.Nd.new
    simp [hinto, hnonces, hsam, LinkLayerState.array_as_mut_eq, ho1, hc1, hr1, hds1, nd₀, nd.MAX_ETHERNET_MTU]
  apply Exists.intro
  simp [hnd, LinkLayerState.array_as_mut_eq, hnb1, hup1, LinkEffect.owed_up_eq]
  rfl

/-- What a test reads of a new Ethernet link. -/
structure Started (s : LinkLayerState.ArrayLink) : Prop where
  medium : s.medium = .Ethernet
  receive_limit : s.receive_limit = core.num.Usize.MAX
  device_mtu : s.device_mtu = MTU
  address : s.address = defaultMac
  addresses_len : s.addresses_len = 0#usize
  broadcasts_len : s.broadcasts_len = 0#usize
  neighbours : s.neighbours.val = List.replicate 8 NO_NEIGHBOUR
  hint : s.neighbour_hint = NeighbourHint.EMPTY
  own_len : s.nd.own_len = 0#usize
  now : s.now = 0#u64
  keep_ms : s.keep_ms = KEEP_MS
  owed_up_len : s.owed_up_len = 0#usize
  upward_notices : s.upward_notices = memory.Config.DEFAULT.upward_notices
  dad_transmits : s.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS

/-- The constructor builds such a link. -/
theorem started : ∃ s₀, Link.new Mem memory.Config.DEFAULT defaultArenas .Ethernet defaultMac defaultSources MTU =
    ok (some s₀) ∧ Started s₀ := by
  obtain ⟨s₀, made⟩ := link_starts_net_default
  refine ⟨s₀, made, ?_⟩
  cases LinkEffect.link_new_to_run Mem _ _ _ _ _ _ _ made with
  | created _ _ _ _ _ _ ndCall nbMut nbFill _ _ fields =>
    obtain ⟨w, run⟩ := LinkEffect.nd_new_to_run Mem _ _ _ _ _ _ _ _ ndCall
    have filled := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone defaultArenas.neighbours.to_slice
        NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _))
    obtain ⟨rows, ran, long, value⟩ := filled
    change Array.Insts.CoreConvertAsMutSlice.as_mut _ = _ at nbMut
    rw [LinkLayerState.array_as_mut_eq] at nbMut
    cases Result.ok_injective nbMut
    rw [ran] at nbFill
    cases Result.ok_injective nbFill
    simp only [Slice.length, Array.val_to_slice, defaultArenas.neighbours.property] at value
    exact {
      medium := fields.mediumEq
      receive_limit := fields.receiveLimitEq
      device_mtu := fields.deviceMtuEq
      address := fields.addressEq
      addresses_len := fields.addressesLenEq
      broadcasts_len := fields.broadcastsLenEq
      neighbours := by
        rw [fields.neighboursEq, LinkLayerState.arrayMutBack_val _ _ (by rw [value]; simp)]
        simpa using value
      hint := fields.neighbourHintEq
      own_len := by rw [fields.ndEq]; exact run.ownLenEq
      now := fields.nowEq
      keep_ms := fields.keepMsEq
      owed_up_len := fields.owedUpLenEq
      upward_notices := LinkEffect.link_new_upward_notices Mem _ _ _ _ _ _ _ made
      dad_transmits := by rw [fields.ndEq]; exact run.dadTransmitsEq }

end LinkLayerAcceptance
