import RouterAcceptance.Contained
import RouterProofs.Contained.Link.Contract
import RouterProofs.Contained.Link.PlacesState
import RouterProofs.Contained.Link.PlacesLinkHeader
import RouterProofs.Contained.Link.PlacesBareIpProofs
import RouterProofs.Contained.Link.PlacesEthConfig
import RouterProofs.Contained.Link.PlacesEthWant
import RouterProofs.Contained.Link.PlacesEthArrive
import RouterProofs.Contained.Link.PlacesEthEmit
import RouterProofs.Contained.Link.PlacesCreditArrive
import RouterProofs.Contained.Link.PlacesOwedUpSend
import RouterProofs.Contained.Link.PlacesOwedUpArrive
import RouterProofs.Contained.Ways.Find
import RouterProofs.Contained.Ways.TableReport
import RouterProofs.Top.BridgePlaces
import RouterProofs.Top.GluePlaces
import LinkLayer.Top.Hardware
import LinkLayer.Effect.ArriveIp

/-! # Isolated router `Places` link bridge for containment

Connects the concrete router `Places` link lemmas (`RouterProofs.Effect.Interface.Places*`,
`RouterProofs.Top.{BridgePlaces,GluePlaces}`), generic `LinkLayer` interface lemmas,
and the `Places` discharge modules (`PlacesLinkProofs`, `PlacesLinkSending6`,
`PlacesLinkHeader`, `PlacesBareIpProofs`, `PlacesEthWant`, `PlacesEthArrive`,
`PlacesEthEmit`, `PlacesCreditOps`, `PlacesCreditArrive`) to `RouterAccept.View`,
to `Ways.{LinkMtuSpec, NeighborLookupSpec}`, and to `LinkContainedContract`.

All bare-IP (`Medium.Ip`) and Ethernet (`want`, `arrive`, `prepare`/`emit`,
`header`/`wrap`, clock/deferral, `Port::new`, `Used::set_ip_addrs`) link
operations are discharged unconditionally. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `hardware_addr`, `supports_family`, `Used::mtu`, `Used::neighbor`
and direct discharge of `Ways.LinkMtuSpec` and `Ways.NeighborLookupSpec` -/

/-- `Link::supports_family` on a `Places` link returns `false` only for IPv6
when the device MTU is strictly below `1280`. -/
theorem places_supports_family_spec {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (h : PlacesLinkStateRel p set v l) (addr : fictionet_core.addresses.Address)
    {inst : memory.Memory memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)} :
    ∃ b, fictionet_layer_link.Link.supports_family inst l addr = ok b ∧
      (b = false →
        (Ways.addrOctets addr).length = 16 ∧
        ∃ m, set.device.ip_mtu = ok m ∧ m.val < 1280) := by
  refine ⟨_, LinkEffect.supports_family_eq inst l addr, fun hf => ?_⟩
  cases addr with
  | V4 _ => cases hf
  | V6 a =>
    have hlt : l.device_mtu.val < nd.MIN_LINK_MTU.val := by
      cases hd : decide (l.device_mtu < nd.MIN_LINK_MTU) with
      | true => exact of_decide_eq_true hd
      | false => rw [hd] at hf; cases hf
    have hmin : nd.MIN_LINK_MTU.val = 1280 := by rw [LinkEffect.min_link_mtu_eq]; rfl
    obtain ⟨dm, hdm, hdmEq⟩ := h.mtu_eq
    exact ⟨a.property, dm, hdm, by omega⟩

/-! ## 2. Concrete `Places` operational bridges (`Port::new`, `set_ip_addrs`,
`arrive`, `timers`) -/

/-- `Link::arrive` on router `Places` is total, preserves `PlacesLinkInv` and
`ExtraSettleInv`, and respects the clock bound. -/
theorem places_arrive_bridge (l : PLink) (ms : U64) (bytes : Slice U8)
    (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l) :
    ∃ a l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l ms { bytes } = ok (a, l') ∧
      PlacesLinkInv l' ∧ Top.ExtraSettleInv l' ∧ l'.now.val ≤ max l.now.val ms.val := by
  obtain ⟨a, l', harr, hl'inv, hl'now⟩ := Top.places_arrive_ok l ms bytes hinv hextra.hint_at_lt
  exact ⟨a, l', harr, hl'inv, Top.places_arrive_extra_inv hinv hextra harr, hl'now⟩

/-! ## 3. Bridging `Places` into `LinkContainedContract` -/

/-- `Link::wrap` keeps `s'.now ≤ max s.now now` on `RouterLink`. -/
theorem places_wrap_now_le {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem s now req out = ok (s', out')) :
    s'.now.val ≤ max s.now.val now.val := by
  cases LinkEffect.wrap_to_run Effect.Places.placesMem h with
  | bare _ => exact Nat.le_max_left _ _
  | unknown _ hasked =>
    have hfr := Effect.Interface.places_destination_for_send_frame hasked
    rw [show s'.now = s.now by rw [hfr]]; exact Nat.le_max_left _ _
  | @resolved _ sd _ _ _ hasked hwrote =>
    have hfr := Effect.Interface.places_destination_for_send_frame hasked
    have hsd_now : sd.now = s.now := by rw [hfr]
    have hi_sd : PlacesLinkInv sd := Top.placesLinkInv_copy (s' := sd) hinv
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
    | bare _ | v4 _ _ _ _ => rw [hsd_now]; exact Nat.le_max_left _ _
    | v6 _ _ hwrap6 _ _ =>
      unfold Link.wrapping6 at hwrap6
      obtain ⟨s2, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
      obtain ⟨_, _, hwrap6⟩ := Library.bind_ok_inv hwrap6
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      have hnow_eq := (Top.places_sending6_inv_owed_up (Top.placesLinkInv_copy hi_sd) hwrap6).2.2
      have htv : (Machines.callNow now).val ≤ now.val := by rw [Machines.callNow_val]; omega
      have hle1 := Top.places_advancedNow_le s.now (Machines.callNow now)
      rw [hnow_eq]; change (LinkEffect.advancedNow sd.now _).val ≤ _; rw [hsd_now]; omega

/-- `Port::new` initializes the link clock to `0`. -/
theorem places_port_new_now_zero {D : Type} {driver : fictionet_stack.device.Device D}
    {device : D} {hw : fictionet_net.address.HardwareAddress} {secrets : interface.LinkSecrets}
    {addrs : Slice IpCidr} {port : interface.Port D} {used : interface.Used D}
    (hnew : interface.Port.new driver device hw secrets addrs = ok (.Ok port))
    (hu : port.used = some used) :
    used.link.now.val = 0 := by
  obtain ⟨_, med, station, _, mtu, arenas, _, u1, _, _, _, _, _, _, hl, hset, rfl⟩ :=
    Effect.Interface.port_new_ok_inv hnew
  obtain rfl := Option.some.inj hu
  obtain ⟨_, _, _, _, _, _, hnow, _, _⟩ := places_link_new_bridge arenas med station _ mtu hl
  have hle := (Top.places_set_ip_addrs_now_limit _ _ 0#u64 addrs _ (by dsimp only; rw [hnow]) hset).1
  have h0 : (0#u64).val = 0 := rfl; omega

/-- Combined state relation, upward-notice credit invariant, Ethernet
upward-failure invariant (parameterized by per-port `NoSourceMode`), and link
clock bound for concrete router `Places` links. -/
def PlacesLinkRelWith (mode : Nat → NoSourceMode) {R : Type}
    (p : Nat) (set : PortSet) (v : View R) (l : PLink) : Prop :=
  PlacesLinkStateRel p set v l ∧ PlacesCreditBound l ∧
    (l.medium = .Ethernet → PlacesOwedUpInvWith (mode p) p v l) ∧ l.now.val ≤ v.ms

abbrev PlacesLinkRel {R : Type} (p : Nat) (set : PortSet) (v : View R) (l : PLink) : Prop :=
  PlacesLinkRelWith (fun _ => .normal) p set v l

/-- `LinkModeOpts` for `PlacesLinkRelWith mode`. -/
def placesModeOpts (mode : Nat → NoSourceMode) :
    LinkModeOpts memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize) where
  sendGuard := fun p ms l => SendGuardOfMode (mode p) ms l
  canArrive := fun p => mode p = .backed
  canPull := fun p => ∃ ks, mode p = .snapshot ks
  isKnown6 := fun p a => match mode p with | .snapshot ks => a ∈ ks | _ => False

/-- `PlacesLinkRelWith` is invariant under advancing `v` to `v.at now`. -/
theorem placesLinkRel_at {mode : Nat → NoSourceMode} {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink}
    (now : Instant) (h : PlacesLinkRelWith mode p set v l) :
    PlacesLinkRelWith mode p set (v.at now) l := by
  refine ⟨placesLinkStateRel_at now h.1, h.2.1, fun he => placesOwedUpInv_at now (h.2.2.1 he), ?_⟩
  have hle := h.2.2.2
  unfold View.at View.ms msOf at hle ⊢
  split
  · rename_i hlt; dsimp only; have : v.now.micros.val < now.micros.val := hlt; omega
  · exact hle

/-- Every bare-IP `Places` link satisfying `PlacesLinkStateRel` automatically
satisfies `PlacesCreditBound` (zero pending IPv4/IPv6 lookups and `owed_up_len ≤ 32`). -/
theorem placesCreditBound_of_bare_ip {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (h : PlacesLinkStateRel p set v l) (hip : l.medium = .Ip) :
    PlacesCreditBound l := by
  unfold PlacesCreditBound pending4Count pending6Count
  have hq := h.bare_quiet hip
  have hp4 : l.neighbours.val.countP (fun r => LinkEffect.isPending r.kept) = 0 :=
    List.countP_eq_zero.mpr fun r hr => by rw [hq.neighbours_empty r hr]; simp [LinkEffect.isPending]
  have hp6 : l.nd.cache.val.countP isPending6 = 0 :=
    List.countP_eq_zero.mpr fun r hr => by
      obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hr
      have h0 := h.extra.ip_cache_empty hip j (by rw [l.nd.cache.property] at hj; exact hj) r
        (by rw [List.getElem?_eq_getElem hj, hgj])
      simp [isPending6, h0]
  have how := h.inv.owed_up_len_le
  omega

private theorem places_header_now_eth_dest {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l l' : PLink} {req : fictionet_interface_packets.Frame U32} {hdr}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem l req = ok (.Now hdr, l')) :
    l'.medium = .Ethernet ∧ ∃ mac, Link.destination Effect.Places.placesMem l' req.next_hop = ok (some mac) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at hhdr
  obtain ⟨⟨s0, s1⟩, hprep, hok⟩ := Library.bind_ok_inv hhdr; simp only [Std.uncurry_apply_pair] at hok
  obtain ⟨hd0, rfl, rfl⟩ : ∃ hd0, s0 = .Now hd0 ∧ s1 = l' := by
    cases s0 with
    | Now hd0 => exact ⟨hd0, rfl, (Library.ok_pair_inj hok).2⟩
    | Later | Never _ => cases (Library.ok_pair_inj hok).1
  unfold Link.prepare_header at hprep; obtain ⟨dec, hdec, hstep⟩ := Library.bind_ok_inv hprep
  cases LinkEffect.decide_to_run Effect.Places.placesMem hdec with
  | @answer o _ hnoDest =>
    cases o with
    | Now hd => have hip := hnoDest hd rfl; rw [heth] at hip; cases hip
    | Later | Never _ =>
      dsimp only [LinkEffect.placed] at hstep; cases (Library.ok_pair_inj hstep).1
  | @now mac slot _ _ hslotted =>
    change (if (slot != core.num.Usize.MAX) = true then
        Std.bind (Link.remember_neighbour Effect.Places.placesMem l slot)
          (fun remembered => ok (fictionet_core.layer.Sending.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, remembered))
      else ok (fictionet_core.layer.Sending.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, l)) = ok (.Now hd0, s1) at hstep
    by_cases hmax : slot = core.num.Usize.MAX
    · have hcond : ¬ ((slot != core.num.Usize.MAX) = true) := by simp [hmax]
      rw [ite_eq_right hcond] at hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      exact ⟨heth, mac, (LinkEffect.destination_effect Effect.Places.placesMem l req.next_hop (some mac)).mpr ⟨slot, hslotted⟩⟩
    · have hcond : (slot != core.num.Usize.MAX) = true := by simpa using hmax
      rw [ite_eq_left hcond] at hstep
      obtain ⟨_, hrem, hstep⟩ := Library.bind_ok_inv hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem l _ slot).mp hrem).frame
      refine ⟨by rw [hfr]; exact heth, ?_⟩
      cases hnh : req.next_hop with
      | V6 a =>
        rw [hnh] at hslotted
        exact absurd (LinkEffect.destination_slot_v6_slot Effect.Places.placesMem hslotted) hmax
      | V4 a =>
        rw [hnh] at hslotted
        obtain ⟨p0, hp0, hslotInfo, _⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
          Effect.Places.placesMem l l.neighbours.to_slice (LinkLayerState.array_as_ref_eq l.neighbours)
          l.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq l.ipv4_broadcasts)
          (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact h.inv.neighbours_used_le)
          (fun hnz => by simpa [Array.val_to_slice] using (h.coh heth).hint_coherent hnz) a)
        obtain rfl := Library.ok_inj (hslotted.symm.trans hp0)
        obtain ⟨hbound, n, hget, _, hna, hlt, _⟩ := hslotInfo hmax
        cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem l _ slot).mp hrem with
        | @ok _ n' asRef read =>
          change Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours = ok _ at asRef
          rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
          obtain ⟨_, hget'⟩ := places_slice_get_eq l.neighbours read
          have hget_eq : l.neighbours.val[slot.val]? = some n := by simpa [Array.val_to_slice] using hget
          obtain rfl := Option.some.inj (hget_eq.symm.trans hget')
          by_cases hll : core.num.U32.from_be_bytes a = LINK_LOCAL_BROADCAST
          · exact ⟨BROADCAST, (LinkEffect.destination_effect Effect.Places.placesMem _ (.V4 a) (some BROADCAST)).mpr
              ⟨core.num.Usize.MAX, LinkEffect.destination_slot_link_local Effect.Places.placesMem _ a hll⟩⟩
          · exact ⟨n.link, (LinkEffect.destination_effect Effect.Places.placesMem _ (.V4 a) (some n.link)).mpr
              ⟨core.num.Usize.MAX, LinkEffect.destination_slot_v4_cached Effect.Places.placesMem _ a n.link hll
                (by rw [LinkEffect.cached_link_eq]; dsimp only [LinkEffect.hintOf]; exact congrArg ok (ite_eq_left ⟨hna, hlt⟩))⟩⟩

private theorem placesOwedUpInv_filter_of_owes_failure_false {mode : NoSourceMode} {R : Type}
    {p : Nat} {v : View R} {l : PLink} {hop : fictionet_core.addresses.Address}
    (hinv : PlacesLinkInv l) (hou : PlacesOwedUpInvWith mode p v l)
    (htold : Link.owes_failure Effect.Places.placesMem l hop = ok false) :
    PlacesOwedUpInvWith mode p
      { v with lookups := v.lookups.filter (fun lk => decide (lk.hop ≠ (p, octetsOf hop))) } l := by
  intro k hk item hget
  have h1 := hou k hk item hget
  have hnot_match : ¬ OwedUpMatches hop item := fun hm => by
    have ht := (places_owes_failure_true_iff hinv).mpr ⟨k, hk, item, hget, hm⟩
    rw [htold] at ht; cases Library.ok_inj ht
  cases item with
  | Unreachable4 addr =>
    obtain ⟨⟨lk0, hlk0, hhop0, rest⟩, hbh, hmc, hemp⟩ := h1
    refine ⟨⟨lk0, List.mem_filter.mpr ⟨hlk0, decide_eq_true fun heq => hnot_match ?_⟩, hhop0, rest⟩, hbh, hmc, hemp⟩
    have h2 : (core.num.U32.to_be_bytes addr).val = octetsOf hop := congrArg Prod.snd (hhop0.symm.trans heq)
    cases hop with
    | V4 a =>
      have ha : core.num.U32.to_be_bytes addr = a := Std.Array.ext _ _ h2
      dsimp only [OwedUpMatches]; rw [← ha, AddressOctets.u32_from_to]
    | V6 a =>
      have hlen := congrArg List.length h2
      dsimp only [octetsOf] at hlen; rw [(core.num.U32.to_be_bytes addr).property, a.property] at hlen; cases hlen
  | Unreachable addr =>
    obtain ⟨⟨lk0, hlk0, hhop0, rest⟩, ha0, hmc, hf⟩ := h1
    refine ⟨⟨lk0, List.mem_filter.mpr ⟨hlk0, decide_eq_true fun heq => hnot_match ?_⟩, hhop0, rest⟩, ha0, hmc, hf⟩
    have h2 : (core.num.U128.to_be_bytes addr).val = octetsOf hop := congrArg Prod.snd (hhop0.symm.trans heq)
    cases hop with
    | V4 a =>
      have hlen := congrArg List.length h2
      dsimp only [octetsOf] at hlen; rw [(core.num.U128.to_be_bytes addr).property, a.property] at hlen; cases hlen
    | V6 a =>
      have ha : core.num.U128.to_be_bytes addr = a := Std.Array.ext _ _ h2
      dsimp only [OwedUpMatches]; rw [← ha, AddressOctets.u128_from_to]
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    refine ⟨hor.elim (fun himp => Or.inl fun hpkt => ?_) Or.inr, ha0, hmc⟩
    obtain ⟨lk0, hlk0, hhop0⟩ := himp hpkt
    refine ⟨lk0, List.mem_filter.mpr ⟨hlk0, decide_eq_true fun heq => hnot_match ?_⟩, hhop0⟩
    have h2 : (core.num.U128.to_be_bytes addr).val = octetsOf hop := congrArg Prod.snd (hhop0.symm.trans heq)
    cases hop with
    | V4 a =>
      have hlen := congrArg List.length h2
      dsimp only [octetsOf] at hlen; rw [(core.num.U128.to_be_bytes addr).property, a.property] at hlen; cases hlen
    | V6 a =>
      have ha : core.num.U128.to_be_bytes addr = a := Std.Array.ext _ _ h2
      dsimp only [OwedUpMatches]; rw [← ha, AddressOctets.u128_from_to]
  | Address _ | Parameters _ | GivenUp _ => exact h1

private theorem placesOwedUpInv_of_looks {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {l : PLink}
    {hop : Nat × Octets} {lks : List Lookup}
    (hou : PlacesOwedUpInvWith mode p v l) (hlks : v.Looks hop lks) :
    PlacesOwedUpInvWith mode p { v with lookups := lks } l := by
  cases hlks with
  | joins _ => exact hou
  | begins _ _ => exact placesOwedUpInv_lookups_append _ hou

private theorem linkEmittedMove_ms_eq {R : Type} {p : Nat} {f : Octets} {v v' : View R}
    (hmv : LinkEmittedMove p f v v') : v'.ms = v.ms := by
  cases hmv with
  | asks _ hmay _ _ => cases hmay <;> rfl
  | tests _ _ _ | answers _ _ _ => rfl

theorem placesLinkContainedContractWith (mode : Nat → NoSourceMode) :
    LinkContainedContract Effect.Places.placesMem (PlacesLinkRelWith mode) (placesModeOpts mode) where
  frame := fun h heq => ⟨placesLinkStateRel_frame h.1 heq, h.2.1,
    fun he => placesOwedUpInv_frame (h.2.2.1 he) heq, heq.ms_eq ▸ h.2.2.2⟩
  sendGuard_of_owed_up_zero := fun hz => sendGuardOfMode_of_len_zero hz
  advance := fun {_ _ _ v l} now h hms => by
    have hadv := LinkEffect.advance_eq Effect.Places.placesMem l now
    have hle : l.now.val ≤ (LinkEffect.advancedLink l now).now.val := by
      change l.now.val ≤ (LinkEffect.advancedNow l.now now).val
      rw [LinkEffect.advancedNow_val]
      exact Nat.le_max_right _ _
    have hnow' : (LinkEffect.advancedLink l now).now.val ≤ v.ms := by
      change (LinkEffect.advancedNow l.now now).val ≤ v.ms
      rw [LinkEffect.advancedNow_val]; have := h.2.2.2; omega
    exact ⟨LinkEffect.advancedLink l now, hadv,
      ⟨places_clock_deferral_preserves h.1
        (Effect.Interface.places_advance_inv h.1.inv hadv)
        (Top.places_advance_extra_inv h.1.extra hadv) rfl hle (fun _ => hnow'),
       placesCreditBound_advance h.2.1 hadv,
       fun he => placesOwedUpInv_advance (h.2.2.1 he) hadv, hnow'⟩,
      fun hg => places_sendGuard_advance hg hadv⟩
  header := fun {_ p _ v l} req h => by
    obtain ⟨s, l', hhdr, hl', hrest⟩ := places_header_wrap req h.1
    have hcb' := placesCreditBound_header h.2.1 hhdr
    have hfr_h := (Top.places_header_inv_frame h.1.inv hhdr).2
    have hmed_eq : l'.medium = l.medium := by rw [hfr_h]
    have hnow' : l'.now.val ≤ v.ms := by rw [show l'.now = l.now by rw [hfr_h]]; exact h.2.2.2
    have hou' : l'.medium = .Ethernet → PlacesOwedUpInvWith (mode p) p v l' := fun he =>
      placesOwedUpInv_header (h.2.2.1 (hmed_eq.symm.trans he)) hhdr
    refine ⟨s, l', hhdr, ⟨hl', hcb', hou', hnow'⟩, fun hg => places_sendGuard_header hg hhdr, ?_⟩
    cases s with
    | Now hdr =>
      obtain ⟨h1, h2, hw⟩ := hrest
      refine ⟨h1, h2, fun now out hsg hnow hout => ?_⟩
      obtain ⟨l'', out1, hwrap, hlen, hl'', hfr⟩ := hw now out hnow hout
      have hnow'' : l''.now.val ≤ v.ms := by
        have := places_wrap_now_le hl'.inv hwrap; omega
      have hsg'' : SendGuardOfMode (mode p) v.ms l'' :=
        places_sendGuard_wrap hl'.inv hl'.extra (fun he => (hl'.coh he).nd_failed_not_stale)
          hsg hnow (view_ms_add_5000_lt_u64_max v) hwrap
      refine ⟨l'', out1, hwrap, hlen, ⟨hl'', placesCreditBound_wrap hl'.inv hl'.extra hcb' hwrap, fun he'' => ?_, hnow''⟩, hsg'', hfr⟩
      have he : l.medium = .Ethernet := by
        cases hm : l.medium with
        | Ethernet => rfl
        | Ip =>
          cases LinkEffect.wrap_to_run Effect.Places.placesMem hwrap with
          | bare _ => rw [hmed_eq, hm] at he''; cases he''
          | unknown hip _ => rw [hmed_eq, hm] at hip; cases hip
          | resolved hip _ _ => rw [hmed_eq, hm] at hip; cases hip
      obtain ⟨he', mac, hdest⟩ := places_header_now_eth_dest h.1 he hhdr
      exact placesOwedUpInv_wrap hl' he' hdest (hou' he') hsg hwrap
    | Later => exact hrest
    | Never _ => trivial
  want := fun {_ p _ v l} now req h hsg hms hll hprior => by
    have hnow_of : ∀ {l'}, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        Effect.Places.placesMem l now req = ok l' → l'.now.val ≤ v.ms := fun hrun => by
      obtain ⟨l0, h0, _, hn0⟩ := Top.places_want_ok l now req h.1.inv h.1.extra.hint_at_lt
      obtain rfl := Library.ok_inj (hrun.symm.trans h0); have := h.2.2.2; omega
    have hnorm_sg : mode p = .normal → NoDueForgetNoSource v.ms l := fun hnorm => by
      change SendGuardOfMode (mode p) v.ms l at hsg; rw [hnorm] at hsg; exact hsg
    cases hm : l.medium with
    | Ethernet =>
      obtain ⟨l', hrun, hcb', b, hb, ht, hf⟩ := places_want_eth now req h.1 hm h.2.1 hms hll hprior
      have hou' := placesOwedUpInv_want h.1 hm (h.2.2.1 hm) hnorm_sg hms hrun
      have hn' := hnow_of hrun
      have hsg' := places_sendGuard_want h.1.inv h.1.extra hsg h.2.2.2 hms hrun
      refine ⟨l', hrun, hsg', b, hb, fun hbt => ?_, fun hbf => ⟨hf hbf, hcb', (fun _ => hou'), hn'⟩⟩
      obtain ⟨lksMid, lks, hsh, hlks, hmidCase, hr⟩ := ht hbt
      have houMid : PlacesOwedUpInvWith (mode p) p { v with lookups := lksMid } l' := by
        rcases hmidCase with rfl | ⟨rfl, htold'⟩
        · exact hou'
        · exact placesOwedUpInv_filter_of_owes_failure_false hr.inv hou' htold'
      exact ⟨lksMid, lks, hsh, hlks, hr, hcb', fun _ => placesOwedUpInv_of_looks (v := { v with lookups := lksMid }) houMid hlks, hn'⟩
    | Ip =>
      obtain ⟨l', hrun, b, hb, ht, hf⟩ := places_want_bare_ip now req h.1 hm hms
      have hn' := hnow_of hrun
      have hsg' := places_sendGuard_want h.1.inv h.1.extra hsg h.2.2.2 hms hrun
      have hip' : l'.medium = .Ip := by
        cases hbv : b with
        | true => obtain ⟨_, _, hr⟩ := ht hbv; rcases hr.medium_eq with ⟨hip', _⟩ | ⟨_, hdev, _⟩; exact hip'; rcases h.1.medium_eq with ⟨_, hd⟩ | ⟨he, _⟩; rw [hd] at hdev; cases hdev; rw [hm] at he; cases he
        | false => have hr := hf hbv; rcases hr.medium_eq with ⟨hip', _⟩ | ⟨_, hdev, _⟩; exact hip'; rcases h.1.medium_eq with ⟨_, hd⟩ | ⟨he, _⟩; rw [hd] at hdev; cases hdev; rw [hm] at he; cases he
      exact ⟨l', hrun, hsg', b, hb,
        fun hbt => let ⟨lks, hlks, hr⟩ := ht hbt; ⟨v.lookups, lks, ⟨List.Sublist.refl _, fun _ hm hnm => (hnm hm).elim⟩, hlks, hr, placesCreditBound_of_bare_ip hr hip', (fun he => by rw [hip'] at he; cases he), hn'⟩,
        fun hbf => ⟨hf hbf, placesCreditBound_of_bare_ip (hf hbf) hip', (fun he => by rw [hip'] at he; cases he), hn'⟩⟩
  resolving_ok := fun {_ _ _ _ l} hop h => Top.places_resolving_ok l hop h.1.inv.neighbours_used_le
  hopBacked_advance := fun h h' hrun _ hb => places_hopBacked_advance h.1 h'.1 hrun hb
  hopBacked_header := fun h h' hrun _ hb => places_hopBacked_header h.1 h'.1 hrun hb
  hopBacked_deferred := fun h h' hrun _ hb => places_hopBacked_deferred h.1 h'.1 hrun hb
  hopBacked_wrap := fun h h' hrun _ hb => places_hopBacked_wrap h.1 h'.1 hrun hb
  hopBacked_want := fun h h' hms hrun _ hb => places_hopBacked_want h.1 h'.1 hms hrun hb
  wrap_v4_no_later := fun h hadv0 hhdr hwrap hadv1 hhdr2 =>
    places_wrap_v4_no_later h.1 hadv0 hhdr hwrap hadv1 hhdr2
  resolution_failed := fun {_ _ _ _ l} hop _ => Top.places_resolution_failed_ok l hop
  deferred := fun {_ _ _ v l} now h hms => by
    have hdef := LinkEffect.deferred_eq Effect.Places.placesMem l now
    have hle : l.now.val ≤ (LinkEffect.markDeferred (LinkEffect.advancedLink l now)).now.val := by
      change l.now.val ≤ (LinkEffect.advancedNow l.now now).val
      rw [LinkEffect.advancedNow_val]
      exact Nat.le_max_right _ _
    have hnow' : (LinkEffect.markDeferred (LinkEffect.advancedLink l now)).now.val ≤ v.ms := by
      change (LinkEffect.advancedNow l.now now).val ≤ v.ms
      rw [LinkEffect.advancedNow_val]; have := h.2.2.2; omega
    exact ⟨LinkEffect.markDeferred (LinkEffect.advancedLink l now), hdef,
      ⟨places_clock_deferral_preserves h.1
        (Effect.Interface.places_deferred_inv h.1.inv hdef)
        (Top.places_deferred_extra_inv h.1.extra hdef) rfl hle (fun _ => hnow'),
       placesCreditBound_deferred h.2.1 hdef,
       fun he => placesOwedUpInv_deferred (h.2.2.1 he) hdef, hnow'⟩,
      fun hg => places_sendGuard_deferred hg hdef⟩
  mtu_for := fun {_ _ _ _ l} addr h => by
    obtain ⟨dm, hdm, hdmEq⟩ := h.1.mtu_eq
    cases addr with
    | V4 _ => exact ⟨l.device_mtu, rfl, dm, hdm, hdmEq, h.1.inv.device_mtu_min⟩
    | V6 _ => exact ⟨l.nd.link_mtu, rfl, dm, hdm, by rw [h.1.nd_mtu_eq]; exact hdmEq,
        by rw [h.1.nd_mtu_eq]; exact h.1.inv.device_mtu_min⟩
  unblocked := fun {_ _ _ _ l} h => by
    have hunb := LinkEffect.unblocked_eq Effect.Places.placesMem l
    exact ⟨{ l with deferred := .Never }, hunb,
      ⟨places_clock_deferral_preserves h.1
        (Effect.Interface.places_unblocked_inv h.1.inv hunb)
        (Top.places_unblocked_extra_inv h.1.extra hunb) rfl (Nat.le_refl _) (fun heth => (h.1.asked_inv heth).now_le_ms),
       placesCreditBound_unblocked h.2.1 hunb,
       fun he => placesOwedUpInv_unblocked (h.2.2.1 he) hunb, h.2.2.2⟩,
      fun hg => places_sendGuard_unblocked hg hunb⟩
  wake := fun {_ _ _ _ l} _ =>
    let ⟨w, hw, _⟩ := LinkEffect.wake_effect Effect.Places.placesMem l
    ⟨w, hw⟩
  arrive := fun {_ p _ v l} now wire more h hcan hnu hndf hms hcom => by
    have hnow_of : ∀ {arr l'}, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l now wire = ok (arr, l') → l'.now.val ≤ v.ms := fun harr => by
      obtain ⟨_, _, harr0, _, _, hn0⟩ := places_arrive_bridge l now wire.bytes h.1.inv h.1.extra
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (harr.symm.trans harr0); have := h.2.2.2; omega
    have hmode_b : mode p = .backed := hcan
    cases hm : l.medium with
    | Ethernet =>
      obtain ⟨arr, l', harr, hpay, hl'⟩ := places_arrive_eth now wire more h.1 hm hms hcom
      exact ⟨arr, l', harr, hpay, hl', placesCreditBound_arrive h.1.inv h.1.extra h.2.1 harr,
        (fun _ => hmode_b.symm ▸ placesOwedUpInv_arrive (v := v) h.1 hm (hmode_b ▸ h.2.2.1 hm) hnu hndf h.2.2.2 hms harr), hnow_of harr⟩
    | Ip =>
      obtain ⟨arr, l', harr, hpay, hl'⟩ := places_arrive_bare_ip now wire more h.1 hm hms hcom
      have hip' : l'.medium = .Ip := by
        rcases hl'.medium_eq with ⟨hi, _⟩ | ⟨_, hd, _⟩
        · exact hi
        · rcases h.1.medium_eq with ⟨_, hd0⟩ | ⟨he, _⟩
          · rw [hd0] at hd; cases hd
          · rw [hm] at he; cases he
      exact ⟨arr, l', harr, hpay, hl', placesCreditBound_arrive h.1.inv h.1.extra h.2.1 harr,
        (fun he => by rw [hip'] at he; cases he), hnow_of harr⟩
  pull := fun {_ p _ v l} now h hcan hms => by
    have hnow_of : ∀ {pulled l'}, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem l now = ok (pulled, l') → l'.now.val ≤ v.ms := fun hrun => by
      obtain ⟨_, _, hpull0, _, _, hn0, _, _⟩ := places_pull_bridge l now h.1.inv h.1.extra
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hpull0); have := h.2.2.2; omega
    obtain ⟨ks, hks⟩ := hcan
    cases hm : l.medium with
    | Ethernet =>
      obtain ⟨pulled, l', lks', hrun, hsh, hzero, hunr, hl', hou'⟩ :=
        places_pull_eth now h.1 hm (hks ▸ h.2.2.1 hm) hms
      exact ⟨pulled, l', lks', hrun, hsh, hzero,
        (fun u hu => by
          have h1 := hunr u hu
          cases hr : u.reason with
          | NoAnswer => rw [hr] at h1; exact h1
          | PlaceNeeded => trivial
          | NoSource =>
            rw [hr] at h1; obtain ⟨hmed, a, ha, hnz, hor⟩ := h1
            refine ⟨hmed, a, ha, hnz, hor.elim Or.inl fun hmem => Or.inr ?_⟩
            dsimp only [placesModeOpts]; rw [hks]; exact hmem),
        hl', placesCreditBound_pull h.1.inv h.1.extra (by rw [hm]; intro hc; cases hc) h.2.1 hrun,
        (fun _ => hks.symm ▸ hou'), hnow_of hrun⟩
    | Ip =>
      obtain ⟨pulled, l', lks', hrun, hsh, hzero, hunr, hl'⟩ :=
        places_pull_bare_ip (IsKnown6 := (placesModeOpts mode).isKnown6 p) now h.1 hm hms
      have hip' : l'.medium = .Ip := by
        rcases hl'.medium_eq with ⟨hi, _⟩ | ⟨_, hd, _⟩
        · exact hi
        · rcases h.1.medium_eq with ⟨_, hd0⟩ | ⟨he, _⟩
          · rw [hd0] at hd; cases hd
          · rw [hm] at he; cases he
      exact ⟨pulled, l', lks', hrun, hsh, hzero, hunr, hl', placesCreditBound_of_bare_ip hl' hip',
        (fun he => by rw [hip'] at he; cases he), hnow_of hrun⟩
  nd_no_source6 := fun {_ p set v l} h hmed hasrc htent own hown h16 => by
    have heth : l.medium = .Ethernet := by
      rcases h.1.medium_eq with ⟨_, hip⟩ | ⟨he, _⟩
      · rw [hmed] at hip; cases hip
      · exact he
    let a : Std.Array U8 16#usize := Std.Array.make 16#usize own h16
    have ha_val : a.val = own := by simp [a, Std.Array.make, Std.Array.from_val]
    obtain ⟨j, hj, o, hget, haddr, hany⟩ := (h.1.own_inv heth).v6_mem a (ha_val.symm ▸ hown)
    have hno_ass := places_assigned_source_zero_inv h.1.inv
      (fun j' hj' o' hg' => ((h.1.own_inv heth).v6_valid j' hj' o' hg').1) hasrc j hj o hget
    have hno_tent := places_has_tentative_false h.1.inv htent j hj o hget
    have hdup : o.state = .Duplicate := by
      cases hs : o.state with
      | Tentative => exact absurd hs hno_tent
      | Assigned => exact False.elim (hno_ass hs hany)
      | Duplicate => rfl
    have hf := ((h.1.untested_inv heth).duplicate_failed j hj o hget hdup).2
    rw [haddr, AddressOctets.u128_to_from, ha_val] at hf
    exact hf
  prepare := fun {_ p _ v l} now h hsg hms => by
    obtain ⟨o0, l0', hprep0, _, _, hn0', hemit0⟩ := places_prepare_emit_bridge l now h.1.inv h.1.extra
    have hnorm_sg : mode p = .normal → NoDueForgetNoSource v.ms l := fun hnorm => by
      change SendGuardOfMode (mode p) v.ms l at hsg; rw [hnorm] at hsg; exact hsg
    cases hm : l.medium with
    | Ethernet =>
      obtain ⟨o, l', hprep, hl', hemit⟩ := places_prepare_eth now h.1 hm hms
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
      have hcb' := placesCreditBound_prepare h.1.inv h.1.extra (by rw [hm]; intro hc; cases hc) h.2.1 hprep
      have hou' := placesOwedUpInv_prepare h.1 hm (h.2.2.1 hm) hnorm_sg hms hprep
      have hnow' : l'.now.val ≤ v.ms := by have := h.2.2.2; omega
      have hsg' := places_sendGuard_prepare h.1.inv h.1.extra hsg h.2.2.2 hms hprep
      refine ⟨o, l', hprep, ⟨hl', hcb', (fun _ => hou'), hnow'⟩, hsg', fun own hown out hout => ?_⟩
      obtain ⟨l'', out', v', hrun, hlen, hmv, hl''⟩ := hemit own hown out hout
      obtain ⟨l2, out2, hemit2, _, _, hn2⟩ := hemit0 own hown out hout
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hemit2)
      have hnow'' : l''.now.val ≤ v'.ms := by rw [linkEmittedMove_ms_eq hmv]; omega
      have hsg'' : SendGuardOfMode (mode p) v'.ms l'' := by
        rw [linkEmittedMove_ms_eq hmv]; exact places_sendGuard_emit hl'.inv hsg' hms hrun
      exact ⟨l'', out', v', hrun, hlen, hmv, ⟨hl'', placesCreditBound_emit hcb' hrun,
        (fun _ => placesOwedUpInv_emit hou' hmv hrun), hnow''⟩, hsg''⟩
    | Ip =>
      obtain ⟨o, l', hprep, hl', hemit⟩ := places_prepare_bare_ip now h.1 hm hms
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
      have hnow' : l'.now.val ≤ v.ms := by have := h.2.2.2; omega
      have hsg' := places_sendGuard_prepare h.1.inv h.1.extra hsg h.2.2.2 hms hprep
      have hip' : l'.medium = .Ip := by
        rcases hl'.medium_eq with ⟨hi, _⟩ | ⟨_, hd, _⟩
        · exact hi
        · rcases h.1.medium_eq with ⟨_, hd0⟩ | ⟨he, _⟩
          · rw [hd0] at hd; cases hd
          · rw [hm] at he; cases he
      have hcb' := placesCreditBound_of_bare_ip hl' hip'
      refine ⟨o, l', hprep, ⟨hl', hcb', (fun he => by rw [hip'] at he; cases he), hnow'⟩, hsg', fun own hown out hout => ?_⟩
      obtain ⟨l'', out', v', hrun, hlen, hmv, hl''⟩ := hemit own hown out hout
      obtain ⟨l2, out2, hemit2, _, _, hn2⟩ := hemit0 own hown out hout
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hemit2)
      have hnow'' : l''.now.val ≤ v'.ms := by rw [linkEmittedMove_ms_eq hmv]; omega
      have hsg'' : SendGuardOfMode (mode p) v'.ms l'' := by
        rw [linkEmittedMove_ms_eq hmv]; exact places_sendGuard_emit hl'.inv hsg' hms hrun
      have hip'' : l''.medium = .Ip := by
        rcases hl''.medium_eq with ⟨hi, _⟩ | ⟨_, hd, _⟩
        · exact hi
        · rcases h.1.medium_eq with ⟨_, hd0⟩ | ⟨he, _⟩
          · rw [hd0] at hd; cases hd
          · rw [hm] at he; cases he
      exact ⟨l'', out', v', hrun, hlen, hmv, ⟨hl'', placesCreditBound_emit hcb' hrun,
        (fun he => by rw [hip''] at he; cases he), hnow''⟩, hsg''⟩
  hardware_addr := fun {_ _ _ _ l} h => by
    refine ⟨match l.medium with | .Ethernet => some l.address | .Ip => none,
      LinkHardware.hardware_addr_spec Effect.Places.placesMem l, ?_, ?_⟩
    · intro mac hmac
      rcases h.1.medium_eq with ⟨hip, _⟩ | ⟨heth, hdev, own, hhw, haddr⟩
      · rw [hip] at hmac; cases hmac
      · rw [heth] at hmac; cases Option.some.inj hmac
        exact ⟨hdev, own, hhw, congrArg (fun x : Std.Array U8 6#usize => x.val) haddr⟩
    · rcases h.1.medium_eq with ⟨hip, hdev⟩ | ⟨heth, hdev, _⟩
      · rw [hip, hdev]; simp
      · rw [heth, hdev]; simp
  supports_family := fun {_ _ _ _ _} addr h => by
    obtain ⟨b, hb, hfalse⟩ := places_supports_family_spec h.1 addr (inst := Effect.Places.placesMem)
    exact ⟨b, hb, fun hf => by rw [← places_addrOctets_eq]; exact hfalse hf⟩
  nd_resolved := fun {_ _ _ _ l} a h => by
    obtain ⟨o, ho⟩ := Top.places_nd_resolved_ok l.nd (core.num.U128.from_be_bytes a)
    refine ⟨o, ho, fun mac hmac => ?_⟩
    cases hm : l.medium with
    | Ethernet => exact broadcastFreeReaches_to_reaches rfl (h.1.v6_resolved_reaches hm a mac (hmac ▸ ho))
    | Ip => rw [places_nd_resolved_none_of_ip h.1.extra hm] at ho; rw [hmac] at ho; cases Library.ok_inj ho

theorem placesLinkContainedContract :
    LinkContainedContract Effect.Places.placesMem PlacesLinkRel (placesModeOpts (fun _ => .normal)) :=
  placesLinkContainedContractWith (fun _ => .normal)

end RouterProofs.Contained.Link
