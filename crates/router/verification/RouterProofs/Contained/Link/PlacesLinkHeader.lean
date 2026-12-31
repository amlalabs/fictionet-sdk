import RouterProofs.Contained.Link.PlacesLinkSending6
import LinkLayer.Effect.Decide
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.EtherType
import LinkLayer.Effect.Header
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.WrapResolved
import LinkLayer.Top.SendTo
import RouterProofs.Contained.Link.PlacesOwedRing
import RouterProofs.Contained.Packets.Kinds
import IpLayer.Top.Given.Lists
import CoreProofs.Lemmas.Loop.For
import FictionetRouter.Groups.interface_Used_replace_loop0
import FictionetRouter.Groups.interface_Used_withdraw
import FictionetRouter.Groups.interface_Used_install

/-! # Proof of `Link::header` and `Link::wrap` on router `Places`

Proves `places_header_wrap`: `Link::header` followed by `Link::wrap` preserves
`PlacesLinkStateRel`, yields exact header lengths (`0/0` on bare IP, `14/60` on
Ethernet), and witnesses `View.Frames` for every packet matching the next hop's
address family, including IPv6 NUD state updates in `wrapping6` / `sending6`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Preparing headers and remembering IPv4 neighbour slots -/

private theorem places_remember_from_slot {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l l' : PLink} {hop : fictionet_core.addresses.Address}
    {mac : Option (Std.Array U8 6#usize)} {slot : Usize}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hinv' : PlacesLinkInv l') (hextra' : Top.ExtraSettleInv l')
    (hslotted : Link.destination_slot Effect.Places.placesMem l hop = ok (mac, slot))
    (hne : slot ≠ core.num.Usize.MAX)
    (hrem : Link.remember_neighbour Effect.Places.placesMem l slot = ok l') :
    PlacesLinkStateRel p set v l' ∧
      ∃ dst', Link.destination Effect.Places.placesMem l' hop = ok (some dst') := by
  have hcoh := h.coh heth
  cases hop with
  | V6 a => exact absurd (LinkEffect.destination_slot_v6_slot Effect.Places.placesMem hslotted) hne
  | V4 a =>
    obtain ⟨p0, hp0, hslotInfo, _⟩ := LinkStationSend.ok_of_spec (LinkStationSend.destination_slot_v4_spec
      Effect.Places.placesMem l l.neighbours.to_slice (LinkLayerState.array_as_ref_eq l.neighbours)
      l.ipv4_broadcasts.to_slice (LinkLayerState.array_as_ref_eq l.ipv4_broadcasts)
      (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact h.inv.neighbours_used_le)
      (fun hnz => by simpa [Array.val_to_slice] using hcoh.hint_coherent hnz) a)
    obtain rfl := Library.ok_inj (hslotted.symm.trans hp0)
    obtain ⟨_, n, hget, hresn, hna, hlt, _⟩ := hslotInfo hne
    have hget' : l.neighbours.val[slot.val]? = some n := by simpa [Array.val_to_slice] using hget
    cases (LinkEffect.remember_neighbour_effect Effect.Places.placesMem l l' slot).mp hrem with
    | ok hasRef hread =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours = ok _ at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨_, hget0⟩ := places_slice_get_eq l.neighbours hread
      rw [hget'] at hget0; obtain rfl := Option.some.inj hget0
      have hcoh' : PlacesCacheCoherent p v { l with neighbour_hint := LinkEffect.hintOf slot n } :=
        ⟨fun _ => ⟨n, hget', hresn, rfl, rfl, rfl⟩,
         hcoh.neighbours_reaches, hcoh.broadcasts_valid, hcoh.nd_failed_not_stale⟩
      have hown0 := h.own_inv heth; have hw0 := h.wanted_inv heth; have ha0 := h.asked_inv heth
      have hlk0 := h.lookup_inv heth
      refine ⟨places_rel_of_same_nd_fields h hinv' hextra'
        (fun hip => by rw [heth] at hip; cases hip) (fun _ => hcoh')
        (fun _ => placesOwnInv_of_eq hown0 rfl rfl rfl rfl rfl rfl rfl)
        (fun _ => placesUntestedInv_of_own_eq (h.untested_inv heth) rfl rfl) (fun _ => h.owed_inv heth)
        (fun _ => ⟨hw0.delay_wanted, hw0.probe_wanted, hw0.unicast_ns_probe, hw0.cache_valid⟩)
        (fun _ => ⟨ha0.spacing, ha0.v4_backed, ha0.v6_backed, ha0.v4_asked_le_now, ha0.v6_asked_le_now, ha0.now_le_ms⟩)
        (fun _ => ⟨hlk0.v4_used_tail, hlk0.v4_nb_nodup, hlk0.v4_empty_asked, hlk0.v4_failed_le, hlk0.v4_lookups, hlk0.v6_lookups⟩)
        rfl rfl rfl rfl, ?_⟩
      by_cases hll : core.num.U32.from_be_bytes a = LINK_LOCAL_BROADCAST
      · exact ⟨BROADCAST, (LinkEffect.destination_effect Effect.Places.placesMem _ (.V4 a) (some BROADCAST)).mpr
          ⟨core.num.Usize.MAX, LinkEffect.destination_slot_link_local Effect.Places.placesMem _ a hll⟩⟩
      · exact ⟨n.link, (LinkEffect.destination_effect Effect.Places.placesMem _ (.V4 a) (some n.link)).mpr
          ⟨core.num.Usize.MAX, LinkEffect.destination_slot_v4_cached Effect.Places.placesMem _ a n.link hll
            (by rw [LinkEffect.cached_link_eq]; dsimp only [LinkEffect.hintOf]; exact congrArg ok (ite_eq_left ⟨hna, hlt⟩))⟩⟩

private theorem places_prepare_header_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l l' : PLink} {req : fictionet_interface_packets.Frame U32}
    {res : fictionet_core.layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal}
    (h : PlacesLinkStateRel p set v l)
    (hinv' : PlacesLinkInv l') (hextra' : Top.ExtraSettleInv l')
    (hprep : Link.prepare_header Effect.Places.placesMem l req = ok (res, l')) :
    PlacesLinkStateRel p set v l' ∧
      (∀ dst, Link.destination Effect.Places.placesMem l req.next_hop = ok (some dst) →
        ∃ dst', Link.destination Effect.Places.placesMem l' req.next_hop = ok (some dst')) := by
  unfold Link.prepare_header at hprep; obtain ⟨dec, hdec, hstep⟩ := Library.bind_ok_inv hprep
  cases LinkEffect.decide_to_run Effect.Places.placesMem hdec with
  | @answer o _ _ =>
    cases o with
    | Now hd =>
      change (if (core.num.Usize.MAX != core.num.Usize.MAX) = true then
          Std.bind (Link.remember_neighbour Effect.Places.placesMem l core.num.Usize.MAX)
            (fun remembered => ok (.Now ⟨hd.len, LinkEffect.noMac, hd.least⟩, remembered))
        else ok (.Now ⟨hd.len, LinkEffect.noMac, hd.least⟩, l)) = ok (res, l') at hstep
      have hcond : ¬ ((core.num.Usize.MAX != core.num.Usize.MAX) = true) := by simp
      rw [ite_eq_right hcond] at hstep
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      exact ⟨h, fun dst hdest => ⟨dst, hdest⟩⟩
    | Later | Never _ =>
      dsimp only [LinkEffect.placed] at hstep
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      exact ⟨h, fun dst hdest => ⟨dst, hdest⟩⟩
  | @now mac slot _ heth hslotted =>
    change (if (slot != core.num.Usize.MAX) = true then
        Std.bind (Link.remember_neighbour Effect.Places.placesMem l slot)
          (fun remembered => ok (.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, remembered))
      else ok (.Now ⟨LinkEffect.resolvedHeader.len, mac, LinkEffect.resolvedHeader.least⟩, l)) = ok (res, l') at hstep
    by_cases hmax : slot = core.num.Usize.MAX
    · have hcond : ¬ ((slot != core.num.Usize.MAX) = true) := by simp [hmax]
      rw [ite_eq_right hcond] at hstep
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      exact ⟨h, fun dst hdest => ⟨dst, hdest⟩⟩
    · have hcond : (slot != core.num.Usize.MAX) = true := by simpa using hmax
      rw [ite_eq_left hcond] at hstep
      obtain ⟨_, hrem, hstep⟩ := Library.bind_ok_inv hstep; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hstep
      obtain ⟨hr', hd'⟩ := places_remember_from_slot h heth hinv' hextra' hslotted hmax hrem
      exact ⟨hr', fun _ _ => hd'⟩

/-! ## 2. `Link::header` and `Link::wrap` -/

private theorem places_write_eth_header_frames {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink} {hop : fictionet_core.addresses.Address}
    {mac : Std.Array U8 6#usize} {out out1 : Slice U8} {k : U16} {hdrLen hdrLeast : Nat}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hdest : Link.destination Effect.Places.placesMem l hop = ok (some mac))
    (h14 : 14 ≤ out.length) (hwrite : write_header out mac l.address k = ok out1)
    (hlen14 : hdrLen = 14) (hleast60 : hdrLeast = 60)
    (pkt : Octets) (hk : k.val = if IsV4 pkt then 0x0800 else 0x86dd) :
    v.Frames p (octetsOf hop) pkt (assembleFrame (out1.val.take hdrLen) pkt hdrLeast) := by
  obtain ⟨o1, ho1, ho1v⟩ := LinkStationSend.ok_of_spec (LinkStationSend.write_header_spec out mac l.address k h14)
  obtain rfl := Library.ok_inj (hwrite.symm.trans ho1)
  have hd : mac.val.length = 6 := mac.property
  have hs : l.address.val.length = 6 := l.address.property
  have hb : (Wire.beBytes 2 k.val).length = 2 := rfl
  have htake : out1.val.take 14 = ether mac.val l.address.val k.val := by
    rw [ho1v, LinkStationSend.to_be16,
      List.take_append_of_le_length (by simp [hd, hs, hb]),
      List.take_of_length_le (by simp [hd, hs, hb])]
    rfl
  refine places_wrap_eth_frames h.at_port h heth hdest pkt _ ?_
  rw [hlen14, hleast60, htake, hk]
  simp only [assembleFrame, padding, ether, List.length_append, hd, hs]; rfl

/-- `Link::header` followed by `Link::wrap` on router `Places` preserves
`PlacesLinkStateRel`, yields exact header lengths (`0/0` on bare IP, `14/60` on
Ethernet), and witnesses `View.Frames` for every packet matching the next hop's
address family. -/
theorem places_header_wrap {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink}
    (req : fictionet_interface_packets.Frame U32)
    (h : PlacesLinkStateRel p set v l) :
    ∃ s l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        Effect.Places.placesMem l req = ok (s, l') ∧
      PlacesLinkStateRel p set v l' ∧
      match s with
      | .Now hdr =>
          hdr.len.val = (if set.device.medium = .Ip then 0 else 14) ∧
          hdr.least.val = (if set.device.medium = .Ip then 0 else 60) ∧
          ∀ (now : U64) (out : Slice U8),
            now.val = v.ms →
            max (hdr.len.val + req.bytes.val) hdr.least.val ≤ out.length →
            ∃ l'' out1,
              Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
                Effect.Places.placesMem l' now req out = ok (l'', out1) ∧
              out1.length = out.length ∧
              PlacesLinkStateRel p set (v.went (p, octetsOf req.next_hop)) l'' ∧
              ∀ pkt : Octets, pkt.length = req.bytes.val →
                (IsV4 pkt ↔ (octetsOf req.next_hop).length = 4) →
                v.Frames p (octetsOf req.next_hop) pkt
                  (assembleFrame (out1.val.take hdr.len.val) pkt hdr.least.val)
      | .Later => ∀ a, req.next_hop = .V4 a →
          core.num.U32.from_be_bytes a ≠ LINK_LOCAL_BROADCAST ∧
          l'.addresses_len ≠ 0#usize
      | .Never _ => True := by
  obtain ⟨s, l', hhdr, hl'inv, hl'extra, _, hnowWrap⟩ := places_header_bridge l req h.inv h.extra
  obtain ⟨res, hprep⟩ : ∃ res, Link.prepare_header Effect.Places.placesMem l req = ok (res, l') := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at hhdr
    obtain ⟨⟨res, _⟩, hp, hrest⟩ := Library.bind_ok_inv hhdr
    cases res <;> simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hrest <;> exact ⟨_, hrest.2 ▸ hp⟩
  obtain ⟨hl'rel, hdestPres⟩ := places_prepare_header_preserves h hl'inv hl'extra hprep
  refine ⟨s, l', hhdr, hl'rel, ?_⟩
  cases s with
  | Never _ => trivial
  | Later =>
    intro a hhop
    have hwait : Link.destination Effect.Places.placesMem l (.V4 a) = ok none ∧ l.addresses_len ≠ 0#usize := by
      cases (LinkEffect.header_effect Effect.Places.placesMem l req _).mp
          (LinkEffect.header_answer_of_ok Effect.Places.placesMem l l' req _ hhdr) with
      | v4 _ _ hhop' hsend =>
        rw [hhop] at hhop'; obtain rfl := fictionet_core.addresses.Address.V4.inj hhop'
        cases hsend with | waiting hd _ haddr => exact ⟨hd, haddr⟩
      | v6 _ _ _ hhop' _ => rw [hhop] at hhop'; cases hhop'
    refine ⟨fun heq => ?_, by rw [LinkEffect.header_frame Effect.Places.placesMem hhdr]; exact hwait.2⟩
    obtain ⟨_, hsl⟩ := (LinkEffect.destination_effect Effect.Places.placesMem l (.V4 a) none).mp hwait.1
    unfold Link.destination_slot at hsl
    simp only [lift, Std.bind_ok, heq, ↓reduceIte] at hsl
    cases (Library.ok_pair_inj hsl).1
  | Now hdr =>
    have hmed_hdr : hdr.len.val = (if set.device.medium = .Ip then 0 else 14) ∧
        hdr.least.val = (if set.device.medium = .Ip then 0 else 60) := by
      rcases h.medium_eq with ⟨hip, hset_ip⟩ | ⟨heth, hset_eth, _⟩
      · cases (LinkEffect.header_effect Effect.Places.placesMem l req _).mp
            (LinkEffect.header_answer_of_ok Effect.Places.placesMem l l' req _ hhdr) with
        | bare _ _ _ => simp [hset_ip]
        | v4 _ he _ _ | v6 _ _ he _ _ => rw [hip] at he; cases he
      · have heq := LinkLayerTop.header_ethernet heth hhdr
        subst heq; simp [hset_eth, LinkEffect.header_eq, LinkEffect.min_frame_eq]
    refine ⟨hmed_hdr.1, hmed_hdr.2, fun now out hnow hout => ?_⟩
    obtain ⟨_, _, hwrapFn⟩ := hnowWrap hdr rfl
    obtain ⟨l'', out1, hwrap, hl''inv, hl''extra, hout1Len, _⟩ :=
      hwrapFn now out (le_trans (Nat.le_max_left _ _) hout) (le_trans (Nat.le_max_right _ _) hout)
    refine ⟨l'', out1, hwrap, hout1Len, ?_⟩
    cases LinkEffect.wrap_to_run Effect.Places.placesMem hwrap with
    | bare hip =>
      have hset_ip : set.device.medium = .Ip := by
        rcases hl'rel.medium_eq with ⟨_, hs⟩ | ⟨he, _⟩
        · exact hs
        · rw [hip] at he; cases he
      exact ⟨placesLinkStateRel_went hl'rel (fun heth => by rw [hip] at heth; cases heth), fun pkt _ _ =>
        ⟨set, h.at_port, Or.inl ⟨hset_ip, by simp [assembleFrame, hmed_hdr.1, hmed_hdr.2, hset_ip]⟩⟩⟩
    | unknown heth hasked =>
      exfalso
      have hslotNone : Link.destination Effect.Places.placesMem l' req.next_hop = ok none := by
        cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
        | kept hsl _ | remembered hsl _ _ =>
          exact (LinkEffect.destination_effect Effect.Places.placesMem l' req.next_hop none).mpr ⟨_, hsl⟩
      have hl_eth : l.medium = .Ethernet := by rw [LinkEffect.header_frame Effect.Places.placesMem hhdr] at heth; exact heth
      obtain ⟨dst, hdst⟩ : ∃ dst, Link.destination Effect.Places.placesMem l req.next_hop = ok (some dst) := by
        cases (LinkEffect.header_effect Effect.Places.placesMem l req _).mp
            (LinkEffect.header_answer_of_ok Effect.Places.placesMem l l' req _ hhdr) with
        | bare _ _ hip => rw [hl_eth] at hip; cases hip
        | v4 _ _ hhop hsend => cases hsend with | resolved hd => rw [hhop]; exact ⟨_, hd⟩
        | v6 _ _ _ hhop hsend => cases hsend with | resolved _ hd => rw [hhop]; exact ⟨_, hd⟩
      obtain ⟨_, hdst'⟩ := hdestPres dst hdst
      rw [hdst'] at hslotNone; cases Library.ok_inj hslotNone
    | @resolved mac next _ _ heth hasked hwrote =>
      have hset_eth : set.device.medium = .Ethernet := by
        rcases hl'rel.medium_eq with ⟨hip, _⟩ | ⟨_, hs, _⟩
        · rw [heth] at hip; cases hip
        · exact hs
      have hlen14 : hdr.len.val = 14 := by rw [hmed_hdr.1, ite_eq_right (by rw [hset_eth]; simp)]
      have hleast60 : hdr.least.val = 60 := by rw [hmed_hdr.2, ite_eq_right (by rw [hset_eth]; simp)]
      have hdest_mac : Link.destination Effect.Places.placesMem l' req.next_hop = ok (some mac) := by
        cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
        | kept hsl _ | remembered hsl _ _ =>
          exact (LinkEffect.destination_effect Effect.Places.placesMem l' req.next_hop (some mac)).mpr ⟨_, hsl⟩
      have hnextRel : PlacesLinkStateRel p set v next ∧
          ∃ mac', Link.destination Effect.Places.placesMem next req.next_hop = ok (some mac') := by
        cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
        | kept _ _ => exact ⟨hl'rel, mac, hdest_mac⟩
        | @remembered _ slot _ hslotted hne hrem =>
          have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem l' next slot).mp hrem).frame
          have hinvN : PlacesLinkInv next := by
            rw [hfr]; exact { hl'rel.inv with device_mtu_min := hl'rel.inv.device_mtu_min }
          exact places_remember_from_slot hl'rel heth hinvN
            (Top.places_remember_neighbour_extra_inv hl'rel.extra hrem) hslotted hne hrem
      have hnext_addr : next.address = l'.address := by rw [LinkEffect.destination_for_send_frame hasked]
      have h14 : 14 ≤ out.length := by omega
      cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
      | bare hip => rw [LinkEffect.destination_for_send_frame hasked, heth] at hip; cases hip
      | @v4 a k _ _ hhop hkind hwrite =>
        rw [LinkEffect.ether_type_eq, hhop] at hkind; obtain rfl := Library.ok_inj hkind
        rw [hnext_addr] at hwrite
        exact ⟨placesLinkStateRel_went hnextRel.1 (fun hethN => let ⟨m, hm⟩ := hnextRel.2; places_not_pending_of_dest_some hnextRel.1 hethN hm), fun pkt _ hfam =>
          places_write_eth_header_frames hl'rel heth hdest_mac h14 hwrite hlen14 hleast60 pkt
            (by rw [ite_eq_left (hfam.mpr (by rw [hhop]; exact a.property))]; dsimp only [LinkEffect.etherTypeOf]; rw [LinkEffect.ipv4_eq]; rfl)⟩
      | @v6 a _ k _ _ hhop hwrap6 hkind hwrite =>
        unfold Link.wrapping6 at hwrap6
        obtain ⟨sAdv, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6; obtain ⟨_, _, hsend6⟩ := Library.bind_ok_inv hwrap6
        rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
        have hAdvRel := places_clock_deferral_preserves hnextRel.1
          (Effect.Interface.places_advance_inv hnextRel.1.inv
            (LinkEffect.advance_eq Effect.Places.placesMem next (Machines.callNow now)))
          (Top.places_advance_extra_inv hnextRel.1.extra
            (LinkEffect.advance_eq Effect.Places.placesMem next (Machines.callNow now))) rfl
          (by change next.now.val ≤ (LinkEffect.advancedNow next.now (Machines.callNow now)).val
              rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
          (fun _ => by
              change (LinkEffect.advancedNow next.now (Machines.callNow now)).val ≤ v.ms
              rw [LinkEffect.advancedNow_val]
              have hnextEth : next.medium = .Ethernet := by rw [LinkEffect.destination_for_send_frame hasked]; exact heth
              have h1 := (hnextRel.1.asked_inv hnextEth).now_le_ms
              have h2 : (Machines.callNow now).val ≤ v.ms := by rw [Machines.callNow_val, ← hnow]; omega
              omega)
        have hAdvEth : (LinkEffect.advancedLink next (Machines.callNow now)).medium = .Ethernet := by
          change next.medium = .Ethernet; rw [LinkEffect.destination_for_send_frame hasked]; exact heth
        have hAdvCoh := hAdvRel.coh hAdvEth
        have hk6 := places_sending6_preserves hAdvRel.inv hAdvRel.extra
          (by rw [hAdvEth]; simp) hAdvCoh.nd_failed_not_stale hsend6
        have hCoh6 : PlacesCacheCoherent p v l'' :=
          ⟨by unfold HintCoherent; rw [hk6.v4.1, hk6.v4.2.2.1]; exact hAdvCoh.hint_coherent,
           by unfold NeighboursReaches; rw [hk6.v4.1, hk6.v4.2.2.2.2.2]; exact hAdvCoh.neighbours_reaches,
           by rw [hk6.v4.2.2.2.1, hk6.v4.2.2.2.2.1]; exact hAdvCoh.broadcasts_valid,
           hk6.nd_failed_not_stale hAdvCoh.nd_failed_not_stale⟩
        have hdest6 : ∀ hop0 mac0, Link.destination Effect.Places.placesMem l'' hop0 = ok (some mac0) →
            v.Reaches p (Ways.addrOctets hop0) mac0.val := by
          intro hop0 mac0 hd0
          cases hop0 with
          | V4 a0 =>
            exact places_dest_v4_reaches_of_coherent hl''inv hCoh6 a0 mac0 hd0
          | V6 a0 =>
            by_cases hdis : l''.device_mtu < nd.MIN_LINK_MTU
            · obtain ⟨_, hslot6⟩ :=
                (LinkEffect.destination_effect Effect.Places.placesMem l'' (.V6 a0) (some mac0)).mp hd0
              unfold Link.destination_slot at hslot6; dsimp only at hslot6
              rw [LinkEffect.ipv6_disabled_eq, decide_eq_true hdis, Std.bind_ok, ite_eq_left rfl] at hslot6
              cases (Library.ok_pair_inj hslot6).1
            · have hon1 : Link.ipv6_disabled Effect.Places.placesMem l'' = ok false := by
                rw [LinkEffect.ipv6_disabled_eq, decide_eq_false hdis]
              have honA : Link.ipv6_disabled Effect.Places.placesMem
                  (LinkEffect.advancedLink next (Machines.callNow now)) = ok false := by
                rw [LinkEffect.ipv6_disabled_eq, ← hk6.cfg.2.2.1, decide_eq_false hdis]
              by_cases hmc6 : a0.val[0]'(by rw [a0.property]; decide) = 255#u8
              · have h1 := (LinkEffect.destination_effect Effect.Places.placesMem l'' (.V6 a0) _).mpr
                  ⟨core.num.Usize.MAX, LinkEffect.destination_slot_v6_group Effect.Places.placesMem l'' a0 hon1 hmc6⟩
                rw [h1] at hd0; obtain rfl := Option.some.inj (Library.ok_inj hd0)
                exact hAdvRel.dest_reaches hAdvEth (.V6 a0) _
                  ((LinkEffect.destination_effect Effect.Places.placesMem _ (.V6 a0) _).mpr
                    ⟨core.num.Usize.MAX, LinkEffect.destination_slot_v6_group Effect.Places.placesMem _ a0 honA hmc6⟩)
              · obtain ⟨_, hslot6⟩ :=
                  (LinkEffect.destination_effect Effect.Places.placesMem l'' (.V6 a0) (some mac0)).mp hd0
                unfold Link.destination_slot at hslot6
                obtain ⟨b0, hb0, hb0v⟩ := LinkStationSend.ok_of_spec
                  (Array.index_usize_spec a0 0#usize (by simp [a0.property]))
                have hb0ne : b0 ≠ 255#u8 := by rw [hb0v]; exact hmc6
                simp only [hon1, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hb0, hb0ne, lift] at hslot6
                obtain ⟨om, hom, hslot6⟩ := Library.bind_ok_inv hslot6
                obtain ⟨rfl, _⟩ := Library.ok_pair_inj hslot6
                exact broadcastFreeReaches_to_reaches rfl (hAdvRel.v6_resolved_reaches hAdvEth a0 mac0 (hk6.resolved_sub _ mac0 hom))
        have hRel6 : PlacesLinkStateRel p set (v.went (p, octetsOf req.next_hop)) l'' :=
          let hAdvOwn := hAdvRel.own_inv hAdvEth
          let hAdvUnt := hAdvRel.untested_inv hAdvEth
          let hAdvOwed := hAdvRel.owed_inv hAdvEth
          let hAdvW := hAdvRel.wanted_inv hAdvEth
          let hAdvAsk := hAdvRel.asked_inv hAdvEth
          let hAdvLk := hAdvRel.lookup_inv hAdvEth
          let hnpA := let ⟨m, hm⟩ := hnextRel.2
            places_not_pending_of_dest_some hAdvRel hAdvEth (by
              rw [hhop] at hm ⊢; rw [places_dest_v6_eq_of_fields rfl rfl]; exact hm)
          { at_port := hAdvRel.at_port
            inv := hl''inv
            extra := hl''extra
            bare_quiet := fun hip => by rw [hk6.cfg.1, hAdvEth] at hip; cases hip
            bare_no_lookups := fun hip => by rw [hk6.cfg.1, hAdvEth] at hip; cases hip
            coh := fun _ =>
              ⟨hCoh6.hint_coherent, hCoh6.neighbours_reaches, hCoh6.broadcasts_valid, hCoh6.nd_failed_not_stale⟩
            medium_eq := by rw [hk6.cfg.1, hk6.cfg.2.1]; exact hAdvRel.medium_eq
            mtu_eq := by rw [hk6.cfg.2.2.1]; exact hAdvRel.mtu_eq
            nd_mtu_eq := by rw [hk6.cfg.2.2.2.1, hk6.cfg.2.2.1]; exact hAdvRel.nd_mtu_eq
            v6_resolved_reaches := fun _ a0 mac0 hr =>
              hAdvRel.v6_resolved_reaches hAdvEth a0 mac0 (hk6.resolved_sub _ mac0 hr)
            dest_reaches := fun _ => hdest6
            own_inv := fun _ =>
              placesOwnInv_of_ports_eq (placesOwnInv_of_eq hAdvOwn hk6.own_cfg.1 hk6.own_cfg.2.1
                hk6.cfg.2.2.2.2.1 hk6.cfg.2.2.2.2.2 hk6.own_cfg.2.2.2.1 hk6.own_cfg.2.2.1 hk6.own_cfg.2.2.2.2) rfl
            untested_inv := fun _ =>
              placesUntestedInv_of_view_eq (placesUntestedInv_of_own_eq hAdvUnt hk6.cfg.2.2.2.2.1 hk6.cfg.2.2.2.2.2) rfl rfl rfl rfl rfl
            owed_inv := fun _ => hk6.owed_pres (hAdvRel.v6_resolved_reaches hAdvEth) hAdvOwed
            wanted_inv := fun _ =>
              { delay_wanted := fun n hn ha0 hf hr => by
                  rcases hk6.cache_step n hn ha0 with hold | ⟨_, _, _, hst | ⟨_, haddr⟩⟩
                  · by_cases heq : (core.num.U128.to_be_bytes n.address).val = octetsOf req.next_hop
                    · rw [(count_wanted_went_ge v p (octetsOf req.next_hop) _).1 heq]
                    · rw [(count_wanted_went_ge v p (octetsOf req.next_hop) _).2 heq]; exact hAdvW.delay_wanted n hold ha0 hf hr
                  · rw [hst] at hr; cases hr
                  · have heq : (core.num.U128.to_be_bytes n.address).val = octetsOf req.next_hop := by
                      rw [haddr, hhop, AddressOctets.u128_to_from]; rfl
                    rw [(count_wanted_went_ge v p (octetsOf req.next_hop) _).1 heq]
                probe_wanted := fun n hn ha0 hf hr => by
                  rcases hk6.cache_step n hn ha0 with hold | ⟨_, _, _, hst | ⟨hd, _⟩⟩
                  · obtain ⟨h1, h2, h3⟩ := hAdvW.probe_wanted n hold ha0 hf hr
                    refine ⟨h1, h2, ?_⟩
                    by_cases heq : (core.num.U128.to_be_bytes n.address).val = octetsOf req.next_hop
                    · rw [(count_wanted_went_ge v p (octetsOf req.next_hop) _).1 heq]; omega
                    · rw [(count_wanted_went_ge v p (octetsOf req.next_hop) _).2 heq]; exact h3
                  · rw [hst] at hr; cases hr
                  · rw [hd] at hr; cases hr
                unicast_ns_probe := fun n hn ha0 huni => by
                  rcases hk6.cache_step n hn ha0 with hold | ⟨_, _, hno, _⟩
                  · exact hAdvW.unicast_ns_probe n hold ha0 huni
                  · rw [hno] at huni; cases huni
                cache_valid := fun n hn ha0 => by
                  rcases hk6.cache_step n hn ha0 with hold | ⟨⟨old, hold, haeq, _⟩, _⟩
                  · exact hAdvW.cache_valid n hold ha0
                  · exact haeq ▸ hAdvW.cache_valid old hold (haeq.symm ▸ ha0) }
            asked_inv := fun _ =>
              ⟨hAdvAsk.spacing,
               fun a0 t hm h4 => by rw [hk6.v4.1, hk6.v4.2.2.2.2.2]; exact hAdvAsk.v4_backed a0 t hm h4,
               fun a0 t hm h16 => (hAdvAsk.v6_backed a0 t hm h16).elim
                 (fun hle => Or.inl (by rw [hk6.v4.2.2.2.2.2]; exact hle))
                 (fun ⟨addr, hnz, haeq, hrest⟩ => Or.inr ⟨addr, hnz, haeq, hk6.asked6_pres addr (min t (U64.max - 1)) hnz hrest⟩),
               fun n hn t ht => by rw [hk6.v4.1] at hn; rw [hk6.v4.2.2.2.2.2]; exact hAdvAsk.v4_asked_le_now n hn t ht,
               hk6.asked6_le_now hAdvAsk.v6_asked_le_now,
               by rw [hk6.v4.2.2.2.2.2]; exact hAdvAsk.now_le_ms⟩
            lookup_inv := fun _ =>
              { v4_used_tail := by rw [hk6.v4.1, hk6.v4.2.1]; exact hAdvLk.v4_used_tail
                v4_nb_nodup := by rw [hk6.v4.1]; exact hAdvLk.v4_nb_nodup
                v4_empty_asked := by rw [hk6.v4.1]; exact hAdvLk.v4_empty_asked
                v4_failed_le := by rw [hk6.v4.1, hk6.v4.2.2.2.2.2]; exact hAdvLk.v4_failed_le
                v4_lookups := fun n hn hp => by
                  rw [hk6.v4.1] at hn
                  obtain ⟨hw, hs, ha, hbh, hmc, lk, hlk, hhopL, hleft, hlast⟩ := hAdvLk.v4_lookups n hn hp
                  refine ⟨hw, hs, ha, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [hk6.v4.2.2.2.1, hk6.v4.2.2.2.2.1]; exact hbh,
                    hmc, lk, List.mem_filter.mpr ⟨hlk, decide_eq_true ?_⟩, hhopL, hleft, hlast⟩
                  intro heq; rw [hhopL] at heq; exact hnpA.1 n hn hp (congrArg Prod.snd heq)
                v6_lookups := fun n hn ha0 hf hr => by
                  rcases hk6.cache_step n hn ha0 with hold | ⟨_, _, _, hst | ⟨hd, _⟩⟩
                  · rw [hk6.cfg.2.2.1]
                    obtain ⟨hs, h1, h2, hmc, lk, hlk, hhopL, hleft, hsince, hsp⟩ := hAdvLk.v6_lookups n hold ha0 hf hr
                    refine ⟨hs, h1, h2, hmc, lk, List.mem_filter.mpr ⟨hlk, decide_eq_true ?_⟩, hhopL, hleft, hsince, hsp⟩
                    intro heq; rw [hhopL] at heq; exact hnpA.2 n hold ha0 hf hr (congrArg Prod.snd heq)
                  · rw [hst] at hr; cases hr
                  · rw [hd] at hr; cases hr } }
        rw [LinkEffect.ether_type_eq, hhop] at hkind; obtain rfl := Library.ok_inj hkind
        rw [hk6.cfg.2.1] at hwrite; dsimp only [LinkEffect.advancedLink] at hwrite; rw [hnext_addr] at hwrite
        exact ⟨hRel6, fun pkt _ hfam =>
          places_write_eth_header_frames hl'rel heth hdest_mac h14 hwrite hlen14 hleast60 pkt
            (by
              rw [ite_eq_right (fun hv4 => by
                have h4 := hfam.mp hv4; rw [hhop] at h4
                change a.val.length = 4 at h4; rw [a.property] at h4
                have h16 : (16#usize : Usize).val = 16 := rfl
                rw [h16] at h4; exact absurd h4 (by decide))]
              dsimp only [LinkEffect.etherTypeOf]; rw [LinkEffect.ipv6_eq]; rfl)⟩

/-- After `advance now`, `header` returning `.Now`, and `wrap now` on an IPv4
next hop, a subsequent `advance now` and `header` for the same IPv4 next hop
cannot return `.Later`. -/
theorem places_wrap_v4_no_later {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l0 l l1 l2 l3 l4 : PLink} {now : U64} {a : Std.Array U8 4#usize}
    {bytes bytes' : U32} {out out1 : Slice U8} {hdr}
    (h : PlacesLinkStateRel p set v l)
    (hadv0 : Link.advance Effect.Places.placesMem l0 now = ok l)
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem l { next_hop := .V4 a, bytes, tos := 0#u8 } = ok (.Now hdr, l1))
    (hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Effect.Places.placesMem l1 now { next_hop := .V4 a, bytes, tos := 0#u8 } out = ok (l2, out1))
    (hadv1 : Link.advance Effect.Places.placesMem l2 now = ok l3)
    (hhdr2 : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      Effect.Places.placesMem l3 { next_hop := .V4 a, bytes := bytes', tos := 0#u8 } = ok (.Later, l4)) :
    False := by
  rw [LinkEffect.advance_eq] at hadv0 hadv1
  obtain rfl := Library.ok_inj hadv0
  obtain rfl := Library.ok_inj hadv1
  obtain ⟨s0, l1', hhdr0, hl1inv, hl1extra, _, _⟩ := places_header_bridge _ { next_hop := .V4 a, bytes, tos := 0#u8 } h.inv h.extra
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr0)
  obtain ⟨res, hprep⟩ : ∃ res, Link.prepare_header Effect.Places.placesMem _ { next_hop := .V4 a, bytes, tos := 0#u8 } = ok (res, l1) := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at hhdr
    obtain ⟨⟨res, _⟩, hp, hrest⟩ := Library.bind_ok_inv hhdr
    cases res <;> simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hrest <;> exact ⟨_, hrest.2 ▸ hp⟩
  obtain ⟨hl1rel, hdestPres⟩ := places_prepare_header_preserves h hl1inv hl1extra hprep
  have hl1_fr := LinkEffect.header_frame Effect.Places.placesMem hhdr
  cases LinkEffect.wrap_to_run Effect.Places.placesMem hwrap with
  | bare hip =>
    cases (LinkEffect.header_effect Effect.Places.placesMem _ _ .Later).mp
        (LinkEffect.header_answer_of_ok Effect.Places.placesMem _ _ _ _ hhdr2) with
    | v4 _ heth _ _ | v6 _ _ heth _ _ =>
      change l1.medium = .Ethernet at heth; rw [hip] at heth; cases heth
  | unknown heth hasked =>
    have hslotNone : Link.destination Effect.Places.placesMem l1 (.V4 a) = ok none := by
      cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
      | kept hsl _ | remembered hsl _ _ =>
        exact (LinkEffect.destination_effect Effect.Places.placesMem l1 (.V4 a) none).mpr ⟨_, hsl⟩
    have hl_eth : (LinkEffect.advancedLink l0 now).medium = .Ethernet := by rw [hl1_fr] at heth; exact heth
    obtain ⟨dst, hdst⟩ : ∃ dst, Link.destination Effect.Places.placesMem (LinkEffect.advancedLink l0 now) (.V4 a) = ok (some dst) := by
      cases (LinkEffect.header_effect Effect.Places.placesMem _ _ _).mp
          (LinkEffect.header_answer_of_ok Effect.Places.placesMem _ _ _ _ hhdr) with
      | bare _ _ hip => rw [hl_eth] at hip; cases hip
      | v4 _ _ hhop hsend => cases hsend with | resolved hd => obtain rfl := fictionet_core.addresses.Address.V4.inj hhop; exact ⟨_, hd⟩
      | v6 _ _ _ hhop _ => cases hhop
    obtain ⟨_, hdst'⟩ := hdestPres dst hdst
    rw [hdst'] at hslotNone; cases Library.ok_inj hslotNone
  | @resolved mac next _ _ heth hasked hwrote =>
    cases LinkEffect.wrap_resolved_to_run Effect.Places.placesMem hwrote with
    | bare hip => rw [LinkEffect.destination_for_send_frame hasked, heth] at hip; cases hip
    | @v6 _ _ _ _ _ hhop _ _ _ => cases hhop
    | @v4 _ _ _ _ _ _ _ =>
      have hnext_now : l2.now = LinkEffect.advancedNow l0.now now := by
        rw [LinkEffect.destination_for_send_frame hasked, hl1_fr]; rfl
      have hadv_eq : LinkEffect.advancedLink l2 now = l2 := by
        unfold LinkEffect.advancedLink
        have hn : LinkEffect.advancedNow l2.now now = l2.now := by
          apply UScalar.eq_of_val_eq
          rw [LinkEffect.advancedNow_val, hnext_now, LinkEffect.advancedNow_val]
          omega
        cases l2; simp only [hn]
      rw [hadv_eq] at hhdr2
      have hdest_some : ∃ mac', Link.destination Effect.Places.placesMem l2 (.V4 a) = ok (some mac') := by
        cases LinkEffect.destination_for_send_to_run Effect.Places.placesMem hasked with
        | kept hsl _ => exact ⟨mac, (LinkEffect.destination_effect Effect.Places.placesMem l1 (.V4 a) (some mac)).mpr ⟨_, hsl⟩⟩
        | @remembered _ slot _ hslotted hne hrem =>
          have hfr := ((LinkEffect.remember_neighbour_effect Effect.Places.placesMem l1 l2 slot).mp hrem).frame
          have hinvN : PlacesLinkInv l2 := by
            rw [hfr]; exact { hl1rel.inv with device_mtu_min := hl1rel.inv.device_mtu_min }
          exact (places_remember_from_slot hl1rel heth hinvN
            (Top.places_remember_neighbour_extra_inv hl1rel.extra hrem) hslotted hne hrem).2
      obtain ⟨mac', hmac'⟩ := hdest_some
      cases (LinkEffect.header_effect Effect.Places.placesMem l2 _ .Later).mp
          (LinkEffect.header_answer_of_ok Effect.Places.placesMem l2 _ _ _ hhdr2) with
      | v4 _ _ hhop hsend =>
        obtain rfl := fictionet_core.addresses.Address.V4.inj hhop
        cases hsend with
        | waiting hd _ _ => rw [hmac'] at hd; cases Library.ok_inj hd
      | v6 _ _ _ hhop _ => cases hhop



attribute [local instance] Classical.propDecidable

theorem packets_addrOctets_eq (a : fictionet_core.addresses.Address) :
    Packets.addrOctets a = octetsOf a := by cases a <;> rfl

theorem cidrMatch_list_eq {xs ys : List IpCidr} (h : List.Forall₂ Ways.CidrMatch xs ys) : xs = ys := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hm _ ih =>
    have hab : a = b := by
      obtain ⟨ha, hl, _⟩ := hm
      have haddr : a.address = b.address := Ways.addrOctets_inj (ha.trans (places_addrOctets_eq _).symm)
      cases a; cases b; simp only at haddr hl; subst haddr; subst hl; rfl
    rw [hab, ih]

private theorem listed_loop_spec (s : Slice IpCidr) (addr : fictionet_core.addresses.Address) :
    ∀ (k : Nat) (at_ : Usize), s.val.length - at_.val = k → at_.val ≤ s.val.length →
      interface.listed_loop s addr at_ = ok (decide (∃ j, at_.val ≤ j ∧ j < s.val.length ∧ (s.val[j]?).map (·.address) = some addr)) := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    rw [interface.listed_loop.eq_1, ite_eq_right (by scalar_tac)]
    have hf : ¬ (∃ j, at_.val ≤ j ∧ j < s.val.length ∧ (s.val[j]?).map (·.address) = some addr) := fun ⟨j, h1, h2, _⟩ => by omega
    rw [decide_eq_false hf]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len s := by scalar_tac
    have hlt' : at_.val < s.val.length := by omega
    have hidx : Slice.index_usize s at_ = ok (s.val[at_.val]'hlt') := by simp [Slice.index_usize, hlt']
    rw [interface.listed_loop.eq_1, ite_eq_left hlt, hidx, Std.bind_ok, fictionet_core.addresses.Cidr.impl.address,
      Std.bind_ok, Packets.same_spec, Std.bind_ok]
    by_cases heq : (s.val[at_.val]'hlt').address = addr
    · have ht : Packets.addrOctets (s.val[at_.val]'hlt').address = Packets.addrOctets addr := by rw [heq]
      rw [decide_eq_true ht, ite_eq_left rfl]; congr 1
      exact (decide_eq_true ⟨at_.val, le_refl _, hlt', by rw [List.getElem?_eq_getElem hlt', Option.map_some, heq]⟩).symm
    · have hf : Packets.addrOctets (s.val[at_.val]'hlt').address ≠ Packets.addrOctets addr := fun h =>
        heq (Ways.addrOctets_inj (by rw [places_addrOctets_eq, places_addrOctets_eq, ← packets_addrOctets_eq, ← packets_addrOctets_eq]; exact h))
      rw [decide_eq_false hf, ite_eq_right Bool.false_ne_true]
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len s) hlt
      rw [hat1, Std.bind_ok, ih at1 (by scalar_tac) (by scalar_tac)]; congr 1
      apply decide_eq_decide.mpr; constructor
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by scalar_tac, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩
        by_cases hj : j = at_.val
        · subst hj; rw [List.getElem?_eq_getElem hlt', Option.map_some] at h3; exact absurd (Option.some.inj h3) heq
        · exact ⟨j, by scalar_tac, h2, h3⟩

theorem listed_spec (s : Slice IpCidr) (addr : fictionet_core.addresses.Address) :
    interface.listed s addr = ok (decide (∃ c ∈ s.val, c.address = addr)) := by
  unfold interface.listed
  rw [listed_loop_spec s addr s.val.length 0#usize (by simp) (Nat.zero_le _)]
  congr 1
  apply decide_eq_decide.mpr; constructor
  · rintro ⟨j, -, hj, hget⟩; rw [List.getElem?_eq_getElem hj, Option.map_some] at hget
    exact ⟨s.val[j]'hj, List.getElem_mem hj, Option.some.inj hget⟩
  · rintro ⟨c, hc, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, Nat.zero_le _, hj, by rw [List.getElem?_eq_getElem hj, Option.map_some]⟩

private theorem lists_anycast_loop_spec (s : Slice IpCidr) (addr : fictionet_core.addresses.Address) :
    ∀ (k : Nat) (at_ : Usize), s.val.length - at_.val = k → at_.val ≤ s.val.length →
      interface.lists_anycast_loop s addr at_ =
        ok (decide (∃ j, at_.val ≤ j ∧ j < s.val.length ∧
          ∃ c, s.val[j]? = some c ∧ AnycastOf (octetsOf c.address) c.length.val (octetsOf addr))) := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    rw [interface.lists_anycast_loop.eq_1, ite_eq_right (by scalar_tac)]
    have hf : ¬ (∃ j, at_.val ≤ j ∧ j < s.val.length ∧ ∃ c, s.val[j]? = some c ∧ AnycastOf (octetsOf c.address) c.length.val (octetsOf addr)) :=
      fun ⟨j, h1, h2, _⟩ => by omega
    rw [decide_eq_false hf]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < Slice.len s := by scalar_tac
    have hlt' : at_.val < s.val.length := by omega
    have hidx : Slice.index_usize s at_ = ok (s.val[at_.val]'hlt') := by simp [Slice.index_usize, hlt']
    obtain ⟨o, ho, hosp⟩ := Packets.anycast_of_spec (s.val[at_.val]'hlt')
    obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len s) hlt
    rw [interface.lists_anycast_loop.eq_1, ite_eq_left hlt, hidx, Std.bind_ok, ho, Std.bind_ok]
    cases o with
    | none =>
      dsimp only; rw [hat1, Std.bind_ok, ih at1 (by scalar_tac) (by scalar_tac)]
      congr 1
      apply decide_eq_decide.mpr; constructor
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by scalar_tac, h2, h3⟩
      · rintro ⟨j, h1, h2, c, hgc, hany⟩
        by_cases hj : j = at_.val
        · subst hj; rw [List.getElem?_eq_getElem hlt'] at hgc; obtain rfl := Option.some.inj hgc
          rw [← packets_addrOctets_eq, ← packets_addrOctets_eq] at hany
          have := (hosp addr).mpr hany; cases this
        · exact ⟨j, by scalar_tac, h2, c, hgc, hany⟩
    | some anyc =>
      dsimp only; rw [Packets.same_spec, Std.bind_ok]
      by_cases heq : anyc = addr
      · subst heq
        rw [decide_eq_true rfl, ite_eq_left rfl]; congr 1
        have hany := (hosp anyc).mp rfl
        rw [packets_addrOctets_eq, packets_addrOctets_eq] at hany
        exact (decide_eq_true ⟨at_.val, le_refl _, hlt', _, List.getElem?_eq_getElem hlt', hany⟩).symm
      · have hf : Packets.addrOctets anyc ≠ Packets.addrOctets addr := fun h =>
          heq (Ways.addrOctets_inj (by rw [places_addrOctets_eq, places_addrOctets_eq, ← packets_addrOctets_eq, ← packets_addrOctets_eq]; exact h))
        rw [decide_eq_false hf, ite_eq_right Bool.false_ne_true, hat1, Std.bind_ok, ih at1 (by scalar_tac) (by scalar_tac)]
        congr 1; apply decide_eq_decide.mpr; constructor
        · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by scalar_tac, h2, h3⟩
        · rintro ⟨j, h1, h2, c, hgc, hany⟩
          by_cases hj : j = at_.val
          · subst hj; rw [List.getElem?_eq_getElem hlt'] at hgc; obtain rfl := Option.some.inj hgc
            rw [← packets_addrOctets_eq, ← packets_addrOctets_eq] at hany
            exact absurd (Option.some.inj ((hosp addr).mpr hany)) heq
          · exact ⟨j, by scalar_tac, h2, c, hgc, hany⟩

theorem lists_anycast_spec (s : Slice IpCidr) (addr : fictionet_core.addresses.Address) :
    interface.lists_anycast s addr =
      ok (decide (∃ c ∈ s.val, AnycastOf (octetsOf c.address) c.length.val (octetsOf addr))) := by
  unfold interface.lists_anycast
  rw [lists_anycast_loop_spec s addr s.val.length 0#usize (by simp) (Nat.zero_le _)]
  congr 1
  apply decide_eq_decide.mpr; constructor
  · rintro ⟨j, -, hj, c, hgc, hany⟩; exact ⟨c, List.mem_of_getElem? hgc, hany⟩
  · rintro ⟨c, hc, hany⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact ⟨j, Nat.zero_le _, hj, _, List.getElem?_eq_getElem hj, hany⟩

theorem mem_own_iff_exists_cidr {R : Type} {p : Nat} {set : PortSet} {v : View R}
    (hat : v.At p set) (a : Octets) :
    a ∈ v.own p ↔ ∃ c ∈ set.addrs, octetsOf c.address = a := by
  unfold View.own; rw [hat]; simp only [List.mem_map]

theorem v4_octets_eq_iff (a : U32) (c : fictionet_core.addresses.Address) :
    octetsOf c = (core.num.U32.to_be_bytes a).val ↔ c = .V4 (core.num.U32.to_be_bytes a) := by
  cases c with
  | V4 o =>
    constructor
    · intro h; exact congrArg fictionet_core.addresses.Address.V4 ((Array.eq_iff o _).mpr h)
    · intro h; cases h; rfl
  | V6 o =>
    constructor
    · intro h; have hl := congrArg List.length h; simp [octetsOf, o.property, (core.num.U32.to_be_bytes a).property] at hl
    · intro h; cases h

theorem v6_octets_eq_iff (a : U128) (c : fictionet_core.addresses.Address) :
    octetsOf c = (core.num.U128.to_be_bytes a).val ↔ c = .V6 (core.num.U128.to_be_bytes a) := by
  cases c with
  | V6 o =>
    constructor
    · intro h; exact congrArg fictionet_core.addresses.Address.V6 ((Array.eq_iff o _).mpr h)
    · intro h; cases h; rfl
  | V4 o =>
    constructor
    · intro h; have hl := congrArg List.length h; simp [octetsOf, o.property, (core.num.U128.to_be_bytes a).property] at hl
    · intro h; cases h

theorem answersFor_of_at {R : Type} {p : Nat} {set : PortSet} {v : View R}
    (hat : v.At p set) (a : Octets) :
    v.AnswersFor p a ↔ ∃ c ∈ set.addrs, octetsOf c.address = a ∨ AnycastOf (octetsOf c.address) c.length.val a := by
  unfold View.AnswersFor View.Has
  constructor
  · rintro ⟨own, n, ⟨set1, hat1, c, hc, rfl, rfl⟩, hdisj⟩
    unfold View.At at hat hat1; rw [hat] at hat1; obtain rfl := Option.some.inj (Option.some.inj hat1)
    exact ⟨c, hc, hdisj.imp Eq.symm id⟩
  · rintro ⟨c, hc, hdisj⟩
    exact ⟨octetsOf c.address, c.length.val, ⟨set, hat, c, hc, rfl, rfl⟩, hdisj.imp Eq.symm id⟩

theorem replaceBase_of_fields {l0 l1 l2 : PLink} (hb : PlacesReplaceBase l0 l1) (now : U64)
    (h : l2.medium = l1.medium ∧ l2.address = l1.address ∧ l2.device_mtu = l1.device_mtu ∧
      l2.nd.link_mtu = l1.nd.link_mtu ∧ l2.nd.cache = l1.nd.cache ∧ l2.nd.ns_unheld = l1.nd.ns_unheld ∧
      l2.nd.retrans_ms = l1.nd.retrans_ms ∧ l2.unreachable_ms = l1.unreachable_ms ∧
      l2.neighbours = l1.neighbours ∧ l2.neighbours_used = l1.neighbours_used ∧
      l2.neighbour_hint = l1.neighbour_hint ∧ l2.ipv4_broadcasts = l1.ipv4_broadcasts ∧
      l2.broadcasts_len = l1.broadcasts_len ∧ l2.receive_limit = l1.receive_limit ∧
      (LinkEffect.advancedLink l1 now).now.val ≤ l2.now.val) :
    PlacesReplaceBase l0 l2 :=
  (hb.trans (PlacesReplaceBase.advance hb.medium now)).trans
    ⟨h.1.trans hb.medium, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Per-row DAD sync invariant used during `Used::replace`. -/
def ReplaceDadRowInv {R : Type} (p : Nat) (w : View R) (x : nd.Own) : Prop :=
  (x.state = .Tentative → x.dad.sent = 0#u32 → (p, (core.num.U128.to_be_bytes x.address).val) ∈ w.untested) ∧
  (x.state = .Tentative → x.dad.sent ≠ 0#u32 → (p, (core.num.U128.to_be_bytes x.address).val, x.last.val, nonceOpt x.nonce) ∈ w.tested) ∧
  (x.state = .Tentative → ∀ t optN, (p, (core.num.U128.to_be_bytes x.address).val, t, optN) ∈ w.tested →
    x.dad.sent ≠ 0#u32 ∧ optN = nonceOpt x.nonce ∧ t = x.last.val) ∧
  (x.state = .Tentative → x.nonce.val < 2 ^ 48) ∧
  (x.state = .Duplicate → x.anycast = false ∧ (p, (core.num.U128.to_be_bytes x.address).val) ∈ w.failed) ∧
  (x.state ≠ .Duplicate → (p, (core.num.U128.to_be_bytes x.address).val) ∉ w.failed) ∧
  (x.state = .Assigned → x.anycast = false →
    (∃ t optN, (p, (core.num.U128.to_be_bytes x.address).val, t, optN) ∈ w.tested) ∧
    ∀ t optN, (p, (core.num.U128.to_be_bytes x.address).val, t, optN) ∈ w.tested → t + 1000 ≤ w.ms)

theorem anycastOf_eq_subnetAnycast {own a : Octets} {n : Nat}
    (hany : AnycastOf own n a) :
    own.length = 16 ∧ n < 127 ∧ a = subnetAnycast own n := by
  obtain ⟨ha16, hn127, ⟨hown_len, hcov⟩, hmod⟩ := hany
  have hown16 : own.length = 16 := hown_len.trans ha16
  refine ⟨hown16, hn127, ?_⟩
  have ha_lt : Wire.beNat a < 2 ^ 128 := by
    have := Wire.beNat_lt a; rw [ha16] at this; simpa using this
  have hown_lt : Wire.beNat own < 2 ^ 128 := by
    have := Wire.beNat_lt own; rw [hown16] at this; simpa using this
  simp only [FictionetSpec.Router.Route.covers, ha16, show 8 * 16 = 128 from rfl,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hown_lt] at hcov
  have ha_eq : Wire.beNat a = Wire.beNat own / 2 ^ (128 - n) * 2 ^ (128 - n) := by
    have hdm := Nat.div_add_mod (Wire.beNat a) (2 ^ (128 - n))
    rw [hcov.2, hmod, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  unfold subnetAnycast
  rw [← ha_eq, ← ha16, Wire.beBytes_beNat]

theorem subnetAnycast_anycastOf {own : Octets} {n : Nat}
    (h16 : own.length = 16) (hn : n < 127) :
    AnycastOf own n (subnetAnycast own n) := by
  have hown_lt : Wire.beNat own < 2 ^ 128 := by
    have := Wire.beNat_lt own; rw [h16] at this; simpa using this
  have hpos : 0 < 2 ^ (128 - n) := Nat.pow_pos (by decide)
  have hval_lt : Wire.beNat own / 2 ^ (128 - n) * 2 ^ (128 - n) < 2 ^ 128 := by
    have hle := Nat.div_mul_le_self (Wire.beNat own) (2 ^ (128 - n)); omega
  have hbe : Wire.beNat (subnetAnycast own n) = Wire.beNat own / 2 ^ (128 - n) * 2 ^ (128 - n) := by
    unfold subnetAnycast; rw [Wire.beNat_beBytes]; exact Nat.mod_eq_of_lt (by simpa using hval_lt)
  refine ⟨by simp [subnetAnycast, Wire.beBytes], hn, ⟨by simp [subnetAnycast, Wire.beBytes, h16], ?_⟩, ?_⟩
  · simp only [FictionetSpec.Router.Route.covers, show (subnetAnycast own n).length = 16 by simp [subnetAnycast, Wire.beBytes],
      show 8 * 16 = 128 from rfl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
      hbe, Nat.mod_eq_of_lt hval_lt, Nat.mod_eq_of_lt hown_lt, Nat.mul_div_cancel _ hpos]
    exact ⟨by omega, trivial⟩
  · rw [hbe]; exact Nat.mul_mod_left _ _

theorem held4_lt4 {R : Type} {p : Nat} {set' : PortSet} {v' : View R}
    (hat' : v'.At p set') (hn4 : (IpGiven.fours set'.addrs).length ≤ 4)
    (hs : List U32) (a : U32) (hnd : hs.Nodup)
    (hsub : ∀ x ∈ hs, (core.num.U32.to_be_bytes x).val ∈ v'.own p)
    (ha : (core.num.U32.to_be_bytes a).val ∈ v'.own p) (hnot : a ∉ hs) : hs.length < 4 := by
  have hcard : (a :: hs).length ≤ ((IpGiven.fours set'.addrs).map (·.address)).length := by
    have hnd' : (a :: hs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hsub' : ∀ x ∈ a :: hs, x ∈ (IpGiven.fours set'.addrs).map (·.address) := fun x hx => by
      have hown_x : (core.num.U32.to_be_bytes x).val ∈ v'.own p := by
        rcases List.mem_cons.mp hx with rfl | hx'; exacts [ha, hsub x hx']
      obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat' _).mp hown_x
      have hcv4 := (v4_octets_eq_iff x c.address).mp hce
      exact List.mem_map.mpr ⟨⟨core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x), c.length⟩,
        List.mem_filterMap.mpr ⟨c, hc, by simp [hcv4]⟩, AddressOctets.u32_from_to x⟩
    exact List.Subperm.length_le (List.subperm_of_subset hnd' hsub')
  rw [List.length_cons, List.length_map] at hcard; omega

/-- One `Used::withdraw` step on Ethernet inside `Used::replace`. -/
theorem places_used_withdraw_step {D : Type} {l0 : PLink} {u u' : interface.Used D}
    {now : U64} {ms : Nat} {addr : fictionet_core.addresses.Address}
    (hnow_le : now.val ≤ ms)
    (hi : RouterProofs.Effect.Interface.PlacesLinkInv u.link) (hx : Top.ExtraSettleInv u.link)
    (hb : PlacesReplaceBase l0 u.link) (hnowu : u.link.now.val ≤ ms)
    (hnd : ((u.link.nd.own.val.take u.link.nd.own_len.val).map nd.Own.address).Nodup)
    (hw : interface.Used.withdraw u now addr = ok u') :
    RouterProofs.Effect.Interface.PlacesLinkInv u'.link ∧ Top.ExtraSettleInv u'.link ∧
    PlacesReplaceBase l0 u'.link ∧ u'.link.now.val ≤ ms ∧
    (owedList u'.link).Sublist (owedList u.link) ∧
    (match addr with
      | .V4 o =>
          u'.link.addresses.val.take u'.link.addresses_len.val =
            (u.link.addresses.val.take u.link.addresses_len.val).erase (core.num.U32.from_be_bytes o) ∧
          u'.link.nd.own.val.take u'.link.nd.own_len.val = u.link.nd.own.val.take u.link.nd.own_len.val ∧
          owedList u'.link = (owedList u.link).filter (fun item => !LinkEffect.claims (core.num.U32.from_be_bytes o) item)
      | .V6 o =>
          u'.link.addresses.val.take u'.link.addresses_len.val = u.link.addresses.val.take u.link.addresses_len.val ∧
          u'.link.nd.own.val.take u'.link.nd.own_len.val =
            (u.link.nd.own.val.take u.link.nd.own_len.val).filter (fun x => x.address != core.num.U128.from_be_bytes o) ∧
          owedList u'.link = (owedList u.link).filter (fun item => !LinkEffect.advertises (core.num.U128.from_be_bytes o) item)) := by
  have hadv_now_le : ∀ {l : PLink}, l.now.val ≤ ms → (LinkEffect.advancedLink l now).now.val ≤ ms := fun {l} hl => by
    change (LinkEffect.advancedNow l.now now).val ≤ ms
    rw [LinkEffect.advancedNow_val]; omega
  unfold interface.Used.withdraw at hw
  cases addr with
  | V4 o =>
    simp only [Std.lift, Std.bind_ok] at hw
    obtain ⟨⟨_, l'⟩, hcall, hok2⟩ := Library.bind_ok_inv hw; obtain rfl := Library.ok_inj hok2
    have hi' := Top.places_call_inv now u.link _ _ l' hi hcall
    have hx' := Top.places_call_extra_inv hi hx hcall
    let s1 := LinkEffect.advancedLink u.link now
    have hadv : Link.advance Effect.Places.placesMem u.link now = ok s1 := LinkEffect.advance_eq _ _ _
    have ha4 : Link.address4 Effect.Places.placesMem s1 (.Withdraw (core.num.U32.from_be_bytes o)) = ok l' := by
      unfold Link.call at hcall; rw [hadv, Std.bind_ok] at hcall
      obtain ⟨l2, h2, hok3⟩ := Library.bind_ok_inv hcall; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok3; exact h2
    have hi1 := Effect.Interface.places_advance_inv hi hadv
    obtain ⟨hfr, hheld, howed⟩ := places_address4_spec hi1.addresses_len_le hi1.owed_start_lt hi1.owed_len_le ha4
    have hb' : PlacesReplaceBase l0 l' := replaceBase_of_fields hb now (by rw [hfr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩)
    refine ⟨hi', hx', hb', by rw [hfr]; exact hadv_now_le hnowu, howed ▸ List.filter_sublist, hheld, ?_, howed⟩
    change l'.nd.own.val.take l'.nd.own_len.val = _; rw [hfr]; rfl
  | V6 o =>
    simp only [Std.lift, Std.bind_ok] at hw
    obtain ⟨⟨_, l'⟩, hcall, hok2⟩ := Library.bind_ok_inv hw; obtain rfl := Library.ok_inj hok2
    have hi' := Top.places_call_inv now u.link _ _ l' hi hcall
    have hx' := Top.places_call_extra_inv hi hx hcall
    let s1 := LinkEffect.advancedLink u.link now
    have hadv : Link.advance Effect.Places.placesMem u.link now = ok s1 := LinkEffect.advance_eq _ _ _
    have hreq : discovery.Link.request Effect.Places.placesMem s1 s1.now (.Withdraw (core.num.U128.from_be_bytes o)) = ok l' := by
      unfold Link.call at hcall; rw [hadv, Std.bind_ok] at hcall
      obtain ⟨l2, h2, hok3⟩ := Library.bind_ok_inv hcall; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok3; exact h2
    have hi1 := Effect.Interface.places_advance_inv hi hadv
    obtain ⟨hfr, hrows, howed⟩ := places_request_withdraw_spec hi1 hnd hreq
    have hb' : PlacesReplaceBase l0 l' := replaceBase_of_fields hb now (by rw [hfr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩)
    refine ⟨hi', hx', hb', by rw [hfr]; exact hadv_now_le hnowu, howed ▸ List.filter_sublist, ?_, hrows, howed⟩
    change l'.addresses.val.take l'.addresses_len.val = _; rw [hfr]; rfl

/-- Installing a distinct IPv6 address via `Used::install` preserves any existing `nd.Own` row
with a different address. -/
theorem places_used_install_v6_preserves_other {D : Type} {u u' : interface.Used D}
    {now : U64} {ob : Std.Array U8 16#usize} {anyc : Bool} {x : nd.Own}
    (heth : u.link.medium = .Ethernet)
    (hi : RouterProofs.Effect.Interface.PlacesLinkInv u.link) (hx : Top.ExtraSettleInv u.link)
    (hnd : ((u.link.nd.own.val.take u.link.nd.own_len.val).map nd.Own.address).Nodup)
    (hmem : x ∈ u.link.nd.own.val.take u.link.nd.own_len.val)
    (hne : x.address ≠ core.num.U128.from_be_bytes ob)
    (hins : interface.Used.install u now (.V6 ob) anyc = ok u') :
    x ∈ u'.link.nd.own.val.take u'.link.nd.own_len.val := by
  unfold interface.Used.install at hins; simp only [Std.lift, Std.bind_ok] at hins
  obtain ⟨⟨_, l'⟩, hcall, hok2⟩ := Library.bind_ok_inv hins; obtain rfl := Library.ok_inj hok2
  let s1 := LinkEffect.advancedLink u.link now
  have hadv : Link.advance Effect.Places.placesMem u.link now = ok s1 := LinkEffect.advance_eq _ _ _
  have hreq : discovery.Link.request Effect.Places.placesMem s1 s1.now (.Install (core.num.U128.from_be_bytes ob) anyc none none) = ok l' := by
    unfold Link.call at hcall; rw [hadv, Std.bind_ok] at hcall
    obtain ⟨l2, h2, hok3⟩ := Library.bind_ok_inv hcall; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok3; exact h2
  obtain ⟨_, _, _, _, _, hrows⟩ := places_request_install_spec (show s1.medium = .Ethernet from heth)
    (Effect.Interface.places_advance_inv hi hadv) (Top.places_advance_extra_inv hx hadv) hnd hreq
  rcases hrows with ⟨_, hsame⟩ | ⟨_, hfilt⟩ | ⟨_, _, _, _, _, _, _, _, hcons⟩
  · exact hsame ▸ hmem
  · exact hfilt ▸ List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hne⟩
  · exact hcons ▸ List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hne⟩)

/-- `PlacesOwedInv` conversion after `replace_loop0` finishes. -/
theorem places_replace_loop0_owed {R : Type} {p : Nat} {set set' : PortSet} {v v' : View R} {l0 l1 : PLink}
    (hat : v.At p set) (hat' : v'.At p set') (hheard : v'.heard = v.heard) (howed_v : v'.owed = v.owed)
    (howed0 : PlacesOwedInv p v l0) (howsub1 : (owedList l1).Sublist (owedList l0))
    (howf1 : ∀ item ∈ owedList l1,
      match item with
      | .Arp a => ∀ c ∈ set.addrs.take set.addrs.length, octetsOf c.address = (core.num.U32.to_be_bytes a.sender).val →
          (core.num.U32.to_be_bytes a.sender).val ∈ v'.own p
      | .Nd m => match m.header with
        | .NeighborAdvertisement _ _ _ tgt =>
            (∀ c ∈ set.addrs.take set.addrs.length, octetsOf c.address = (core.num.U128.to_be_bytes tgt).val → (core.num.U128.to_be_bytes tgt).val ∈ v'.own p) ∧
            ((core.num.U128.to_be_bytes tgt).val ∉ v.own p →
              ∀ c ∈ set.addrs.take set.addrs.length, AnycastOf (octetsOf c.address) c.length.val (core.num.U128.to_be_bytes tgt).val →
                v'.AnswersFor p (core.num.U128.to_be_bytes tgt).val)
        | _ => True) :
    PlacesOwedInv p v' l1 := by
  obtain ⟨qs, hqsub, hqf2⟩ := howed0
  obtain ⟨qs1, hqs1_sub, hqf2_1⟩ := forall₂_sublist_left hqf2 howsub1
  refine ⟨qs1, (hqs1_sub.map _).trans (howed_v.symm ▸ hqsub), ?_⟩
  have hconv : ∀ {xs ys}, List.Forall₂ (OwedItemMatches p v) xs ys →
      (∀ item ∈ xs, item ∈ owedList l1) → List.Forall₂ (OwedItemMatches p v') xs ys := by
    intro xs ys hf2 hmem
    induction hf2 with
    | nil => exact .nil
    | @cons item q xs ys hm hrest ih =>
      refine .cons ?_ (ih fun z hz => hmem z (List.mem_cons_of_mem _ hz))
      have hcond := howf1 item (hmem item (List.mem_cons_self ..))
      cases item with
      | Arp a =>
        obtain ⟨hop, hsnd, hcar⟩ := hm
        obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat _).mp hsnd
        exact ⟨hop, hcond c (by rw [List.take_length]; exact hc) hce, hcar⟩
      | Nd m =>
        obtain ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst, hreach⟩ := hm
        dsimp only at hcond; rw [hh] at hcond
        have hans' : v'.AnswersFor p (core.num.U128.to_be_bytes tgt).val := by
          by_cases hin : (core.num.U128.to_be_bytes tgt).val ∈ v.own p
          · obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr hat _).mp hin
            obtain ⟨c', hc', hce'⟩ := (mem_own_iff_exists_cidr hat' _).mp (hcond.1 c (by rw [List.take_length]; exact hc) hce)
            exact (answersFor_of_at hat' _).mpr ⟨c', hc', Or.inl hce'⟩
          · obtain ⟨c, hc, hdisj⟩ := (answersFor_of_at hat _).mp hans
            rcases hdisj with hce | hany
            · exact absurd ((mem_own_iff_exists_cidr hat _).mpr ⟨c, hc, hce⟩) hin
            · exact hcond.2 hin c (by rw [List.take_length]; exact hc) hany
        have hreach' : BroadcastFreeReaches p v' (core.num.U128.to_be_bytes m.destination).val m.to.val := by
          rcases hreach with h1 | h2 | h3 | ⟨f, hf, hcl⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨f, hheard ▸ hf, hcl⟩))
        exact ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans', hcar, hty, hpt, hdst, hreach'⟩
  exact hconv hqf2_1 (fun _ hx => hx)

theorem own_nodup_to_list {R : Type} {p : Nat} {v : View R} {l : PLink}
    (hinv : RouterProofs.Effect.Interface.PlacesLinkInv l) (hown : PlacesOwnInv p v l) :
    ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have h8 : l.nd.own.val.length = 8 := l.nd.own.property
  have hl : ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).length = l.nd.own_len.val := by
    rw [List.length_map, List.length_take, h8, Nat.min_eq_left hinv.own_len_le]
  have hi : i.val < l.nd.own_len.val := lt_of_lt_of_eq i.isLt hl
  have hj : j.val < l.nd.own_len.val := lt_of_lt_of_eq j.isLt hl
  by_contra hne
  have hneq : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hgi : l.nd.own.val[i.val]? = some (l.nd.own.val[i.val]'(by have := hinv.own_len_le; omega)) :=
    List.getElem?_eq_getElem (by have := hinv.own_len_le; omega)
  have hgj : l.nd.own.val[j.val]? = some (l.nd.own.val[j.val]'(by have := hinv.own_len_le; omega)) :=
    List.getElem?_eq_getElem (by have := hinv.own_len_le; omega)
  exact hown.own_nodup i.val j.val hi hj hneq _ _ hgi hgj (by simpa using hij)

theorem own_nodup_of_list {l : PLink}
    (hinv : RouterProofs.Effect.Interface.PlacesLinkInv l)
    (hnd : ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup) :
    ∀ j1 j2, j1 < l.nd.own_len.val → j2 < l.nd.own_len.val → j1 ≠ j2 →
      ∀ o1 o2, l.nd.own.val[j1]? = some o1 → l.nd.own.val[j2]? = some o2 →
      o1.address ≠ o2.address := by
  intro j1 j2 hj1 hj2 hne o1 o2 hg1 hg2 heq
  have h8 : l.nd.own.val.length = 8 := l.nd.own.property
  have hlen_l : (l.nd.own.val.take l.nd.own_len.val).length = l.nd.own_len.val := by
    rw [List.length_take, h8, Nat.min_eq_left hinv.own_len_le]
  have ht1 : (l.nd.own.val.take l.nd.own_len.val)[j1]? = some o1 := by rw [List.getElem?_take_of_lt hj1]; exact hg1
  have ht2 : (l.nd.own.val.take l.nd.own_len.val)[j2]? = some o2 := by rw [List.getElem?_take_of_lt hj2]; exact hg2
  have hget1 : (l.nd.own.val.take l.nd.own_len.val)[j1]'(by omega) = o1 := by
    rw [List.getElem?_eq_getElem (by omega)] at ht1; exact Option.some.inj ht1
  have hget2 : (l.nd.own.val.take l.nd.own_len.val)[j2]'(by omega) = o2 := by
    rw [List.getElem?_eq_getElem (by omega)] at ht2; exact Option.some.inj ht2
  have hinj : (⟨j1, by rw [List.length_map, hlen_l]; exact hj1⟩ : Fin ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).length) =
      ⟨j2, by rw [List.length_map, hlen_l]; exact hj2⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (by simp only [List.getElem_map, hget1, hget2, heq])
  exact hne (congrArg Fin.val hinj)

end RouterProofs.Contained.Link
