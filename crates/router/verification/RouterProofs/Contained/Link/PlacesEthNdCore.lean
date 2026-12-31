import RouterProofs.Contained.Link.PlacesLinkSending6
import RouterProofs.Top.GlueSettlePrepare
import LinkLayer.Effect.Discovery.DropOwedNaTo
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.GiveUpPlace

/-! # Core Ethernet ND6 state preservation on `Places`

Proves `PlacesLinkStateRel` builders and preservation across `drop_owed_na_to`,
`expire_anycast_owed`, `remove_router`, `pass_router`, `give_up_place`,
`forget6`, and `fail_resolution6`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Shared Ethernet relation builders and tiny helpers -/

/-- Rebuild `PlacesLinkStateRel p set v s'` on Ethernet from unchanged static fields
plus updated coherence, `v6_resolved_reaches`, `own`, `untested`, `owed`, `wanted`,
`asked`, `lookup`, and `blockers`. -/
theorem places_eth_rel_of_fields {R : Type} {p : Nat} {set : PortSet} {v : View R} {s s' : PLink}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hinv' : PlacesLinkInv s') (hextra' : Top.ExtraSettleInv s')
    (hmed : s'.medium = .Ethernet) (haddr : s'.address = s.address)
    (hmtu : s'.device_mtu = s.device_mtu) (hndmtu : s'.nd.link_mtu = s.nd.link_mtu)
    (hcoh' : PlacesCacheCoherent p v s')
    (hv6' : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem s'.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
      BroadcastFreeReaches p v a.val mac.val)
    (hown' : PlacesOwnInv p v s') (hunt' : PlacesUntestedInv p v s')
    (howed' : PlacesOwedInv p v s') (hwanted' : PlacesWantedInv p v s')
    (hasked' : PlacesAskedInv p v s') (hlookup' : PlacesLookupInv p v s') :
    PlacesLinkStateRel p set v s' :=
  { at_port := h.at_port
    inv := hinv'
    extra := hextra'
    bare_quiet := fun hip => by rw [hmed] at hip; cases hip
    bare_no_lookups := fun hip => by rw [hmed] at hip; cases hip
    coh := fun _ => hcoh'
    medium_eq := by
      rw [hmed, haddr]
      exact h.medium_eq.imp (fun ⟨h1, _⟩ => by rw [heth] at h1; cases h1) (fun ⟨_, h2, h3⟩ => ⟨rfl, h2, h3⟩)
    mtu_eq := by rw [hmtu]; exact h.mtu_eq
    nd_mtu_eq := by rw [hndmtu, hmtu]; exact h.nd_mtu_eq
    v6_resolved_reaches := fun _ => hv6'
    dest_reaches := fun _ hop mac hd => by
      cases hop with
      | V4 a => exact places_dest_v4_reaches_of_coherent hinv' hcoh' a mac hd
      | V6 a => exact places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 => broadcastFreeReaches_to_reaches rfl (hv6' a0 mac0 hr0)) a mac hd
    own_inv := fun _ => hown'
    untested_inv := fun _ => hunt'
    owed_inv := fun _ => howed'
    wanted_inv := fun _ => hwanted'
    asked_inv := fun _ => hasked'
    lookup_inv := fun _ => hlookup' }

/-- Rebuild `PlacesLinkStateRel` on Ethernet when all core fields (`medium`, `address`,
`device_mtu`, `addresses*`, `unreachable_ms`, `ipv4_broadcasts`, `broadcasts_len`,
`neighbours*`, `neighbour_hint`, `now`, `nd.{own,own_len,cache,ns_unheld,retrans_ms,link_mtu}`)
are preserved and only `owed*` (or `owed_up*`/`due`/`routers`/`generation`) changed. -/
theorem places_eth_rel_of_core_eq {R : Type} {p : Nat} {set : PortSet} {v : View R} {s s' : PLink}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hinv' : PlacesLinkInv s') (hextra' : Top.ExtraSettleInv s')
    (hmed : s'.medium = s.medium) (haddr : s'.address = s.address)
    (hmtu : s'.device_mtu = s.device_mtu) (hndmtu : s'.nd.link_mtu = s.nd.link_mtu)
    (haddrs : s'.addresses = s.addresses) (haddrslen : s'.addresses_len = s.addresses_len)
    (hunr : s'.unreachable_ms = s.unreachable_ms)
    (hbcast : s'.ipv4_broadcasts = s.ipv4_broadcasts) (hbclen : s'.broadcasts_len = s.broadcasts_len)
    (hnb : s'.neighbours = s.neighbours) (hnbu : s'.neighbours_used = s.neighbours_used)
    (hhint : s'.neighbour_hint = s.neighbour_hint) (hnow : s'.now = s.now)
    (hown : s'.nd.own = s.nd.own) (hownlen : s'.nd.own_len = s.nd.own_len)
    (hcache : s'.nd.cache = s.nd.cache) (hunheld : s'.nd.ns_unheld = s.nd.ns_unheld)
    (hret : s'.nd.retrans_ms = s.nd.retrans_ms)
    (hlim : s'.receive_limit = s.receive_limit)
    (howed' : PlacesOwedInv p v s') :
    PlacesLinkStateRel p set v s' := by
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
  exact places_eth_rel_of_fields h heth hinv' hextra' (hmed.trans heth) haddr hmtu hndmtu
    ⟨by unfold HintCoherent; rw [hnb, hhint]; exact hcoh.hint_coherent,
     by unfold NeighboursReaches; rw [hnb, hnow]; exact hcoh.neighbours_reaches,
     by rw [hbcast, hbclen]; exact hcoh.broadcasts_valid,
     by rw [hcache]; exact hcoh.nd_failed_not_stale⟩
    (fun a mac hr => h.v6_resolved_reaches heth a mac (by rw [places_nd_resolved_congr hcache] at hr; exact hr))
    (placesOwnInv_of_eq ho haddrs haddrslen hown hownlen hret hunr hlim)
    (placesUntestedInv_of_own_eq hu hown hownlen)
    howed'
    ⟨by rw [hcache]; exact hw.delay_wanted,
     by rw [hcache]; exact hw.probe_wanted,
     by rw [hcache]; exact hw.unicast_ns_probe,
     by rw [hcache]; exact hw.cache_valid⟩
    ⟨ha.spacing,
     by rw [hnow, hnb]; exact ha.v4_backed,
     by rw [hnow, hcache, hunheld]; exact ha.v6_backed,
     by rw [hnow, hnb]; exact ha.v4_asked_le_now,
     by rw [hnow, hcache, hunheld]; exact ha.v6_asked_le_now,
     by rw [hnow]; exact ha.now_le_ms⟩
    ⟨by rw [hnb, hnbu]; exact hl.v4_used_tail,
     by rw [hnb]; exact hl.v4_nb_nodup,
     by rw [hnb]; exact hl.v4_empty_asked,
     by rw [hnb, hnow]; exact hl.v4_failed_le,
     fun n hn hp => by
       rw [hnb] at hn
       obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
       exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hbcast, hbclen]; exact h4, h5, rest⟩,
     by rw [hcache, hmtu]; exact hl.v6_lookups⟩

theorem places_owed_inv_of_sublist {R : Type} {p : Nat} {v : View R} {s s' : PLink}
    (h : PlacesOwedInv p v s) (hsub : (owedList s').Sublist (owedList s)) :
    PlacesOwedInv p v s' := by
  obtain ⟨qs, hqsub, hf2⟩ := h
  obtain ⟨qs', hqs', hf2'⟩ := forall₂_sublist_left hf2 hsub
  exact ⟨qs', (hqs'.map _).trans hqsub, hf2'⟩

theorem places_owed_inv_of_ring_eq {R : Type} {p : Nat} {v : View R} {s s' : PLink}
    (h : PlacesOwedInv p v s) (h1 : s'.owed = s.owed) (h2 : s'.owed_start = s.owed_start)
    (h3 : s'.owed_len = s.owed_len) : PlacesOwedInv p v s' := by
  unfold PlacesOwedInv owedList at h ⊢; rw [h1, h2, h3]; exact h

theorem places_drop_owed_na_to_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {dst : U128}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.drop_owed_na_to Effect.Places.placesMem s dst = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hk := LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem hrun
  obtain ⟨hinv', _, _⟩ := Top.places_drop_owed_na_to_inv h.inv hrun
  obtain ⟨hextra', _⟩ := Top.places_drop_owed_na_to_extra_inv h.extra hrun
  obtain ⟨ring, hread, hsweep⟩ := (LinkEffect.drop_owed_na_to_effect Effect.Places.placesMem s dst s').mp hrun
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok ring at hread
  rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
  have h8 : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  rw [h8] at hsweep
  obtain ⟨_, _, hsub⟩ := places_sweep_owed_sublist hsweep h.inv.owed_start_lt h.inv.owed_len_le
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hk.medium hk.address hk.device_mtu hk.nd_link_mtu
    hk.addresses hk.addresses_len hk.unreachable_ms hk.ipv4_broadcasts hk.broadcasts_len
    hk.neighbours hk.neighbours_used hk.neighbour_hint hk.now hk.nd_own hk.nd_own_len
    hk.nd_cache hk.nd_ns_unheld hk.nd_retrans_ms hk.receive_limit (places_owed_inv_of_sublist (h.owed_inv heth) hsub),
    hk.medium.trans heth, hk.now⟩

theorem places_expire_anycast_owed_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.expire_anycast_owed Effect.Places.placesMem s now = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hrun
  obtain ⟨hinv', _, _⟩ := Top.places_expire_anycast_owed_inv h.inv hrun
  obtain ⟨hextra', _, _, _, _⟩ := Top.places_expire_anycast_owed_extra_inv h.extra hrun
  obtain ⟨ring, hread, hsweep⟩ := (LinkEffect.expire_anycast_owed_effect Effect.Places.placesMem s now s').mp hrun
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok ring at hread
  rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
  have h8 : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  rw [h8] at hsweep
  obtain ⟨_, _, hsub⟩ := places_sweep_owed_sublist hsweep h.inv.owed_start_lt h.inv.owed_len_le
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hk.medium hk.address hk.device_mtu hk.nd_link_mtu
    hk.addresses hk.addresses_len hk.unreachable_ms hk.ipv4_broadcasts hk.broadcasts_len
    hk.neighbours hk.neighbours_used hk.neighbour_hint hk.now hk.nd_own hk.nd_own_len
    hk.nd_cache hk.nd_ns_unheld hk.nd_retrans_ms hk.receive_limit (places_owed_inv_of_sublist (h.owed_inv heth) hsub),
    hk.medium.trans heth, hk.now⟩

theorem places_remove_router_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {router : U128}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.remove_router Effect.Places.placesMem s router = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now ∧ s'.nd.cache = s.nd.cache := by
  have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrun
  obtain ⟨hinv', _, _⟩ := Top.places_remove_router_inv h.inv hrun
  obtain ⟨hextra', _, _, _, _, _, _⟩ := Top.places_remove_router_extra_inv h.extra hrun
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hk.medium hk.address hk.device_mtu hk.nd_link_mtu
    hk.addresses hk.addresses_len hk.unreachable_ms hk.ipv4_broadcasts hk.broadcasts_len
    hk.neighbours hk.neighbours_used hk.neighbour_hint hk.now hk.nd_own hk.nd_own_len
    hk.nd_cache hk.nd_ns_unheld hk.nd_retrans_ms hk.receive_limit
    (places_owed_inv_of_ring_eq (h.owed_inv heth) hk.owed hk.owed_start hk.owed_len),
    hk.medium.trans heth, hk.now, hk.nd_cache⟩

theorem places_pass_router_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {router : U128}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.pass_router Effect.Places.placesMem s router = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hk := LinkEffect.pass_router_keeps_parts Effect.Places.placesMem hrun
  obtain ⟨hinv', _, _⟩ := Top.places_pass_router_inv h.inv hrun
  obtain ⟨hextra', _, _⟩ := Top.places_pass_router_extra_inv h.extra hrun
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hk.medium hk.address hk.device_mtu hk.nd_link_mtu
    hk.addresses hk.addresses_len hk.unreachable_ms hk.ipv4_broadcasts hk.broadcasts_len
    hk.neighbours hk.neighbours_used hk.neighbour_hint hk.now hk.nd_own hk.nd_own_len
    hk.nd_cache hk.nd_ns_unheld hk.nd_retrans_ms hk.receive_limit
    (places_owed_inv_of_ring_eq (h.owed_inv heth) hk.owed hk.owed_start hk.owed_len),
    hk.medium.trans heth, hk.now⟩

theorem places_give_up_place_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.give_up_place Effect.Places.placesMem s evicted = ok (b, s')) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now ∧ s'.nd = s.nd := by
  obtain ⟨hinv', _⟩ := Top.places_give_up_place_inv h.inv hrun
  obtain ⟨hextra', hnd, _, hmed, hnow, _⟩ := Top.places_give_up_place_extra_inv h.extra hrun
  have hfr : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
    cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s evicted b s').mp hrun with
    | idle => rfl
    | resolving _ _ _ hq =>
      cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ _ b s').mp hq <;> rfl
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hmed (by rw [hfr]) (by rw [hfr]) (by rw [hnd])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) hnow (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hfr])
    (places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])),
    hmed.trans heth, hnow, hnd⟩

theorem places_no_source_place_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : discovery.Link.no_source_place Effect.Places.placesMem s evicted = ok (b, s')) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now ∧ s'.nd = s.nd := by
  obtain ⟨hinv', _⟩ := Top.places_no_source_place_inv h.inv hrun
  obtain ⟨hextra', hnd, _, hmed, hnow, _⟩ := Top.places_no_source_place_extra_inv h.extra hrun
  have hfr : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
    cases (LinkEffect.no_source_place_effect Effect.Places.placesMem s evicted b s').mp hrun with
    | idle => rfl
    | resolving _ _ _ hq =>
      cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ _ b s').mp hq <;> rfl
  exact ⟨places_eth_rel_of_core_eq h heth hinv' hextra' hmed (by rw [hfr]) (by rw [hfr]) (by rw [hnd])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) hnow (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hnd]) (by rw [hfr])
    (places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])),
    hmed.trans heth, hnow, hnd⟩

/-! ## 2. `forget6` and `fail_resolution6` -/

theorem places_forget6_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {at_ : Usize} {row : nd.Neighbour6}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hat : at_.val < 8) (hget : s.nd.cache.val[at_.val]? = some row)
    (hrun : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨hfr, hunh⟩ := places_forget6_frame hget hrun
  obtain ⟨hinv', _, _⟩ := Top.places_forget6_inv h.inv hrun
  obtain ⟨hextra', _, _, _, _, _, _, _, hcache⟩ := Top.places_forget6_extra_inv h.extra hrun
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
  have hmed' : s'.medium = .Ethernet := by rw [hfr]; exact heth
  have hnow' : s'.now = s.now := by rw [hfr]
  have hown' : s'.nd.own = s.nd.own := by rw [hfr]
  have hownlen' : s'.nd.own_len = s.nd.own_len := by rw [hfr]
  have hmem_other : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n ∈ s.nd.cache.val := by
    intro n hn hn0; rw [hcache] at hn
    rcases List.mem_or_eq_of_mem_set hn with hm | rfl
    · exact hm
    · simp [LinkEffect.no_neighbour6_eq] at hn0
  refine ⟨places_eth_rel_of_fields h heth hinv' hextra' hmed' (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    ⟨by unfold HintCoherent; rw [show s'.neighbours = s.neighbours by rw [hfr], show s'.neighbour_hint = s.neighbour_hint by rw [hfr]]; exact hcoh.hint_coherent,
     by unfold NeighboursReaches; rw [show s'.neighbours = s.neighbours by rw [hfr], hnow']; exact hcoh.neighbours_reaches,
     by rw [show s'.ipv4_broadcasts = s.ipv4_broadcasts by rw [hfr], show s'.broadcasts_len = s.broadcasts_len by rw [hfr]]; exact hcoh.broadcasts_valid,
     fun n hn hf => by
       rw [hcache] at hn
       rcases List.mem_or_eq_of_mem_set hn with hm | rfl
       · exact hcoh.nd_failed_not_stale n hm hf
       · simp [LinkEffect.no_neighbour6_eq] at hf⟩
    (fun a mac hr => h.v6_resolved_reaches heth a mac
      (places_nd_resolved_of_single_update h.extra hat hget hcache (Or.inl rfl) _ mac hr))
    (placesOwnInv_of_eq ho (by rw [hfr]) (by rw [hfr]) hown' hownlen' (by rw [hfr]) (by rw [hfr]) (by rw [hfr]))
    (placesUntestedInv_of_own_eq hu hown' hownlen')
    (places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]))
    ⟨fun n hn ha0 => hw.delay_wanted n (hmem_other n hn ha0) ha0,
     fun n hn ha0 => hw.probe_wanted n (hmem_other n hn ha0) ha0,
     fun n hn ha0 => hw.unicast_ns_probe n (hmem_other n hn ha0) ha0,
     fun n hn ha0 => hw.cache_valid n (hmem_other n hn ha0) ha0⟩
    ⟨ha.spacing,
     by rw [hnow', show s'.neighbours = s.neighbours by rw [hfr]]; exact ha.v4_backed,
     fun a t hmem h16 => by
       rw [hnow']
       refine (ha.v6_backed a t hmem h16).elim Or.inl ?_
       rintro ⟨addr, ha0, hab, ⟨n, hn, hna, hnz, ta, hsp, htle⟩ | ⟨hnone, ta, hla, htle⟩⟩
       · right; refine ⟨addr, ha0, hab, ?_⟩
         obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
         have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
         by_cases hja : j = at_.val
         · right
           have hreq : s.nd.cache.val[j]'hj = row := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hja, hget])
           rw [hreq] at hna hsp
           obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_own s.nd.ns_unheld hsp
           refine ⟨fun y hy => ?_, w, by rw [hunh, ← hna]; exact hw, Nat.le_trans htle htw⟩
           obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy
           have hk8 : k < 8 := by rw [s'.nd.cache.property] at hk; exact hk
           have hgk : s'.nd.cache.val[k]? = some y := by rw [List.getElem?_eq_getElem hk, hky]
           rw [hcache] at hgk
           by_cases hka : k = at_.val
           · rw [hka, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat)] at hgk
             obtain rfl := Option.some.inj hgk
             simp [LinkEffect.no_neighbour6_eq]; exact fun h0 => ha0 (UScalar.eq_of_val_eq h0)
           · rw [List.getElem?_set_ne (Ne.symm hka)] at hgk
             exact fun heq => h.extra.cache_nodup at_.val k hat hk8 (Ne.symm hka) row y hget hgk (hna.symm ▸ ha0) (hna.trans heq.symm)
         · left
           refine ⟨s.nd.cache.val[j]'hj, ?_, hna, hnz, ta, hsp, htle⟩
           rw [hcache]
           exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj])
       · right; refine ⟨addr, ha0, hab, Or.inr ?_⟩
         have hne_addr : LinkLayerState.ip6Of addr ≠ LinkLayerState.ip6Of row.address := fun heq =>
           hnone row (List.mem_of_getElem? hget) (LinkLayerState.ip6Of_inj heq).symm
         obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_other hne_addr hla
         refine ⟨fun y hy => ?_, w, by rw [hunh]; exact hw, Nat.le_trans htle htw⟩
         rw [hcache] at hy
         rcases List.mem_or_eq_of_mem_set hy with hm | rfl
         · exact hnone y hm
         · simp [LinkEffect.no_neighbour6_eq]; exact fun h0 => ha0 (UScalar.eq_of_val_eq h0),
     by rw [hnow', show s'.neighbours = s.neighbours by rw [hfr]]; exact ha.v4_asked_le_now,
     ⟨fun x hx t ht => by
        rw [hnow']; rw [hcache] at hx
        rcases List.mem_or_eq_of_mem_set hx with hm | rfl
        · exact ha.v6_asked_le_now.1 x hm t ht
        · simp [LinkEffect.no_neighbour6_eq] at ht,
      by rw [hnow', hunh]; exact ha.v6_asked_le_now.2.noted (fun t ht => ha.v6_asked_le_now.1 row (List.mem_of_getElem? hget) t ht)⟩,
     by rw [hnow']; exact ha.now_le_ms⟩
    ⟨by rw [show s'.neighbours = s.neighbours by rw [hfr], show s'.neighbours_used = s.neighbours_used by rw [hfr]]; exact hl.v4_used_tail,
     by rw [show s'.neighbours = s.neighbours by rw [hfr]]; exact hl.v4_nb_nodup,
     by rw [show s'.neighbours = s.neighbours by rw [hfr]]; exact hl.v4_empty_asked,
     by rw [show s'.neighbours = s.neighbours by rw [hfr], hnow']; exact hl.v4_failed_le,
     fun n hn hp => by
       rw [show s'.neighbours = s.neighbours by rw [hfr]] at hn
       obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
       exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [show s'.ipv4_broadcasts = s.ipv4_broadcasts by rw [hfr], show s'.broadcasts_len = s.broadcasts_len by rw [hfr]]; exact h4, h5, rest⟩,
     fun n hn ha0 => by rw [show s'.device_mtu = s.device_mtu by rw [hfr]]; exact hl.v6_lookups n (hmem_other n hn ha0) ha0⟩,
    hmed', hnow'⟩

theorem places_fail_resolution6_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {address : U128}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hwant : ∀ at_ n, nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ →
      s.nd.cache.val[at_.val]? = some n →
      n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable ∧ n.entry.reach ≠ .Stale)
    (hrun : discovery.Link.fail_resolution6 Effect.Places.placesMem s now address = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at_, hplace, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize b s1).mp hqu with
  | full =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    exact ⟨h, heth, rfl⟩
  | @queued _ _ len _ ring' qback _ _ _ _ _ _ =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    let s1' : PLink := { s with owed_up := qback ring', owed_up_len := len }
    have hs1_rel : PlacesLinkStateRel p set v s1' :=
      places_eth_rel_of_core_eq h heth (Effect.Interface.places_queue_up_inv h.inv (by decide) hqu)
        (Top.extraSettleInv_copy h.extra (h14 := h.extra.now_lt_max))
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (h.owed_inv heth)
    obtain ⟨hs2_rel, hs2_eth, hs2_now⟩ := places_drop_owed_na_to_eth_preserves hs1_rel heth hdrop
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem hdrop
    have hs3_rel : PlacesLinkStateRel p set v s3 ∧ s3.medium = .Ethernet ∧ s3.now = s2.now := by
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hs3
        obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨⟨sl, back⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (sl, back) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3
        simp only [Std.uncurry_apply_pair] at hs3
        have hat8 : at_.val < 8 := hlt
        have hlen8 : at_.val < s2.nd.cache.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hat8
        obtain ⟨⟨row', put'⟩, himut', hrow'v, hput'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s2.nd.cache.to_slice at_ hlen8)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans himut')
        have hrow_get2 : s2.nd.cache.val[at_.val]? = some row := by
          rw [List.getElem?_eq_getElem (by rw [s2.nd.cache.property]; exact hat8)]
          simpa [Array.val_to_slice] using congrArg some hrow'v.symm
        have hrow_get : s.nd.cache.val[at_.val]? = some row := by rw [← hkdrop.nd_cache]; exact hrow_get2
        have hrow_w := hwant at_ row hplace hrow_get
        have hputval : (put { row with deadline := dl, failed := true }).val =
            s2.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        let newCache := LinkLayerState.arrayMutBack s2.nd.cache (put { row with deadline := dl, failed := true })
        have hback : newCache.val = s2.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          dsimp only [newCache]
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s2.nd.cache.property), hputval]
        have hks := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs3
        have hcache3 : s3.nd.cache.val = s2.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          rw [hks.nd_cache]; exact hback
        have hinv3 : PlacesLinkInv s3 :=
          { addresses_len_le := by rw [hks.addresses_len]; exact hs2_rel.inv.addresses_len_le
            broadcasts_len_le := by rw [hks.broadcasts_len]; exact hs2_rel.inv.broadcasts_len_le
            broadcasts_cap_eq := by rw [hks.broadcasts_capacity]; exact hs2_rel.inv.broadcasts_cap_eq
            neighbours_used_le := by rw [hks.neighbours_used]; exact hs2_rel.inv.neighbours_used_le
            owed_start_lt := by rw [hks.owed_start]; exact hs2_rel.inv.owed_start_lt
            owed_len_le := by rw [hks.owed_len]; exact hs2_rel.inv.owed_len_le
            owed_up_start_lt := by rw [hks.owed_up_start]; exact hs2_rel.inv.owed_up_start_lt
            owed_up_len_le := by rw [hks.owed_up_len]; exact hs2_rel.inv.owed_up_len_le
            upward_notices_eq := by rw [hks.upward_notices]; exact hs2_rel.inv.upward_notices_eq
            own_len_le := by rw [hks.nd_own_len]; exact hs2_rel.inv.own_len_le
            dest_next_lt := by rw [hks.nd_dest_next]; exact hs2_rel.inv.dest_next_lt
            router_next_lt := by rw [hks.nd_router_next]; exact hs2_rel.inv.router_next_lt
            routers_empty := by rw [hks.nd_routers]; exact hs2_rel.inv.routers_empty
            router_told_zero := by rw [hks.nd_router_told]; exact hs2_rel.inv.router_told_zero
            retrans_pos := by rw [hks.nd_retrans_ms]; exact hs2_rel.inv.retrans_pos
            unreachable_pos := by rw [hks.unreachable_ms]; exact hs2_rel.inv.unreachable_pos
            device_mtu_min := by rw [hks.device_mtu]; exact hs2_rel.inv.device_mtu_min
            device_mtu_max := by rw [hks.device_mtu]; exact hs2_rel.inv.device_mtu_max
            random_ok := by rw [hks.nd_random]; exact hs2_rel.inv.random_ok
            nonces_ok := by rw [hks.nd_nonces]; exact hs2_rel.inv.nonces_ok }
        have hsdue := Top.places_schedule_due_le hs3; dsimp only at hsdue
        have hex3 : Top.ExtraSettleInv s3 := by
          have hex2 := hs2_rel.extra
          have hdue2 : s3.due.val ≤ s2.due.val ∧ s3.due.val ≤ dl.val := hsdue
          exact {
            enabled_yes := by rw [hks.nd_enabled]; exact hex2.enabled_yes
            solicit_at_max := by rw [hks.nd_solicit_at]; exact hex2.solicit_at_max
            dad_transmits_eq := by rw [hks.nd_dad_transmits]; exact hex2.dad_transmits_eq
            arp_sent_le := by rw [hks.neighbours]; exact hex2.arp_sent_le
            hint_at_lt := by rw [hks.neighbour_hint]; exact hex2.hint_at_lt
            cache_nodup := fun i j hi hj hne ni nj hgi hgj hni0 => by
              rw [hcache3] at hgi hgj
              by_cases hia : i = at_.val
              · subst hia; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hgi
                obtain rfl := Option.some.inj hgi; rw [List.getElem?_set_ne hne] at hgj
                exact hex2.cache_nodup at_.val j hi hj hne row nj hrow_get2 hgj hni0
              · rw [List.getElem?_set_ne (Ne.symm hia)] at hgi
                by_cases hja : j = at_.val
                · subst hja; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hgj
                  obtain rfl := Option.some.inj hgj
                  exact hex2.cache_nodup i at_.val hi hj hne ni row hgi hrow_get2 hni0
                · rw [List.getElem?_set_ne (Ne.symm hja)] at hgj
                  exact hex2.cache_nodup i j hi hj hne ni nj hgi hgj hni0
            own_dad_inv := by rw [hks.nd_own, hks.nd_own_len, hks.nd_dad_transmits, hks.nd_retrans_ms]; exact hex2.own_dad_inv
            cache_deadline_inv := fun j hj m hget hm0 => by
              rw [hcache3] at hget; rw [hks.nd_retrans_ms, hks.nd_reachable_ms]
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hget
                obtain rfl := Option.some.inj hget
                exact ⟨fun _ => ⟨hrow_w.1, hrow_w.2.1⟩, fun hc => absurd hrow_w.1 hc, fun hf => nomatch hf⟩
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                exact hex2.cache_deadline_inv j hj m hget hm0
            ip_cache_empty := fun hip => by rw [hks.medium, hs2_eth] at hip; cases hip
            own_dad_zero_deadline := by rw [hks.nd_own, hks.nd_own_len, hks.now]; exact hex2.own_dad_zero_deadline
            due_le_dad := fun j hj o hget hst => by
              rw [hks.nd_own_len] at hj; rw [hks.nd_own] at hget
              exact Nat.le_trans hdue2.1 (hex2.due_le_dad j hj o hget hst)
            due_le_cache := fun j hj m hget hm0 => by
              rw [hcache3] at hget
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hget
                obtain rfl := Option.some.inj hget; exact hdue2.2
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                exact Nat.le_trans hdue2.1 (hex2.due_le_cache j hj m hget hm0)
            due_le_ns := fun hsrc j hj m hget hm0 hw => by
              rw [hcache3] at hget
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hget
                obtain rfl := Option.some.inj hget; exact absurd hrow_w.1 hw
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                rw [Top.places_assigned_source_congr hks.nd_own hks.nd_own_len,
                    Top.places_has_tentative_congr hks.nd_own hks.nd_own_len] at hsrc
                obtain ⟨hnev, hat_⟩ := hex2.due_le_ns hsrc j hj m hget hm0 hw
                rw [hks.nd_retrans_ms]
                exact ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans hdue2.1 (by rw [hnev hn])),
                  fun f hf => Nat.le_trans hdue2.1 (hat_ f hf)⟩
            due_le_ns_tentative := fun hasrc htent j hj m hget hm0 hw => by
              rw [hcache3] at hget
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hget
                obtain rfl := Option.some.inj hget; exact absurd hrow_w.1 hw
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                rw [Top.places_assigned_source_congr hks.nd_own hks.nd_own_len] at hasrc
                rw [Top.places_has_tentative_congr hks.nd_own hks.nd_own_len] at htent
                rw [hks.nd_retrans_ms]
                exact Nat.le_trans hdue2.1 (hex2.due_le_ns_tentative hasrc htent j hj m hget hm0 hw)
            arp_sent_want := by rw [hks.neighbours]; exact hex2.arp_sent_want
            arp_due_le_pending := by rw [hks.addresses_len, hks.neighbours, hks.arp_due, hks.now]; exact hex2.arp_due_le_pending
            now_lt_max := by rw [hks.now]; exact hex2.now_lt_max
            reachable_pos := by rw [hks.nd_reachable_ms]; exact hex2.reachable_pos }
        have hcoh2 := hs2_rel.coh hs2_eth; have ho2 := hs2_rel.own_inv hs2_eth; have hu2 := hs2_rel.untested_inv hs2_eth
        have hw2 := hs2_rel.wanted_inv hs2_eth; have ha2 := hs2_rel.asked_inv hs2_eth; have hl2 := hs2_rel.lookup_inv hs2_eth
        have hnf_mem : ∀ n ∈ s3.nd.cache.val, n.failed = false → n ∈ s2.nd.cache.val := by
          intro n hn hnf; rw [hcache3] at hn
          rcases List.mem_or_eq_of_mem_set hn with hm | rfl
          · exact hm
          · cases hnf
        have hv6_3 : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
            nd.Nd.resolved Effect.Places.placesMem s3.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
            BroadcastFreeReaches p v a.val mac.val := by
          intro a mac hr
          unfold nd.Nd.resolved nd.Nd.entry at hr
          obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
          cases o with
          | none => cases Library.ok_inj hr
          | some en =>
            obtain ⟨idx, hpl3, ho⟩ := Library.bind_ok_inv ho
            obtain ⟨sl3, hsl3, ho⟩ := Library.bind_ok_inv ho
            change Array.Insts.CoreConvertAsRefSlice.as_ref s3.nd.cache = ok sl3 at hsl3
            rw [LinkLayerState.array_as_ref_eq] at hsl3; obtain rfl := Library.ok_inj hsl3
            dsimp only at ho
            rw [show Slice.len s3.nd.cache.to_slice = 8#usize from
              UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s3.nd.cache.property])] at ho
            by_cases hidx8 : idx = 8#usize
            · rw [ite_eq_left hidx8] at ho; cases Library.ok_inj ho
            · rw [ite_eq_right hidx8] at ho
              obtain ⟨_, hfound3, _⟩ := Top.places_nd_place_spec hpl3
              have hidxlt : idx.val < 8 := by have : idx.val ≠ 8 := fun h8 => hidx8 (UScalar.eq_of_val_eq h8); omega
              obtain ⟨ha0, hmap3⟩ := hfound3 hidxlt
              obtain ⟨n3, hn3, ho⟩ := Library.bind_ok_inv ho
              obtain ⟨_, hget3⟩ := places_slice_get_eq s3.nd.cache hn3
              rw [hget3] at hmap3; have haddr3 : n3.address = core.num.U128.from_be_bytes a := Option.some.inj hmap3
              cases hf3 : n3.failed with
              | true => rw [hf3, ite_eq_left rfl] at ho; cases Library.ok_inj ho
              | false =>
                rw [hf3, ite_eq_right Bool.false_ne_true] at ho; obtain rfl := Option.some.inj (Library.ok_inj ho)
                have hne_at : idx.val ≠ at_.val := fun heq => by
                  rw [hcache3, heq, List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)] at hget3
                  obtain rfl := Option.some.inj hget3; cases hf3
                have hget2 : s2.nd.cache.val[idx.val]? = some n3 := by
                  rw [hcache3, List.getElem?_set_ne (Ne.symm hne_at)] at hget3; exact hget3
                obtain ⟨pl2, hpl2, _⟩ := Top.places_nd_place_ok s2.nd (core.num.U128.from_be_bytes a)
                have hpl2_eq : pl2 = idx := Top.places_nd_place_eq_of_nodup hs2_rel.extra hidxlt hget2 (haddr3.symm ▸ ha0) (haddr3 ▸ hpl2)
                subst hpl2_eq
                obtain ⟨en2, hen2, hen2v⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_usize_spec s2.nd.cache.to_slice pl2 (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hidxlt))
                have heq2 : en2 = n3 := by
                  have hg : s2.nd.cache.val[pl2.val]? = some en2 := by
                    rw [List.getElem?_eq_getElem (by rw [s2.nd.cache.property]; exact hidxlt)]
                    simpa [Array.val_to_slice] using congrArg some hen2v.symm
                  rw [hget2] at hg; exact (Option.some.inj hg).symm
                subst heq2
                have hent2 : nd.Nd.entry Effect.Places.placesMem s2.nd (core.num.U128.from_be_bytes a) = ok (some en2.entry) := by
                  unfold nd.Nd.entry; rw [hpl2, Std.bind_ok]
                  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache) _ = _
                  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; dsimp only
                  rw [show Slice.len s2.nd.cache.to_slice = 8#usize from
                    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s2.nd.cache.property]),
                    ite_eq_right hidx8, hen2, Std.bind_ok, hf3, ite_eq_right Bool.false_ne_true]
                have hres2 : nd.Nd.resolved Effect.Places.placesMem s2.nd (core.num.U128.from_be_bytes a) = ok (some mac) := by
                  unfold nd.Nd.resolved; rw [hent2, Std.bind_ok]; exact hr
                exact hs2_rel.v6_resolved_reaches hs2_eth a mac hres2
        refine ⟨places_eth_rel_of_fields hs2_rel hs2_eth hinv3 hex3 (hks.medium.trans hs2_eth) hks.address hks.device_mtu hks.nd_link_mtu
          ⟨by unfold HintCoherent; rw [hks.neighbours, hks.neighbour_hint]; exact hcoh2.hint_coherent,
           by unfold NeighboursReaches; rw [hks.neighbours, hks.now]; exact hcoh2.neighbours_reaches,
           by rw [hks.ipv4_broadcasts, hks.broadcasts_len]; exact hcoh2.broadcasts_valid,
           fun n hn hf => by
             rw [hcache3] at hn
             rcases List.mem_or_eq_of_mem_set hn with hm | rfl
             · exact hcoh2.nd_failed_not_stale n hm hf
             · exact hrow_w.2.2⟩
          hv6_3
          (placesOwnInv_of_eq ho2 hks.addresses hks.addresses_len hks.nd_own hks.nd_own_len hks.nd_retrans_ms hks.unreachable_ms hks.receive_limit)
          (placesUntestedInv_of_own_eq hu2 hks.nd_own hks.nd_own_len)
          (places_owed_inv_of_ring_eq (hs2_rel.owed_inv hs2_eth) hks.owed hks.owed_start hks.owed_len)
          ⟨fun n hn ha0 hf => hw2.delay_wanted n (hnf_mem n hn hf) ha0 hf,
           fun n hn ha0 hf => hw2.probe_wanted n (hnf_mem n hn hf) ha0 hf,
           (fun n hn ha0 hwu => by
             rw [hcache3] at hn
             rcases List.mem_or_eq_of_mem_set hn with hm | rfl
             · exact hw2.unicast_ns_probe n hm ha0 hwu
             · dsimp only at hwu; rw [hrow_w.1] at hwu; cases hwu),
           (fun n hn ha0 => by
             rw [hcache3] at hn
             rcases List.mem_or_eq_of_mem_set hn with hm | rfl
             · exact hw2.cache_valid n hm ha0
             · exact hw2.cache_valid row (List.mem_of_getElem? hrow_get2) ha0)⟩
          ⟨ha2.spacing,
           by rw [hks.now, hks.neighbours]; exact ha2.v4_backed,
           fun a t hmem h16 => by
             rw [hks.now, hks.nd_ns_unheld]
             refine (ha2.v6_backed a t hmem h16).elim Or.inl ?_
             rintro ⟨addr, ha0, hab, ⟨n, hn, hna, hnz, ta, hsp, htle⟩ | ⟨hnone, ta, hla, htle⟩⟩
             · right; refine ⟨addr, ha0, hab, Or.inl ?_⟩
               obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
               by_cases hja : j = at_.val
               · have hreq : s2.nd.cache.val[j]'hj = row := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hja, hrow_get2])
                 rw [hreq] at hna hsp
                 exact ⟨{ row with deadline := dl, failed := true },
                   by rw [hcache3]; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hat8)),
                   hna, hna.symm ▸ ha0, ta, hsp, htle⟩
               · exact ⟨s2.nd.cache.val[j]'hj,
                   by rw [hcache3]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]),
                   hna, hnz, ta, hsp, htle⟩
             · right; refine ⟨addr, ha0, hab, Or.inr ⟨fun y hy => ?_, ta, hla, htle⟩⟩
               rw [hcache3] at hy
               rcases List.mem_or_eq_of_mem_set hy with hm | rfl
               · exact hnone y hm
               · exact hnone row (List.mem_of_getElem? hrow_get2),
           by rw [hks.now, hks.neighbours]; exact ha2.v4_asked_le_now,
           ⟨fun x hx t ht => by
              rw [hks.now]; rw [hcache3] at hx
              rcases List.mem_or_eq_of_mem_set hx with hm | rfl
              · exact ha2.v6_asked_le_now.1 x hm t ht
              · exact ha2.v6_asked_le_now.1 row (List.mem_of_getElem? hrow_get2) t ht,
            by rw [hks.now, hks.nd_ns_unheld]; exact ha2.v6_asked_le_now.2⟩,
           by rw [hks.now]; exact ha2.now_le_ms⟩
          ⟨by rw [hks.neighbours, hks.neighbours_used]; exact hl2.v4_used_tail,
           by rw [hks.neighbours]; exact hl2.v4_nb_nodup,
           by rw [hks.neighbours]; exact hl2.v4_empty_asked,
           by rw [hks.neighbours, hks.now]; exact hl2.v4_failed_le,
           fun n hn hp => by
             rw [hks.neighbours] at hn
             obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl2.v4_lookups n hn hp
             exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hks.ipv4_broadcasts, hks.broadcasts_len]; exact h4, h5, rest⟩,
           fun n hn ha0 hf => by rw [hks.device_mtu]; exact hl2.v6_lookups n (hnf_mem n hn hf) ha0 hf⟩,
          hks.medium.trans hs2_eth, hks.now⟩
      · rw [ite_eq_right hlt] at hs3; obtain rfl := Library.ok_inj hs3
        exact ⟨hs2_rel, hs2_eth, rfl⟩
    obtain ⟨hs4_rel, hs4_eth, hs4_now⟩ := places_pass_router_eth_preserves hs3_rel.1 hs3_rel.2.1 hpass
    exact ⟨hs4_rel, hs4_eth, hs4_now.trans (hs3_rel.2.2.trans hs2_now)⟩


end RouterProofs.Contained.Link
