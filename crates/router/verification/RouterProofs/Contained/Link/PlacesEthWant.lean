import RouterProofs.Contained.Link.PlacesHopBacked

/-! # Ethernet `Link::want` containment proof on `Places`

Proves `places_want_eth`, discharging Ethernet `Link::want` + `Link::resolving`
against `RouterAccept.View.Looks` and `PlacesLinkStateRel` unconditionally
(given `PlacesCreditBound` and `HopBacked` or no prior asked waiter). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Ethernet `Link::resolve4` containment -/

private theorem unawaitedLookupShrink_refl {R : Type} (p : Nat) (v : View R) :
    UnawaitedLookupShrink p v v.lookups :=
  ⟨List.Sublist.refl _, fun _ _ h => absurd ‹_› h⟩

private theorem unawaitedLookupShrink_filter_hop {R : Type} (p : Nat) (v : View R) (a : Octets)
    (hno : ∀ k ∈ v.held, ¬ k.Asked (p, a)) :
    UnawaitedLookupShrink p v (v.lookups.filter (fun lk => decide (lk.hop ≠ (p, a)))) :=
  ⟨List.filter_sublist, fun lk hmem hnot => by
    have heq : lk.hop = (p, a) := by
      by_contra hne
      exact hnot (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)
    exact ⟨congrArg Prod.fst heq, heq ▸ hno⟩⟩

private theorem places_resolve4_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s1 s' : PLink} {a : Std.Array U8 4#usize}
    (h : PlacesLinkStateRel p set v s1) (heth : s1.medium = .Ethernet)
    (hcb : PlacesCreditBound s1) (hnow : s1.now.val = v.ms)
    (hll : core.num.U32.from_be_bytes a ≠ LINK_LOCAL_BROADCAST)
    (haddr : s1.addresses_len ≠ 0#usize)
    (hprior : HopBacked Effect.Places.placesMem s1 (.V4 a) ∨ ∀ k ∈ v.held, ¬ k.Asked (p, a.val))
    (hrun : Link.resolve4 Effect.Places.placesMem s1 s1.now (core.num.U32.from_be_bytes a) = ok s') :
    ∃ b, Link.resolving Effect.Places.placesMem s' (.V4 a) = ok b ∧
      (b = true → ∃ lookupsMid lookups,
        UnawaitedLookupShrink p v lookupsMid ∧
        { v with lookups := lookupsMid }.Looks (p, a.val) lookups ∧
        (lookupsMid = v.lookups ∨
          (lookupsMid = v.lookups.filter (fun lk => decide (lk.hop ≠ (p, a.val))) ∧
            Link.owes_failure Effect.Places.placesMem s' (.V4 a) = ok false)) ∧
        PlacesLinkStateRel p set { v with lookups } s') ∧
      (b = false → PlacesLinkStateRel p set v s') := by
  have hinv' := (Top.places_resolve4_inv_owed_up h.inv hrun).1
  have hextra' := Top.places_resolve4_extra_inv h.inv h.extra hrun
  obtain ⟨b, hb⟩ := Top.places_resolving_ok s' (.V4 a) hinv'.neighbours_used_le
  refine ⟨b, hb, ?_⟩
  cases (LinkEffect.resolve4_effect Effect.Places.placesMem s1 s1.now (core.num.U32.from_be_bytes a) s').mp hrun with
  | group hgrp =>
    refine ⟨fun hbt => ?_, fun _ => h⟩
    obtain ⟨n, hn, hna, hp, _⟩ := places_resolving_v4_true h heth (hbt ▸ hb)
    obtain ⟨_, _, _, hbh, hmc, _⟩ := (h.lookup_inv heth).v4_lookups n hn hp
    exact absurd (places_arp_group4_true_contradicts (hna ▸ hgrp) hbh hmc) False.elim
  | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue =>
    obtain ⟨hs2_rel, hs2_eth, hs2_now, _, hne2⟩ := places_v4_not_expired_after_due h heth hcb haddr hdue
    refine ⟨fun hbt => ?_, fun _ => hs2_rel⟩
    obtain ⟨n, hn, hna, hp, _⟩ := places_resolving_v4_true hs2_rel hs2_eth (hbt ▸ hb)
    exact ⟨v.lookups, v.lookups, unawaitedLookupShrink_refl p v,
      places_looks_joins_of_v4_row hs2_rel hs2_eth ((congrArg UScalar.val hs2_now).trans hnow) hn hp hna (hne2 n hn hp),
      Or.inl rfl, hs2_rel⟩
  | @full s2 _ count at_ _ _ _ _ _ _ _ _ _ _ _ hask hdue =>
    obtain ⟨hs2_rel, hs2_eth, hs2_now, _, hne2⟩ := places_v4_not_expired_after_due h heth hcb haddr hdue
    have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
    have hs'_rel : PlacesLinkStateRel p set v s' :=
      places_eth_rel_of_core_eq hs2_rel hs2_eth hinv' hextra' hk.medium hk.address hk.device_mtu hk.nd_link_mtu
        hk.addresses hk.addresses_len hk.unreachable_ms hk.ipv4_broadcasts hk.broadcasts_len
        hk.neighbours hk.neighbours_used hk.neighbour_hint hk.now hk.nd_own hk.nd_own_len
        hk.nd_cache hk.nd_ns_unheld hk.nd_retrans_ms hk.receive_limit
        (places_owed_inv_of_ring_eq (hs2_rel.owed_inv hs2_eth) hk.owed hk.owed_start hk.owed_len)
    refine ⟨fun hbt => ?_, fun _ => hs'_rel⟩
    obtain ⟨n, hn, hna, hp, _⟩ := places_resolving_v4_true hs'_rel (hk.medium.trans hs2_eth) (hbt ▸ hb)
    have hn2 : n ∈ s2.neighbours.val := by rw [hk.neighbours] at hn; exact hn
    have hnot_exp : n.sent.val < 3 ∨ LinkEffect.spacedNow n.asked s'.now = false := by
      rw [hk.now]; exact hne2 n hn2 hp
    exact ⟨v.lookups, v.lookups, unawaitedLookupShrink_refl p v,
      places_looks_joins_of_v4_row hs'_rel (hk.medium.trans hs2_eth) (by rw [hk.now, hs2_now]; exact hnow) hn hp hna hnot_exp,
      Or.inl rfl, hs'_rel⟩
  | @taken s2 _ count at_ pSlot hgrp hopen _ hlen hpl hspot htail hdue =>
    obtain ⟨hs2_rel, hs2_eth, hs2_now, _, hne2⟩ := places_v4_not_expired_after_due h heth hcb haddr hdue
    have hs2_now_ms : s2.now.val = v.ms := (congrArg UScalar.val hs2_now).trans hnow
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    cases htail with
    | noCredit _ _ _ _ =>
      refine ⟨fun hbt => ?_, fun _ => hs2_rel⟩
      obtain ⟨n, hn, hna, hp, _⟩ := places_resolving_v4_true hs2_rel hs2_eth (hbt ▸ hb)
      exact ⟨v.lookups, v.lookups, unawaitedLookupShrink_refl p v,
        places_looks_joins_of_v4_row hs2_rel hs2_eth hs2_now_ms hn hp hna (hne2 n hn hp),
        Or.inl rfl, hs2_rel⟩
    | @write rows rowsMut before n back put used1 ready sMid _ hasRef hread _ hnextUsed hforg hasMut hwrite _ hask =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s2.neighbours = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨hslot_lt, hbef_get⟩ := places_slice_get_eq s2.neighbours hread
      have hslot8 : pSlot.val < 8 := by rw [s2.neighbours.property] at hslot_lt; scalar_tac
      rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
      have hnbMid : (LinkEffect.forgottenHintLink { s2 with neighbours_used := LinkEffect.grownUsed s2.neighbours_used used1 } pSlot).neighbours =
          s2.neighbours := by unfold LinkEffect.forgottenHintLink; rfl
      change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (rowsMut, back) at hasMut
      rw [hnbMid, LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
      obtain ⟨⟨n', put'⟩, hwr', hn'v, hput'v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s2.neighbours.to_slice pSlot (by simp [Slice.length, Array.val_to_slice, s2.neighbours.property]; exact hslot8))
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hwrite.symm.trans hwr')
      have hn_eq : n = before := by
        have hg : s2.neighbours.val[pSlot.val]? = some n := by
          rw [List.getElem?_eq_getElem hslot_lt]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
        rw [hbef_get] at hg; exact (Option.some.inj hg).symm
      obtain rfl := hn_eq
      let newRow := LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize n) (core.num.U32.from_be_bytes a) n
      have hputval : (put newRow).val = s2.neighbours.val.set pSlot.val newRow := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
      have hnb' : s'.neighbours.val = s2.neighbours.val.set pSlot.val newRow := by
        rw [hk.neighbours]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s2.neighbours.property), hputval]
      have hused1v : used1.val = pSlot.val + 1 := by rw [Library.add_val hnextUsed]; rfl
      have hused' : s'.neighbours_used.val = max s2.neighbours_used.val (pSlot.val + 1) := by
        rw [hk.neighbours_used]; dsimp only [LinkEffect.forgottenHintLink, LinkEffect.grownUsed]
        split <;> scalar_tac
      have hhint_eq : s'.neighbour_hint = LinkEffect.forgottenHint s2.neighbour_hint pSlot := by
        rw [hk.neighbour_hint]; rfl
      have hl := hs2_rel.lookup_inv hs2_eth
      obtain ⟨hat_le, hpl_found, hpl_skip⟩ := places_place_of_spec hs2_rel hs2_eth hpl
      have hnew_pend : newRow.kept = .Wanted ∨ newRow.kept = .Unresolved := by
        have hp := LinkEffect.lookupRow_pending at_ 8#usize (core.num.U32.from_be_bytes a) n
        cases hk0 : newRow.kept <;> rw [hk0] at hp <;> simp [LinkEffect.isPending] at hp <;> simp
      have hnew_addr : newRow.address = core.num.U32.from_be_bytes a := by
        dsimp only [newRow]; unfold LinkEffect.lookupRow LinkEffect.roundRow LinkEffect.startRow
        cases hspot with
        | fresh hlacks _ _ =>
          rw [ite_eq_left hlacks]; split <;> rfl
        | own hhas _ =>
          rw [ite_eq_right hhas]
          obtain ⟨r0, hgr0, _, hra0⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
          rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0
          split <;> exact hra0
      have hmk_rel : ∀ {v' : View R} (hbase : PlacesLinkStateRel p set v' s2)
          (hv4_lk : ∀ r ∈ s'.neighbours.val, (r.kept = .Wanted ∨ r.kept = .Unresolved) →
            r.want = .Yes ∧ r.sent.val ≤ 3 ∧ (r.asked = .Never → r.sent = 0#u8) ∧
            Link.broadcast_hop4 Effect.Places.placesMem s' r.address = ok false ∧
            ((core.num.U32.to_be_bytes r.address).val.getD 0 0#u8).val / 16 ≠ 14 ∧
            ∃ lk ∈ v'.lookups, lk.hop = (p, (core.num.U32.to_be_bytes r.address).val) ∧
              lk.left = 3 - r.sent.val ∧
              (∀ t, r.asked = .At t → t.val ≤ lk.last ∧ (0 < r.sent.val → lk.last ≤ t.val)))
          (hv6_lk : ∀ r ∈ s'.nd.cache.val, r.address ≠ 0#u128 → r.failed = false → r.entry.reach = .Incomplete →
            r.sent.val ≤ 3 ∧ (r.want_ns = .Nothing → 0 < r.sent.val) ∧ (r.want_ns ≠ .Nothing → r.sent.val < 3) ∧
            (core.num.U128.to_be_bytes r.address).val.getD 0 0#u8 ≠ 255#u8 ∧
            ∃ lk ∈ v'.lookups, lk.hop = (p, (core.num.U128.to_be_bytes r.address).val) ∧
              lk.left = 3 - r.sent.val ∧
              (r.want_ns = .Nothing → r.since.val = lk.last ∧ r.deadline.val = r.since.val + 1000) ∧
              (∀ t, r.ns_spaced_from = .At t → t.val ≤ lk.last) ∧
              r.address ≠ 1#u128 ∧ 1280 ≤ s'.device_mtu.val ∧
              (r.sent = 0#u8 → r.since.val ≤ lk.last) ∧ (0 < r.sent.val → ∃ t, r.ns_spaced_from = .At t)),
          PlacesLinkStateRel p set v' s' := by
        intro v' hbase hv4_lk hv6_lk
        have hcoh := hbase.coh hs2_eth; have ho := hbase.own_inv hs2_eth; have hu := hbase.untested_inv hs2_eth
        have hw := hbase.wanted_inv hs2_eth; have ha := hbase.asked_inv hs2_eth
        refine places_eth_rel_of_fields hbase hs2_eth hinv' hextra' (hk.medium.trans hs2_eth)
          hk.address hk.device_mtu hk.nd_link_mtu
          ⟨(fun hnz => by
             rw [hhint_eq] at hnz ⊢
             unfold LinkEffect.forgottenHint at hnz ⊢
             by_cases heq : s2.neighbour_hint.at = pSlot
             · rw [ite_eq_left heq] at hnz; exact absurd rfl hnz
             · rw [ite_eq_right heq] at hnz ⊢
               obtain ⟨r, hgr, hres, hra, hrl, hru⟩ := hcoh.hint_coherent hnz
               have hne : s2.neighbour_hint.at.val ≠ pSlot.val := fun h' => heq (UScalar.eq_of_val_eq h')
               exact ⟨r, by rw [hnb', List.getElem?_set_ne (Ne.symm hne)]; exact hgr, hres, hra, hrl, hru⟩),
           (fun r hr hres hlt => by
             rw [hnb'] at hr; rw [hk.now] at hlt
             rcases List.mem_or_eq_of_mem_set hr with hm | rfl
             · exact hcoh.neighbours_reaches r hm hres hlt
             · rcases hnew_pend with h0 | h0 <;> rw [h0] at hres <;> cases hres),
           (by rw [hk.ipv4_broadcasts, hk.broadcasts_len]; exact hcoh.broadcasts_valid),
           (by rw [hk.nd_cache]; exact hcoh.nd_failed_not_stale)⟩
          (fun a0 mac hr => hbase.v6_resolved_reaches hs2_eth a0 mac (by rw [places_nd_resolved_congr hk.nd_cache] at hr; exact hr))
          (placesOwnInv_of_eq ho hk.addresses hk.addresses_len hk.nd_own hk.nd_own_len hk.nd_retrans_ms hk.unreachable_ms hk.receive_limit)
          (placesUntestedInv_of_own_eq hu hk.nd_own hk.nd_own_len)
          (places_owed_inv_of_ring_eq (hbase.owed_inv hs2_eth) hk.owed hk.owed_start hk.owed_len)
          ⟨by rw [hk.nd_cache]; exact hw.delay_wanted,
           by rw [hk.nd_cache]; exact hw.probe_wanted,
           by rw [hk.nd_cache]; exact hw.unicast_ns_probe,
           by rw [hk.nd_cache]; exact hw.cache_valid⟩
          ⟨ha.spacing,
           (fun a0 t hmem h4 => by
             rw [hk.now]
             refine (ha.v4_backed a0 t hmem h4).elim Or.inl ?_
             rintro ⟨r, hr, hne, hra, ta, hta, htle⟩
             obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
             have hj8 : j < 8 := by rw [s2.neighbours.property] at hj; scalar_tac
             by_cases hjs : j = pSlot.val
             · subst hjs
               have hreq : s2.neighbours.val[pSlot.val]'hj = n :=
                 Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hbef_get])
               rw [hreq] at hne hra hta
               cases hspot with
               | fresh hlacks hpf hroom =>
                 rcases places_place_for_evict_spec hpf hroom hbef_get with hemp | ⟨_, hsp⟩
                 · rw [hl.v4_empty_asked n (List.mem_of_getElem? hbef_get) hemp] at hta; cases hta
                 · left
                   dsimp only [LinkEffect.forgottenHintLink]
                   rw [hta] at hsp; simp only [LinkEffect.spacedNow, decide_eq_true_eq] at hsp
                   have hlt_max := hs2_rel.extra.now_lt_max
                   omega
               | own hhas _ =>
                 right
                 refine ⟨newRow, by rw [hnb']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s2.neighbours.property]; exact hslot8)),
                   by rcases hnew_pend with h0 | h0 <;> rw [h0] <;> simp, ?_, ta, ?_, htle⟩
                 · have hna : newRow.address = n.address := by
                     dsimp only [newRow]; rw [LinkEffect.lookupRow, LinkEffect.roundRow_address]
                     unfold LinkEffect.startRow; rw [ite_eq_right hhas]
                   rw [hna]; exact hra
                 · dsimp only [newRow]; rw [LinkEffect.lookupRow, LinkEffect.roundRow_asked]
                   unfold LinkEffect.startRow; rw [ite_eq_right hhas]; exact hta
             · right
               refine ⟨s2.neighbours.val[j]'hj, ?_, hne, hra, ta, hta, htle⟩
               rw [hnb']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hjs), List.getElem?_eq_getElem hj])),
           (by rw [hk.now, hk.nd_cache, hk.nd_ns_unheld]; exact ha.v6_backed),
           (fun r hr t ht => by
             rw [hk.now]; rw [hnb'] at hr
             rcases List.mem_or_eq_of_mem_set hr with hm | rfl
             · exact ha.v4_asked_le_now r hm t ht
             · dsimp only [newRow] at ht
               rw [LinkEffect.lookupRow, LinkEffect.roundRow_asked] at ht
               unfold LinkEffect.startRow at ht
               split at ht
               · simp [LinkEffect.emptiedRow] at ht
               · exact ha.v4_asked_le_now n (List.mem_of_getElem? hbef_get) t ht),
           (by rw [hk.now, hk.nd_cache, hk.nd_ns_unheld]; exact ha.v6_asked_le_now),
           (by rw [hk.now]; exact ha.now_le_ms)⟩
          ⟨(fun j hj1 hj2 r hgr => by
             rw [hused'] at hj1; rw [hnb', List.getElem?_set_ne (by omega)] at hgr
             exact hl.v4_used_tail j (by omega) hj2 r hgr),
           (fun i j hi hj hij r1 r2 hg1 hg2 hne1 hne2 => by
             rw [hnb'] at hg1 hg2
             by_cases his : i = pSlot.val
             · subst his
               rw [List.getElem?_set_self (by rw [s2.neighbours.property]; exact hslot8)] at hg1
               obtain rfl := Option.some.inj hg1
               rw [List.getElem?_set_ne hij] at hg2
               rw [hnew_addr]
               cases hspot with
               | fresh hlacks _ _ => exact Ne.symm (hpl_skip (by rw [hlacks]; rfl) j hj r2 hg2 hne2)
               | own hhas _ =>
                 have hba : n.address = core.num.U32.from_be_bytes a := by
                   obtain ⟨r0, hgr0, _, hra0⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
                   rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact hra0
                 have hbne : n.kept ≠ .Empty := by
                   obtain ⟨r0, hgr0, hne0, _⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
                   rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact hne0
                 rw [← hba]; exact hl.v4_nb_nodup at_.val j hslot8 hj hij n r2 hbef_get hg2 hbne hne2
             · by_cases hjs : j = pSlot.val
               · subst hjs
                 rw [List.getElem?_set_self (by rw [s2.neighbours.property]; exact hslot8)] at hg2
                 obtain rfl := Option.some.inj hg2
                 rw [List.getElem?_set_ne (Ne.symm his)] at hg1
                 rw [hnew_addr]
                 cases hspot with
                 | fresh hlacks _ _ => exact hpl_skip (by rw [hlacks]; rfl) i hi r1 hg1 hne1
                 | own hhas _ =>
                   have hba : n.address = core.num.U32.from_be_bytes a := by
                     obtain ⟨r0, hgr0, _, hra0⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
                     rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact hra0
                   have hbne : n.kept ≠ .Empty := by
                     obtain ⟨r0, hgr0, hne0, _⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
                     rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact hne0
                   rw [← hba]; exact hl.v4_nb_nodup i at_.val hi hslot8 hij r1 n hg1 hbef_get hne1 hbne
               · rw [List.getElem?_set_ne (Ne.symm his)] at hg1; rw [List.getElem?_set_ne (Ne.symm hjs)] at hg2
                 exact hl.v4_nb_nodup i j hi hj hij r1 r2 hg1 hg2 hne1 hne2),
           (fun r hr he => by
             rw [hnb'] at hr
             rcases List.mem_or_eq_of_mem_set hr with hm | rfl
             · exact hl.v4_empty_asked r hm he
             · rcases hnew_pend with h0 | h0 <;> rw [h0] at he <;> cases he),
           (fun r hr => by
             rw [hk.now]; dsimp only [LinkEffect.forgottenHintLink]; rw [hnb'] at hr
             rcases List.mem_or_eq_of_mem_set hr with hm | rfl
             · exact hl.v4_failed_le r hm
             · have hf0 := hl.v4_failed_le n (List.mem_of_getElem? hbef_get)
               dsimp only [newRow]
               rw [LinkEffect.lookupRow, LinkEffect.roundRow_failed, LinkEffect.roundRow_asked]
               unfold LinkEffect.startRow
               split
               · exact ⟨by simpa [LinkEffect.emptiedRow] using hf0.1, fun _ ht => by simp [LinkEffect.emptiedRow] at ht⟩
               · exact hf0),
           hv4_lk, hv6_lk⟩
      cases hpa : LinkEffect.pendingAt at_ 8#usize n with
      | true =>
        have hhas : at_ ≠ 8#usize := by
          unfold LinkEffect.pendingAt at hpa; split at hpa
          · cases hpa
          · assumption
        have hbp : n.kept = .Wanted ∨ n.kept = .Unresolved := by
          unfold LinkEffect.pendingAt at hpa; rw [ite_eq_right hhas] at hpa
          cases hk0 : n.kept <;> rw [hk0] at hpa <;> simp [LinkEffect.isPending] at hpa <;> simp
        have hslot_eq : pSlot = at_ := by
          cases hspot with
          | fresh hlacks _ _ => exact absurd hlacks hhas
          | own _ _ => rfl
        have hba : n.address = core.num.U32.from_be_bytes a := by
          obtain ⟨r0, hgr0, _, hra0⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
          rw [← hslot_eq, hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact hra0
        have hnew_fields : newRow.sent = n.sent ∧ newRow.asked = n.asked ∧ newRow.want = .Yes := by
          dsimp only [newRow]; rw [hpa]; unfold LinkEffect.lookupRow LinkEffect.roundRow LinkEffect.startRow
          rw [ite_eq_right hhas]; simp
        have hs'_rel : PlacesLinkStateRel p set v s' := hmk_rel hs2_rel
          (fun r hr hp => by
            rw [hnb'] at hr
            rcases List.mem_or_eq_of_mem_set hr with hm | rfl
            · obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups r hm hp
              exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hk.ipv4_broadcasts, hk.broadcasts_len]; exact h4, h5, rest⟩
            · obtain ⟨_, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n (List.mem_of_getElem? hbef_get) hbp
              rw [hnew_fields.1, hnew_fields.2.1, hnew_fields.2.2, hnew_addr, ← hba]
              exact ⟨rfl, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hk.ipv4_broadcasts, hk.broadcasts_len]; exact h4, h5, rest⟩)
          (by rw [hk.nd_cache, hk.device_mtu]; exact hl.v6_lookups)
        exact ⟨fun _ => ⟨v.lookups, v.lookups, unawaitedLookupShrink_refl p v,
          places_looks_joins_of_v4_row hs2_rel hs2_eth hs2_now_ms
            (List.mem_of_getElem? hbef_get) hbp hba (hne2 n (List.mem_of_getElem? hbef_get) hbp),
          Or.inl rfl, hs'_rel⟩, fun _ => hs'_rel⟩
      | false =>
        have hno_pend : ∀ r ∈ s2.neighbours.val, r.address = core.num.U32.from_be_bytes a →
            r.kept ≠ .Wanted ∧ r.kept ≠ .Unresolved ∧ (r.kept = .Resolved → r.until.val ≤ s2.now.val) := by
          intro r hr hra
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
          have hj8 : j < 8 := by rw [s2.neighbours.property] at hj; exact hj
          cases hspot with
          | fresh hlacks _ _ =>
            have hne := fun hne => hpl_skip (by rw [hlacks]; rfl) j hj8 _ (List.getElem?_eq_getElem hj) hne hra
            exact ⟨fun h1 => hne (by rw [h1]; simp), fun h1 => hne (by rw [h1]; simp),
              fun h1 => (hne (by rw [h1]; simp)).elim⟩
          | own hhas hunheld =>
            have hba : n.address = core.num.U32.from_be_bytes a ∧ n.kept ≠ .Empty := by
              obtain ⟨r0, hgr0, hne0, hra0⟩ := hpl_found (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); omega)
              rw [hbef_get] at hgr0; obtain rfl := Option.some.inj hgr0; exact ⟨hra0, hne0⟩
            have hnotp : LinkEffect.isPending n.kept = false := by
              unfold LinkEffect.pendingAt at hpa; rw [ite_eq_right hhas] at hpa; exact hpa
            by_cases hja : j = at_.val
            · subst hja
              have heq : s2.neighbours.val[at_.val]'hj = n :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hbef_get])
              rw [heq]
              refine ⟨?_, ?_, places_held_false_imp hbef_get (hs2_now ▸ hunheld)⟩
              · cases hk0 : n.kept <;> rw [hk0] at hnotp <;> simp [LinkEffect.isPending] at hnotp ⊢
              · cases hk0 : n.kept <;> rw [hk0] at hnotp <;> simp [LinkEffect.isPending] at hnotp ⊢
            · have habs : ∀ hne : (s2.neighbours.val[j]'hj).kept ≠ .Empty, False := fun hne =>
                hl.v4_nb_nodup j at_.val hj8 hslot8 hja _ n (List.getElem?_eq_getElem hj) hbef_get
                  hne hba.2 (hra.trans hba.1.symm)
              exact ⟨fun h1 => habs (by rw [h1]; simp), fun h1 => habs (by rw [h1]; simp),
                fun h1 => (habs (by rw [h1]; simp)).elim⟩
        have htold2 : Link.owes_failure Effect.Places.placesMem s2 (.V4 a) = ok false := by
          have ht := hopen.told; rw [AddressOctets.u32_to_from] at ht; exact ht
        have hno_asked : ∀ k ∈ v.held, ¬ k.Asked (p, a.val) := by
          rcases hprior with hbk1 | hno
          · exfalso
            have hbk2 : HopBacked Effect.Places.placesMem s2 (.V4 a) := by
              cases hdue with
              | skip _ => exact hbk1
              | fail _ hfail => exact places_hopBacked_fail_due_arp h heth hs2_rel hfail hbk1
            rcases hbk2 with hres2 | howe2
            · obtain ⟨r, hr, hra, hrp, _⟩ := places_resolving_v4_true hs2_rel hs2_eth hres2
              obtain ⟨h1, h2, _⟩ := hno_pend r hr hra
              exact hrp.elim h1 h2
            · rw [htold2] at howe2; cases Library.ok_inj howe2
          · exact hno
        let lookupsMid : List Lookup := v.lookups.filter (fun lk => decide (lk.hop ≠ (p, a.val)))
        let lkNew : Lookup := ⟨(p, a.val), v.ms, 3⟩
        have hsh : UnawaitedLookupShrink p v lookupsMid := unawaitedLookupShrink_filter_hop p v a.val hno_asked
        have hlooks : { v with lookups := lookupsMid }.Looks (p, a.val) (lookupsMid ++ [lkNew]) :=
          View.Looks.begins (fun lk hlk => of_decide_eq_true (List.mem_filter.mp hlk).2) hno_asked
        have hnew_fresh : newRow.sent = 0#u8 ∧ newRow.want = .Yes := by
          dsimp only [newRow]; rw [hpa]; unfold LinkEffect.lookupRow LinkEffect.roundRow; simp
        obtain ⟨hbh_f, hmc_f⟩ := places_arp_group4_false hgrp hll
        have hbd_eq : s2.ipv4_broadcasts = s1.ipv4_broadcasts ∧ s2.broadcasts_len = s1.broadcasts_len := by
          cases hdue with
          | skip => exact ⟨rfl, rfl⟩
          | fail _ hf =>
            have hk1 := LinkEffect.fail_due_arp_keeps_parts Effect.Places.placesMem hf
            exact ⟨hk1.ipv4_broadcasts, hk1.broadcasts_len⟩
        have hbase_filt : PlacesLinkStateRel p set { v with lookups := lookupsMid ++ [lkNew] } s2 :=
          placesLinkStateRel_lookups_filter_append lkNew hs2_rel hs2_eth
            (fun r hr hrp heq => by
              have hra : r.address = core.num.U32.from_be_bytes a := by
                have h1 : core.num.U32.to_be_bytes r.address = a := Std.Array.ext _ _ heq
                rw [← h1, AddressOctets.u32_from_to]
              obtain ⟨h1, h2, _⟩ := hno_pend r hr hra; exact hrp.elim h1 h2)
            (fun r _ _ _ _ heq => by
              have hlen := congrArg List.length heq
              rw [(core.num.U128.to_be_bytes r.address).property, a.property] at hlen; cases hlen)
        have hrel_new : PlacesLinkStateRel p set { v with lookups := lookupsMid ++ [lkNew] } s' :=
          hmk_rel hbase_filt
            (fun r hr hp => by
              rw [hnb'] at hr
              rcases List.mem_or_eq_of_mem_set hr with hm | rfl
              · obtain ⟨h1, h2, h3, h4, h5, lk0, hlk0, rest⟩ := (hbase_filt.lookup_inv hs2_eth).v4_lookups r hm hp
                exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hk.ipv4_broadcasts, hk.broadcasts_len]; exact h4,
                  h5, lk0, hlk0, rest⟩
              · refine ⟨hnew_fresh.2, by rw [hnew_fresh.1]; decide, fun _ => hnew_fresh.1,
                  by rw [hnew_addr]; unfold Link.broadcast_hop4 Link.broadcast4 at hbh_f ⊢; rw [hk.ipv4_broadcasts, hk.broadcasts_len, hbd_eq.1, hbd_eq.2]; exact hbh_f,
                  by rw [hnew_addr]; exact hmc_f,
                  lkNew, List.mem_append_right _ (List.mem_singleton_self _),
                  by rw [hnew_addr, AddressOctets.u32_to_from], by rw [hnew_fresh.1]; rfl,
                  fun t ht => by
                    have htle : t.val ≤ s2.now.val := by
                      dsimp only [newRow] at ht; rw [LinkEffect.lookupRow, LinkEffect.roundRow_asked] at ht
                      unfold LinkEffect.startRow at ht
                      split at ht
                      · simp [LinkEffect.emptiedRow] at ht
                      · exact (hs2_rel.asked_inv hs2_eth).v4_asked_le_now n (List.mem_of_getElem? hbef_get) t ht
                    exact ⟨by dsimp only [lkNew]; omega, fun hpos => by rw [hnew_fresh.1] at hpos; cases hpos⟩⟩)
            (by rw [hk.nd_cache, hk.device_mtu]; exact (hbase_filt.lookup_inv hs2_eth).v6_lookups)
        have htold' : Link.owes_failure Effect.Places.placesMem s' (.V4 a) = ok false := by
          obtain ⟨bo, hbo, hboiff⟩ := places_owes_failure_spec hinv' (.V4 a)
          cases bo with
          | false => exact hbo
          | true =>
            exfalso
            have h2t : Link.owes_failure Effect.Places.placesMem s2 (.V4 a) = ok true :=
              places_owes_failure_mono hinv' hs2_rel.inv (by rw [hk.owed_up_start]; unfold LinkEffect.forgottenHintLink; rfl)
                (by rw [hk.owed_up_len]; unfold LinkEffect.forgottenHintLink; exact le_refl _)
                (fun _ _ => by rw [hk.owed_up, hk.owed_up_start]; unfold LinkEffect.forgottenHintLink; rfl) hbo
            rw [htold2] at h2t; cases Library.ok_inj h2t
        refine ⟨fun _ => ⟨lookupsMid, lookupsMid ++ [lkNew], hsh, hlooks, Or.inr ⟨rfl, htold'⟩, hrel_new⟩, fun hbf => ?_⟩
        exfalso
        rw [hbf] at hb
        unfold Link.resolving at hb; simp only [lift, Std.bind_ok] at hb
        obtain ⟨at', hpl', hb⟩ := Library.bind_ok_inv hb
        obtain ⟨len', hlen', hb⟩ := Library.bind_ok_inv hb
        rw [Effect.Interface.places_neighbours_len_eq] at hlen'; obtain rfl := Library.ok_inj hlen'
        obtain ⟨_, hfound', hskip'⟩ := places_place_of_spec hrel_new (hk.medium.trans hs2_eth) hpl'
        have hslot_get' : s'.neighbours.val[pSlot.val]? = some newRow := by
          rw [hnb', List.getElem?_set_self (by rw [s2.neighbours.property]; exact hslot8)]
        have hne_empty : newRow.kept ≠ .Empty := by rcases hnew_pend with h0 | h0 <;> rw [h0] <;> simp
        by_cases hge : at' ≥ 8#usize
        · have hat'8 : at'.val = 8 := by have := (places_place_of_spec hrel_new (hk.medium.trans hs2_eth) hpl').1; scalar_tac
          exact hskip' hat'8 pSlot.val hslot8 newRow hslot_get' hne_empty hnew_addr
        · rw [ite_eq_right hge] at hb
          have hat'lt : at'.val < 8 := by scalar_tac
          obtain ⟨r', hgr', hne', hra'⟩ := hfound' hat'lt
          have heq_idx : at'.val = pSlot.val := by
            by_contra hne
            exact (hrel_new.lookup_inv (hk.medium.trans hs2_eth)).v4_nb_nodup at'.val pSlot.val hat'lt hslot8 hne r' newRow
              hgr' hslot_get' hne' hne_empty (hra'.trans hnew_addr.symm)
          rw [heq_idx, hslot_get'] at hgr'; obtain rfl := Option.some.inj hgr'
          obtain ⟨sl', hsl', hb⟩ := Library.bind_ok_inv hb
          change Array.Insts.CoreConvertAsRefSlice.as_ref s'.neighbours = ok sl' at hsl'
          rw [LinkLayerState.array_as_ref_eq] at hsl'; obtain rfl := Library.ok_inj hsl'
          obtain ⟨r'', hr'', hb⟩ := Library.bind_ok_inv hb
          obtain ⟨_, hgr''⟩ := places_slice_get_eq s'.neighbours hr''
          rw [heq_idx, hslot_get'] at hgr''; obtain rfl := Option.some.inj hgr''
          obtain ⟨bp, hbp, hb⟩ := Library.bind_ok_inv hb
          rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
          have hpt : LinkEffect.isPending newRow.kept = true := LinkEffect.lookupRow_pending _ _ _ _
          rw [hpt, hnew_fresh.2] at hb; simp at hb

/-! ## 2. Ethernet `discovery::Link::resolve6` containment -/

private theorem places_resolve6_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s1 s' : PLink} {a : Std.Array U8 16#usize}
    (h : PlacesLinkStateRel p set v s1) (heth : s1.medium = .Ethernet)
    (hcb : PlacesCreditBound s1) (hnow : s1.now.val = v.ms)
    (hprior : HopBacked Effect.Places.placesMem s1 (.V6 a) ∨ ∀ k ∈ v.held, ¬ k.Asked (p, a.val))
    (hrun : discovery.Link.resolve6 Effect.Places.placesMem s1 s1.now (core.num.U128.from_be_bytes a) = ok s') :
    ∃ b, Link.resolving Effect.Places.placesMem s' (.V6 a) = ok b ∧
      (b = true → ∃ lookupsMid lookups,
        UnawaitedLookupShrink p v lookupsMid ∧
        { v with lookups := lookupsMid }.Looks (p, a.val) lookups ∧
        (lookupsMid = v.lookups ∨
          (lookupsMid = v.lookups.filter (fun lk => decide (lk.hop ≠ (p, a.val))) ∧
            Link.owes_failure Effect.Places.placesMem s' (.V6 a) = ok false)) ∧
        PlacesLinkStateRel p set { v with lookups } s') ∧
      (b = false → PlacesLinkStateRel p set v s') := by
  have hinv' := (Top.places_resolve6_inv h.inv hrun).1
  obtain ⟨b, hb⟩ := Top.places_resolving_ok s' (.V6 a) hinv'.neighbours_used_le
  refine ⟨b, hb, ?_⟩
  unfold discovery.Link.resolve6 at hrun
  obtain ⟨bdis, hbdis, hrun⟩ := Library.bind_ok_inv hrun
  rw [LinkEffect.ipv6_disabled_eq] at hbdis; obtain rfl := Library.ok_inj hbdis
  obtain ⟨bmc, hbmc, hrun⟩ := Library.bind_ok_inv hrun
  have hmin1280 : nd.MIN_LINK_MTU.val = 1280 := by rw [LinkEffect.min_link_mtu_eq]; rfl
  by_cases hskip : (((decide (s1.device_mtu < nd.MIN_LINK_MTU) || decide (core.num.U128.from_be_bytes a = 0#u128)) ||
      decide (core.num.U128.from_be_bytes a = 1#u128)) || bmc) = true
  · rw [ite_eq_left hskip] at hrun; obtain rfl := Library.ok_inj hrun
    refine ⟨fun hbt => ?_, fun _ => h⟩
    exfalso
    obtain ⟨at0, row, hpl0, hat0, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true (hbt ▸ hb)
    have hne0 : row.address ≠ 0#u128 := by
      have := (Top.places_nd_place_spec hpl0).2.1 hat0
      rw [← hra] at this; exact this.1
    obtain ⟨_, _, _, hmc_r, _, _, _, _, _, _, hne1_r, hmtu_r, _, _⟩ :=
      (h.lookup_inv heth).v6_lookups row (List.mem_of_getElem? hget) hne0 hrf hrinc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
    rcases hskip with ((hdis | h0) | h1) | hmc
    · have : s1.device_mtu.val < 1280 := by rw [← hmin1280]; exact hdis
      omega
    · exact hne0 (hra.trans h0)
    · exact hne1_r (hra.trans h1)
    · obtain ⟨hrunm, _⟩ := LinkLayerNdCore.is_multicast_spec (core.num.U128.from_be_bytes a)
      have hdiv : (core.num.U128.from_be_bytes a).val / 2 ^ 120 = 255 :=
        of_decide_eq_true (Library.ok_inj (hrunm.symm.trans (hmc ▸ hbmc)))
      have hbe := CodecMeaning.u128_to_be_bytes (core.num.U128.from_be_bytes a)
      rw [hra] at hmc_r; rw [hbe] at hmc_r
      have hbyte0 : (Wire.beBytes 16 (core.num.U128.from_be_bytes a).val).getD 0 0#u8 = 255#u8 := by
        apply UScalar.eq_of_val_eq
        have h1 : ((Wire.beBytes 16 (core.num.U128.from_be_bytes a).val).getD 0 0#u8).val =
            ((core.num.U128.from_be_bytes a).val / 2 ^ 120) % 256 := by
          simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
        rw [h1, hdiv]; rfl
      exact hmc_r hbyte0
  · rw [ite_eq_right hskip] at hrun
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hskip
    obtain ⟨⟨⟨hndis, hne0⟩, hne1⟩, rfl⟩ := hskip
    have hmtu1280 : 1280 ≤ s1.device_mtu.val := by
      have : ¬ (s1.device_mtu.val < nd.MIN_LINK_MTU.val) := hndis; omega
    obtain ⟨s2, hs2, hrun⟩ := Library.bind_ok_inv hrun
    have hs2_all : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s1.now ∧
        PlacesCreditBound s2 ∧
        (HopBacked Effect.Places.placesMem s2 (.V6 a) ∨ ∀ k ∈ v.held, ¬ k.Asked (p, a.val)) ∧
        ∀ j < 8, ∀ n, s2.nd.cache.val[j]? = some n → isPending6 n = true →
          n.want_ns = .Nothing → s1.now.val < n.deadline.val := by
      by_cases hdue : s1.now ≥ s1.due
      · rw [ite_eq_left hdue] at hs2
        obtain ⟨hr2, he2, hn2⟩ := places_timers_eth_preserves h heth hs2 (h.asked_inv heth).now_le_ms
        obtain ⟨hcb2, hq2⟩ := placesCreditBound_timers_and_quiet h.inv h.extra (by rw [heth]; simp) hcb hs2
        exact ⟨hr2, he2, hn2, hcb2, hprior.imp (places_hopBacked_timers h heth hr2 hs2 (h.asked_inv heth).now_le_ms) id,
          hq2 (hnow ▸ view_ms_lt_u64_max_sub_one v)⟩
      · rw [ite_eq_right hdue] at hs2; obtain rfl := Library.ok_inj hs2
        have hlt_due : s1.now.val < s1.due.val := by scalar_tac
        exact ⟨h, heth, rfl, hcb, hprior, fun j hj n hgn hnp _ =>
          Nat.lt_of_lt_of_le hlt_due (h.extra.due_le_cache j hj n hgn ((isPending6_eq_true n).mp hnp).1)⟩
    obtain ⟨hs2_rel, hs2_eth, hs2_now, hcb2, hprior2, hq2⟩ := hs2_all
    cases (LinkEffect.resolve6_now_effect Effect.Places.placesMem s2 s1.now (core.num.U128.from_be_bytes a) s').mp hrun with
    | stays _ =>
      refine ⟨fun hbt => ?_, fun _ => hs2_rel⟩
      obtain ⟨at_, row, _, hat, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true (hbt ▸ hb)
      have hrne0 : row.address ≠ 0#u128 := hra.symm ▸ hne0
      obtain ⟨hsle, _, hlt3, _, lk, hlk_mem, hlk_hop, hlk_left, hlk_since, _, _, _⟩ :=
        (hs2_rel.lookup_inv hs2_eth).v6_lookups row (List.mem_of_getElem? hget) hrne0 hrf hrinc
      rw [hra, AddressOctets.u128_to_from] at hlk_hop
      refine ⟨v.lookups, v.lookups, unawaitedLookupShrink_refl p v, View.Looks.joins hlk_mem hlk_hop ?_, Or.inl rfl, hs2_rel⟩
      cases hwn : row.want_ns with
      | Multicast | Unicast => exact Or.inl (by have := hlt3 (by rw [hwn]; simp); omega)
      | Nothing =>
        obtain ⟨hs_le, hdl_le⟩ := hlk_since hwn
        have hdl_gt := hq2 at_.val hat row hget ((isPending6_eq_true row).mpr ⟨hrne0, hrf, hrinc⟩) hwn
        have hms_v : ({ v with lookups := v.lookups } : View R).ms = v.ms := rfl
        exact Or.inr (by rw [hms_v]; omega)
    | @asks len victim listed claim _ hall hclaim hvic hrow hrt happ =>
      have hlen8 : len = 8#usize :=
        Library.ok_inj (hall.wanted.size.symm.trans (Effect.Interface.places_cache_len_eq s2.nd))
      subst hlen8
      have hno_entry : ∀ n ∈ s2.nd.cache.val, n.address ≠ core.num.U128.from_be_bytes a := by
        intro n hn
        obtain ⟨at0, hpl0, habs0⟩ := hall.wanted.absent
        obtain ⟨hle0, _, hskip0⟩ := Top.places_nd_place_spec hpl0
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [s2.nd.cache.property] at hj; scalar_tac
        have hat8 : at0.val = 8 := by
          have hge0 : ¬ at0.val < 8 := fun hlt => habs0 (by scalar_tac)
          omega
        exact hskip0 hne0 j (by omega) _ (List.getElem?_eq_getElem hj)
      have htold2 : Link.owes_failure Effect.Places.placesMem s2 (.V6 a) = ok false := by
        have ht := hall.wanted.told; rw [AddressOctets.u128_to_from] at ht; exact ht
      have hno_asked : ∀ k ∈ v.held, ¬ k.Asked (p, a.val) := by
        rcases hprior2 with hbk2 | hno
        · exfalso
          rcases hbk2 with hres2 | howe2
          · obtain ⟨_, row, _, _, hget, hra, _, _⟩ := places_resolving_v6_true hres2
            exact hno_entry row (List.mem_of_getElem? hget) hra
          · rw [htold2] at howe2; cases Library.ok_inj howe2
        · exact hno
      let lookupsMid : List Lookup := v.lookups.filter (fun lk => decide (lk.hop ≠ (p, a.val)))
      let lkNew : Lookup := ⟨(p, a.val), v.ms, 3⟩
      have hsh : UnawaitedLookupShrink p v lookupsMid := unawaitedLookupShrink_filter_hop p v a.val hno_asked
      have hlooks : { v with lookups := lookupsMid }.Looks (p, a.val) (lookupsMid ++ [lkNew]) :=
        View.Looks.begins (fun lk hlk => of_decide_eq_true (List.mem_filter.mp hlk).2) hno_asked
      have hs2_v1 : PlacesLinkStateRel p set { v with lookups := lookupsMid ++ [lkNew] } s2 :=
        placesLinkStateRel_lookups_filter_append lkNew hs2_rel hs2_eth
          (fun r _ _ heq => by
            have hlen := congrArg List.length heq
            rw [(core.num.U32.to_be_bytes r.address).property, a.property] at hlen; cases hlen)
          (fun r hr _ _ _ heq => by
            have h1 : core.num.U128.to_be_bytes r.address = a := Std.Array.ext _ _ heq
            exact hno_entry r hr (by rw [← h1, AddressOctets.u128_from_to]))
      have hmtu2 : 1280 ≤ s2.device_mtu.val := by
        obtain ⟨dm1, hdm1, h1⟩ := hs2_rel.mtu_eq; obtain ⟨dm2, hdm2, h2⟩ := h.mtu_eq
        rw [hdm1] at hdm2; obtain rfl := Library.ok_inj hdm2; omega
      have hnmc : (core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a)).val.getD 0 0#u8 ≠ 255#u8 :=
        places_u128_is_multicast_false hall.wanted.unicast
      obtain ⟨hs'_v1, _, _⟩ := places_apply6_eth_preserves hs2_v1 hs2_eth
        { addr_valid := fun _ _ _ => ⟨hne1, hnmc⟩
          unreach_ok := fun hc => by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hc
          solicit_ok := fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inl rfl
          unicast_probe := fun hc => by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hc
          link_reaches := fun en hen hni => by obtain rfl := Option.some.inj hen; exact absurd rfl hni
          delay_ok := fun en hen hdel => by obtain rfl := Option.some.inj hen; cases hdel
          probe_ok := fun en hen hpr => by obtain rfl := Option.some.inj hen; cases hpr
          inc_ok := fun en hen _ => by
            obtain rfl := Option.some.inj hen
            refine ⟨⟨hnmc, hne1, hmtu2⟩, fun b hb hba _ _ _ => (hno_entry b hb hba).elim, fun _ => ?_⟩
            exact ⟨by simp [LinkEffect.lookupActions], lkNew, List.mem_append_right _ (List.mem_singleton_self _),
              by rw [AddressOctets.u128_to_from], rfl, by dsimp only [lkNew]; rw [hs2_now, hnow],
              by dsimp only [lkNew]; rw [hnow]⟩ } happ
      have htold' : Link.owes_failure Effect.Places.placesMem s' (.V6 a) = ok false := by
        obtain ⟨bo, hbo, hboiff⟩ := places_owes_failure_spec hinv' (.V6 a)
        cases bo with
        | false => exact hbo
        | true =>
          exfalso
          obtain ⟨k, hk, x, hgx, hmx⟩ := hboiff.mp rfl
          cases (LinkEffect.apply6_effect Effect.Places.placesMem s2 s1.now (core.num.U128.from_be_bytes a)
              (some (LinkEffect.lookupEntry listed)) LinkEffect.lookupActions .No s').mp happ with
          | unreachable _ hu _ => simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hu
          | @kept sA pl len hsettle hrest =>
            have hsA_eq : sA = s2 := by
              cases hsettle.routers with
              | keep => rfl
              | remove hrem _ => simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hrem
            obtain rfl := hsA_eq.symm
            have hcontra2 : ∀ (k0 : Nat), k0 < s2.owed_up_len.val →
                s2.owed_up.val[(s2.owed_up_start.val + k0) % 32]? = some x → False := fun k0 hk0 hgx0 => by
              have ht := (places_owes_failure_true_iff hs2_rel.inv).mpr ⟨k0, hk0, x, hgx0, hmx⟩
              rw [htold2] at ht; cases Library.ok_inj ht
            cases hrest with
            | full _ _ _ => exact hcontra2 k hk hgx
            | evictRefused _ _ _ _ _ _ _ _ hgive =>
              cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s2 _ false s').mp hgive with
              | resolving _ _ _ hqu =>
                cases (LinkEffect.queue_up_effect Effect.Places.placesMem s2 _ _ false s').mp hqu with
                | full => exact hcontra2 k hk hgx
            | update hne' _ =>
              obtain ⟨at0, hpl0, habs0⟩ := hall.wanted.absent
              obtain rfl := Library.ok_inj (hsettle.place.symm.trans hpl0)
              obtain rfl := Library.ok_inj (hsettle.size.symm.trans hall.wanted.size)
              have hle0 := (Top.places_nd_place_spec hpl0).1
              exact absurd (show pl < 8#usize by have : pl.val ≠ 8 := fun h8 => hne' (UScalar.eq_of_val_eq h8); scalar_tac) habs0
            | @fresh _ _ pSlot sl bef sB _ _ _ _ _ _ _ _ _ _ hpl =>
              obtain ⟨_, _, _, _, _, hkfin, _⟩ := LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
              rw [hkfin.owed_up_len] at hk; rw [hkfin.owed_up, hkfin.owed_up_start] at hgx
              cases hpl.evict with
              | keep _ => exact hcontra2 k hk hgx
              | note hfr hne hgive hnote =>
                rename_i sm
                have hfn : sB.owed_up = sm.owed_up ∧ sB.owed_up_start = sm.owed_up_start ∧ sB.owed_up_len = sm.owed_up_len := by
                  unfold discovery.Link.note_ns_evicted at hnote
                  obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
                  exact ⟨rfl, rfl, rfl⟩
                rw [hfn.2.2] at hk; rw [hfn.1, hfn.2.1] at hgx
                cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s2 bef true sm).mp hgive with
                | idle _ => exact hcontra2 k hk hgx
                | resolving _ _ hcap_r hqu =>
                  have hcap32 : _ = 32#usize := Library.ok_inj (hcap_r.symm.trans (Effect.Interface.places_up_capacity_eq s2))
                  subst hcap32
                  obtain ⟨hst_eq, hpush⟩ := places_queue_up_push_item hs2_rel.inv.owed_up_start_lt rfl hqu
                  rcases hpush k hk x hgx with ⟨hk0, hgx0⟩ | ⟨_, _, rfl⟩
                  · exact hcontra2 k hk0 hgx0
                  · have hbef_mem : bef ∈ s2.nd.cache.val := by
                      have hsl := hpl.slice; change Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache = ok sl at hsl
                      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
                      exact List.mem_of_getElem? (places_slice_get_eq s2.nd.cache hpl.row).2
                    exact hno_entry bef hbef_mem hmx
      refine ⟨fun _ => ⟨lookupsMid, lookupsMid ++ [lkNew], hsh, hlooks, Or.inr ⟨rfl, htold'⟩, hs'_v1⟩, fun hbf => ?_⟩
      cases (LinkEffect.apply6_effect Effect.Places.placesMem s2 s1.now (core.num.U128.from_be_bytes a)
          (some (LinkEffect.lookupEntry listed)) LinkEffect.lookupActions .No s').mp happ with
      | unreachable _ hu _ => simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hu
      | @kept sA pl len hsettle hrest =>
        have hsA_eq : sA = s2 := by
          cases hsettle.routers with
          | keep => rfl
          | remove hrem _ => simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hrem
        obtain rfl := hsA_eq.symm
        cases hrest with
        | full _ _ _ => exact hs2_rel
        | evictRefused _ _ _ _ _ _ _ _ hgive =>
          cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s2 _ false s').mp hgive with
          | resolving _ _ _ hqu =>
            cases (LinkEffect.queue_up_effect Effect.Places.placesMem s2 _ _ false s').mp hqu with
            | full => exact hs2_rel
        | update hne' _ =>
          obtain ⟨at0, hpl0, habs0⟩ := hall.wanted.absent
          obtain rfl := Library.ok_inj (hsettle.place.symm.trans hpl0)
          obtain rfl := Library.ok_inj (hsettle.size.symm.trans hall.wanted.size)
          have hle0 := (Top.places_nd_place_spec hpl0).1
          exact absurd (show pl < 8#usize by have : pl.val ≠ 8 := fun h8 => hne' (UScalar.eq_of_val_eq h8); scalar_tac) habs0
        | @fresh _ _ pSlot sl bef sB same since dl sent spf _ _ _ _ _ hpl =>
          exfalso
          have hlen8 : len = 8#usize := by
            have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
          subst hlen8
          obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
            LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
          have hslot_lt : pSlot.val < 8 := by
            have hidx := hpl.row; have hsl := hpl.slice
            change Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache = ok sl at hsl
            rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
            obtain ⟨hlt, _⟩ := places_slice_get_eq s2.nd.cache hidx
            rw [s2.nd.cache.property] at hlt; scalar_tac
          change Array.Insts.CoreConvertAsMutSlice.as_mut sB.nd.cache = ok (rows, back) at hmut
          rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
          let newRow6 : nd.Neighbour6 :=
            { address := core.num.U128.from_be_bytes a, entry := LinkEffect.lookupEntry listed,
              since, deadline := dl, sent, failed := false,
              want_ns := LinkEffect.apply6WantNs LinkEffect.lookupActions.solicit
                (LinkEffect.apply6Moved true bef same) bef.want_ns,
              ns_spaced_from := spf,
              confirmed := LinkEffect.apply6Confirmed s1.now (LinkEffect.lookupEntry listed).reach true bef
                (LinkEffect.apply6Restamp (LinkEffect.apply6Moved true bef same) .No
                  (LinkEffect.lookupEntry listed).reach LinkEffect.lookupActions.solicit) }
          obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec sB.nd.cache.to_slice pSlot newRow6 (by simp [Slice.length, Array.val_to_slice, sB.nd.cache.property]; exact hslot_lt))
          obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
          have hwrval : written.val = sB.nd.cache.val.set pSlot.val newRow6 := by
            rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
          have hcache' : s'.nd.cache.val = sB.nd.cache.val.set pSlot.val newRow6 := by
            rw [hkfin.nd_cache]; dsimp only
            rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact sB.nd.cache.property), hwrval]
          have hget' : s'.nd.cache.val[pSlot.val]? = some newRow6 := by
            rw [hcache', List.getElem?_set_self (by rw [sB.nd.cache.property]; exact hslot_lt)]
          rw [hbf] at hb
          unfold Link.resolving at hb; simp only [lift, Std.bind_ok] at hb
          obtain ⟨o, ho, hb⟩ := Library.bind_ok_inv hb
          unfold nd.Nd.entry at ho
          obtain ⟨idx, hpl', ho⟩ := Library.bind_ok_inv ho
          have hidx_eq : idx = pSlot := Top.places_nd_place_eq_of_nodup hs'_v1.extra hslot_lt hget' hne0 hpl'
          subst hidx_eq
          obtain ⟨sl', hsl', ho⟩ := Library.bind_ok_inv ho
          change Array.Insts.CoreConvertAsRefSlice.as_ref s'.nd.cache = ok sl' at hsl'
          rw [LinkLayerState.array_as_ref_eq] at hsl'; obtain rfl := Library.ok_inj hsl'
          dsimp only at ho
          rw [show Slice.len s'.nd.cache.to_slice = 8#usize from
            UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s'.nd.cache.property]),
            ite_eq_right (fun h8 => by have : idx.val = 8 := congrArg UScalar.val h8; omega)] at ho
          obtain ⟨r0, hr0, ho⟩ := Library.bind_ok_inv ho
          obtain ⟨_, hgr0⟩ := places_slice_get_eq s'.nd.cache hr0
          rw [hget'] at hgr0; obtain rfl := Option.some.inj hgr0
          dsimp only [newRow6] at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho; obtain rfl := Library.ok_inj ho
          dsimp only [newRow6, LinkEffect.lookupEntry] at hb; cases Library.ok_inj hb

/-! ## 3. Top-level Ethernet `Link::want` discharge -/

/-- Ethernet `Link::want` + `Link::resolving` containment on concrete router `Places`
links, unconditionally discharged given `PlacesCreditBound` and `HopBacked` or
no prior asked waiter. -/
theorem places_want_eth {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (req : fictionet_interface_packets.Frame U32)
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hcb : PlacesCreditBound l)
    (hms : now.val = v.ms)
    (hll : ∀ a, req.next_hop = .V4 a →
      core.num.U32.from_be_bytes a ≠ LINK_LOCAL_BROADCAST ∧ l.addresses_len ≠ 0#usize)
    (hprior : HopBacked Effect.Places.placesMem l req.next_hop ∨
      ∀ k ∈ v.held, ¬ k.Asked (p, octetsOf req.next_hop)) :
    ∃ l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
        Effect.Places.placesMem l now req = ok l' ∧
      PlacesCreditBound l' ∧
      ∃ b, fictionet_layer_link.Link.resolving Effect.Places.placesMem l' req.next_hop = ok b ∧
        (b = true → ∃ lookupsMid lookups,
          UnawaitedLookupShrink p v lookupsMid ∧
          { v with lookups := lookupsMid }.Looks (p, octetsOf req.next_hop) lookups ∧
          (lookupsMid = v.lookups ∨
            (lookupsMid = v.lookups.filter (fun lk => decide (lk.hop ≠ (p, octetsOf req.next_hop))) ∧
              Link.owes_failure Effect.Places.placesMem l' req.next_hop = ok false)) ∧
          PlacesLinkStateRel p set { v with lookups } l') ∧
        (b = false → PlacesLinkStateRel p set v l') := by
  obtain ⟨l', hwant, _, _⟩ := Top.places_want_ok l now req h.inv h.extra.hint_at_lt
  have hcb' := placesCreditBound_want h.inv h.extra hcb hwant
  refine ⟨l', hwant, hcb', ?_⟩
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
  rw [heth] at hwant; simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hwant
  obtain ⟨s1, hadv, hwant⟩ := Library.bind_ok_inv hwant
  have hs1_eq : s1 = LinkEffect.advancedLink l now := by
    have hmeq : { l with medium := .Ethernet } = l := by cases l; simp only at heth; subst heth; rfl
    rw [hmeq, LinkEffect.advance_eq] at hadv; exact (Library.ok_inj hadv).symm
  subst hs1_eq
  have hs1_now : (LinkEffect.advancedLink l now).now.val = v.ms :=
    advancedNow_eq_of_le_ms (h.asked_inv heth).now_le_ms hms
  have hs1_rel : PlacesLinkStateRel p set v (LinkEffect.advancedLink l now) :=
    places_clock_deferral_preserves h
      (Effect.Interface.places_advance_inv h.inv (LinkEffect.advance_eq Effect.Places.placesMem l now))
      (Top.places_advance_extra_inv h.extra (LinkEffect.advance_eq Effect.Places.placesMem l now))
      rfl (by change l.now.val ≤ (LinkEffect.advancedNow l.now now).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
      (fun _ => by omega)
  have hprior1 := hprior.imp (places_hopBacked_advance h hs1_rel (LinkEffect.advance_eq Effect.Places.placesMem l now)) id
  cases hnh : req.next_hop with
  | V4 a =>
    rw [hnh] at hwant hprior1; simp only [lift, Std.bind_ok] at hwant
    exact places_resolve4_eth hs1_rel heth hcb hs1_now (hll a hnh).1 (hll a hnh).2 hprior1 hwant
  | V6 a =>
    rw [hnh] at hwant hprior1; simp only [lift, Std.bind_ok] at hwant
    exact places_resolve6_eth hs1_rel heth hcb hs1_now hprior1 hwant

end RouterProofs.Contained.Link
