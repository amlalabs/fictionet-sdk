import RouterProofs.Contained.Link.PlacesEthTimers
import RouterProofs.Top.GluePlacesArp
import RouterProofs.Top.GlueSettlePresArrive
import LinkLayer.Effect.Owe
import LinkLayer.Effect.PlaceFor
import LinkLayer.Effect.Spaced

/-! # Shared Ethernet arrival containment helpers on `Places`

Proves view monotonicity, clock bounds for `Link::advance`, neighbour-table
update lifting, owed-ring append for `Link::owe` and `discovery::Link::owe_nd`,
and ARP table lookup and eviction specs. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. View monotonicity, clock bound, and `neighbours`-only relation builder -/

theorem view_ms_lt_u64_max {R : Type} (v : View R) : v.ms < U64.max - 1 := by
  unfold View.ms msOf
  have hlt : v.now.micros.val < 2 ^ 63 := by
    have := v.now.micros.hBounds
    simp [IScalarTy.numBits] at this; omega
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  omega

private theorem broadcastFreeReaches_heard_append {R : Type} {p : Nat} {v : View R}
    {more : List Octets} {f a mac : Octets} (h : BroadcastFreeReaches p v a mac) :
    BroadcastFreeReaches p { v with coming := Function.update v.coming p more, heard := v.heard ++ [(p, f)] } a mac := by
  rcases h with h1 | h2 | h3 | ⟨f0, hf0, hc⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨f0, List.mem_append_left _ hf0, hc⟩))

private theorem reaches_heard_append {R : Type} {p : Nat} {v : View R}
    {more : List Octets} {f a mac : Octets} (h : v.Reaches p a mac) :
    ({ v with coming := Function.update v.coming p more, heard := v.heard ++ [(p, f)] } : View R).Reaches p a mac := by
  rcases h with h1 | h2 | h3 | ⟨f0, hf0, hc⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨f0, List.mem_append_left _ hf0, hc⟩))

private theorem owedItemMatches_heard_append {R : Type} {p : Nat} {v : View R}
    {more : List Octets} {f : Octets} {item : Owed} {q : Octets} (h : OwedItemMatches p v item q) :
    OwedItemMatches p { v with coming := Function.update v.coming p more, heard := v.heard ++ [(p, f)] } item q := by
  cases item with
  | Arp _ => exact h
  | Nd _ =>
    obtain ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst, hreach⟩ := h
    exact ⟨r, s, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst,
      broadcastFreeReaches_heard_append hreach⟩

/-- Updating `coming` and appending `(p, f)` to `v.heard` preserves `PlacesLinkStateRel`. -/
theorem placesLinkStateRel_heard_append {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} (more : List Octets) (f : Octets) (h : PlacesLinkStateRel p set v l) :
    PlacesLinkStateRel p set { v with coming := Function.update v.coming p more, heard := v.heard ++ [(p, f)] } l :=
  { at_port := h.at_port, inv := h.inv, extra := h.extra, bare_quiet := h.bare_quiet,
    bare_no_lookups := h.bare_no_lookups,
    coh := fun heth =>
      let hc := h.coh heth
      ⟨hc.hint_coherent, fun n hn hres hlt => broadcastFreeReaches_heard_append (hc.neighbours_reaches n hn hres hlt),
       hc.broadcasts_valid, hc.nd_failed_not_stale⟩,
    medium_eq := h.medium_eq, mtu_eq := h.mtu_eq, nd_mtu_eq := h.nd_mtu_eq,
    v6_resolved_reaches := fun heth a mac hr => broadcastFreeReaches_heard_append (h.v6_resolved_reaches heth a mac hr),
    dest_reaches := fun heth hop mac hd => reaches_heard_append (h.dest_reaches heth hop mac hd),
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl,
    untested_inv := fun heth => placesUntestedInv_of_view_eq (h.untested_inv heth) rfl rfl rfl rfl rfl,
    owed_inv := fun heth =>
      let ⟨qs, hsub, hf2⟩ := h.owed_inv heth
      ⟨qs, hsub, hf2.imp fun _ _ hm => owedItemMatches_heard_append hm⟩,
    wanted_inv := fun heth =>
      let hw := h.wanted_inv heth; ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩,
    asked_inv := fun heth =>
      let ha := h.asked_inv heth
      ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩,
    lookup_inv := fun heth =>
      let hl := h.lookup_inv heth
      ⟨hl.v4_used_tail, hl.v4_nb_nodup, hl.v4_empty_asked, hl.v4_failed_le, hl.v4_lookups, hl.v6_lookups⟩ }

/-- Appending `(p, f)` to `v.owed` preserves `PlacesLinkStateRel`. -/
theorem placesLinkStateRel_owed_append {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l : PLink} (f : Octets) (h : PlacesLinkStateRel p set v l) :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)] } l :=
  { at_port := h.at_port, inv := h.inv, extra := h.extra, bare_quiet := h.bare_quiet,
    bare_no_lookups := h.bare_no_lookups,
    coh := fun heth =>
      let hc := h.coh heth
      ⟨hc.hint_coherent, hc.neighbours_reaches, hc.broadcasts_valid, hc.nd_failed_not_stale⟩,
    medium_eq := h.medium_eq, mtu_eq := h.mtu_eq, nd_mtu_eq := h.nd_mtu_eq,
    v6_resolved_reaches := h.v6_resolved_reaches, dest_reaches := h.dest_reaches,
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl,
    untested_inv := fun heth => placesUntestedInv_of_view_eq (h.untested_inv heth) rfl rfl rfl rfl rfl,
    owed_inv := fun heth => by
      obtain ⟨qs, hsub, hf2⟩ := h.owed_inv heth
      exact ⟨qs, by dsimp only; rw [List.filter_append]; exact hsub.trans (List.sublist_append_left _ _), hf2⟩,
    wanted_inv := fun heth =>
      let hw := h.wanted_inv heth; ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩,
    asked_inv := fun heth =>
      let ha := h.asked_inv heth
      ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩,
    lookup_inv := fun heth =>
      let hl := h.lookup_inv heth
      ⟨hl.v4_used_tail, hl.v4_nb_nodup, hl.v4_empty_asked, hl.v4_failed_le, hl.v4_lookups, hl.v6_lookups⟩ }

/-- On Ethernet with `now.val = v.ms`, `call_time` + `advance` preserves `PlacesLinkStateRel`
and sets `s1.now.val = v.ms`. -/
theorem places_advance_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s1 : PLink} {now now1 : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hms : now.val = v.ms)
    (htime : fictionet_core.layer.call_time now = ok now1)
    (hadv : Link.advance Effect.Places.placesMem { s with medium := .Ethernet } now1 = ok s1) :
    PlacesLinkStateRel p set v s1 ∧ s1.medium = .Ethernet ∧ s1.now.val = v.ms := by
  have hlt : v.ms < U64.max - 1 := view_ms_lt_u64_max v
  have hnow1 : now1.val = v.ms := by
    unfold fictionet_core.layer.call_time at htime
    have hlt_max : now < core.num.U64.MAX := by
      have hmax : core.num.U64.MAX.val = U64.max := by
        simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits, UScalarTy.numBits]
      scalar_tac
    rw [ite_eq_left hlt_max] at htime
    obtain rfl := Library.ok_inj htime; exact hms
  have hseq : { s with medium := .Ethernet } = s := by cases s; cases heth; rfl
  rw [hseq] at hadv
  have hadv_eq := LinkEffect.advance_eq Effect.Places.placesMem s now1
  rw [hadv_eq] at hadv; obtain rfl := Library.ok_inj hadv
  have hle_ms : s.now.val ≤ v.ms := (h.asked_inv heth).now_le_ms
  have hs1_now : (LinkEffect.advancedLink s now1).now.val = v.ms := by
    change (LinkEffect.advancedNow s.now now1).val = v.ms
    rw [LinkEffect.advancedNow_val, hnow1]; omega
  refine ⟨places_clock_deferral_preserves h
      (Effect.Interface.places_advance_inv h.inv hadv_eq)
      (Top.places_advance_extra_inv h.extra hadv_eq) rfl (by omega) (fun _ => by omega),
    heth, hs1_now⟩

/-- Rebuild `PlacesLinkStateRel` on Ethernet when only `neighbours`, `neighbours_used`,
`neighbour_hint`, and `arp_due` changed. -/
theorem places_eth_rel_of_nb_upd {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hinv' : PlacesLinkInv s') (hextra' : Top.ExtraSettleInv s')
    (hfr : s' = { s with
      neighbours := s'.neighbours, neighbours_used := s'.neighbours_used,
      neighbour_hint := s'.neighbour_hint, arp_due := s'.arp_due })
    (hhint : HintCoherent s') (hreach : NeighboursReaches p v s')
    (hbacked : ∀ (a : Octets) (t : Nat), (p, a, t) ∈ v.asked → a.length = 4 →
      t + 1000 ≤ s.now.val ∨
      ∃ n ∈ s'.neighbours.val, n.kept ≠ .Empty ∧
        (core.num.U32.to_be_bytes n.address).val = a ∧ ∃ ta, n.asked = .At ta ∧ min t (U64.max - 1) ≤ ta.val)
    (hasked_le : ∀ n ∈ s'.neighbours.val, ∀ t, n.asked = .At t → t.val ≤ s.now.val)
    (htail : ∀ j, s'.neighbours_used.val ≤ j → j < 8 → ∀ n, s'.neighbours.val[j]? = some n → n.kept = .Empty)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s'.neighbours.val[i]? = some n1 → s'.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hemp : ∀ n ∈ s'.neighbours.val, n.kept = .Empty → n.asked = .Never)
    (hfail : ∀ n ∈ s'.neighbours.val,
      n.failed.until.val ≤ s.now.val + 1 ∧ (∀ t, n.asked = .At t → n.failed.until.val ≤ t.val + 1))
    (hlk4 : ∀ n ∈ s'.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
      n.want = .Yes ∧ n.sent.val ≤ 3 ∧ (n.asked = .Never → n.sent = 0#u8) ∧
      Link.broadcast_hop4 Effect.Places.placesMem s n.address = ok false ∧
      ((core.num.U32.to_be_bytes n.address).val.getD 0 0#u8).val / 16 ≠ 14 ∧
      ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U32.to_be_bytes n.address).val) ∧
        lk.left = 3 - n.sent.val ∧
        (∀ t, n.asked = .At t → t.val ≤ lk.last ∧ (0 < n.sent.val → lk.last ≤ t.val))) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
  have hmed' : s'.medium = .Ethernet := by rw [hfr]; exact heth
  have hnow' : s'.now = s.now := by rw [hfr]
  have hnd' : s'.nd = s.nd := by rw [hfr]
  refine ⟨places_eth_rel_of_fields h heth hinv' hextra' hmed' (by rw [hfr]) (by rw [hfr]) (by rw [hnd'])
    ⟨hhint, hreach, by rw [show s'.ipv4_broadcasts = s.ipv4_broadcasts by rw [hfr], show s'.broadcasts_len = s.broadcasts_len by rw [hfr]]; exact hcoh.broadcasts_valid,
     by rw [hnd']; exact hcoh.nd_failed_not_stale⟩
    (fun a mac hr => h.v6_resolved_reaches heth a mac (by rw [hnd'] at hr; exact hr))
    (placesOwnInv_of_eq ho (by rw [hfr]) (by rw [hfr]) (by rw [hnd']) (by rw [hnd']) (by rw [hnd']) (by rw [hfr]) (by rw [hfr]))
    (placesUntestedInv_of_own_eq hu (by rw [hnd']) (by rw [hnd']))
    (places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]))
    ⟨by rw [hnd']; exact hw.delay_wanted, by rw [hnd']; exact hw.probe_wanted,
     by rw [hnd']; exact hw.unicast_ns_probe, by rw [hnd']; exact hw.cache_valid⟩
    ⟨ha.spacing, by rw [hnow']; exact hbacked, by rw [hnow', hnd']; exact ha.v6_backed,
     by rw [hnow']; exact hasked_le, by rw [hnow', hnd']; exact ha.v6_asked_le_now, by rw [hnow']; exact ha.now_le_ms⟩
    ⟨htail, hnodup, hemp, by rw [hnow']; exact hfail,
     fun n hn hp => by
       obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hlk4 n hn hp
       exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [show s'.ipv4_broadcasts = s.ipv4_broadcasts by rw [hfr], show s'.broadcasts_len = s.broadcasts_len by rw [hfr]]; exact h4, h5, rest⟩,
     by rw [hnd', show s'.device_mtu = s.device_mtu by rw [hfr]]; exact hl.v6_lookups⟩,
    hmed', hnow'⟩

/-! ## 2. `Link::owe` and `discovery::Link::owe_nd` ring append -/

/-- Exact owed-ring effect of `Link::owe` on a router `Places` link. -/
theorem places_owe_list {s s' : PLink} {item : Owed} {b : Bool}
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hrun : Link.owe Effect.Places.placesMem s item = ok (b, s')) :
    s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
    (b = false → owedList s' = owedList s) ∧
    (b = true → owedList s' = owedList s ++ [item]) := by
  have h8 : s.owed.val.length = 8 := s.owed.property
  have hlen8 : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, h8])
  unfold Link.owe at hrun
  change (do
    let (places, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
    let size := Slice.len places
    if s.owed_len < size then do
      let at_ ← s.owed_start + s.owed_len
      let at1 ← if at_ >= size then at_ - size else ok at_
      let places1 ← Slice.update places at1 item
      let i ← s.owed_len + 1#usize
      ok (true, { s with owed := back places1, owed_len := i })
    else ok (false, { s with owed := back places })) = ok (b, s') at hrun
  simp only [LinkLayerState.array_as_mut_eq, hlen8, Std.bind_ok, Std.uncurry_apply_pair] at hrun
  by_cases hlt : s.owed_len < 8#usize
  · rw [ite_eq_left hlt] at hrun
    obtain ⟨at_, hat, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨pl1, hupd, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨i, hi, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    have hatv : at_.val = s.owed_start.val + s.owed_len.val := by rw [Library.add_val hat]
    have hat1v : at1.val = (s.owed_start.val + s.owed_len.val) % 8 := by
      by_cases hge : at_ >= 8#usize
      · rw [ite_eq_left hge] at hat1
        have hsub := Library.sub_val hat1; have : (8#usize).val = 8 := rfl; have : s.owed_len.val < 8 := hlt; omega
      · rw [ite_eq_right hge] at hat1; obtain rfl := Library.ok_inj hat1
        have : at_.val < 8 := by scalar_tac
        omega
    have hat1lt : at1.val < 8 := by omega
    obtain ⟨pl1', hupd', hupd'v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s.owed.to_slice at1 item (by simp [Slice.length, Array.val_to_slice, h8]; exact hat1lt))
    obtain rfl := Library.ok_inj (hupd.symm.trans hupd')
    have hpl1v : pl1.val = s.owed.val.set at1.val item := by rw [hupd'v, Slice.set_val_eq, Array.val_to_slice]
    have hbackv : (LinkLayerState.arrayMutBack s.owed pl1).val = s.owed.val.set at1.val item := by
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hpl1v, List.length_set]; exact h8), hpl1v]
    have hiv : i.val = s.owed_len.val + 1 := by rw [Library.add_val hi]; rfl
    refine ⟨rfl, (fun hc => by cases hc), fun _ => ?_⟩
    rw [owedList_eq_ringElems, owedList_eq_ringElems]; dsimp only
    rw [hiv, hbackv, LinkLayerState.ringElems]
    apply List.ext_getElem
    · simp [LinkLayerState.ringElems]
    · intro k hk1 _
      have hklt : k < s.owed_len.val + 1 := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hke : k < s.owed_len.val
      · rw [List.getElem_append_left (by simp [LinkLayerState.ringElems]; exact hke)]
        simp only [LinkLayerState.ringElems, List.getElem_map, List.getElem_range]
        have hne : (s.owed_start.val + k) % 8 ≠ at1.val := by rw [hat1v]; have : s.owed_len.val < 8 := hlt; omega
        have hlt1 : (s.owed_start.val + k) % 8 < (s.owed.val.set at1.val item).length := by rw [List.length_set, h8]; omega
        have hlt0 : (s.owed_start.val + k) % 8 < s.owed.val.length := by rw [h8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt1, LinkStationSend.getD_eq _ _ _ hlt0, List.getElem_set_ne (Ne.symm hne)]
      · have hkeq : k = s.owed_len.val := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp [LinkLayerState.ringElems])]
        simp only [LinkLayerState.ringElems, List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
        have hlt1 : (s.owed_start.val + s.owed_len.val) % 8 < (s.owed.val.set at1.val item).length := by rw [List.length_set, h8]; omega
        rw [LinkStationSend.getD_eq _ _ _ hlt1]
        have : (s.owed.val.set at1.val item)[(s.owed_start.val + s.owed_len.val) % 8]'hlt1 = item := by
          simp [← hat1v]
        exact this
  · rw [ite_eq_right hlt] at hrun
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    refine ⟨rfl, fun _ => ?_, (fun hc => by cases hc)⟩
    have hbv : (LinkLayerState.arrayMutBack s.owed s.owed.to_slice).val = s.owed.val := by
      rw [LinkLayerState.arrayMutBack_val _ _ (by simp [Array.val_to_slice, h8]), Array.val_to_slice]
    unfold owedList; dsimp only; rw [hbv]

private theorem forall₂_append_single {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {a : α} {b : β}
    (h1 : List.Forall₂ R xs ys) (h2 : R a b) : List.Forall₂ R (xs ++ [a]) (ys ++ [b]) := by
  induction h1 with
  | nil => exact .cons h2 .nil
  | cons hm _ ih => exact .cons hm ih

/-- `Link::owe` preserves `PlacesLinkStateRel` while appending `(p, f)` to `v.owed`. -/
theorem places_owe_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {item : Owed} {b : Bool} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hmatch : OwedItemMatches p v item f)
    (hrun : Link.owe Effect.Places.placesMem s item = ok (b, s')) :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)] } s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  obtain ⟨hfr, hfalse, htrue⟩ := places_owe_list h.inv.owed_start_lt h.inv.owed_len_le hrun
  obtain ⟨b0, s0, hrun0, hinv0, _⟩ := Top.places_owe_ok_inv_now s item h.inv
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hrun0)
  have hextra' : Top.ExtraSettleInv s' :=
    Top.extraSettleInv_copy h.extra (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]; exact h.extra.now_lt_max)
      (by rw [hfr]) (by rw [hfr])
  have hrel0 := placesLinkStateRel_owed_append f h
  have howed' : PlacesOwedInv p { v with owed := v.owed ++ [(p, f)] } s' := by
    obtain ⟨qs, hqsub, hf2⟩ := h.owed_inv heth
    cases b with
    | false =>
      exact ⟨qs, by dsimp only; rw [List.filter_append]; exact hqsub.trans (List.sublist_append_left _ _),
        by rw [hfalse rfl]; exact hf2⟩
    | true =>
      have hf2' : List.Forall₂ (OwedItemMatches p { v with owed := v.owed ++ [(p, f)] })
          (owedList s ++ [item]) (qs ++ [f]) := forall₂_append_single hf2 hmatch
      exact ⟨qs ++ [f], by dsimp only; rw [List.map_append, List.filter_append]; exact hqsub.append (by simp),
        by rw [htrue rfl]; exact hf2'⟩
  exact ⟨places_eth_rel_of_core_eq hrel0 heth hinv0 hextra'
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    howed', by rw [hfr]; exact heth, by rw [hfr]⟩

/-- `discovery::Link::owe_nd` preserves `PlacesLinkStateRel` while appending `(p, f)` to `v.owed`. -/
theorem places_owe_nd_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {out : ndwire.NdOut} {b : Bool} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hmatch : OwedItemMatches p v (.Nd out) f)
    (hrun : discovery.Link.owe_nd Effect.Places.placesMem s out = ok (b, s')) :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)] } s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  unfold discovery.Link.owe_nd at hrun
  obtain ⟨w, _, hrun⟩ := Library.bind_ok_inv hrun
  cases w with
  | true => exact places_owe_eth_preserves h heth hmatch (by simpa using hrun)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨placesLinkStateRel_owed_append f h, heth, rfl⟩

/-! ## 3. ARP table lookup, eviction, and `forget_failure` helpers -/

theorem places_ours_true_mem {s : PLink} {addr : U32}
    (hrun : Link.ours Effect.Places.placesMem s addr = ok true) :
    addr ∈ s.addresses.val.take s.addresses_len.val := by
  unfold Link.ours at hrun
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.addresses) _ = _ at hrun
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrun
  have hloop : ∀ (k : Nat) (i : Usize), s.addresses_len.val - i.val = k → i.val ≤ s.addresses_len.val →
      Link.ours_loop s.addresses_len addr s.addresses.to_slice i = ok true →
      addr ∈ s.addresses.val.take s.addresses_len.val := by
    intro k; induction k with
    | zero => intro i _ _ hr; rw [Link.ours_loop.eq_1, ite_eq_right (by scalar_tac)] at hr; cases Library.ok_inj hr
    | succ k ih =>
      intro i _ _ hr
      have hlt : i < s.addresses_len := by scalar_tac
      rw [Link.ours_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨x, hx, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.addresses hx
      by_cases heq : x = addr
      · subst heq; exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hlt]; exact hget)
      · rw [ite_eq_right heq] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih i1 (by omega) (by omega) hr
  exact hloop s.addresses_len.val 0#usize (by scalar_tac) (Nat.zero_le _) hrun

theorem places_arrive_place_of_spec {s : PLink} {addr : U32} {at_ : Usize}
    (hused : s.neighbours_used.val ≤ 8) (hhint : HintCoherent s)
    (htail : ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n → n.kept = .Empty)
    (hrun : Link.place_of Effect.Places.placesMem s addr = ok at_) :
    at_.val ≤ 8 ∧
    (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
    (at_.val = 8 → ∀ n ∈ s.neighbours.val, n.kept ≠ .Empty → n.address ≠ addr) := by
  have hmatch_iff : ∀ (n : Neighbour) (b : Bool),
      neighbour_matches n addr = ok b → (b = true ↔ n.kept ≠ .Empty ∧ n.address = addr) := fun n b hb => by
    unfold neighbour_matches at hb
    cases hk : n.kept <;> rw [hk] at hb <;> simp only [Std.bind_ok] at hb <;>
      obtain rfl := Library.ok_inj hb <;> simp
  have hloop : ∀ (k : Nat) (i : Usize), s.neighbours_used.val - i.val = k → i.val ≤ s.neighbours_used.val →
      (Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice i = ok at_ ∨
       Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice i = ok at_) →
      at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ j, i.val ≤ j → j < s.neighbours_used.val → ∀ n, s.neighbours.val[j]? = some n →
        n.kept ≠ .Empty → n.address ≠ addr) := by
    intro k; induction k with
    | zero =>
      intro i _ _ hr
      have hge : ¬ i < s.neighbours_used := by scalar_tac
      have hlen8 : (Slice.len s.neighbours.to_slice).val = 8 := by simp [Slice.len, Array.val_to_slice, s.neighbours.property]
      have hat8 : at_.val = 8 := by
        rcases hr with hr | hr
        · rw [Link.place_of_loop0.eq_1, ite_eq_right hge] at hr; rw [← Library.ok_inj hr, hlen8]
        · rw [Link.place_of_loop1.eq_1, ite_eq_right hge] at hr; rw [← Library.ok_inj hr, hlen8]
      exact ⟨by omega, fun hlt => by omega, fun _ j hj1 hj2 => by omega⟩
    | succ k ih =>
      intro i _ _ hr
      have hlt : i < s.neighbours_used := by scalar_tac
      have hstep : ∀ (n : Neighbour) (b : Bool),
          Slice.index_usize s.neighbours.to_slice i = ok n → neighbour_matches n addr = ok b →
          ((if b = true then ok i else do let i1 ← i + 1#usize; Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice i1) = ok at_ ∨
           (if b = true then ok i else do let i1 ← i + 1#usize; Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice i1) = ok at_) →
          at_.val ≤ 8 ∧
          (at_.val < 8 → ∃ m, s.neighbours.val[at_.val]? = some m ∧ m.kept ≠ .Empty ∧ m.address = addr) ∧
          (at_.val = 8 → ∀ j, i.val ≤ j → j < s.neighbours_used.val → ∀ m, s.neighbours.val[j]? = some m →
            m.kept ≠ .Empty → m.address ≠ addr) := by
        intro n b hn hb hbr
        obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
        cases b with
        | true =>
          have heq : at_ = i := by
            rcases hbr with h0 | h1 <;> (simp only [↓reduceIte] at *; exact (Library.ok_inj ‹_›).symm)
          subst heq
          exact ⟨by omega, fun _ => ⟨n, hget, (hmatch_iff n true hb).mp rfl⟩, fun h8 => by omega⟩
        | false =>
          obtain ⟨i1, hi1, hrest⟩ : ∃ i1, i + 1#usize = ok i1 ∧
              (Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice i1 = ok at_ ∨
               Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice i1 = ok at_) := by
            rcases hbr with h0 | h1
            · simp only [Bool.false_eq_true, ↓reduceIte] at h0; obtain ⟨i1, hi1, h0⟩ := Library.bind_ok_inv h0; exact ⟨i1, hi1, Or.inl h0⟩
            · simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨i1, hi1, h1⟩ := Library.bind_ok_inv h1; exact ⟨i1, hi1, Or.inr h1⟩
          have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
          obtain ⟨h1, h2, h3⟩ := ih i1 (by omega) (by omega) hrest
          refine ⟨h1, h2, fun h8 j hj1 hj2 m hgm hkne => ?_⟩
          by_cases hji : j = i.val
          · subst hji; rw [hget] at hgm; obtain rfl := Option.some.inj hgm
            intro hma; exact Bool.false_ne_true ((hmatch_iff n false hb).mpr ⟨hkne, hma⟩)
          · exact h3 h8 j (by omega) hj2 m hgm hkne
      rcases hr with hr | hr
      · rw [Link.place_of_loop0.eq_1, ite_eq_left hlt] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr; obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
        exact hstep n b hn hb (Or.inl hr)
      · rw [Link.place_of_loop1.eq_1, ite_eq_left hlt] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr; obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
        exact hstep n b hn hb (Or.inr hr)
  unfold Link.place_of at hrun
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours) _ = _ at hrun
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrun
  have hfinish : (Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice 0#usize = ok at_ ∨
      Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice 0#usize = ok at_) →
      at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ n ∈ s.neighbours.val, n.kept ≠ .Empty → n.address ≠ addr) := fun hr => by
    obtain ⟨h1, h2, h3⟩ := hloop s.neighbours_used.val 0#usize (by scalar_tac) (Nat.zero_le _) hr
    refine ⟨h1, h2, fun h8 m hm hkne => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
    by_cases hju : j < s.neighbours_used.val
    · exact h3 h8 j (Nat.zero_le _) hju _ (List.getElem?_eq_getElem hj) hkne
    · exact absurd (htail j (by omega) hj8 _ (List.getElem?_eq_getElem hj)) hkne
  by_cases hnz : s.neighbour_hint.until ≠ 0#u64
  · rw [ite_eq_left (bne_iff_ne.mpr hnz)] at hrun
    by_cases ha : s.neighbour_hint.address = addr
    · rw [ite_eq_left ha] at hrun; obtain rfl := Library.ok_inj hrun
      obtain ⟨n, hget, hres, hna, _, _⟩ := hhint hnz
      have hlt8 : s.neighbour_hint.at.val < 8 := by
        have := (List.getElem?_eq_some_iff.mp hget).1; rw [s.neighbours.property] at this; exact this
      exact ⟨by omega, fun _ => ⟨n, hget, by rw [hres]; simp, hna.trans ha⟩, fun h8 => by omega⟩
    · rw [ite_eq_right ha] at hrun; exact hfinish (Or.inl hrun)
  · have hz : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
    simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrun
    exact hfinish (Or.inr hrun)

theorem places_held_true_spec {s : PLink} {at_ : Usize} {now : U64}
    (hrun : Link.held Effect.Places.placesMem s at_ now = ok true) :
    at_.val < 8 ∧ ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept = .Resolved ∧ now.val < n.until.val := by
  unfold Link.held at hrun
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours) _ = _ at hrun
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrun
  have hlen8 : (Slice.len s.neighbours.to_slice).val = 8 := by simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  by_cases hge : at_ ≥ Slice.len s.neighbours.to_slice
  · rw [ite_eq_left hge] at hrun; cases Library.ok_inj hrun
  · rw [ite_eq_right hge] at hrun
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    have htrue := Library.ok_inj hrun
    have hlt8 : at_.val < 8 := by scalar_tac
    cases hk : n.kept with
    | Empty | Wanted | Unresolved => rw [hk] at hb; obtain rfl := Library.ok_inj hb; simp at htrue
    | Resolved =>
      rw [hk] at hb; obtain rfl := Library.ok_inj hb
      simp only [Bool.true_and, decide_eq_true_eq] at htrue
      exact ⟨hlt8, n, hget, hk, htrue⟩

private theorem places_free_true_spec {s : PLink} {at_ : Usize} {now : U64}
    (hrun : Link.free Effect.Places.placesMem s at_ now = ok true) :
    ∃ n, s.neighbours.val[at_.val]? = some n ∧
      (n.kept = .Empty ∨ (n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true)) := by
  unfold Link.free at hrun
  obtain ⟨h, _, hrun⟩ := Library.bind_ok_inv hrun
  cases h with
  | true => rw [ite_eq_left rfl] at hrun; cases Library.ok_inj hrun
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hrun
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours) _ = _ at hrun
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrun
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
    cases hk : n.kept with
    | Empty => exact ⟨n, hget, Or.inl hk⟩
    | Wanted | Unresolved => rw [hk] at hrun; cases Library.ok_inj hrun
    | Resolved => rw [hk, LinkEffect.spaced_eq] at hrun; exact ⟨n, hget, Or.inr ⟨hk, Library.ok_inj hrun⟩⟩

theorem places_place_for_spec {s : PLink} {now : U64} {origin : Origin} {at_ : Usize}
    (hat : at_.val < 8) (hrun : Link.place_for Effect.Places.placesMem s now origin = ok at_) :
    ∃ n, s.neighbours.val[at_.val]? = some n ∧
      (n.kept = .Empty ∨ (n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true)) := by
  have hfirst_empty : ∀ (k : Nat) (i : Usize), 8 - i.val = k → i.val ≤ 8 →
      Link.first_empty_loop s.neighbours.to_slice i = ok at_ →
      ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept = .Empty := by
    intro k; induction k with
    | zero =>
      intro i _ _ hr
      have hlen8 : (Slice.len s.neighbours.to_slice).val = 8 := by simp [Slice.len, Array.val_to_slice, s.neighbours.property]
      rw [Link.first_empty_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      have : at_.val = 8 := by rw [← Library.ok_inj hr, hlen8]
      omega
    | succ k ih =>
      intro i _ _ hr
      have hlen8 : (Slice.len s.neighbours.to_slice).val = 8 := by simp [Slice.len, Array.val_to_slice, s.neighbours.property]
      rw [Link.first_empty_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
      cases hk : n.kept with
      | Empty => rw [hk, Std.bind_ok, ite_eq_left rfl] at hr; obtain rfl := Library.ok_inj hr; exact ⟨n, hget, hk⟩
      | Wanted | Unresolved | Resolved =>
        rw [hk, Std.bind_ok, ite_eq_right Bool.false_ne_true] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih i1 (by omega) (by omega) hr
  have hfirst_free : ∀ (k : Nat) (i : Usize), 8 - i.val = k → i.val ≤ 8 →
      Link.first_free_loop Effect.Places.placesMem s now 8#usize i = ok at_ →
      ∃ n, s.neighbours.val[at_.val]? = some n ∧
        (n.kept = .Empty ∨ (n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true)) := by
    intro k; induction k with
    | zero =>
      intro i _ _ hr
      rw [Link.first_free_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      have : at_.val = 8 := by rw [← Library.ok_inj hr]; rfl
      omega
    | succ k ih =>
      intro i _ _ hr
      rw [Link.first_free_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      cases b with
      | true => rw [ite_eq_left rfl] at hr; obtain rfl := Library.ok_inj hr; exact places_free_true_spec hb
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih i1 (by omega) (by omega) hr
  have holdest : ∀ (orig : Origin), Link.oldest_of Effect.Places.placesMem s now orig = ok at_ →
      ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true := by
    intro orig ho
    cases (LinkEffect.oldest_of_effect Effect.Places.placesMem s now orig at_).mp ho with
    | @scan rows last hasRef hfold =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      have hlen8 : Slice.len s.neighbours.to_slice = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
      rw [hlen8] at hfold
      have hinv : ∀ (start : Usize) (init fin : Usize × U64),
          (init.1 = 8#usize ∨ ∃ n, s.neighbours.val[init.1.val]? = some n ∧ n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true) →
          Loop.LoopFold 8#usize (LinkEffect.OldestStep s.neighbours.to_slice now orig 8#usize) start init fin →
          (fin.1 = 8#usize ∨ ∃ n, s.neighbours.val[fin.1.val]? = some n ∧ n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true) := by
        intro start init fin h0 hf
        induction hf with
        | done _ => exact h0
        | step _ hst _ _ ih =>
          apply ih
          cases hst with
          | keep _ _ => exact h0
          | take hread hrep =>
            right; obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hread
            have hgw := LinkEffect.givesWay_true (Bool.and_eq_true _ _ |>.mp hrep).1
            exact ⟨_, hget, hgw.resolved, hgw.spaced⟩
      rcases hinv 0#usize (8#usize, core.num.U64.MAX) last (Or.inl rfl) hfold with h8 | hex
      · have : last.1.val = 8 := congrArg UScalar.val h8; omega
      · exact hex
  cases (LinkEffect.place_for_effect Effect.Places.placesMem s now origin at_).mp hrun with
  | free hlen hfree _ =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    unfold Link.free_place Link.first_empty Link.first_free at hfree
    change Std.bind (Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours) _) _ = _ at hfree
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hfree
    obtain ⟨emp, hemp, hfree⟩ := Library.bind_ok_inv hfree
    rw [Effect.Interface.places_neighbours_len_eq, Std.bind_ok] at hfree
    by_cases he : emp < 8#usize
    · rw [ite_eq_left he] at hfree; obtain rfl := Library.ok_inj hfree
      obtain ⟨n, hget, hk⟩ := hfirst_empty 8 0#usize rfl (by decide) hemp
      exact ⟨n, hget, Or.inl hk⟩
    · rw [ite_eq_right he, Std.bind_ok] at hfree
      exact hfirst_free 8 0#usize rfl (by decide) hfree
  | peer _ _ _ hold _ => obtain ⟨n, hget, hres, hsp⟩ := holdest .Peer hold; exact ⟨n, hget, Or.inr ⟨hres, hsp⟩⟩
  | ours _ _ _ _ _ _ hold => obtain ⟨n, hget, hres, hsp⟩ := holdest .Ours hold; exact ⟨n, hget, Or.inr ⟨hres, hsp⟩⟩


end RouterProofs.Contained.Link
