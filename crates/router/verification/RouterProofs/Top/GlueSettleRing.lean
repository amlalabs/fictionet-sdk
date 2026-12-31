import RouterProofs.Top.GlueSettleDue
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.FinishApply6
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Prepare

/-! # ND6 helper `ExtraSettleInv` preservation on `RouterLink`

Proves `ExtraSettleInv` preservation across the `RouterLink` ND6 helpers:
ring/router/eviction steps, `forget6`, `fail_resolution6`, `apply6`,
`neighbour_timer`, `dad_timer`, and `unsendable6`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Ring, router, schedule, and eviction helpers -/

theorem places_schedule_due_le {s s' : PLink} {at_ : U64}
    (h : Link.schedule Effect.Places.placesMem s at_ = ok s') :
    s'.due.val ≤ s.due.val ∧ s'.due.val ≤ at_.val := by
  unfold Link.schedule at h
  by_cases hlt : at_ < s.due
  · rw [ite_eq_left hlt] at h; obtain rfl := Library.ok_inj h
    exact ⟨by scalar_tac, Nat.le_refl _⟩
  · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h
    exact ⟨Nat.le_refl _, by scalar_tac⟩

theorem places_pop_owed_extra_inv {s s' : PLink} {offset : Usize} {item : Owed}
    (hextra : ExtraSettleInv s)
    (h : Link.pop_owed Effect.Places.placesMem s offset = ok (item, s')) :
    ExtraSettleInv s' := by
  cases (LinkEffect.pop_owed_effect Effect.Places.placesMem s offset item s').mp h <;>
    exact extraSettleInv_copy hextra (h14 := hextra.now_lt_max)

theorem places_drop_owed_na_to_extra_inv {s s' : PLink} {dst : U128}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.drop_owed_na_to Effect.Places.placesMem s dst = ok s') :
    ExtraSettleInv s' ∧ s'.owed_up_len = s.owed_up_len := by
  have hk := LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem h
  exact ⟨extraSettleInv_copy hextra hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
    hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len hk.nd_retrans_ms
    hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due]) (hk.now ▸ hextra.now_lt_max)
    hk.addresses_len (by rw [hk.arp_due]),
    hk.owed_up_len⟩

theorem places_expire_anycast_owed_extra_inv {s s' : PLink} {now : U64}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.expire_anycast_owed Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.medium = s.medium := by
  have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem h
  refine ⟨extraSettleInv_copy hextra hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
    hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len hk.nd_retrans_ms
    hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due]) (hk.now ▸ hextra.now_lt_max)
    hk.addresses_len (by rw [hk.arp_due]),
    ?_, hk.due, hk.owed_up_len, hk.medium⟩
  cases s with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 =>
    cases s' with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd2 =>
      cases nd1; cases nd2
      have h1 := hk.nd_own; have h2 := hk.nd_own_len; have h3 := hk.nd_cache
      have h4 := hk.nd_routers; have h5 := hk.nd_base_reachable_ms; have h6 := hk.nd_reachable_ms
      have h7 := hk.nd_retrans_ms; have h8 := hk.nd_cur_hop_limit; have h9 := hk.nd_link_mtu
      have h10 := hk.nd_dad_transmits; have h11 := hk.nd_solicitations; have h12 := hk.nd_solicit_at
      have h13 := hk.nd_random; have h14 := hk.nd_nonces; have h15 := hk.nd_generation
      have h16 := hk.nd_router_told; have h17 := hk.nd_router_next; have h18 := hk.nd_dests
      have h19 := hk.nd_enabled; have h20 := hk.nd_enabled_at; have h21 := hk.nd_rs_delay
      have h22 := hk.nd_last_rs; have h23 := hk.nd_ns_unheld; have h24 := hk.nd_dest_next
      dsimp only at *
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
      rfl

private theorem routers_changed_owed_up_le {s s' : PLink} {count : U64}
    (h : LinkEffect.RoutersChanged Effect.Places.placesMem s count s') :
    s.owed_up_len.val ≤ s'.owed_up_len.val := by
  cases h with
  | same _ => exact Nat.le_refl _
  | moved _ _ htold =>
    cases htold with
    | full _ _ => exact Nat.le_refl _
    | told _ hqu =>
      cases hqu with
      | queued _ _ _ _ _ hcnt => dsimp only [LinkEffect.newGeneration] at hcnt ⊢; omega

theorem places_remove_router_extra_inv {s s' : PLink} {router : U128}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.remove_router Effect.Places.placesMem s router = ok s') :
    ExtraSettleInv s' ∧ s'.nd.cache = s.nd.cache ∧ s'.nd.own = s.nd.own ∧
      s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.nd.reachable_ms = s.nd.reachable_ms ∧ s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem h
  have hup : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    cases (LinkEffect.remove_router_effect Effect.Places.placesMem s router s').mp h with
    | none _ => exact Nat.le_refl _
    | removed _ _ _ _ hch =>
      have hle := routers_changed_owed_up_le hch
      dsimp only at hle
      exact hle
  exact ⟨extraSettleInv_copy hextra hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
    hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len hk.nd_retrans_ms
    hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due]) (hk.now ▸ hextra.now_lt_max)
    hk.addresses_len (by rw [hk.arp_due]),
    hk.nd_cache, hk.nd_own, hk.nd_own_len, hk.nd_retrans_ms, hk.nd_reachable_ms, hup⟩

theorem places_pass_router_extra_inv {s s' : PLink} {router : U128}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.pass_router Effect.Places.placesMem s router = ok s') :
    ExtraSettleInv s' ∧ s'.nd.cache = s.nd.cache ∧ s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have hk := LinkEffect.pass_router_keeps_parts Effect.Places.placesMem h
  have hup : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    cases (LinkEffect.pass_router_effect Effect.Places.placesMem s router s').mp h with
    | absent _ _ _ => exact Nat.le_refl _
    | passed _ _ _ _ _ hch =>
      have hle := routers_changed_owed_up_le hch
      dsimp only at hle
      exact hle
  exact ⟨extraSettleInv_copy hextra hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
    hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len hk.nd_retrans_ms
    hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due]) (hk.now ▸ hextra.now_lt_max)
    hk.addresses_len (by rw [hk.arp_due]),
    hk.nd_cache, hup⟩

theorem places_note_ns_evicted_extra_inv {s s' : PLink} {evicted : nd.Neighbour6}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.note_ns_evicted Effect.Places.placesMem s evicted = ok s') :
    ExtraSettleInv s' ∧ s'.nd.cache = s.nd.cache ∧ s'.nd.own = s.nd.own ∧
      s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.nd.reachable_ms = s.nd.reachable_ms ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.medium = s.medium ∧ s'.now = s.now ∧ s'.due = s.due := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem places_give_up_place_extra_inv {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.give_up_place Effect.Places.placesMem s evicted = ok (b, s')) :
    ExtraSettleInv s' ∧ s'.nd = s.nd ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.medium = s.medium ∧ s'.now = s.now ∧ s'.due = s.due := by
  cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s evicted b s').mp h with
  | idle _ => exact ⟨hextra, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | resolving _ _ _ hq =>
    cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ _ b s').mp hq with
    | full => exact ⟨hextra, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    | queued _ _ _ _ _ _ =>
      exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl,
        by dsimp only; omega, rfl, rfl, rfl⟩

theorem places_no_source_place_extra_inv {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.no_source_place Effect.Places.placesMem s evicted = ok (b, s')) :
    ExtraSettleInv s' ∧ s'.nd = s.nd ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.medium = s.medium ∧ s'.now = s.now ∧ s'.due = s.due := by
  cases (LinkEffect.no_source_place_effect Effect.Places.placesMem s evicted b s').mp h with
  | idle _ => exact ⟨hextra, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  | resolving _ _ _ hq =>
    cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ _ b s').mp hq with
    | full => exact ⟨hextra, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    | queued _ _ _ _ _ _ =>
      exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl,
        by dsimp only; omega, rfl, rfl, rfl⟩

/-! ## 2. `forget6`, `fail_resolution6`, `finish_apply6`, and `apply6` -/

theorem places_forget6_extra_inv {s s' : PLink} {at_ : Usize}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    ExtraSettleInv s' ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium ∧
      s'.nd.cache.val = s.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6 := by
  unfold discovery.Link.forget6 at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨n, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
  obtain ⟨hex1, hc1, hown1, hlen1, hret1, hrch1, hup1, hmed1, hnow1, hdue1⟩ :=
    places_note_ns_evicted_extra_inv hextra hnote
  obtain ⟨⟨s1c, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s1.nd.cache = ok (s1c, back) at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  obtain ⟨s2, hupd, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  have hlt : at_.val < s1.nd.cache.to_slice.length := by
    by_contra hge
    simp only [Slice.length, Array.val_to_slice] at hge
    have hnone : s1.nd.cache.val[at_.val]? = none := List.getElem?_eq_none (by omega)
    simp [Slice.update, hnone] at hupd
  have hs2v : s2.val = s1.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6 := by
    obtain ⟨s2', hs2', hs2'v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s1.nd.cache.to_slice at_ nd.NO_NEIGHBOUR6 hlt)
    obtain rfl := Library.ok_inj (hupd.symm.trans hs2')
    rw [hs2'v, Slice.set_val_eq, Array.val_to_slice]
  have hback : (LinkLayerState.arrayMutBack s1.nd.cache s2).val =
      s.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6 := by
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hs2v, List.length_set]; exact s1.nd.cache.property),
      hs2v, hc1]
  have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
  refine ⟨{
    enabled_yes := hex1.enabled_yes
    solicit_at_max := hex1.solicit_at_max
    dad_transmits_eq := hex1.dad_transmits_eq
    arp_sent_le := hex1.arp_sent_le
    hint_at_lt := hex1.hint_at_lt
    cache_nodup := by
      intro i j hi hj hne ni nj hgi hgj hni0
      rw [hback] at hgi hgj
      by_cases hia : i = at_.val
      · subst hia
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hgi
        obtain rfl := Option.some.inj hgi
        exact absurd hno0 hni0
      · rw [List.getElem?_set_ne (Ne.symm hia)] at hgi
        by_cases hja : j = at_.val
        · subst hja
          rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hgj
          obtain rfl := Option.some.inj hgj
          rw [hno0]; exact hni0
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hgj
          exact hextra.cache_nodup i j hi hj hne ni nj hgi hgj hni0
    own_dad_inv := hex1.own_dad_inv
    cache_deadline_inv := by
      intro j hj m hget hm0
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
        obtain rfl := Option.some.inj hget
        exact absurd hno0 hm0
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        rw [hret1, hrch1]
        exact hextra.cache_deadline_inv j hj m hget hm0
    ip_cache_empty := by
      intro hmed j hj m hget
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
        obtain rfl := Option.some.inj hget; exact hno0
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hextra.ip_cache_empty (hmed1 ▸ hmed) j hj m hget
    own_dad_zero_deadline := hex1.own_dad_zero_deadline
    due_le_dad := hex1.due_le_dad
    due_le_cache := by
      intro j hj m hget hm0
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
        obtain rfl := Option.some.inj hget; exact absurd hno0 hm0
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        rw [hdue1]; exact hextra.due_le_cache j hj m hget hm0
    due_le_ns := by
      intro hsrc j hj m hget hm0 hw
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
        obtain rfl := Option.some.inj hget; exact absurd hno0 hm0
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        dsimp only at hsrc ⊢
        rw [places_assigned_source_congr (n1 := { s1.nd with cache := LinkLayerState.arrayMutBack s1.nd.cache s2 }) hown1 hlen1,
            places_has_tentative_congr (n1 := { s1.nd with cache := LinkLayerState.arrayMutBack s1.nd.cache s2 }) hown1 hlen1] at hsrc
        rw [hdue1, hret1]
        exact hextra.due_le_ns hsrc j hj m hget hm0 hw
    due_le_ns_tentative := by
      intro hasrc htent j hj m hget hm0 hw
      rw [hback] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
        obtain rfl := Option.some.inj hget; exact absurd hno0 hm0
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        dsimp only at hasrc htent ⊢
        rw [places_assigned_source_congr (n1 := { s1.nd with cache := LinkLayerState.arrayMutBack s1.nd.cache s2 }) hown1 hlen1] at hasrc
        rw [places_has_tentative_congr (n1 := { s1.nd with cache := LinkLayerState.arrayMutBack s1.nd.cache s2 }) hown1 hlen1] at htent
        rw [hdue1, hret1]
        exact hextra.due_le_ns_tentative hasrc htent j hj m hget hm0 hw
    arp_sent_want := hex1.arp_sent_want
    arp_due_le_pending := hex1.arp_due_le_pending
    now_lt_max := hex1.now_lt_max
    reachable_pos := hex1.reachable_pos
  }, hup1, hown1, hlen1, hret1, hrch1, by rw [hex1.dad_transmits_eq, hextra.dad_transmits_eq], hmed1, hback⟩

theorem places_fail_resolution6_extra_inv {s s' : PLink} {now : U64} {address : U128}
    (hextra : ExtraSettleInv s)
    (hwant : ∀ at_ n, nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ →
      s.nd.cache.val[at_.val]? = some n → n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable)
    (h : discovery.Link.fail_resolution6 Effect.Places.placesMem s now address = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.owed_up_len.val ≠ 0 ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h
  obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h
  rw [Effect.Interface.places_up_capacity_eq] at hcap
  obtain rfl := Library.ok_inj hcap
  obtain ⟨⟨b, s1⟩, hqu, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize b s1).mp hqu with
  | full hfull =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    have h32 : 32 ≤ s.owed_up_len.val := hfull
    exact ⟨hextra, Nat.le_refl _, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @queued _ _ len _ ring' qback _ _ _ _ _ hcnt =>
    simp only [↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := Library.bind_ok_inv h
    have hex1 : ExtraSettleInv { s with owed_up := qback ring', owed_up_len := len } :=
      extraSettleInv_copy hextra (h14 := hextra.now_lt_max)
    obtain ⟨hex2, hup2⟩ := places_drop_owed_na_to_extra_inv hex1 hdrop
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem hdrop
    have hdue2 : s2.due = s.due := hkdrop.due
    obtain ⟨clen, hclen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv h
    have h3 : ExtraSettleInv s3 ∧ s3.owed_up_len = s2.owed_up_len ∧
        s3.nd.own = s.nd.own ∧ s3.nd.own_len = s.nd.own_len ∧
        s3.nd.retrans_ms = s.nd.retrans_ms ∧ s3.nd.reachable_ms = s.nd.reachable_ms ∧
        s3.nd.dad_transmits = s.nd.dad_transmits ∧ s3.medium = s.medium := by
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
        have hlen8 : at_.val < s2.nd.cache.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; scalar_tac
        obtain ⟨⟨row', put'⟩, himut', hrow'v, hput'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s2.nd.cache.to_slice at_ hlen8)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans himut')
        have hrow_get : s.nd.cache.val[at_.val]? = some row := by
          have hl : at_.val < s2.nd.cache.val.length := by rw [s2.nd.cache.property]; scalar_tac
          rw [← hkdrop.nd_cache, List.getElem?_eq_getElem hl]
          simpa [Array.val_to_slice] using congrArg some hrow'v.symm
        have hrow_want : row.want_ns = .Nothing ∧ row.entry.reach ≠ .Reachable := hwant at_ row hplace hrow_get
        have hputval : (put { row with deadline := dl, failed := true }).val =
            s2.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        let newCache := LinkLayerState.arrayMutBack s2.nd.cache
          (put { row with deadline := dl, failed := true })
        have hback : newCache.val =
            s.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          dsimp only [newCache]
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s2.nd.cache.property),
            hputval, hkdrop.nd_cache]
        have hks := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs3
        have hsdue := places_schedule_due_le hs3
        dsimp only at hsdue
        let mid : PLink :=
          { s2 with nd := { s2.nd with cache := newCache }, due := s3.due }
        have hxmid : ExtraSettleInv mid := {
          enabled_yes := hex2.enabled_yes
          solicit_at_max := hex2.solicit_at_max
          dad_transmits_eq := hex2.dad_transmits_eq
          arp_sent_le := hex2.arp_sent_le
          hint_at_lt := hex2.hint_at_lt
          cache_nodup := by
            intro i j hi hj hne ni nj hgi hgj hni0
            dsimp only [mid] at hgi hgj
            rw [hback] at hgi hgj
            by_cases hia : i = at_.val
            · subst hia
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hgi
              obtain rfl := Option.some.inj hgi
              rw [List.getElem?_set_ne hne] at hgj
              exact hextra.cache_nodup at_.val j hi hj hne row nj hrow_get hgj hni0
            · rw [List.getElem?_set_ne (Ne.symm hia)] at hgi
              by_cases hja : j = at_.val
              · subst hja
                rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hgj
                obtain rfl := Option.some.inj hgj
                exact hextra.cache_nodup i at_.val hi hj hne ni row hgi hrow_get hni0
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hgj
                exact hextra.cache_nodup i j hi hj hne ni nj hgi hgj hni0
          own_dad_inv := hex2.own_dad_inv
          cache_deadline_inv := by
            intro j hj m hget hm0
            dsimp only [mid] at hget ⊢
            rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
              obtain rfl := Option.some.inj hget
              exact ⟨fun _ => hrow_want, fun hc => absurd hrow_want.1 hc, fun hf => nomatch hf⟩
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
              rw [hkdrop.nd_retrans_ms, hkdrop.nd_reachable_ms]
              exact hextra.cache_deadline_inv j hj m hget hm0
          ip_cache_empty := by
            intro hmed j hj m hget
            dsimp only [mid] at hmed hget
            rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
              obtain rfl := Option.some.inj hget
              exact hextra.ip_cache_empty (hkdrop.medium ▸ hmed) at_.val (by scalar_tac) row hrow_get
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
              exact hextra.ip_cache_empty (hkdrop.medium ▸ hmed) j hj m hget
          own_dad_zero_deadline := hex2.own_dad_zero_deadline
          due_le_dad := fun j hj o hget hst => Nat.le_trans hsdue.1 (hex2.due_le_dad j hj o hget hst)
          due_le_cache := by
            intro j hj m hget hm0
            dsimp only [mid] at hget ⊢
            rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
              obtain rfl := Option.some.inj hget
              exact hsdue.2
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
              exact Nat.le_trans hsdue.1 (by rw [hdue2]; exact hextra.due_le_cache j hj m hget hm0)
          due_le_ns := by
            intro hsrc j hj m hget hm0 hw
            dsimp only [mid] at hsrc hget ⊢
            rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
              obtain rfl := Option.some.inj hget
              exact absurd hrow_want.1 hw
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
              rw [places_assigned_source_congr
                    (n1 := { s2.nd with cache := newCache })
                    hkdrop.nd_own hkdrop.nd_own_len,
                  places_has_tentative_congr
                    (n1 := { s2.nd with cache := newCache })
                    hkdrop.nd_own hkdrop.nd_own_len] at hsrc
              obtain ⟨hnev, hat⟩ := hextra.due_le_ns hsrc j hj m hget hm0 hw
              rw [hkdrop.nd_retrans_ms]
              exact ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans hsdue.1 (by rw [hdue2, hnev hn])),
                fun f hf => Nat.le_trans hsdue.1 (by rw [hdue2]; exact hat f hf)⟩
          due_le_ns_tentative := by
            intro hasrc htent j hj m hget hm0 hw
            dsimp only [mid] at hasrc htent hget ⊢
            rw [hback] at hget
            by_cases hja : j = at_.val
            · subst hja
              rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
              obtain rfl := Option.some.inj hget
              exact absurd hrow_want.1 hw
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
              rw [places_assigned_source_congr (n1 := { s2.nd with cache := newCache })
                    hkdrop.nd_own hkdrop.nd_own_len] at hasrc
              rw [places_has_tentative_congr (n1 := { s2.nd with cache := newCache })
                    hkdrop.nd_own hkdrop.nd_own_len] at htent
              rw [hkdrop.nd_retrans_ms]
              exact Nat.le_trans hsdue.1
                (by rw [hdue2]; exact hextra.due_le_ns_tentative hasrc htent j hj m hget hm0 hw)
          arp_sent_want := hex2.arp_sent_want
          arp_due_le_pending := hex2.arp_due_le_pending
          now_lt_max := hex2.now_lt_max
          reachable_pos := hex2.reachable_pos
        }
        refine ⟨extraSettleInv_copy hxmid hks.nd_enabled hks.nd_solicit_at hks.nd_dad_transmits
          hks.neighbours hks.neighbour_hint hks.nd_cache hks.nd_own hks.nd_own_len
          hks.nd_retrans_ms hks.nd_reachable_ms hks.medium (by rw [hks.now]) (Nat.le_refl _)
          (hks.now ▸ hex2.now_lt_max) hks.addresses_len (by rw [hks.arp_due]),
          hks.owed_up_len, hks.nd_own.trans hkdrop.nd_own, hks.nd_own_len.trans hkdrop.nd_own_len,
          hks.nd_retrans_ms.trans hkdrop.nd_retrans_ms, hks.nd_reachable_ms.trans hkdrop.nd_reachable_ms,
          hks.nd_dad_transmits.trans hkdrop.nd_dad_transmits, hks.medium.trans hkdrop.medium⟩
      · rw [ite_eq_right hlt] at hs3
        obtain rfl := Library.ok_inj hs3
        exact ⟨hex2, rfl, hkdrop.nd_own, hkdrop.nd_own_len, hkdrop.nd_retrans_ms,
          hkdrop.nd_reachable_ms, hkdrop.nd_dad_transmits, hkdrop.medium⟩
    obtain ⟨hex4, _, hup4⟩ := places_pass_router_extra_inv h3.1 hpass
    have hkp := LinkEffect.pass_router_keeps_parts Effect.Places.placesMem hpass
    have hup_ge : s.owed_up_len.val + 1 ≤ s'.owed_up_len.val := by
      rw [h3.2.1, hup2] at hup4; dsimp only at hup4; omega
    exact ⟨hex4, by omega, by omega, hkp.nd_own.trans h3.2.2.1, hkp.nd_own_len.trans h3.2.2.2.1,
      hkp.nd_retrans_ms.trans h3.2.2.2.2.1, hkp.nd_reachable_ms.trans h3.2.2.2.2.2.1,
      hkp.nd_dad_transmits.trans h3.2.2.2.2.2.2.1, hkp.medium.trans h3.2.2.2.2.2.2.2⟩

theorem places_finish_apply6_due {s s' : PLink} {now : U64} {at_ : Usize}
    {place : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Effect.Places.placesMem s now at_ place = ok s') :
    s'.due.val ≤ s.due.val ∧ s'.due.val ≤ place.deadline.val ∧
    (place.want_ns ≠ .Nothing →
      (∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧
        (src ≠ 0#u128 ∨ nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false)) →
      (place.ns_spaced_from = .Never → s'.due.val = 0) ∧
      (∀ f, place.ns_spaced_from = .At f →
        s'.due.val ≤ min (f.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
    (place.want_ns ≠ .Nothing →
      nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
      nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
      s'.due.val ≤ LinkLayerState.activeAt (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val place)) := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
  have hks1 := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs1
  have hd1 := places_schedule_due_le hs1
  obtain ⟨⟨s2w, b⟩, hsb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨s2, hs2, hres⟩ := Library.bind_ok_inv h
  have hkres := LinkEffect.resolve_owed_na_keeps_parts Effect.Places.placesMem hres
  have hd2_le : s2.due.val ≤ s1.due.val := by
    split at hs2
    · obtain rfl := Library.ok_inj hs2; exact Nat.le_refl _
    · obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; exact (places_schedule_due_le hs2).1
  refine ⟨by rw [hkres.due]; exact Nat.le_trans hd2_le hd1.1,
    by rw [hkres.due]; exact Nat.le_trans hd2_le hd1.2,
    fun hw ⟨src, hsrc, hsrc_or⟩ => ?_, fun hw hasrc htent => ?_⟩
  · cases hwn : place.want_ns with
    | Nothing => exact absurd hwn hw
    | Multicast | Unicast =>
      rw [hwn] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨i, hi, hs2⟩ := Library.bind_ok_inv hs2
      have hle_i := (places_schedule_due_le hs2).2
      unfold discovery.Link.ns_due at hi
      have hown1 : s1.nd.own = s.nd.own := hks1.nd_own
      have hlen1 : s1.nd.own_len = s.nd.own_len := hks1.nd_own_len
      rw [places_assigned_source_congr hown1 hlen1, hsrc, Std.bind_ok] at hi
      obtain ⟨htent, htent_eq, hi⟩ := Library.bind_ok_inv hi
      have hwait_f : ¬ (decide (src = 0#u128) && htent) = true := by
        rcases hsrc_or with hne0 | htf
        · simp [hne0]
        · rw [places_has_tentative_congr hown1 hlen1] at htent_eq
          obtain rfl := Library.ok_inj (htent_eq.symm.trans htf); simp
      rw [ite_eq_right hwait_f] at hi
      obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hi
      unfold discovery.Link.ns_ready_at at hr0
      obtain ⟨r0', hr0', hr0'v⟩ := LinkLayerState.when_ready_at_spec place.ns_spaced_from s1.nd.retrans_ms
      obtain rfl := Library.ok_inj (hr0.symm.trans hr0')
      have hact_v := places_active_at_val hact
      have hret1 : s1.nd.retrans_ms = s.nd.retrans_ms := hks1.nd_retrans_ms
      refine ⟨fun hnev => ?_, fun f hf => ?_⟩
      · rw [hnev] at hr0'v; dsimp only at hr0'v; rw [hkres.due]; omega
      · rw [hf] at hr0'v; dsimp only at hr0'v; rw [hkres.due, ← hret1]; omega
  · cases hwn : place.want_ns with
    | Nothing => exact absurd hwn hw
    | Multicast | Unicast =>
      rw [hwn] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨i, hi, hs2⟩ := Library.bind_ok_inv hs2
      have hle_i := (places_schedule_due_le hs2).2
      unfold discovery.Link.ns_due at hi
      have hown1 : s1.nd.own = s.nd.own := hks1.nd_own
      have hlen1 : s1.nd.own_len = s.nd.own_len := hks1.nd_own_len
      rw [places_assigned_source_congr hown1 hlen1, hasrc, Std.bind_ok,
          places_has_tentative_congr hown1 hlen1, htent, Std.bind_ok] at hi
      simp only [decide_true, Bool.and_self, ↓reduceIte] at hi
      obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hi
      have hsame : { place with want_ns := place.want_ns } = place := rfl
      rw [← hwn, hsame] at hr0
      obtain ⟨r0', hr0', hr0'v⟩ := places_unsendable_tentative_at_spec s1 place
      obtain rfl := Library.ok_inj (hr0.symm.trans hr0')
      have hact_v := places_active_at_val hact
      have hret1 : s1.nd.retrans_ms = s.nd.retrans_ms := hks1.nd_retrans_ms
      rw [hkres.due, ← hret1]; unfold LinkLayerState.activeAt; omega

end RouterProofs.Top
