import RouterProofs.Contained.Link.PlacesEthNdCore
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Nd.RetransTimeout

/-! # Unified Ethernet `discovery::Link::apply6` preservation on `Places`

Proves `places_apply6_eth_preserves`: `discovery::Link::apply6` preserves
`PlacesLinkStateRel` on Ethernet router `Places` links under `PlacesApply6StepOk`,
covering `neighbour_timer`, `resolve6_now`, and `arrive`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 3. Unified `apply6` preservation -/

/-- Step-level semantic conditions under which `discovery::Link::apply6` preserves
`PlacesLinkStateRel p set v`. Covers every Ethernet caller: `neighbour_timer`,
`resolve6_now`, and `arrive`. -/
structure PlacesApply6StepOk {R : Type} (p : Nat) (v : View R) (s : PLink) (now : U64)
    (address : U128) (after : Option nd.Entry) (actions : nd.Actions) : Prop where
  addr_valid :
    ∀ en, after = some en → address ≠ 0#u128 →
      address ≠ 1#u128 ∧ (core.num.U128.to_be_bytes address).val.getD 0 0#u8 ≠ 255#u8
  unreach_ok :
    actions.queued = .Unreachable →
      ∀ at_ n, nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ →
        s.nd.cache.val[at_.val]? = some n →
        n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable ∧ n.entry.reach ≠ .Stale
  solicit_ok :
    actions.solicit ≠ .Nothing → ∀ en, after = some en → en.reach = .Incomplete ∨ en.reach = .Probe
  unicast_probe :
    actions.solicit = .Unicast → ∀ en, after = some en → en.reach = .Probe
  link_reaches :
    ∀ en, after = some en → en.reach ≠ .Incomplete →
      BroadcastFreeReaches p v (core.num.U128.to_be_bytes address).val en.link.val
  delay_ok :
    ∀ en, after = some en → en.reach = .Delay →
      3 ≤ v.wanted.count (p, (core.num.U128.to_be_bytes address).val)
  probe_ok :
    ∀ en, after = some en → en.reach = .Probe →
      (∀ before ∈ s.nd.cache.val, before.address = address → before.failed = false →
        before.entry.reach = .Probe → actions.solicit ≠ .Nothing → before.sent.val < 3) ∧
      ((∀ before ∈ s.nd.cache.val, before.address = address → before.failed = false →
        before.entry.reach = .Probe → False) →
        3 ≤ v.wanted.count (p, (core.num.U128.to_be_bytes address).val))
  inc_ok :
    ∀ en, after = some en → en.reach = .Incomplete →
      ((core.num.U128.to_be_bytes address).val.getD 0 0#u8 ≠ 255#u8 ∧
        address ≠ 1#u128 ∧ 1280 ≤ s.device_mtu.val) ∧
      (∀ before ∈ s.nd.cache.val, before.address = address → before.failed = false →
        before.entry.reach = .Incomplete → actions.solicit ≠ .Nothing →
        before.sent.val < 3 ∧ 0 < before.sent.val) ∧
      ((∀ before ∈ s.nd.cache.val, before.address = address → before.failed = false →
        before.entry.reach = .Incomplete → False) →
        actions.solicit ≠ .Nothing ∧
        ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes address).val) ∧
          lk.left = 3 ∧ s.now.val ≤ lk.last ∧ now.val ≤ lk.last)

theorem places_apply6_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hok : PlacesApply6StepOk p v s now address after actions)
    (hrun : discovery.Link.apply6 Effect.Places.placesMem s now address after actions confirmed = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hinv' := (Top.places_apply6_inv h.inv hrun).1
  have hextra' := (Top.places_apply6_extra_inv h.extra (by rw [heth]; simp)
    (fun hu at_ n hpl hgn => let ⟨h1, h2, _⟩ := hok.unreach_ok hu at_ n hpl hgn; ⟨h1, h2⟩)
    hok.solicit_ok hrun).1
  have hrouters : ∀ {s1 : PLink},
      LinkEffect.Apply6Routers Effect.Places.placesMem s address actions.routers s1 →
      PlacesLinkStateRel p set v s1 ∧ s1.medium = .Ethernet ∧ s1.now = s.now ∧ s1.nd.cache = s.nd.cache := by
    intro s1 hr
    cases hr with
    | keep => exact ⟨h, heth, rfl, rfl⟩
    | remove _ hrem => exact places_remove_router_eth_preserves h heth hrem
  cases (LinkEffect.apply6_effect Effect.Places.placesMem s now address after actions confirmed s').mp hrun with
  | @unreachable s1 hr hunr hfail =>
    obtain ⟨hs1, hs1_eth, hs1_now, hc1⟩ := hrouters hr
    obtain ⟨hs', hs'_eth, hs'_now⟩ := places_fail_resolution6_eth_preserves hs1 hs1_eth
      (fun at_ n hpl hgn => hok.unreach_ok hunr at_ n (by unfold nd.Nd.place at hpl ⊢; rw [← hc1]; exact hpl) (hc1 ▸ hgn)) hfail
    exact ⟨hs', hs'_eth, hs'_now.trans hs1_now⟩
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hs1, hs1_eth, hs1_now, hc1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := by
      have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
    subst hlen8
    have hplace_handle : ∀ {en : nd.Entry} {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8}
        {spacedFrom : When},
        after = some en →
        (fresh = false → slot = pl ∧ pl.val < 8) →
        (fresh = true → pl = 8#usize) →
        LinkEffect.Apply6Place Effect.Places.placesMem s1 now address en actions confirmed fresh slot
          sl before s2 same since deadline sent spacedFrom s' →
        PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
      intro en fresh slot sl before s2 same since deadline sent spacedFrom haeq hfr_f hfr_t hpl
      have hsl_eq : sl = s1.nd.cache.to_slice := by
        have hs := hpl.slice; change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hs
        rw [LinkLayerState.array_as_ref_eq] at hs; exact (Library.ok_inj hs).symm
      obtain ⟨hslot_lt, hbef_get⟩ : slot.val < 8 ∧ s1.nd.cache.val[slot.val]? = some before := by
        have hidx := hpl.row; rw [hsl_eq] at hidx
        obtain ⟨hlt, hget⟩ := places_slice_get_eq s1.nd.cache hidx
        exact ⟨by rw [s1.nd.cache.property] at hlt; exact hlt, hget⟩
      -- Analyze `s1 -> s2` (`evict`)
      have hs2_info : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s1.now ∧
          s2.nd.cache = s1.nd.cache ∧ s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧
          ((fresh = true ∧ before.address ≠ 0#u128 ∧ s2.nd.ns_unheld = LinkLayerState.noted s1.nd.ns_unheld before) ∨
           (¬ (fresh = true ∧ before.address ≠ 0#u128) ∧ s2.nd.ns_unheld = s1.nd.ns_unheld)) := by
        cases hpl.evict with
        | keep hsp => exact ⟨hs1, hs1_eth, rfl, rfl, rfl, rfl, Or.inr ⟨hsp, rfl⟩⟩
        | note hft hbnz hgive hnote =>
          obtain ⟨hsG, hsG_eth, hsG_now, hsG_nd⟩ := places_give_up_place_eth_preserves hs1 hs1_eth hgive
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨u, hu, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          have hu_eq : u = LinkLayerState.noted s1.nd.ns_unheld before := by
            rw [hsG_nd] at hu; exact Library.ok_inj (hu.symm.trans (LinkLayerState.unheld_note_eq s1.nd.ns_unheld before))
          have haG := hsG.asked_inv hsG_eth; have hcohG := hsG.coh hsG_eth; have hoG := hsG.own_inv hsG_eth
          have huG := hsG.untested_inv hsG_eth; have hwG := hsG.wanted_inv hsG_eth; have hlG := hsG.lookup_inv hsG_eth
          refine ⟨places_eth_rel_of_fields hsG hsG_eth (Top.placesLinkInv_copy hsG.inv)
            (Top.extraSettleInv_copy hsG.extra (h14 := hsG.extra.now_lt_max))
            hsG_eth rfl rfl rfl
            ⟨hcohG.hint_coherent, hcohG.neighbours_reaches, hcohG.broadcasts_valid, hcohG.nd_failed_not_stale⟩
            (fun a mac hr => hsG.v6_resolved_reaches hsG_eth a mac (by rw [places_nd_resolved_congr rfl] at hr; exact hr))
            (placesOwnInv_of_eq hoG rfl rfl rfl rfl rfl rfl rfl)
            (placesUntestedInv_of_own_eq huG rfl rfl)
            (places_owed_inv_of_ring_eq (hsG.owed_inv hsG_eth) rfl rfl rfl)
            ⟨hwG.delay_wanted, hwG.probe_wanted, hwG.unicast_ns_probe, hwG.cache_valid⟩
            ⟨haG.spacing, haG.v4_backed,
             fun a t hmem h16 => (haG.v6_backed a t hmem h16).elim Or.inl fun ⟨addr, ha0, hab, hdisj⟩ =>
               Or.inr ⟨addr, ha0, hab, hdisj.elim Or.inl fun ⟨hnone, ta, hla, htle⟩ => by
                 have hne_b : LinkLayerState.ip6Of addr ≠ LinkLayerState.ip6Of before.address := fun heq =>
                   hnone before (by rw [hsG_nd]; exact List.mem_of_getElem? hbef_get) (LinkLayerState.ip6Of_inj heq).symm
                 obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_other hne_b (by rw [hsG_nd] at hla; exact hla)
                 exact Or.inr ⟨hnone, w, by dsimp only; rw [hu_eq]; exact hw, Nat.le_trans htle htw⟩⟩,
             haG.v4_asked_le_now,
             ⟨haG.v6_asked_le_now.1, by
               dsimp only; rw [hu_eq, hsG_now]
               exact (hsG_nd ▸ hsG_now ▸ haG.v6_asked_le_now.2).noted (fun t ht =>
                 hsG_now ▸ haG.v6_asked_le_now.1 before (by rw [hsG_nd]; exact List.mem_of_getElem? hbef_get) t ht)⟩,
             haG.now_le_ms⟩
            ⟨hlG.v4_used_tail, hlG.v4_nb_nodup, hlG.v4_empty_asked, hlG.v4_failed_le, hlG.v4_lookups, hlG.v6_lookups⟩,
            hsG_eth, hsG_now, by dsimp only; rw [hsG_nd], by dsimp only; rw [hsG_nd], by dsimp only; rw [hsG_nd],
            Or.inl ⟨hft, hbnz, by dsimp only; exact hu_eq⟩⟩
      obtain ⟨hs2, hs2_eth, hs2_now, hc2, ho2, hol2, hunh2⟩ := hs2_info
      -- Unpack `finish_apply6`
      let moved := LinkEffect.apply6Moved fresh before same
      let restamp := LinkEffect.apply6Restamp moved confirmed en.reach actions.solicit
      let newRow : nd.Neighbour6 :=
        { address, entry := en, since, deadline, sent, failed := false,
          want_ns := LinkEffect.apply6WantNs actions.solicit moved before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach fresh before restamp }
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
        LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (rows, back) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlen2 : slot.val < s2.nd.cache.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslot_lt
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice slot newRow hlen2)
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      have hwrval : written.val = s2.nd.cache.val.set slot.val newRow := by
        rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
      have hcache' : s'.nd.cache.val = s1.nd.cache.val.set slot.val newRow := by
        rw [hkfin.nd_cache]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s2.nd.cache.property), hwrval, hc2]
      -- Owed preservation via `finish_apply6_settles`
      have howed' : PlacesOwedInv p v s' := by
        obtain ⟨mid, hkmid, hres_na⟩ := LinkEffect.finish_apply6_settles Effect.Places.placesMem hpl.finish
        have hmid_owed : PlacesOwedInv p v mid :=
          places_owed_inv_of_ring_eq (hs2.owed_inv hs2_eth) hkmid.owed hkmid.owed_start hkmid.owed_len
        have hmid_st : mid.owed_start.val < 8 := by rw [hkmid.owed_start]; exact hs2.inv.owed_start_lt
        have hmid_le : mid.owed_len.val ≤ 8 := by rw [hkmid.owed_len]; exact hs2.inv.owed_len_le
        exact places_resolve_owed_na_preserves hmid_st hmid_le (fun hni => hok.link_reaches en haeq hni) hmid_owed hres_na
      -- Basic field equalities from `s2` to `s'`
      have hmed' : s'.medium = .Ethernet := hkfin.medium.trans hs2_eth
      have hnow' : s'.now = s1.now := hkfin.now.trans hs2_now
      have hown' : s'.nd.own = s2.nd.own := hkfin.nd_own
      have hownlen' : s'.nd.own_len = s2.nd.own_len := hkfin.nd_own_len
      have hunh' : s'.nd.ns_unheld = s2.nd.ns_unheld := hkfin.nd_ns_unheld
      have hcoh2 := hs2.coh hs2_eth; have ho2i := hs2.own_inv hs2_eth; have hu2 := hs2.untested_inv hs2_eth
      have hw1 := hs1.wanted_inv hs1_eth; have ha1 := hs1.asked_inv hs1_eth; have hl1 := hs1.lookup_inv hs1_eth
      -- Key facts relating `fresh`, `before`, `pl`, `s1.nd.cache`
      obtain ⟨_, hpl_found, hpl_skip⟩ := Top.places_nd_place_spec hsettle.place
      have hbef_addr : fresh = false → before.address = address := fun hff => by
        obtain ⟨rfl, hplt⟩ := hfr_f hff; obtain ⟨_, hmap⟩ := hpl_found hplt
        rw [hbef_get] at hmap; exact Option.some.inj hmap
      have hfresh_absent : fresh = true → address ≠ 0#u128 → ∀ x ∈ s1.nd.cache.val, x.address ≠ address := fun hft ha0 x hx => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
        exact hpl_skip ha0 j (by rw [hfr_t hft]; exact hj8) _ (List.getElem?_eq_getElem hj)
      -- `spacedFrom` upper bound `≤ s1.now.val`
      have hsp_le : ∀ t, spacedFrom = .At t → t.val ≤ s1.now.val := by
        intro t ht
        have hsp := hpl.spacing
        cases hfr : fresh with
        | false =>
          rw [hfr, ite_eq_right Bool.false_ne_true] at hsp; obtain rfl := Library.ok_inj hsp
          exact ha1.v6_asked_le_now.1 before (List.mem_of_getElem? hbef_get) t ht
        | true =>
          rw [hfr, ite_eq_left rfl, LinkLayerState.unheld_asked_eq] at hsp; obtain rfl := Library.ok_inj hsp
          exact (hs2_now ▸ (hs2.asked_inv hs2_eth).v6_asked_le_now.2).lastAsked ht
      -- `v6_resolved_reaches` for `s'`
      have hv6' : ∀ (a : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize),
          nd.Nd.resolved Effect.Places.placesMem s'.nd (core.num.U128.from_be_bytes a) = ok (some mac) →
          BroadcastFreeReaches p v a.val mac.val := by
        intro a mac hr
        unfold nd.Nd.resolved nd.Nd.entry at hr
        obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
        cases o with
        | none => cases Library.ok_inj hr
        | some en' =>
          dsimp only at hr
          have hen'_ne : en'.reach ≠ .Incomplete ∧ en'.link = mac := by
            cases hrc : en'.reach <;> rw [hrc, Std.bind_ok] at hr
            · rw [ite_eq_left rfl] at hr; cases Library.ok_inj hr
            all_goals (rw [ite_eq_right Bool.false_ne_true] at hr; exact ⟨by simp, Option.some.inj (Library.ok_inj hr)⟩)
          obtain ⟨idx, hpl', ho⟩ := Library.bind_ok_inv ho
          obtain ⟨sl', hsl', ho⟩ := Library.bind_ok_inv ho
          change Array.Insts.CoreConvertAsRefSlice.as_ref s'.nd.cache = ok sl' at hsl'
          rw [LinkLayerState.array_as_ref_eq] at hsl'; obtain rfl := Library.ok_inj hsl'
          dsimp only at ho
          rw [show Slice.len s'.nd.cache.to_slice = 8#usize from
            UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s'.nd.cache.property])] at ho
          by_cases hidx8 : idx = 8#usize
          · rw [ite_eq_left hidx8] at ho; cases Library.ok_inj ho
          · rw [ite_eq_right hidx8] at ho
            obtain ⟨_, hfound', _⟩ := Top.places_nd_place_spec hpl'
            have hidxlt : idx.val < 8 := by have : idx.val ≠ 8 := fun h8 => hidx8 (UScalar.eq_of_val_eq h8); omega
            obtain ⟨ha0, hmap'⟩ := hfound' hidxlt
            obtain ⟨n', hn', ho⟩ := Library.bind_ok_inv ho
            obtain ⟨_, hget'⟩ := places_slice_get_eq s'.nd.cache hn'
            rw [hget'] at hmap'; have hn'a : n'.address = core.num.U128.from_be_bytes a := Option.some.inj hmap'
            cases hf' : n'.failed with
            | true => rw [hf', ite_eq_left rfl] at ho; cases Library.ok_inj ho
            | false =>
              rw [hf', ite_eq_right Bool.false_ne_true] at ho; obtain rfl := Option.some.inj (Library.ok_inj ho)
              rw [hcache'] at hget'
              by_cases his : idx.val = slot.val
              · rw [his, List.getElem?_set_self (by rw [s1.nd.cache.property]; exact hslot_lt)] at hget'
                obtain rfl := Option.some.inj hget'
                dsimp only [newRow] at hn'a hen'_ne
                have ha_eq : (core.num.U128.to_be_bytes address).val = a.val := by
                  rw [hn'a, AddressOctets.u128_to_from]
                rw [← ha_eq, ← hen'_ne.2]
                exact hok.link_reaches en haeq hen'_ne.1
              · rw [List.getElem?_set_ne (Ne.symm his)] at hget'
                obtain ⟨pl1, hpl1, _⟩ := Top.places_nd_place_ok s1.nd (core.num.U128.from_be_bytes a)
                have hpl1_eq : pl1 = idx := Top.places_nd_place_eq_of_nodup hs1.extra hidxlt hget' (hn'a.symm ▸ ha0) (hn'a ▸ hpl1)
                subst hpl1_eq
                obtain ⟨n1, hn1, hn1v⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_usize_spec s1.nd.cache.to_slice pl1 (by simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; exact hidxlt))
                have heq1 : n1 = n' := by
                  have hg : s1.nd.cache.val[pl1.val]? = some n1 := by
                    rw [List.getElem?_eq_getElem (by rw [s1.nd.cache.property]; exact hidxlt)]
                    simpa [Array.val_to_slice] using congrArg some hn1v.symm
                  rw [hget'] at hg; exact (Option.some.inj hg).symm
                subst heq1
                have hent1 : nd.Nd.entry Effect.Places.placesMem s1.nd (core.num.U128.from_be_bytes a) = ok (some n1.entry) := by
                  unfold nd.Nd.entry; rw [hpl1, Std.bind_ok]
                  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache) _ = _
                  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; dsimp only
                  rw [show Slice.len s1.nd.cache.to_slice = 8#usize from
                    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s1.nd.cache.property]),
                    ite_eq_right hidx8, hn1, Std.bind_ok, hf', ite_eq_right Bool.false_ne_true]
                have hres1 : nd.Nd.resolved Effect.Places.placesMem s1.nd (core.num.U128.from_be_bytes a) = ok (some mac) := by
                  unfold nd.Nd.resolved; rw [hent1, Std.bind_ok]; exact hr
                exact hs1.v6_resolved_reaches hs1_eth a mac hres1
      -- Helper: if `moved = false`, then `fresh = false`, `before.failed = false`, `before.entry.reach = en.reach`, and `before.address = address`
      have hnot_moved : moved = false →
          fresh = false ∧ before.failed = false ∧ before.entry.reach = en.reach ∧ before.address = address := fun hmf => by
        dsimp only [moved, LinkEffect.apply6Moved] at hmf
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hmf
        exact ⟨hmf.1.1, hmf.1.2, (Top.places_same_reach_true_iff hpl.sameReach).mp hmf.2, hbef_addr hmf.1.1⟩
      have hstamp : LinkEffect.Apply6Stamp now s2.nd.reachable_ms en.reach before moved restamp since deadline sent := hpl.stamp
      -- Helper: if `moved = true`, then `sent = 0#u8` and `want_ns = actions.solicit`
      have hmoved_info : moved = true → sent = 0#u8 ∧ LinkEffect.apply6WantNs actions.solicit moved before.want_ns = actions.solicit := fun hmt => by
        have hrst : restamp = true := by dsimp only [restamp, LinkEffect.apply6Restamp]; rw [hmt]; simp
        have hs0 : sent = 0#u8 := by
          cases hstamp with
          | keep hk => rw [hrst] at hk; cases hk
          | stamp _ _ => rw [ite_eq_left hmt]
        have hwn : LinkEffect.apply6WantNs actions.solicit moved before.want_ns = actions.solicit := by
          dsimp only [LinkEffect.apply6WantNs]
          cases hs : actions.solicit <;> simp [LinkEffect.apply6Solicits, hmt]
        exact ⟨hs0, hwn⟩
      -- Helper: if `moved = true`, no live row in `s.nd.cache` has `address` and `reach = en.reach` (provided `address ≠ 0`)
      have hmoved_absent : moved = true → address ≠ 0#u128 →
          ∀ b ∈ s.nd.cache.val, b.address = address → b.failed = false → b.entry.reach = en.reach → False := fun hmt ha0 b hb hba hbf hbr => by
        rw [← hc1] at hb
        cases hfr : fresh with
        | true => exact hfresh_absent hfr ha0 b hb hba
        | false =>
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
          have hjeq : j = slot.val := by
            by_contra hne
            have hba0 := hbef_addr hfr
            exact hs1.extra.cache_nodup j slot.val hj8 hslot_lt hne _ before (List.getElem?_eq_getElem hj) hbef_get (hba.symm ▸ ha0) (hba.trans hba0.symm)
          have hbeq : s1.nd.cache.val[j]'hj = before := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjeq, hbef_get])
          rw [hbeq] at hbf hbr
          have hsame_t : same = true := (Top.places_same_reach_true_iff hpl.sameReach).mpr hbr
          dsimp only [moved, LinkEffect.apply6Moved] at hmt
          rw [hfr, hbf, hsame_t] at hmt; cases hmt
      -- Helper: `v6_backed` on `s'`
      have hv6_backed' : ∀ (a : Octets) (t : Nat), (p, a, t) ∈ v.asked → a.length = 16 →
          t + 1000 ≤ s'.now.val ∨
          ∃ addr : U128, addr ≠ 0#u128 ∧ (core.num.U128.to_be_bytes addr).val = a ∧
            ((∃ n ∈ s'.nd.cache.val, n.address = addr ∧ n.address ≠ 0#u128 ∧
                ∃ ta, n.ns_spaced_from = .At ta ∧ min t (U64.max - 1) ≤ ta.val) ∨
              ((∀ n ∈ s'.nd.cache.val, n.address ≠ addr) ∧
                ∃ ta, LinkLayerState.lastAsked s'.nd.ns_unheld (LinkLayerState.ip6Of addr) = .At ta ∧
                  min t (U64.max - 1) ≤ ta.val)) := by
        intro a t hmem h16
        rw [hnow']
        refine (ha1.v6_backed a t hmem h16).elim Or.inl ?_
        rintro ⟨addr, ha0, hab, ⟨n, hn, hna, hnz, ta, hsp, htle⟩ | ⟨hnone, ta, hla, htle⟩⟩
        · right; refine ⟨addr, ha0, hab, ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
          by_cases hjs : j = slot.val
          · have hneq : s1.nd.cache.val[j]'hj = before := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjs, hbef_get])
            rw [hneq] at hna hsp
            cases hfr : fresh with
            | false =>
              have hsp_eq : spacedFrom = before.ns_spaced_from := by
                have hs := hpl.spacing; rw [hfr, ite_eq_right Bool.false_ne_true] at hs; exact (Library.ok_inj hs).symm
              left; refine ⟨newRow, by rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s1.nd.cache.property]; exact hslot_lt)),
                (hbef_addr hfr).symm.trans hna, by dsimp only [newRow]; rw [← hbef_addr hfr, hna]; exact ha0,
                ta, by dsimp only [newRow]; rw [hsp_eq, hsp], htle⟩
            | true =>
              rcases hunh2 with ⟨_, _, hunh_eq⟩ | ⟨hnot, _⟩
              · right
                obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_own s1.nd.ns_unheld hsp
                have hne_ad : address ≠ addr := fun heq => hfresh_absent hfr (heq.symm ▸ ha0) before (List.mem_of_getElem? hbef_get) (hna.trans heq.symm)
                refine ⟨fun y hy => ?_, w, by rw [hunh', hunh_eq, ← hna]; exact hw, Nat.le_trans htle htw⟩
                obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy
                have hk8 : k < 8 := by rw [s'.nd.cache.property] at hk; exact hk
                have hgk : s'.nd.cache.val[k]? = some y := by rw [List.getElem?_eq_getElem hk, hky]
                rw [hcache'] at hgk
                by_cases hks : k = slot.val
                · rw [hks, List.getElem?_set_self (by rw [s1.nd.cache.property]; exact hslot_lt)] at hgk
                  obtain rfl := Option.some.inj hgk; exact hne_ad
                · rw [List.getElem?_set_ne (Ne.symm hks)] at hgk
                  exact fun heq => hs1.extra.cache_nodup slot.val k hslot_lt hk8 (Ne.symm hks) before y hbef_get hgk (hna.symm ▸ ha0) (hna.trans heq.symm)
              · exact absurd ⟨hfr, hna.symm ▸ ha0⟩ hnot
          · left
            refine ⟨s1.nd.cache.val[j]'hj, by rw [hcache']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hjs), List.getElem?_eq_getElem hj]),
              hna, hnz, ta, hsp, htle⟩
        · right; refine ⟨addr, ha0, hab, ?_⟩
          by_cases haddr_eq : address = addr
          · subst haddr_eq
            have hfr : fresh = true := by
              cases hf : fresh with
              | true => rfl
              | false => exact absurd (hbef_addr hf) (hnone before (List.mem_of_getElem? hbef_get))
            have hsp_eq : spacedFrom = LinkLayerState.lastAsked s2.nd.ns_unheld (LinkLayerState.ip6Of address) := by
              have hs := hpl.spacing; rw [hfr, ite_eq_left rfl, LinkLayerState.unheld_asked_eq] at hs; exact (Library.ok_inj hs).symm
            rcases hunh2 with ⟨_, _, hunh_eq⟩ | ⟨_, hunh_eq⟩
            · have hne_b : LinkLayerState.ip6Of address ≠ LinkLayerState.ip6Of before.address := fun heq =>
                hnone before (List.mem_of_getElem? hbef_get) (LinkLayerState.ip6Of_inj heq).symm
              obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_other hne_b hla
              left; refine ⟨newRow, by rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s1.nd.cache.property]; exact hslot_lt)),
                rfl, ha0, w, by dsimp only [newRow]; rw [hsp_eq, hunh_eq, hw], Nat.le_trans htle htw⟩
            · left; refine ⟨newRow, by rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s1.nd.cache.property]; exact hslot_lt)),
                rfl, ha0, ta, by dsimp only [newRow]; rw [hsp_eq, hunh_eq, hla], htle⟩
          · right
            have hnone' : ∀ y ∈ s'.nd.cache.val, y.address ≠ addr := fun y hy => by
              rw [hcache'] at hy
              rcases List.mem_or_eq_of_mem_set hy with hm | rfl
              · exact hnone y hm
              · exact haddr_eq
            rcases hunh2 with ⟨_, _, hunh_eq⟩ | ⟨_, hunh_eq⟩
            · have hne_b : LinkLayerState.ip6Of addr ≠ LinkLayerState.ip6Of before.address := fun heq =>
                hnone before (List.mem_of_getElem? hbef_get) (LinkLayerState.ip6Of_inj heq).symm
              obtain ⟨w, hw, htw⟩ := LinkLayerState.lastAsked_noted_other hne_b hla
              exact ⟨hnone', w, by rw [hunh', hunh_eq]; exact hw, Nat.le_trans htle htw⟩
            · exact ⟨hnone', ta, by rw [hunh', hunh_eq]; exact hla, htle⟩
      -- Assemble final `PlacesLinkStateRel p set v s'`
      refine ⟨places_eth_rel_of_fields hs2 hs2_eth hinv' hextra' hmed' hkfin.address hkfin.device_mtu hkfin.nd_link_mtu
        ⟨by unfold HintCoherent; rw [hkfin.neighbours, hkfin.neighbour_hint]; exact hcoh2.hint_coherent,
         by unfold NeighboursReaches; rw [hkfin.neighbours, hkfin.now]; exact hcoh2.neighbours_reaches,
         by rw [hkfin.ipv4_broadcasts, hkfin.broadcasts_len]; exact hcoh2.broadcasts_valid,
         fun n hn hf => by
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · exact (hs1.coh hs1_eth).nd_failed_not_stale n hm hf
           · cases hf⟩
        hv6'
        (placesOwnInv_of_eq ho2i hkfin.addresses hkfin.addresses_len hown' hownlen' hkfin.nd_retrans_ms hkfin.unreachable_ms hkfin.receive_limit)
        (placesUntestedInv_of_own_eq hu2 hown' hownlen')
        howed'
        ⟨fun n hn ha0 hf hdel => by
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · exact hw1.delay_wanted n hm ha0 hf hdel
           · exact hok.delay_ok en haeq hdel,
         fun n hn ha0 hf hpr => by
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · exact hw1.probe_wanted n hm ha0 hf hpr
           · obtain ⟨hpr_bef, hpr_new⟩ := hok.probe_ok en haeq hpr
             cases hmv : moved with
             | true =>
               obtain ⟨hs0, _⟩ := hmoved_info hmv
               have hcnt := hpr_new (fun b hb hba hbf hbr => hmoved_absent hmv ha0 b hb hba hbf (hbr.trans hpr.symm))
               dsimp only [newRow]; rw [hs0]; exact ⟨by decide, fun _ => by decide, by simpa using hcnt⟩
             | false =>
               obtain ⟨_, hbf, hbr, hba⟩ := hnot_moved hmv
               have hsent_eq : sent = before.sent := by
                 cases hstamp with
                 | keep _ => rfl
                 | stamp _ _ => rw [ite_eq_right (by rw [hmv]; exact Bool.false_ne_true)]
               have hb_mem : before ∈ s1.nd.cache.val := List.mem_of_getElem? hbef_get
               obtain ⟨hle3, hlt3, hcnt⟩ := hw1.probe_wanted before hb_mem (hba.symm ▸ ha0) hbf (hbr.trans hpr)
               dsimp only [newRow]; rw [hsent_eq]
               refine ⟨hle3, fun hw => ?_, hba ▸ hcnt⟩
               dsimp only [LinkEffect.apply6WantNs] at hw
               cases hsol : actions.solicit with
               | Nothing =>
                 simp only [hsol, LinkEffect.apply6Solicits, hmv, Bool.false_eq_true, ↓reduceIte] at hw
                 exact hlt3 hw
               | Multicast | Unicast =>
                 exact hpr_bef before (hc1 ▸ hb_mem) hba hbf (hbr.trans hpr) (by rw [hsol]; simp),
         (fun n hn ha0 hwu => by
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · exact hw1.unicast_ns_probe n hm ha0 hwu
           · dsimp only [newRow, LinkEffect.apply6WantNs] at hwu
             cases hsol : actions.solicit with
             | Unicast => exact ⟨rfl, hok.unicast_probe hsol en haeq⟩
             | Multicast => simp [hsol, LinkEffect.apply6Solicits] at hwu
             | Nothing =>
               simp only [hsol, LinkEffect.apply6Solicits, Bool.false_eq_true, ↓reduceIte] at hwu
               cases hmv : moved with
               | true => simp [hmv] at hwu
               | false =>
                 rw [hmv] at hwu; simp only [Bool.false_eq_true, ↓reduceIte] at hwu
                 obtain ⟨_, _, hbr, hba⟩ := hnot_moved hmv
                 have hup := hw1.unicast_ns_probe before (List.mem_of_getElem? hbef_get) (hba.symm ▸ ha0) hwu
                 exact ⟨rfl, hbr.symm.trans hup.2⟩),
         (fun n hn ha0 => by
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · exact hw1.cache_valid n hm ha0
           · exact hok.addr_valid en haeq ha0)⟩
        ⟨(hs2.asked_inv hs2_eth).spacing,
         by rw [hkfin.now, hkfin.neighbours]; exact (hs2.asked_inv hs2_eth).v4_backed,
         hv6_backed',
         by rw [hkfin.now, hkfin.neighbours]; exact (hs2.asked_inv hs2_eth).v4_asked_le_now,
         ⟨fun x hx t ht => by
            rw [hnow']; rw [hcache'] at hx
            rcases List.mem_or_eq_of_mem_set hx with hm | rfl
            · exact ha1.v6_asked_le_now.1 x hm t ht
            · exact hsp_le t ht,
          by rw [hkfin.now, hunh']; exact (hs2.asked_inv hs2_eth).v6_asked_le_now.2⟩,
         by rw [hkfin.now]; exact (hs2.asked_inv hs2_eth).now_le_ms⟩
        ⟨by rw [hkfin.neighbours, hkfin.neighbours_used]; exact (hs2.lookup_inv hs2_eth).v4_used_tail,
         by rw [hkfin.neighbours]; exact (hs2.lookup_inv hs2_eth).v4_nb_nodup,
         by rw [hkfin.neighbours]; exact (hs2.lookup_inv hs2_eth).v4_empty_asked,
         by rw [hkfin.neighbours, hkfin.now]; exact (hs2.lookup_inv hs2_eth).v4_failed_le,
         fun n hn hp => by
           rw [hkfin.neighbours] at hn
           obtain ⟨h1, h2, h3, h4, h5, rest⟩ := (hs2.lookup_inv hs2_eth).v4_lookups n hn hp
           exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hkfin.ipv4_broadcasts, hkfin.broadcasts_len]; exact h4, h5, rest⟩,
         fun n hn ha0 hf hinc => by
           have hmtu_eq : s'.device_mtu.val = s.device_mtu.val := by
             rw [hkfin.device_mtu]; dsimp only
             obtain ⟨dm1, hdm1, h1⟩ := hs2.mtu_eq; obtain ⟨dm2, hdm2, h2⟩ := h.mtu_eq
             rw [hdm1] at hdm2; obtain rfl := Library.ok_inj hdm2; omega
           have hmtu1_eq : s'.device_mtu.val = s1.device_mtu.val := by
             rw [hkfin.device_mtu]; dsimp only
             obtain ⟨dm1, hdm1, h1⟩ := hs2.mtu_eq; obtain ⟨dm2, hdm2, h2⟩ := hs1.mtu_eq
             rw [hdm1] at hdm2; obtain rfl := Library.ok_inj hdm2; omega
           rw [hcache'] at hn
           rcases List.mem_or_eq_of_mem_set hn with hm | rfl
           · rw [hmtu1_eq]; exact hl1.v6_lookups n hm ha0 hf hinc
           · obtain ⟨⟨hnmc, hne1, hmtu1280⟩, hinc_bef, hinc_new⟩ := hok.inc_ok en haeq hinc
             cases hmv : moved with
             | true =>
               obtain ⟨hs0, hwn⟩ := hmoved_info hmv
               have hsince_now : since = now := by
                 have hrst : restamp = true := by dsimp only [restamp, LinkEffect.apply6Restamp]; rw [hmv]; simp
                 cases hstamp with
                 | keep hk => rw [hrst] at hk; cases hk
                 | stamp _ _ => rfl
               obtain ⟨hsol_ne, lk, hlk_mem, hlk_hop, hlk_left, hlk_last, hlk_now_le⟩ :=
                 hinc_new (fun b hb hba hbf hbr => hmoved_absent hmv ha0 b hb hba hbf (hbr.trans hinc.symm))
               dsimp only [newRow]; rw [hs0, hwn, hsince_now, hmtu_eq]
               refine ⟨by decide, fun h0 => absurd h0 hsol_ne, fun _ => by decide, hnmc, lk, hlk_mem, hlk_hop,
                 by simpa using hlk_left, fun h0 => absurd h0 hsol_ne,
                 fun t ht => Nat.le_trans (hsp_le t ht) (hs1_now ▸ hlk_last), hne1, hmtu1280,
                 fun _ => hlk_now_le, fun hc => by cases hc⟩
             | false =>
               obtain ⟨hff, hbf, hbr, hba⟩ := hnot_moved hmv
               have hsent_eq : sent = before.sent := by
                 cases hstamp with
                 | keep _ => rfl
                 | stamp _ _ => rw [ite_eq_right (by rw [hmv]; exact Bool.false_ne_true)]
               have hsp_eq : spacedFrom = before.ns_spaced_from := by
                 have hs := hpl.spacing; rw [hff, ite_eq_right Bool.false_ne_true] at hs; exact (Library.ok_inj hs).symm
               have hb_mem : before ∈ s1.nd.cache.val := List.mem_of_getElem? hbef_get
               obtain ⟨hle3, hpos, hlt3, _, lk, hlk_mem, hlk_hop, hlk_left, hlk_since, hlk_sp, _, _, hlk_s0, hlk_spos⟩ :=
                 hl1.v6_lookups before hb_mem (hba.symm ▸ ha0) hbf (hbr.trans hinc)
               dsimp only [newRow]; rw [hsent_eq, hsp_eq, hmtu_eq]
               cases hsol : actions.solicit with
               | Nothing =>
                 have hinc_en : en.reach = .Incomplete := hinc
                 have hrst_f : restamp = false := by
                   simp [restamp, LinkEffect.apply6Restamp, hmv, hsol, hinc_en, LinkEffect.apply6IsReachable, LinkEffect.apply6Solicits]
                 have hsd_eq : since = before.since ∧ deadline = before.deadline := by
                   cases hstamp with
                   | stamp ht _ => rw [hrst_f] at ht; cases ht
                   | keep _ => exact ⟨rfl, rfl⟩
                 rw [hsd_eq.1, hsd_eq.2]
                 simp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, hmv, Bool.false_eq_true, ↓reduceIte]
                 exact ⟨hle3, hpos, hlt3, hnmc, lk, hlk_mem, hba ▸ hlk_hop, hlk_left, hlk_since, hlk_sp, hne1, hmtu1280,
                   hlk_s0, hlk_spos⟩
               | Multicast | Unicast =>
                 obtain ⟨hlt3', hpos'⟩ := hinc_bef before (hc1 ▸ hb_mem) hba hbf (hbr.trans hinc) (by rw [hsol]; simp)
                 simp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, ↓reduceIte]
                 exact ⟨hle3, (fun h0 => by cases h0), (fun _ => hlt3'), hnmc, lk, hlk_mem,
                   hba ▸ hlk_hop, hlk_left, (fun h0 => by cases h0), hlk_sp, hne1, hmtu1280,
                   (fun h0 => by rw [h0] at hpos'; cases hpos'), hlk_spos⟩⟩,
        hmed', hnow'.trans hs1_now⟩
    cases hrest with
    | absent _ | full _ _ _ => exact ⟨hs1, hs1_eth, hs1_now⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      obtain ⟨hs', hs'_eth, hs'_now, _⟩ := places_give_up_place_eth_preserves hs1 hs1_eth hgive
      exact ⟨hs', hs'_eth, hs'_now.trans hs1_now⟩
    | forget hfound hforg =>
      have hplt : pl.val < 8 := hfound.1
      obtain ⟨_, _, _, _, _⟩ := hfound.2
      obtain ⟨rows, row, hasRef, hidx, _⟩ := hfound.2
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨_, hget⟩ := places_slice_get_eq s1.nd.cache hidx
      obtain ⟨hs', hs'_eth, hs'_now⟩ := places_forget6_eth_preserves hs1 hs1_eth hplt hget hforg
      exact ⟨hs', hs'_eth, hs'_now.trans hs1_now⟩
    | fresh hmiss _ _ _ hpl => exact hplace_handle rfl (fun hc => by cases hc) (fun _ => hmiss) hpl
    | update hfound hpl =>
      have hplt : pl.val < 8 := by
        obtain ⟨hle, _, _⟩ := Top.places_nd_place_spec hsettle.place
        have : pl.val ≠ 8 := fun h8 => hfound (UScalar.eq_of_val_eq h8); omega
      exact hplace_handle rfl (fun _ => ⟨rfl, hplt⟩) (fun hc => by cases hc) hpl

theorem places_emit_rs_frame {s s' : PLink} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs Effect.Places.placesMem s now out = ok (s', out')) :
    s'.now = s.now ∧ s'.neighbour_hint = s.neighbour_hint ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧
    s'.arp_due = s.arp_due ∧ s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.cache = s.nd.cache ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem places_emit_dad_frame {s s' : PLink} {now : U64} {at_ : Usize} {out out' : Slice U8}
    (h : discovery.Link.emit_dad Effect.Places.placesMem s now at_ out = ok (s', out')) :
    s'.now = s.now ∧ s'.neighbour_hint = s.neighbour_hint ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧
    s'.arp_due = s.arp_due ∧ s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧
    s'.nd.own_len = s.nd.own_len ∧ s'.nd.cache = s.nd.cache ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    at_.val < 8 ∧
    ∃ tested dl i1, s.nd.own.val[at_.val]? = some tested ∧
      s'.nd.own.val = s.nd.own.val.set at_.val { tested with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never } := by
  unfold discovery.Link.emit_dad at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨dl, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, back⟩, ham, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok (_, back) at ham
  rw [LinkLayerState.array_as_mut_eq] at ham; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham
  obtain ⟨⟨tested, put⟩, him, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
  obtain ⟨hlt, hg, hback⟩ := places_slice_index_mut_set s.nd.own him
    { tested with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never }
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [s.nd.own.property] at hlt; exact hlt,
    tested, dl, i1, hg, hback⟩

theorem places_emit_ns_frame {s s' : PLink} {now : U64} {at_ : Usize} {out out' : Slice U8}
    (h : discovery.Link.emit_ns Effect.Places.placesMem s now at_ out = ok (s', out')) :
    s'.now = s.now ∧ s'.neighbour_hint = s.neighbour_hint ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧
    s'.arp_due = s.arp_due ∧ s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    at_.val < 8 ∧
    ∃ en dl, s.nd.cache.val[at_.val]? = some en ∧
      s'.nd.cache.val = s.nd.cache.val.set at_.val
        ({ en with since := now, deadline := dl, sent := core.num.U8.saturating_add en.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At now } : nd.Neighbour6) ∧
      (en.entry.reach = .Incomplete → dl.val = min (now.val + s.nd.retrans_ms.val) (U64.max - 1)) := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨sl0, hsl0, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl0 at hsl0
  rw [LinkLayerState.array_as_ref_eq] at hsl0; obtain rfl := Library.ok_inj hsl0
  obtain ⟨n0, hn0, h⟩ := Library.bind_ok_inv h; obtain ⟨_, hget0⟩ := places_slice_get_eq s.nd.cache hn0
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨e0, _, _⟩, he0, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have he0_eq : e0 = n0.entry := by
    cases hwn0 : n0.want_ns <;> rw [hwn0] at he0
    · exact (Library.ok_triple_inj he0).1.symm
    · obtain ⟨_, _, he0⟩ := Library.bind_ok_inv he0; obtain ⟨_, _, he0⟩ := Library.bind_ok_inv he0
      exact (Library.ok_triple_inj he0).1.symm
    · exact (Library.ok_triple_inj he0).1.symm
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, dl⟩, hdl, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, back⟩, hasMut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok (_, back) at hasMut
  rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
  obtain ⟨⟨en, put⟩, him, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  simp only [lift, Std.bind_ok] at h
  let en' : nd.Neighbour6 := { en with since := now, deadline := dl, sent := core.num.U8.saturating_add en.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At now }
  obtain ⟨hlt, hget1, hback⟩ := places_slice_index_mut_set s.nd.cache him en'
  have hn0_eq : n0 = en := Option.some.inj (hget0.symm.trans hget1)
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [s.nd.cache.property] at hlt; exact hlt,
    en, dl, hget1, hback, fun hinc => ?_⟩
  rw [he0_eq, hn0_eq, hinc] at hdl; simp only [lift, Std.bind_ok] at hdl
  obtain ⟨d1, hd1, hact⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hact
  exact Top.places_active_at_sat_add_val hd1

/-! ## 4. Shared `dad_timer`, `neighbour_timer`, and `timers_loop0`/`timers_loop1` combinators -/

/-- Decomposes `discovery::Link::dad_timer` on `RouterLink` into either a no-op
(non-unique verdict) or promoting row `at_` to `.Assigned` (`U64.MAX`) followed by `owe_up`. -/
theorem places_dad_timer_run {s s' : PLink} {now : U64} {at_ : Usize}
    (hrun : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s') :
    ∃ o : nd.Own, at_.val < 8 ∧ s.nd.own.val[at_.val]? = some o ∧
      ((s' = s ∧ ∃ ver ≠ .Unique,
          nd.dad_done (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms o.last now o.dad = ok ver) ∨
        (nd.dad_done (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms o.last now o.dad = ok .Unique ∧
          ∃ (mid : PLink) (told : Bool),
            mid = { s with
              nd := { s.nd with own := mid.nd.own, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 },
              due := 0#u64 } ∧
            mid.nd.own.val = s.nd.own.val.set at_.val { o with state := .Assigned, deadline := core.num.U64.MAX } ∧
            Link.owe_up Effect.Places.placesMem mid (.Address (.Assigned o.address)) = ok (told, s'))) := by
  unfold discovery.Link.dad_timer at hrun
  obtain ⟨sl0, hsl0, hrun⟩ := Library.bind_ok_inv hrun
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl0 at hsl0
  rw [LinkLayerState.array_as_ref_eq] at hsl0; obtain rfl := Library.ok_inj hsl0
  obtain ⟨o0, ho0, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨hat8, hg0⟩ := places_slice_get_eq s.nd.own ho0
  have hat8' : at_.val < 8 := by rw [s.nd.own.property] at hat8; exact hat8
  simp only [lift, Std.bind_ok] at hrun
  obtain ⟨ver, hver, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨b0, hb0, hrun⟩ := Library.bind_ok_inv hrun
  cases ver with
  | Pending | Duplicate =>
    obtain rfl := Library.ok_inj hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨o0, hat8', hg0, Or.inl ⟨rfl, _, by simp, hver⟩⟩
  | Unique =>
    obtain rfl := Library.ok_inj hb0; simp only [↓reduceIte] at hrun
    obtain ⟨⟨_, back1⟩, ham1, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok (_, back1) at ham1
    rw [LinkLayerState.array_as_mut_eq] at ham1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham1
    obtain ⟨⟨oa1, put1⟩, him1, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨_, hga1, hback1⟩ := places_slice_index_mut_set s.nd.own him1 { oa1 with state := .Assigned }
    obtain rfl : oa1 = o0 := Option.some.inj (hga1.symm.trans hg0)
    let t_own := LinkLayerState.arrayMutBack s.nd.own (put1 { oa1 with state := .Assigned })
    obtain ⟨⟨_, back2⟩, ham2, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    change Array.Insts.CoreConvertAsMutSlice.as_mut t_own = ok (_, back2) at ham2
    rw [LinkLayerState.array_as_mut_eq] at ham2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham2
    obtain ⟨⟨oa2, put2⟩, him2, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨_, hga2, hback2⟩ := places_slice_index_mut_set t_own him2 { oa2 with deadline := core.num.U64.MAX }
    have hoa2 : oa2 = { oa1 with state := .Assigned } := by
      rw [hback1, List.getElem?_set_self hat8] at hga2; exact (Option.some.inj hga2).symm
    obtain ⟨⟨told, s1⟩, howe, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    refine ⟨oa1, hat8', hg0, Or.inr ⟨hver, _, told, rfl, ?_, howe⟩⟩
    rw [hback2, hback1, hoa2, List.set_set]

/-- Tuple returned by `discovery::Link::timers_loop0` on `RouterLink`. -/
abbrev PRow49 := LinkMarkFree.Row49 memory.RouterLink (Array U32 4#usize) (Array Neighbour 8#usize)
  (Array nd.Own 8#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
  (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)

/-- Tuple returned by `discovery::Link::timers_loop1` on `RouterLink`. -/
abbrev PRow := LinkMarkFree.Row memory.RouterLink (Array U32 4#usize) (Array Neighbour 8#usize)
  (Array nd.Own 8#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
  (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)

/-- Induction combinator for `discovery::Link::timers_loop0` on `RouterLink`. -/
theorem places_timers_loop0_keeps {P : Nat → PLink → Prop} {s : PLink} {now : U64} {res : PRow49}
    (hP : P 0 s)
    (hstep : ∀ (st : PLink) (at_ : Usize) (o : nd.Own),
      at_.val < st.nd.own_len.val → st.nd.own.val[at_.val]? = some o → P at_.val st →
      ((o.state = .Tentative → now.val < o.deadline.val) → P (at_.val + 1) st) ∧
      (∀ s1, o.state = .Tentative → o.deadline.val ≤ now.val →
        discovery.Link.dad_timer Effect.Places.placesMem st now at_ = ok s1 →
        s1.nd.own_len = st.nd.own_len ∧ P (at_.val + 1) s1))
    (hrun : discovery.Link.timers_loop0 Effect.Places.placesMem s now 0#usize = ok res) :
    P (LinkEffect.linkOfRow49 res).nd.own_len.val (LinkEffect.linkOfRow49 res) := by
  have hloop : ∀ (k : Nat) (st : PLink) (at_ : Usize),
      st.nd.own_len.val - at_.val = k → at_.val ≤ st.nd.own_len.val → P at_.val st →
      discovery.Link.timers_loop0 Effect.Places.placesMem st now at_ = ok res →
      P (LinkEffect.linkOfRow49 res).nd.own_len.val (LinkEffect.linkOfRow49 res) := by
    intro k; induction k with
    | zero =>
      intro st at_ _ _ hPa hr
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      have heq : at_.val = st.nd.own_len.val := by omega
      dsimp only [LinkEffect.linkOfRow49]
      exact heq ▸ hPa
    | succ k ih =>
      intro st at_ _ _ hPa hr
      have hlt : at_ < st.nd.own_len := by scalar_tac
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.own = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hoget⟩ := places_slice_get_eq st.nd.own ho
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      have hb_eq : b = true ↔ o.state = .Tentative := by
        cases hs : o.state <;> rw [hs] at hb <;> obtain rfl := Library.ok_inj hb <;> simp
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have ⟨hkeep, hdad⟩ := hstep st at_ o (by scalar_tac) hoget hPa
      by_cases hc : (b && decide (o.deadline ≤ now)) = true
      · rw [ite_eq_left hc] at hs1
        have ⟨hlen1, hP1⟩ := hdad s1 (hb_eq.mp (Bool.and_eq_true _ _ |>.mp hc).1)
          (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2) hs1
        exact ih s1 at1 (by rw [hlen1]; omega) (by rw [hlen1]; omega) (hat1v.symm ▸ hP1) hr
      · rw [ite_eq_right hc] at hs1; obtain rfl := Library.ok_inj hs1
        refine ih st at1 (by omega) (by omega) (hat1v.symm ▸ hkeep (fun ht => ?_)) hr
        have hbt : b = true := hb_eq.mpr ht
        rw [hbt, Bool.true_and, decide_eq_true_eq] at hc; scalar_tac
  exact hloop s.nd.own_len.val s 0#usize (by scalar_tac) (Nat.zero_le _) hP hrun

/-- Induction combinator for `discovery::Link::timers_loop1` on `RouterLink`. -/
theorem places_timers_loop1_keeps {P : Nat → PLink → Prop} {s : PLink} {now : U64} {res : PRow}
    (hP : P 0 s)
    (hstep : ∀ (st : PLink) (place : Usize) (row : nd.Neighbour6),
      place.val < 8 → st.nd.cache.val[place.val]? = some row → P place.val st →
      (row.address = 0#u128 → P (place.val + 1) st) ∧
      (∀ s2 s1, row.address ≠ 0#u128 →
        ((row.want_ns = .Nothing ∧ row.deadline.val ≤ now.val ∧
            discovery.Link.neighbour_timer Effect.Places.placesMem st now row = ok s2) ∨
         ((row.want_ns = .Nothing → now.val < row.deadline.val) ∧ s2 = st)) →
        discovery.Link.unsendable6 Effect.Places.placesMem s2 now place = ok s1 →
        P (place.val + 1) s1))
    (hrun : discovery.Link.timers_loop1 Effect.Places.placesMem s now 0#usize = ok res) :
    P 8 (LinkEffect.linkOfRow res) := by
  have hloop : ∀ (k : Nat) (st : PLink) (place : Usize),
      8 - place.val = k → place.val ≤ 8 → P place.val st →
      discovery.Link.timers_loop1 Effect.Places.placesMem st now place = ok res →
      P 8 (LinkEffect.linkOfRow res) := by
    intro k; induction k with
    | zero =>
      intro st place _ _ hPa hr
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      have hlr : LinkEffect.linkOfRow res = st := by rw [← Library.ok_inj hr]; cases st; rfl
      rw [hlr, show (8 : Nat) = place.val by omega]; exact hPa
    | succ k ih =>
      intro st place _ _ hPa hr
      have hlt8 : place < 8#usize := by scalar_tac
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_left hlt8] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq st.nd.cache hrow
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
      have hpl1v : pl1.val = place.val + 1 := by rw [Library.add_val hpl1]; rfl
      have ⟨hzero, hnz⟩ := hstep st place row (by scalar_tac) hget hPa
      by_cases hne0 : row.address ≠ 0#u128
      · rw [ite_eq_left (bne_iff_ne.mpr hne0)] at hs1
        obtain ⟨⟨s1w, b⟩, hsb, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
        have hsb_eq : s1w = row.want_ns ∧ (b = true ↔ row.want_ns = .Nothing) := by
          cases hw : row.want_ns <;> rw [hw] at hsb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;> simp
        obtain ⟨s2, hs2, huns⟩ := Library.bind_ok_inv hs1
        by_cases hc : (b && decide (row.deadline ≤ now)) = true
        · rw [ite_eq_left hc] at hs2
          rw [show ({ row with want_ns := s1w } : nd.Neighbour6) = row by rw [hsb_eq.1]] at hs2
          have hP1 := hnz s2 s1 hne0 (Or.inl ⟨hsb_eq.2.mp (Bool.and_eq_true _ _ |>.mp hc).1,
            of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2, hs2⟩) huns
          exact ih s1 pl1 (by omega) (by omega) (hpl1v.symm ▸ hP1) hr
        · rw [ite_eq_right hc] at hs2; obtain rfl := Library.ok_inj hs2
          have hnot : row.want_ns = .Nothing → now.val < row.deadline.val := fun hwn => by
            have hbt : b = true := hsb_eq.2.mpr hwn
            rw [hbt, Bool.true_and, decide_eq_true_eq] at hc; scalar_tac
          exact ih s1 pl1 (by omega) (by omega) (hpl1v.symm ▸ hnz st s1 hne0 (Or.inr ⟨hnot, rfl⟩) huns) hr
      · have h0 : row.address = 0#u128 := Classical.not_not.mp hne0
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
        obtain rfl := Library.ok_inj hs1
        exact ih st pl1 (by omega) (by omega) (hpl1v.symm ▸ hzero h0) hr
  exact hloop 8 s 0#usize rfl (by decide) hP hrun

/-- Exact outcome of `discovery::Link::neighbour_timer` on a known cache slot `place`. -/
inductive PlacesNeighbourTimerRun (s : PLink) (now : U64) (place : Usize) (row : nd.Neighbour6) : PLink → Prop
  | noop (hnot_inc : row.failed = false → row.entry.reach = .Incomplete → ¬ (row.since.val + s.nd.retrans_ms.val ≤ now.val)) :
      PlacesNeighbourTimerRun s now place row s
  | forget {s' : PLink} (hf : row.failed = true)
      (hfg : discovery.Link.forget6 Effect.Places.placesMem s place = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | reachable {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Reachable)
      (hel : row.since.val + s.nd.reachable_ms.val ≤ now.val)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        (some { row.entry with reach := .Stale }) nd.NO_ACTIONS .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | delay {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Delay)
      (hel : row.since.val + nd.DELAY_FIRST_PROBE_TIME_MS.val ≤ now.val)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        (some { row.entry with reach := .Probe }) { nd.NO_ACTIONS with solicit := .Unicast } .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | probeResend {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Probe)
      (hel : row.since.val + s.nd.retrans_ms.val ≤ now.val) (hbl : row.sent < nd.MAX_UNICAST_SOLICIT)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        (some row.entry) { nd.NO_ACTIONS with solicit := .Unicast } .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | probeDrop {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Probe)
      (hel : row.since.val + s.nd.retrans_ms.val ≤ now.val) (hsp : ¬ row.sent < nd.MAX_UNICAST_SOLICIT)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        none nd.NO_ACTIONS .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | incompleteResend {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Incomplete)
      (hel : row.since.val + s.nd.retrans_ms.val ≤ now.val) (hbl : row.sent < nd.MAX_MULTICAST_SOLICIT)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        (some row.entry) { nd.NO_ACTIONS with solicit := .Multicast } .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'
  | incompleteFail {s' : PLink} (hf : row.failed = false) (hrc : row.entry.reach = .Incomplete)
      (hel : row.since.val + s.nd.retrans_ms.val ≤ now.val) (hsp : ¬ row.sent < nd.MAX_MULTICAST_SOLICIT)
      (happ : discovery.Link.apply6 Effect.Places.placesMem s now row.address
        none { nd.NO_ACTIONS with queued := .Unreachable } .No = ok s') :
      PlacesNeighbourTimerRun s now place row s'

theorem places_neighbour_timer_run {s s' : PLink} {now : U64} {place : Usize} {row : nd.Neighbour6}
    (hx : Top.ExtraSettleInv s) (hpl : place.val < 8) (hget : s.nd.cache.val[place.val]? = some row)
    (hne0 : row.address ≠ 0#u128)
    (hrun : discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s') :
    PlacesNeighbourTimerRun s now place row s' := by
  unfold discovery.Link.neighbour_timer at hrun
  by_cases hf : row.failed = true
  · rw [ite_eq_left hf] at hrun
    obtain ⟨at_, hat, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hrun
    have hpeq := Top.places_nd_place_eq_of_nodup hx hpl hget hne0 hat
    rw [hpeq, ite_eq_left (show place < 8#usize by scalar_tac)] at hrun
    exact .forget hf hrun
  · rw [ite_eq_right hf] at hrun
    have hff : row.failed = false := Bool.eq_false_iff.mpr hf
    cases hrc : row.entry.reach with
    | Stale => simp only [hrc] at hrun; obtain rfl := Library.ok_inj hrun; exact .noop (fun _ h => by rw [hrc] at h; cases h)
    | Reachable =>
      simp only [hrc, LinkLayerState.elapsed_spec, Std.bind_ok] at hrun
      split at hrun
      · rename_i hel
        rw [LinkEffect.nud_step_reachable_timeout hrc, Std.bind_ok] at hrun
        exact .reachable hff hrc (of_decide_eq_true hel) hrun
      · obtain rfl := Library.ok_inj hrun; exact .noop (fun _ h => by rw [hrc] at h; cases h)
    | Delay =>
      simp only [hrc, LinkLayerState.elapsed_spec, Std.bind_ok] at hrun
      split at hrun
      · rename_i hel
        rw [LinkEffect.nud_step_delay_timeout hrc, Std.bind_ok] at hrun
        exact .delay hff hrc (of_decide_eq_true hel) hrun
      · obtain rfl := Library.ok_inj hrun; exact .noop (fun _ h => by rw [hrc] at h; cases h)
    | Probe =>
      simp only [hrc, LinkLayerState.elapsed_spec, Std.bind_ok] at hrun
      split at hrun
      · rename_i hel
        obtain ⟨⟨after, actions⟩, hnud, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
        cases (LinkEffect.nud_step_effect (some row.entry) (.RetransTimeout row.sent) (after, actions)).mp hnud with
        | retrans hrt =>
          cases (LinkEffect.retrans_timeout_effect row.entry row.sent (after, actions)).mp hrt with
          | probeResend _ hbl hsol =>
            rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
            exact .probeResend hff hrc (of_decide_eq_true hel) hbl hrun
          | probeUnreachable _ hsp => exact .probeDrop hff hrc (of_decide_eq_true hel) hsp hrun
          | incompleteResend h _ _ | incompleteUnreachable h _ => rw [hrc] at h; cases h
          | idle h => rcases h with h | h | h <;> rw [hrc] at h <;> cases h
      · obtain rfl := Library.ok_inj hrun; exact .noop (fun _ h => by rw [hrc] at h; cases h)
    | Incomplete =>
      simp only [hrc, LinkLayerState.elapsed_spec, Std.bind_ok] at hrun
      split at hrun
      · rename_i hel
        obtain ⟨⟨after, actions⟩, hnud, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
        cases (LinkEffect.nud_step_effect (some row.entry) (.RetransTimeout row.sent) (after, actions)).mp hnud with
        | retrans hrt =>
          cases (LinkEffect.retrans_timeout_effect row.entry row.sent (after, actions)).mp hrt with
          | incompleteResend _ hbl hsol =>
            rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
            exact .incompleteResend hff hrc (of_decide_eq_true hel) hbl hrun
          | incompleteUnreachable _ hsp => exact .incompleteFail hff hrc (of_decide_eq_true hel) hsp hrun
          | probeResend h _ _ | probeUnreachable h _ => rw [hrc] at h; cases h
          | idle h => rcases h with h | h | h <;> rw [hrc] at h <;> cases h
      · rename_i hnot
        obtain rfl := Library.ok_inj hrun
        exact .noop (fun _ _ hle => hnot (decide_eq_true hle))

end RouterProofs.Contained.Link
