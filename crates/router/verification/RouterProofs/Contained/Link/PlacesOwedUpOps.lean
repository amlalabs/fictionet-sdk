import RouterProofs.Contained.Link.PlacesNoSourceGuardTimers

/-! # `PlacesOwedUpInvWith` preservation across `apply6`, `timers`, and `fail_due_arp` -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `apply6`, `timers`, `fail_due_arp` -/

theorem noDueFailV6_iff {ms : Nat} {l : PLink} :
    NoDueFailV6 placesMem ms l ↔
      ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
        n.entry.reach = .Incomplete → n.want_ns = .Nothing → 3 ≤ n.sent.val →
        ms < n.deadline.val := by
  constructor
  · intro h n hn ha0 hf hinc hwn h3
    exact h l.nd.cache.to_slice (LinkLayerState.array_as_ref_eq l.nd.cache) n (by simpa [Array.val_to_slice] using hn) ha0 hf hinc hwn h3
  · intro h cache hcache n hn ha0 hf hinc hwn h3
    change Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache = ok cache at hcache
    rw [LinkLayerState.array_as_ref_eq] at hcache; obtain rfl := Library.ok_inj hcache
    exact h n (by simpa [Array.val_to_slice] using hn) ha0 hf hinc hwn h3

theorem placesOwedUpInv_apply6 {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hunreach : actions.queued = .Unreachable →
      (∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes address).val) ∧
        lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∧
      address ≠ 0#u128 ∧
      (core.num.U128.to_be_bytes address).val.getD 0 0#u8 ≠ 255#u8 ∧
      (∀ r ∈ s.nd.cache.val, r.address = address → r.failed = false → r.entry.reach = .Incomplete))
    (hnot_owed : ∀ en, after = some en → ∀ k < s.owed_up_len.val,
      s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.Unreachable address))
    (hno_live_loss : mode = .normal →
      (after = none → ∀ n ∈ s.nd.cache.val, n.address = address → n.failed = false → n.entry.reach ≠ .Incomplete →
        ∀ k < s.owed_up_len.val, s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.NoSource address)) ∧
      (∀ en, after = some en →
        (∀ pl, nd.Nd.place placesMem s.nd address = ok pl → pl = 8#usize →
          ∀ k < s.owed_up_len.val, ∀ a, s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.NoSource a)) ∧
        (en.reach = .Incomplete → ∀ n ∈ s.nd.cache.val, n.address = address → n.failed = false → n.entry.reach = .Incomplete)))
    (hrun : discovery.Link.apply6 placesMem s now address after actions confirmed = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s address actions.routers r1 →
      PlacesLinkStateRel p set v r1 ∧ r1.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v r1 ∧
      r1.owed_up = s.owed_up ∧ r1.owed_up_start = s.owed_up_start ∧ r1.owed_up_len = s.owed_up_len ∧ r1.nd.cache = s.nd.cache := by
    intro r1 hr
    cases hr with
    | keep => exact ⟨h, heth, hou, rfl, rfl, rfl, rfl⟩
    | remove _ hrem =>
      obtain ⟨_, hfr⟩ := places_remove_router_frame h.inv hrem
      obtain ⟨hr1, he1, _⟩ := places_remove_router_eth_preserves h heth hrem
      exact ⟨hr1, he1,
        placesOwedUpInv_of_fields hou (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩
  have hplace_ok : ∀ {s1 s2 : PLink} {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
      {en : nd.Entry} {before : nd.Neighbour6}
      {same : Bool} {since deadline : U64} {sent : U8} {spacedFrom : When},
      PlacesLinkInv s1 → PlacesOwedUpInvWith mode p v s1 →
      s1.owed_up = s.owed_up → s1.owed_up_start = s.owed_up_start → s1.owed_up_len = s.owed_up_len → s1.nd.cache = s.nd.cache →
      (fresh = true → mode = .normal → ∀ k < s.owed_up_len.val, ∀ a, s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.NoSource a)) →
      (fresh = false → before.address = address) →
      after = some en →
      LinkEffect.Apply6Place placesMem s1 now address en actions confirmed fresh slot sl before
        s2 same since deadline sent spacedFrom s' →
      PlacesOwedUpInvWith mode p v s' := by
    intro s1 s2 fresh slot sl en before same since deadline sent spacedFrom hi1 hou1 how1 host1 holen1 hc1 hfresh_ns hupd_addr haeq hpl
    have hev : PlacesOwedUpInvWith mode p v s2 := by
      cases hpl.evict with
      | keep _ => exact hou1
      | note _ _ hgive hnote =>
        have h1 := placesOwedUpInv_give_up_place hi1 hou1 hgive
        unfold discovery.Link.note_ns_evicted at hnote
        obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
        exact placesOwedUpInv_of_fields h1 rfl rfl rfl rfl rfl rfl rfl
    have hsr := hpl.slice
    change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
    rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
    obtain ⟨hslt', hget_bef⟩ := places_slice_get_eq s1.nd.cache hpl.row
    have hslt : slot.val < 8 := by rw [s1.nd.cache.property] at hslt'; exact hslt'
    have hcache2_eq : s2.nd.cache = s1.nd.cache := by
      cases hpl.evict with
      | keep _ => rfl
      | note _ _ hgive hnote =>
        unfold discovery.Link.note_ns_evicted at hnote
        obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
        cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
        | idle _ => rfl
        | resolving _ _ _ hqu => exact LinkEffect.queue_up_keeps_parts placesMem hqu .ndCache (by decide)
    obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
    change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s2.nd.cache.to_slice slot _ (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslt))
    obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
    have hcache'_val : s'.nd.cache.val = s2.nd.cache.val.set slot.val
        { address := address, entry := en, since := since, deadline := deadline, sent := sent, failed := false,
          want_ns := LinkEffect.apply6WantNs actions.solicit (LinkEffect.apply6Moved fresh before same) before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach fresh before
            (LinkEffect.apply6Restamp (LinkEffect.apply6Moved fresh before same) confirmed en.reach actions.solicit) } := by
      rw [hkfin.nd_cache]; dsimp only
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
        hwr'v, Slice.set_val_eq, Array.val_to_slice]
    intro k hk item hget
    rw [hkfin.owed_up, hkfin.owed_up_start] at hget; rw [hkfin.owed_up_len] at hk
    have h1 := hev k hk item hget
    cases item with
    | Unreachable4 addr =>
      obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
      exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [hkfin.ipv4_broadcasts, hkfin.broadcasts_len]; exact hbh,
        hmc, by rw [hkfin.neighbours]; exact hemp⟩
    | Unreachable addr =>
      obtain ⟨hlk, ha0, hmc, hf⟩ := h1
      have hne_addr : addr ≠ address := by
        intro heq; subst heq
        cases hpl.evict with
        | keep _ => exact hnot_owed en haeq k (holen1 ▸ hk) (by rw [← how1, ← host1]; exact hget)
        | note _ _ hgive hnote =>
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
          | idle _ => exact hnot_owed en haeq k (holen1 ▸ hk) (by rw [← how1, ← host1]; exact hget)
          | resolving _ _ hcap hqu =>
            have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s1))
            obtain ⟨_, hpush⟩ := places_queue_up_push_item hi1.owed_up_start_lt hcap32 hqu
            rcases hpush k hk (.Unreachable addr) hget with ⟨hk0, hg0⟩ | ⟨_, _, hcontra⟩
            · exact hnot_owed en haeq k (holen1 ▸ hk0) (by rw [← how1, ← host1]; exact hg0)
            · cases hcontra
      refine ⟨hlk, ha0, hmc, fun n hn hna => ?_⟩
      rw [hcache'_val] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact hf n hm hna
      · exact absurd hna.symm hne_addr
    | NoSource addr =>
      obtain ⟨hor, ha0, hmc⟩ := h1
      refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
      cases mode with
      | backed | snapshot _ => exact hr
      | normal =>
        obtain ⟨n, hn, hna, hnf, hnr⟩ := hr
        cases hfr : fresh with
        | true =>
          exfalso
          cases hpl.evict with
          | keep _ => exact hfresh_ns hfr rfl k (holen1 ▸ hk) addr (by rw [← how1, ← host1]; exact hget)
          | note _ _ hgive hnote =>
            unfold discovery.Link.note_ns_evicted at hnote
            obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
            cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
            | idle _ => exact hfresh_ns hfr rfl k (holen1 ▸ hk) addr (by rw [← how1, ← host1]; exact hget)
            | resolving _ _ hcap hqu =>
              have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s1))
              obtain ⟨_, hpush⟩ := places_queue_up_push_item hi1.owed_up_start_lt hcap32 hqu
              rcases hpush k hk (.NoSource addr) hget with ⟨hk0, hg0⟩ | ⟨_, _, hc0⟩
              · exact hfresh_ns hfr rfl k (holen1 ▸ hk0) addr (by rw [← how1, ← host1]; exact hg0)
              · cases hc0
        | false =>
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          by_cases hjs : j = slot.val
          · subst hjs
            have hgb2 : s2.nd.cache.val[slot.val]? = some before := by rw [hcache2_eq]; exact hget_bef
            have hbeq : (s2.nd.cache.val[slot.val]'hj) = before := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hgb2)
            have hadr_eq : address = addr := (hupd_addr hfr).symm.trans (hbeq ▸ hna)
            have hen_nr : en.reach ≠ .Incomplete := by
              intro hinc
              have := ((hno_live_loss rfl).2 en haeq).2 hinc before (hc1 ▸ List.mem_of_getElem? hget_bef) (hupd_addr hfr) (hbeq ▸ hnf)
              exact hnr (hbeq.symm ▸ this)
            exact ⟨_, by rw [hcache'_val]; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hslt)),
              hadr_eq, rfl, hen_nr⟩
          · exact ⟨s2.nd.cache.val[j]'hj, by rw [hcache'_val]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hjs), List.getElem?_eq_getElem hj]), hna, hnf, hnr⟩
    | Address _ | Parameters _ | GivenUp _ => trivial
  cases (LinkEffect.apply6_effect placesMem s now address after actions confirmed s').mp hrun with
  | unreachable hrt hu hfail =>
    obtain ⟨hr1, he1, hou1, _, _, _, hc1⟩ := hrouters hrt
    obtain ⟨hg1, hg2, hg3, hinc⟩ := hunreach hu
    exact placesOwedUpInv_fail_resolution6 hr1 he1 hou1 ⟨hg1, hg2, hg3⟩ (by rw [hc1]; exact hinc) hfail
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hr1, _, hou1, how1, host1, holen1, hc1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    cases hrest with
    | absent _ | full _ _ _ => exact hou1
    | evictRefused _ _ _ _ _ _ _ _ hgive => exact placesOwedUpInv_give_up_place hr1.inv hou1 hgive
    | forget hfound hforg =>
      refine placesOwedUpInv_forget6 hou1 hfound.1 (fun hnorm n hgn => ?_) hforg
      by_cases hnf : n.failed = true
      · exact Or.inl hnf
      · by_cases hinc : n.entry.reach = .Incomplete
        · exact Or.inr (Or.inl hinc)
        · right; right
          obtain ⟨_, hfd, _⟩ := Top.places_nd_place_spec hsettle.place
          obtain ⟨_, hmap⟩ := hfd hfound.1
          rw [hgn] at hmap; have hna : n.address = address := Option.some.inj hmap
          intro k hk hg
          rw [how1, host1] at hg; rw [holen1] at hk
          exact (hno_live_loss hnorm).1 rfl n (hc1 ▸ List.mem_of_getElem? hgn) hna (Bool.eq_false_iff.mpr hnf) hinc k hk (hna ▸ hg)
    | fresh hpl8 _ _ _ hpl =>
      have hpl_s : nd.Nd.place placesMem s.nd address = ok pl := by
        unfold nd.Nd.place at *; rw [← hc1]; exact hsettle.place
      exact hplace_ok hr1.inv hou1 how1 host1 holen1 hc1
        (fun _ hnorm => ((hno_live_loss hnorm).2 _ rfl).1 pl hpl_s hpl8) (fun hf => by cases hf) rfl hpl
    | update hpl_ne hpl =>
      have hpl_lt : pl.val < 8 := by
        have := (Top.places_nd_place_spec hsettle.place).1
        have : pl.val ≠ 8 := fun h8 => hpl_ne (UScalar.eq_of_val_eq h8); omega
      exact hplace_ok hr1.inv hou1 how1 host1 holen1 hc1 (fun hf => by cases hf) (fun _ => by
        have hsr := hpl.slice; change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok _ at hsr
        rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
        obtain ⟨_, hgb⟩ := places_slice_get_eq s1.nd.cache hpl.row
        obtain ⟨_, hmap⟩ := (Top.places_nd_place_spec hsettle.place).2.1 hpl_lt
        rw [hgb] at hmap; exact Option.some.inj hmap) rfl hpl

theorem placesOwedUpInv_timers {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hguard : mode = .normal → NoDueForgetNoSource v.ms s ∧ now.val = min v.ms (U64.max - 1)) (hnow : now.val ≤ v.ms)
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨h0, h0_eth, hou0, hg0⟩ :=
    places_timers_loop0_keeps
      (P := fun k st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v st ∧
        (mode = .normal → NoDueForgetNoSource v.ms st ∧ now.val = min v.ms (U64.max - 1) ∧
          ∀ j < k, ∀ o, st.nd.own.val[j]? = some o → o.state = .Tentative →
            min v.ms (U64.max - 1) < o.deadline.val ∨ o.dad.sent.val ≠ 1 ∨
            min v.ms (U64.max - 1) < o.last.val + st.nd.retrans_ms.val))
      ⟨h, heth, hou, fun hnorm => ⟨(hguard hnorm).1, (hguard hnorm).2, fun _ hj => by omega⟩⟩
      (fun st at_ o hlt hoget ⟨hst, he, hou0, hg0⟩ =>
        ⟨fun hnot => ⟨hst, he, hou0, fun hnorm => ⟨(hg0 hnorm).1, (hg0 hnorm).2.1, fun j hj o' hg' hst' => by
          by_cases hja : j = at_.val
          · subst hja; rw [hoget] at hg'; obtain rfl := Option.some.inj hg'
            have hne_now := (hg0 hnorm).2.1; have := hnot hst'; left; omega
          · exact (hg0 hnorm).2.2 j (by omega) o' hg' hst'⟩⟩,
         fun s1 host hdl_le hs1 => by
          have hdt1 : core.convert.num.FromU32U8.from st.nd.dad_transmits = 1#u32 := by
            rw [hst.extra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
          obtain ⟨hs1_rel, hs1_eth, _⟩ := places_dad_timer_eth_preserves hst he hlt
            (fun o' hg => by rw [hoget] at hg; obtain rfl := Option.some.inj hg; exact host) hs1 hnow
          have hlen1 := (Top.places_dad_timer_inv hst.inv hs1).2.2
          obtain ⟨o0, hat8, hg0_o, hdad_res⟩ := places_dad_timer_run hs1
          have ho0 : o0 = o := Option.some.inj (hg0_o.symm.trans hoget); subst o0
          obtain ⟨v0, hv0, hv0_iff⟩ := LinkNdHostRfc.dad_done_once st.nd.retrans_ms o.last now o.dad
          rcases hdad_res with ⟨hseq, ver, hne_u, hver⟩ | ⟨hver, mid, _, hmid, hown_mid, howe⟩
          · subst s1; rw [hdt1] at hver
            have hveq : ver = v0 := Library.ok_inj (hver.symm.trans hv0)
            have hnot_u : ¬ (o.dad.sent.val = 1 ∧ o.last.val + st.nd.retrans_ms.val ≤ now.val) :=
              fun hsat => hne_u (hveq.trans (hv0_iff.mpr hsat))
            refine ⟨hlen1, hs1_rel, hs1_eth, hou0, fun hnorm => ⟨(hg0 hnorm).1, (hg0 hnorm).2.1, fun j hj o' hg' hst' => ?_⟩⟩
            by_cases hja : j = at_.val
            · subst hja; rw [hoget] at hg'; obtain rfl := Option.some.inj hg'
              have hne_now := (hg0 hnorm).2.1
              by_cases hs1' : o.dad.sent.val = 1
              · right; right; omega
              · right; left; exact hs1'
            · exact (hg0 hnorm).2.2 j (by omega) o' hg' hst'
          · rw [hdt1] at hver
            have hveq : v0 = .Unique := Library.ok_inj (hv0.symm.trans hver)
            obtain ⟨hsent1, hwait_le⟩ := hv0_iff.mp hveq
            have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
            have hown_val : s1.nd.own.val = st.nd.own.val.set at_.val { o with state := .Assigned, deadline := core.num.U64.MAX } := by
              rw [hkq.nd_own, hown_mid]
            refine ⟨hlen1, hs1_rel, hs1_eth,
              (places_owe_up_non_unreach_preserves (Top.placesLinkInv_copy (s' := mid) hst.inv
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]))
                trivial howe).2 (placesOwedUpInv_of_fields hou0 (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])),
              fun hnorm => ⟨fun k' hk' addr' hg' => False.elim ?_, (hg0 hnorm).2.1, fun j hj o' hg' hst' => ?_⟩⟩
            · have hne_now := (hg0 hnorm).2.1
              cases (LinkEffect.owe_up_effect placesMem mid _ _ s1).mp howe with
              | full _ =>
                rw [show s1.owed_up_len = st.owed_up_len by rw [hmid]] at hk'
                rw [show s1.owed_up = st.owed_up by rw [hmid], show s1.owed_up_start = st.owed_up_start by rw [hmid]] at hg'
                have hdad := ((hg0 hnorm).1 k' hk' addr' hg').2.2.1 at_.val hlt o hoget host
                rcases hdad with h1 | h2 | h3 <;> omega
              | @queued cap place len _ _ _ hroom hcap hnext hread hwrite hcnt =>
                have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq mid))
                subst hcap32
                have h16 : mid.upward_notices = 16#usize := by rw [show mid.upward_notices = st.upward_notices by rw [hmid]]; exact hst.inv.upward_notices_eq
                have hlt32 : mid.owed_up_len.val < 32 := by
                  have hlt_u : mid.owed_up_len.val < mid.upward_notices.val := hroom
                  rw [h16] at hlt_u; exact Nat.lt_trans hlt_u (by decide)
                obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec mid.owed_up_start mid.owed_up_len 32#usize (by rw [hmid]; exact hst.inv.owed_up_start_lt) hlt32
                have hpm : place.val = (mid.owed_up_start.val + mid.owed_up_len.val) % 32 := by rw [Library.ok_inj (hnext.symm.trans hp0), hp0v]; rfl
                have hplt : place.val < 32 := by omega
                have hring_val := places_array_update_val mid.owed_up hplt hread hwrite
                dsimp only at hk' hg'; rw [hring_val] at hg'
                by_cases hke : k' = mid.owed_up_len.val
                · subst hke; rw [← hpm, List.getElem?_set_self (by rw [mid.owed_up.property]; exact hplt)] at hg'
                  cases Option.some.inj hg'
                · have hne : (mid.owed_up_start.val + k') % 32 ≠ place.val := by rw [hpm]; have : len.val = mid.owed_up_len.val + 1 := hcnt; omega
                  rw [List.getElem?_set_ne hne.symm] at hg'
                  have hk_st : k' < st.owed_up_len.val := by rw [← show mid.owed_up_len = st.owed_up_len by rw [hmid]]; have : len.val = mid.owed_up_len.val + 1 := hcnt; omega
                  rw [show mid.owed_up = st.owed_up by rw [hmid], show mid.owed_up_start = st.owed_up_start by rw [hmid]] at hg'
                  have hdad := ((hg0 hnorm).1 k' hk_st addr' hg').2.2.1 at_.val hlt o hoget host
                  rcases hdad with h1 | h2 | h3 <;> omega
            · rw [hown_val] at hg'
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)] at hg'
                obtain rfl := Option.some.inj hg'; cases hst'
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
                rw [hkq.nd_retrans_ms, show mid.nd.retrans_ms = st.nd.retrans_ms by rw [hmid]]
                exact (hg0 hnorm).2.2 j (by omega) o' hg' hst'⟩) hl0
  obtain ⟨h1, _, hou1, _⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v st ∧
        (mode = .normal → NoDueForgetNoSource v.ms st ∧
          ∀ j < st.nd.own_len.val, ∀ o, st.nd.own.val[j]? = some o → o.state = .Tentative →
            min v.ms (U64.max - 1) < o.deadline.val ∨ o.dad.sent.val ≠ 1 ∨
            min v.ms (U64.max - 1) < o.last.val + st.nd.retrans_ms.val))
      ⟨h0, h0_eth, hou0, fun hnorm => ⟨(hg0 hnorm).1, (hg0 hnorm).2.2⟩⟩
      (fun st place row hlt8 hget ⟨hst, he, hou0, hg0⟩ =>
        ⟨fun _ => ⟨hst, he, hou0, hg0⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v s2 ∧
              (mode = .normal → NoDueForgetNoSource v.ms s2 ∧
                ∀ j < s2.nd.own_len.val, ∀ o, s2.nd.own.val[j]? = some o → o.state = .Tentative →
                  min v.ms (U64.max - 1) < o.deadline.val ∨ o.dad.sent.val ≠ 1 ∨
                  min v.ms (U64.max - 1) < o.last.val + s2.nd.retrans_ms.val) := by
            rcases hstep with ⟨hwn, hdl_le, hs2⟩ | ⟨_, rfl⟩
            · obtain ⟨hs2_rel, hs2_eth, _⟩ := places_neighbour_timer_eth_preserves hst he hlt8 hget hne0 hwn hs2
              have hpl_ne8 : ∀ pl, nd.Nd.place placesMem st.nd row.address = ok pl → pl ≠ 8#usize := fun pl hpl => by
                rw [Top.places_nd_place_eq_of_nodup hst.extra hlt8 hget hne0 hpl]
                intro h8; have := congrArg UScalar.val h8; change place.val = 8 at this; omega
              have hnot_owed : row.failed = false → ∀ k' < st.owed_up_len.val,
                  st.owed_up.val[(st.owed_up_start.val + k') % 32]? ≠ some (.Unreachable row.address) := fun hff k' hk' hg' => by
                have hft := (hou0 k' hk' (.Unreachable row.address) hg').2.2.2 row (List.mem_of_getElem? hget) rfl
                rw [hff] at hft; cases hft
              have hrow_eq_of_mem : ∀ r ∈ st.nd.cache.val, r.address = row.address → r = row := fun r hr hra => by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
                have hj8 : j < 8 := by rw [st.nd.cache.property] at hj; exact hj
                by_cases hjp : j = place.val
                · subst hjp; exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
                · exact absurd hra (hst.extra.cache_nodup j place.val hj8 hlt8 hjp _ row (List.getElem?_eq_getElem hj) hget (hra.symm ▸ hne0))
              refine ⟨hs2_rel, hs2_eth, ?_⟩
              cases places_neighbour_timer_run hst.extra hlt8 hget hne0 hs2 with
              | noop _ => exact ⟨hou0, hg0⟩
              | forget hf hfg =>
                obtain ⟨hfrF, _⟩ := places_forget6_cache_frame hlt8 hfg
                exact ⟨placesOwedUpInv_forget6 hou0 hlt8 (fun _ n hgn => by rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact Or.inl hf) hfg,
                  fun hnorm => ⟨places_noDueForgetNoSource_forget6 (hg0 hnorm).1 hlt8 hfg, by
                    rw [show s2.nd.own = st.nd.own by rw [hfrF], show s2.nd.own_len = st.nd.own_len by rw [hfrF],
                      show s2.nd.retrans_ms = st.nd.retrans_ms by rw [hfrF]]; exact (hg0 hnorm).2⟩⟩
              | reachable hff _ _ happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                exact ⟨placesOwedUpInv_apply6 hst he hou0 (fun hc => by simp [LinkEffect.no_actions_eq] at hc) (fun _ _ => hnot_owed hff)
                    (fun _ => ⟨fun hc => (by cases hc), fun _ hae => ⟨fun pl hpl h8 => absurd h8 (hpl_ne8 pl hpl),
                      fun hinc => by obtain rfl := Option.some.inj hae; cases hinc⟩⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1
                    (fun _ hae _ _ => by obtain rfl := Option.some.inj hae; simp [LinkEffect.no_actions_eq]) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
              | delay hff hrc _ happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                exact ⟨placesOwedUpInv_apply6 hst he hou0 (fun hc => by simp [LinkEffect.no_actions_eq] at hc) (fun _ _ => hnot_owed hff)
                    (fun _ => ⟨fun hc => (by cases hc), fun _ hae => ⟨fun pl hpl h8 => absurd h8 (hpl_ne8 pl hpl),
                      fun hinc => by obtain rfl := Option.some.inj hae; cases hinc⟩⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1
                    (fun _ _ _ ⟨k0, hk0, hg_0⟩ => by
                      have hlt_dl := (((hg0 hnorm).1 k0 hk0 row.address hg_0).2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.2 hrc; omega) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
              | probeResend hff hrc _ _ happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                exact ⟨placesOwedUpInv_apply6 hst he hou0 (fun hc => by simp [LinkEffect.no_actions_eq] at hc) (fun _ _ => hnot_owed hff)
                    (fun hnorm => ⟨fun _ _ _ _ _ _ k' hk' hg' =>
                        absurd hrc (((hg0 hnorm).1 k' hk' row.address hg').2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.1,
                      fun _ hae => ⟨fun pl hpl h8 => absurd h8 (hpl_ne8 pl hpl), fun hinc => by
                        obtain rfl := Option.some.inj hae; rw [hrc] at hinc; cases hinc⟩⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1
                    (fun _ _ _ ⟨k0, hk0, hg_0⟩ =>
                      absurd hrc (((hg0 hnorm).1 k0 hk0 row.address hg_0).2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.1) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
              | probeDrop hff hrc _ _ happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                exact ⟨placesOwedUpInv_apply6 hst he hou0 (fun hc => by simp [LinkEffect.no_actions_eq] at hc) (fun _ _ => hnot_owed hff)
                    (fun hnorm => ⟨fun _ _ _ _ _ _ k' hk' hg' =>
                        absurd hrc (((hg0 hnorm).1 k' hk' row.address hg').2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.1,
                      fun _ hae => by cases hae⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1
                    (fun _ _ _ ⟨k0, hk0, hg_0⟩ =>
                      absurd hrc (((hg0 hnorm).1 k0 hk0 row.address hg_0).2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.1) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
              | incompleteResend hff hrc _ _ happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                exact ⟨placesOwedUpInv_apply6 hst he hou0 (fun hc => by simp [LinkEffect.no_actions_eq] at hc) (fun _ _ => hnot_owed hff)
                    (fun _ => ⟨fun _ r hr hra _ hnr => absurd (hrow_eq_of_mem r hr hra ▸ hrc) hnr,
                      fun _ _ => ⟨fun pl hpl h8 => absurd h8 (hpl_ne8 pl hpl),
                        fun _ r hr hra _ => hrow_eq_of_mem r hr hra ▸ hrc⟩⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1
                    (fun _ hae hnr _ => by obtain rfl := Option.some.inj hae; exact absurd hrc hnr) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
              | incompleteFail hff hrc _ hsp happ =>
                obtain ⟨ho1, ho2, ho3⟩ := places_apply6_own_ret_eq hst.inv happ
                have hge3' : 3 ≤ row.sent.val := by
                  have : ¬ (row.sent.val < nd.MAX_MULTICAST_SOLICIT.val) := hsp
                  simp [LinkEffect.max_multicast_solicit_eq] at this; omega
                obtain ⟨hsle3, _, _, hmc, lk, hlk_mem, hlk_hop, hlk_left, hlk_since, _, _, _⟩ :=
                  (hst.lookup_inv he).v6_lookups row (List.mem_of_getElem? hget) hne0 hff hrc
                obtain ⟨hs_eq, hdl_eq⟩ := hlk_since hwn
                exact ⟨placesOwedUpInv_apply6 hst he hou0
                    (fun _ => ⟨⟨lk, hlk_mem, hlk_hop, by omega, by omega⟩, hne0, hmc, fun r hr hra _ => hrow_eq_of_mem r hr hra ▸ hrc⟩)
                    (fun _ _ => hnot_owed hff)
                    (fun _ => ⟨fun _ r hr hra _ hnr => absurd (hrow_eq_of_mem r hr hra ▸ hrc) hnr,
                      fun _ _ => ⟨fun pl hpl h8 => absurd h8 (hpl_ne8 pl hpl),
                        fun _ r hr hra _ => hrow_eq_of_mem r hr hra ▸ hrc⟩⟩) happ,
                  fun hnorm => ⟨places_noDueForgetNoSource_apply6 hst.inv (hg0 hnorm).1 (fun _ hae _ _ => by cases hae) happ,
                    by rw [ho1, ho2, ho3]; exact (hg0 hnorm).2⟩⟩
            · exact ⟨hst, he, hou0, hg0⟩
          have h2_nz : ∀ r, s2.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128 := by
            rcases hstep with ⟨_, _, hs2⟩ | ⟨_, rfl⟩
            · exact places_neighbour_timer_want_ns_nonzero hst.extra hlt8 hget hne0 hs2
            · intro r hr _; rw [hget] at hr; obtain rfl := Option.some.inj hr; exact hne0
          obtain ⟨hs3_rel, hs3_eth, _⟩ := places_unsendable6_eth_preserves h2.1 h2.2.1 hlt8 huns
          refine ⟨hs3_rel, hs3_eth, ?_⟩
          obtain ⟨row2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ _ => exact ⟨h2.2.2.1, h2.2.2.2⟩
          | @ends sG _ huns_cond hns hforg =>
            have hne0_2 : row2.address ≠ 0#u128 := h2_nz row2 hget2 huns_cond.wants
            cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hns with
            | idle _ =>
              obtain ⟨hfrF, _⟩ := places_forget6_cache_frame hlt8 hforg
              refine ⟨placesOwedUpInv_forget6 h2.2.2.1 hlt8 (fun hnorm n hgn => ?_) hforg,
                fun hnorm => ⟨places_noDueForgetNoSource_forget6 (h2.2.2.2 hnorm).1 hlt8 hforg, by
                  rw [show s1.nd.own = s2.nd.own by rw [hfrF], show s1.nd.own_len = s2.nd.own_len by rw [hfrF],
                    show s1.nd.retrans_ms = s2.nd.retrans_ms by rw [hfrF]]; exact (h2.2.2.2 hnorm).2⟩⟩
              rw [hget2] at hgn; obtain rfl := Option.some.inj hgn
              by_cases hnf : row2.failed = true
              · exact Or.inl hnf
              · by_cases hinc : row2.entry.reach = .Incomplete
                · exact Or.inr (Or.inl hinc)
                · right; right; intro k' hk' hg'
                  have hwn0 := (((h2.2.2.2 hnorm).1 k' hk' row2.address hg').2.2.2 row2 (List.mem_of_getElem? hget2) rfl (Bool.eq_false_iff.mpr hnf) hinc).1
                  exact huns_cond.wants hwn0
            | resolving hinc_2 hff_2 hcap hqu =>
              obtain ⟨_, _, _, hmc2, lk2, hlk2_mem, hlk2_hop, _⟩ :=
                (h2.1.lookup_inv h2.2.1).v6_lookups row2 (List.mem_of_getElem? hget2) hne0_2 hff_2 hinc_2
              have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s2))
              rw [hcap32] at hqu
              have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
              obtain ⟨hstG, hpushG⟩ := places_queue_up_push_item h2.1.inv.owed_up_start_lt rfl hqu
              obtain ⟨hfrF, hcacheF⟩ := places_forget6_cache_frame hlt8 hforg
              have hown_eq : s1.nd.own = s2.nd.own := (show s1.nd.own = sG.nd.own by rw [hfrF]).trans hkq.nd_own
              have hownl_eq : s1.nd.own_len = s2.nd.own_len := (show s1.nd.own_len = sG.nd.own_len by rw [hfrF]).trans hkq.nd_own_len
              have hret_eq : s1.nd.retrans_ms = s2.nd.retrans_ms := (show s1.nd.retrans_ms = sG.nd.retrans_ms by rw [hfrF]).trans hkq.nd_retrans_ms
              refine ⟨fun k' hk' item hget' => ?_, fun hnorm => ⟨fun k' hk' addr' hg' => ?_, by rw [hown_eq, hownl_eq, hret_eq]; exact (h2.2.2.2 hnorm).2⟩⟩
              · rw [show s1.owed_up = sG.owed_up by rw [hfrF], show s1.owed_up_start = sG.owed_up_start by rw [hfrF]] at hget'
                rw [show s1.owed_up_len = sG.owed_up_len by rw [hfrF]] at hk'
                rcases hpushG k' hk' item hget' with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
                · have h0 := h2.2.2.1 k' hk0 item hg0
                  cases item with
                  | Unreachable4 addr =>
                    obtain ⟨hlk0, hbh0, hmc0, hemp0⟩ := h0
                    exact ⟨hlk0, (places_broadcast_hop4_of_fields
                      ((show s1.ipv4_broadcasts = sG.ipv4_broadcasts by rw [hfrF]).trans hkq.ipv4_broadcasts)
                      ((show s1.broadcasts_len = sG.broadcasts_len by rw [hfrF]).trans hkq.broadcasts_len)).trans hbh0,
                      hmc0, by rw [show s1.neighbours = sG.neighbours by rw [hfrF], hkq.neighbours]; exact hemp0⟩
                  | Unreachable addr =>
                    obtain ⟨hlk0, ha0, hmc0, hf0⟩ := h0
                    refine ⟨hlk0, ha0, hmc0, fun n hn hna => ?_⟩
                    rw [hcacheF, hkq.nd_cache] at hn
                    rcases List.mem_or_eq_of_mem_set hn with hm | rfl
                    · exact hf0 n hm hna
                    · exact absurd (by simp [LinkEffect.no_neighbour6_eq] at hna; exact hna.symm) ha0
                  | NoSource addr =>
                    obtain ⟨hor0, ha0, hmc0⟩ := h0
                    refine ⟨hor0.elim Or.inl (fun hr0 => Or.inr ?_), ha0, hmc0⟩
                    cases mode with
                    | backed | snapshot _ => exact hr0
                    | normal =>
                      obtain ⟨n, hn, hna, hnf, hnr⟩ := hr0
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                      by_cases hjp : j = place.val
                      · subst hjp
                        have hreq : (s2.nd.cache.val[place.val]'hj) = row2 := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget2)
                        exact absurd (hreq ▸ hinc_2) hnr
                      · exact ⟨s2.nd.cache.val[j]'hj, by rw [hcacheF, hkq.nd_cache]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hjp), List.getElem?_eq_getElem hj]), hna, hnf, hnr⟩
                  | Address _ | Parameters _ | GivenUp _ => trivial
                · exact ⟨Or.inl fun _ => ⟨lk2, hlk2_mem, hlk2_hop⟩, hne0_2, hmc2⟩
              · rw [show s1.owed_up = sG.owed_up by rw [hfrF], show s1.owed_up_start = sG.owed_up_start by rw [hfrF]] at hg'
                rw [show s1.owed_up_len = sG.owed_up_len by rw [hfrF]] at hk'
                rcases hpushG k' hk' (.NoSource addr') hg' with ⟨hk0, hg0⟩ | ⟨_, _, hnew⟩
                · obtain ⟨ha0, hasrc, hdad, hc⟩ := (h2.2.2.2 hnorm).1 k' hk0 addr' hg0
                  refine ⟨ha0, (assigned_source_eq_of_own hown_eq hownl_eq).trans hasrc,
                    by rw [hown_eq, hownl_eq, hret_eq]; exact hdad,
                    fun n hn hna hnf hnr => ?_⟩
                  rw [hcacheF, hkq.nd_cache] at hn
                  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
                  · exact hc n hm hna hnf hnr
                  · simp [LinkEffect.no_neighbour6_eq] at hnr
                · obtain rfl := OwedUp.NoSource.inj hnew
                  refine ⟨hne0_2, (assigned_source_eq_of_own hown_eq hownl_eq).trans huns_cond.source,
                    by rw [hown_eq, hownl_eq, hret_eq]; exact (h2.2.2.2 hnorm).2,
                    fun n hn hna _ _ => ?_⟩
                  obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
                  have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
                  have hgj : (s2.nd.cache.val.set place.val nd.NO_NEIGHBOUR6)[j]? = some n := by
                    rw [← hkq.nd_cache, ← hcacheF, ← hnj]; exact List.getElem?_eq_getElem hj
                  by_cases hjp : j = place.val
                  · rw [hjp, List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hlt8)] at hgj
                    obtain rfl := Option.some.inj hgj
                    exact absurd (by simp [LinkEffect.no_neighbour6_eq] at hna; exact hna.symm) hne0_2
                  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hgj
                    exact absurd hna (h2.1.extra.cache_nodup j place.val hj8 hlt8 hjp n row2 hgj hget2 (hna.symm ▸ hne0_2))⟩) hl1
  have h2_eq : LinkEffect.linkOfRow routers = LinkEffect.linkOfRow cache :=
    places_timers_loop2_eq_self h1.inv hl2
  rw [h2_eq]; exact placesOwedUpInv_of_fields hou1 rfl rfl rfl rfl rfl rfl rfl

theorem placesOwedUpInv_fail_due_arp {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hnow : now = s.now)
    (hrun : Link.fail_due_arp placesMem s now = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  subst hnow
  have hl := h.lookup_inv heth
  have hms : s.now.val ≤ v.ms := (h.asked_inv heth).now_le_ms
  have hloop : ∀ (k : Nat) (st st' : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      st.owed_up_start.val < 32 → st.ipv4_broadcasts = s.ipv4_broadcasts →
      st.broadcasts_len = s.broadcasts_len → st.nd.cache = s.nd.cache →
      (∀ j < 8, ∀ r, st.neighbours.val[j]? = some r → r.kept ≠ .Empty → s.neighbours.val[j]? = some r) →
      PlacesOwedUpInvWith mode p v st →
      Link.fail_due_arp_loop placesMem st s.now at_ = ok st' →
      PlacesOwedUpInvWith mode p v st' := by
    intro k; induction k with
    | zero =>
      intro st st' at_ _ _ _ _ _ _ _ hou0 hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr; exact hou0
    | succ k ih =>
      intro st st' at_ _ _ hst32 hbc hbcl hc hsub hou0 hr
      have hlt : at_ < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left hlt] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hnget⟩ := places_slice_get_eq st.neighbours hrow
      obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨next, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have h1 : next.owed_up_start.val < 32 ∧ next.ipv4_broadcasts = s.ipv4_broadcasts ∧
          next.broadcasts_len = s.broadcasts_len ∧ next.nd.cache = s.nd.cache ∧
          (∀ j < 8, ∀ r, next.neighbours.val[j]? = some r → r.kept ≠ .Empty → s.neighbours.val[j]? = some r) ∧
          PlacesOwedUpInvWith mode p v next := by
        by_cases hpend : LinkEffect.isPending row.kept
        · rw [ite_eq_left hpend] at hstep
          by_cases h3 : row.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            by_cases hsp : LinkEffect.spacedNow row.asked s.now = true
            · rw [ite_eq_left hsp] at hstep
              by_cases hover : s.now ≥ row.failed.until
              · rw [ite_eq_left hover] at hstep
                obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                cases went with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep
                  cases (LinkEffect.queue_up_effect placesMem st _ 32#usize false queued).mp hqu with
                  | full => exact ⟨hst32, hbc, hbcl, hc, hsub, hou0⟩
                | true =>
                  simp only [↓reduceIte] at hstep
                  have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                  obtain ⟨hst_q, hpush⟩ := places_queue_up_push_item hst32 rfl hqu
                  obtain ⟨⟨_, back⟩, hmut, hstep⟩ := Library.bind_ok_inv hstep
                  change Array.Insts.CoreConvertAsMutSlice.as_mut queued.neighbours = ok (_, back) at hmut
                  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨r1, put⟩, himut, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨hold, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨emp, hemp, hstep⟩ := Library.bind_ok_inv hstep
                  rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                  obtain rfl := Library.ok_inj hstep
                  let empRow := LinkEffect.emptiedRow { r1 with failed := { address := r1.address, «until» := hold } }
                  obtain ⟨_, hget_q, hback⟩ := places_slice_index_mut_set queued.neighbours himut empRow
                  have hr1_eq : row = r1 := by rw [hkq .neighbours (by decide), hnget] at hget_q; exact Option.some.inj hget_q
                  subst hr1_eq
                  have hpend_or : row.kept = .Wanted ∨ row.kept = .Unresolved := by
                    cases hk0 : row.kept <;> rw [hk0] at hpend <;> simp [LinkEffect.isPending] at hpend ⊢
                  have hrow_ne : row.kept ≠ .Empty := by rcases hpend_or with h0 | h0 <;> simp [h0]
                  have hrow_s_get : s.neighbours.val[at_.val]? = some row := hsub at_.val hlt row hnget hrow_ne
                  obtain ⟨_, _, hnever, hbh_r, hmc_r, lk, hlk_mem, hlk_hop, hlk_left, hlk_last⟩ :=
                    hl.v4_lookups row (List.mem_of_getElem? hrow_s_get) hpend_or
                  have hs3 : row.sent.val = 3 := by rw [h3]; simp [LinkEffect.arp_attempts_eq]
                  have hlast_le : lk.last + 1000 ≤ v.ms := by
                    cases ha : row.asked with
                    | Never => have := hnever ha; rw [this] at hs3; simp at hs3
                    | At t =>
                      have htle := (hlk_last t ha).2 (by omega)
                      rw [ha, LinkEffect.spacedNow_iff] at hsp; omega
                  have hnb_eq : (LinkLayerState.arrayMutBack queued.neighbours (put empRow)).val =
                      st.neighbours.val.set at_.val empRow := by rw [hback, hkq .neighbours (by decide)]
                  refine ⟨by dsimp only; rw [hst_q]; exact hst32,
                    by dsimp only; rw [hkq .ipv4Broadcasts (by decide)]; exact hbc,
                    by dsimp only; rw [hkq .broadcastsLen (by decide)]; exact hbcl,
                    by dsimp only; rw [hkq .ndCache (by decide)]; exact hc,
                    fun j hj r hg hne => by
                      dsimp only at hg; rw [hnb_eq] at hg
                      by_cases hja : j = at_.val
                      · subst hja; rw [List.getElem?_set_self (by rw [st.neighbours.property]; exact hlt)] at hg
                        obtain rfl := Option.some.inj hg; simp [empRow, LinkEffect.emptiedRow] at hne
                      · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hsub j hj r hg hne,
                    fun k' hk' item hget => ?_⟩
                  dsimp only at hk' hget
                  rcases hpush k' hk' item hget with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
                  · have h0 := hou0 k' hk0 item hg0
                    cases item with
                    | Unreachable4 addr =>
                      obtain ⟨hlk0, hbh0, hmc0, hemp0⟩ := h0
                      refine ⟨hlk0, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh0 ⊢
                                       dsimp only; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact hbh0,
                        hmc0, fun n hn hna => ?_⟩
                      dsimp only at hn; rw [hnb_eq] at hn
                      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
                      · exact hemp0 n hm hna
                      · simp [empRow, LinkEffect.emptiedRow]
                    | Unreachable addr =>
                      obtain ⟨hlk0, ha0, hmc0, hf0⟩ := h0
                      exact ⟨hlk0, ha0, hmc0, by dsimp only; rw [hkq .ndCache (by decide)]; exact hf0⟩
                    | NoSource addr =>
                      obtain ⟨hor0, ha0, hmc0⟩ := h0
                      refine ⟨hor0.elim Or.inl (fun hr0 => Or.inr ?_), ha0, hmc0⟩
                      cases mode with
                      | normal => dsimp only; rw [hkq .ndCache (by decide)]; exact hr0
                      | backed | snapshot _ => exact hr0
                    | Address _ | Parameters _ | GivenUp _ => trivial
                  · refine ⟨⟨lk, hlk_mem, hlk_hop, by omega, hlast_le⟩,
                      by unfold Link.broadcast_hop4 Link.broadcast4 at hbh_r ⊢
                         dsimp only; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide), hbc, hbcl]; exact hbh_r,
                      hmc_r, fun n hn hna => ?_⟩
                    obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
                    have hj8 : j < 8 := by dsimp only at hj; rw [Array.property] at hj; exact hj
                    have hgj : (st.neighbours.val.set at_.val empRow)[j]? = some n := by
                      rw [← hnb_eq, ← hnj]; exact List.getElem?_eq_getElem hj
                    by_cases hja : j = at_.val
                    · rw [hja, List.getElem?_set_self (by rw [st.neighbours.property]; exact hlt)] at hgj
                      obtain rfl := Option.some.inj hgj; simp [empRow, LinkEffect.emptiedRow]
                    · rw [List.getElem?_set_ne (Ne.symm hja)] at hgj
                      by_contra hne
                      exact hl.v4_nb_nodup j at_.val hj8 hlt hja n row (hsub j hj8 n hgj hne) hrow_s_get hne hrow_ne hna
              · rw [ite_eq_right hover] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst32, hbc, hbcl, hc, hsub, hou0⟩
            · rw [ite_eq_right hsp] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst32, hbc, hbcl, hc, hsub, hou0⟩
          · rw [ite_eq_right h3] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst32, hbc, hbcl, hc, hsub, hou0⟩
        · rw [ite_eq_right hpend] at hstep; obtain rfl := Library.ok_inj hstep; exact ⟨hst32, hbc, hbcl, hc, hsub, hou0⟩
      exact ih next st' at1 (by omega) (by omega) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2 hr
  exact hloop 8 s s' 0#usize rfl (by decide) h.inv.owed_up_start_lt rfl rfl rfl (fun _ _ _ hg _ => hg) hou hrun


end RouterProofs.Contained.Link
