import RouterProofs.Contained.Link.PlacesNoSourceGuard

/-! # Preservation of `NoDueForgetNoSource` and `NoSourceNotInCache` across `timers` -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem places_apply6_own_ret_eq {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (_hinv : PlacesLinkInv s)
    (h : discovery.Link.apply6 placesMem s now address after actions confirmed = ok s') :
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms :=
  let ⟨_, _, h1, h2, h3⟩ := places_apply6_mono_fields h; ⟨h1, h2, h3⟩

theorem places_noDueForgetNoSource_timers {ms : Nat} {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueForgetNoSource ms s) (hnow : now.val = min ms (U64.max - 1))
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    NoDueForgetNoSource ms s' := by
  have hnow_le : now.val ≤ ms := by omega
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨hi0, hx0, h0, hdad0⟩ :=
    places_timers_loop0_keeps
      (P := fun k st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoDueForgetNoSource ms st ∧
        (∀ j < k, ∀ o, st.nd.own.val[j]? = some o → o.state = .Tentative →
          min ms (U64.max - 1) < o.deadline.val ∨ o.dad.sent.val ≠ 1 ∨
          min ms (U64.max - 1) < o.last.val + st.nd.retrans_ms.val))
      ⟨hinv, hextra, h, fun _ hj => by omega⟩
      (fun st at_ o hlt hoget ⟨hi, hx, h0, hprev⟩ =>
        ⟨fun hnot => ⟨hi, hx, h0, fun j hj o' hg' hst' => by
          by_cases hja : j = at_.val
          · subst hja; rw [hoget] at hg'; obtain rfl := Option.some.inj hg'
            have := hnot hst'; left; omega
          · exact hprev j (by omega) o' hg' hst'⟩,
         fun s1 htent_o hdl_le hs1 => by
          have h1i := Top.places_dad_timer_inv hi hs1
          have h1x := (Top.places_dad_timer_extra_inv hx hs1).1
          have hdt1 : core.convert.num.FromU32U8.from st.nd.dad_transmits = 1#u32 := by
            rw [hx.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
          obtain ⟨o0, hat8, hg0, hdad_res⟩ := places_dad_timer_run hs1
          have ho0 : o0 = o := Option.some.inj (hg0.symm.trans hoget); subst o0
          obtain ⟨v0, hv0, hv0_iff⟩ := LinkNdHostRfc.dad_done_once st.nd.retrans_ms o.last now o.dad
          rcases hdad_res with ⟨hseq, ver, hne_u, hver⟩ | ⟨hver, mid, _, hmid, hown_mid, howe⟩
          · subst s1
            rw [hdt1] at hver
            have hveq : ver = v0 := Library.ok_inj (hver.symm.trans hv0)
            have hnot_u : ¬ (o.dad.sent.val = 1 ∧ o.last.val + st.nd.retrans_ms.val ≤ now.val) :=
              fun hsat => hne_u (hveq.trans (hv0_iff.mpr hsat))
            refine ⟨h1i.2.2, h1i.1, h1x, h0, fun j hj o' hg' hst' => ?_⟩
            by_cases hja : j = at_.val
            · subst hja; rw [hoget] at hg'; obtain rfl := Option.some.inj hg'
              by_cases hs1' : o.dad.sent.val = 1
              · right; right; omega
              · right; left; exact hs1'
            · exact hprev j (by omega) o' hg' hst'
          · rw [hdt1] at hver
            have hveq : v0 = .Unique := Library.ok_inj (hv0.symm.trans hver)
            obtain ⟨hsent1, hwait_le⟩ := hv0_iff.mp hveq
            have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
            have hown_val : s1.nd.own.val = st.nd.own.val.set at_.val { o with state := .Assigned, deadline := core.num.U64.MAX } := by
              rw [hkq.nd_own, hown_mid]
            refine ⟨h1i.2.2, h1i.1, h1x, fun k' hk' addr' hg' => False.elim ?_, fun j hj o' hg' hst' => ?_⟩
            · cases (LinkEffect.owe_up_effect placesMem mid _ _ s1).mp howe with
              | full _ =>
                rw [show s1.owed_up_len = st.owed_up_len by rw [hmid]] at hk'
                rw [show s1.owed_up = st.owed_up by rw [hmid], show s1.owed_up_start = st.owed_up_start by rw [hmid]] at hg'
                have hdad := (h0 k' hk' addr' hg').2.2.1 at_.val hlt o hoget htent_o
                rcases hdad with h1 | h2 | h3 <;> omega
              | @queued cap place len _ _ _ hroom hcap hnext hread hwrite hcnt =>
                have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq mid))
                subst hcap32
                have h16 : mid.upward_notices = 16#usize := by rw [hmid]; exact hi.upward_notices_eq
                have hlt32 : mid.owed_up_len.val < 32 := by
                  have hlt_u : mid.owed_up_len.val < mid.upward_notices.val := hroom
                  rw [h16] at hlt_u; exact Nat.lt_trans hlt_u (by decide)
                obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec mid.owed_up_start mid.owed_up_len 32#usize (by rw [hmid]; exact hi.owed_up_start_lt) hlt32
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
                  have hdad := (h0 k' hk_st addr' hg').2.2.1 at_.val hlt o hoget htent_o
                  rcases hdad with h1 | h2 | h3 <;> omega
            · rw [hown_val] at hg'
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)] at hg'
                obtain rfl := Option.some.inj hg'; cases hst'
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
                rw [hkq.nd_retrans_ms, show mid.nd.retrans_ms = st.nd.retrans_ms by rw [hmid]]
                exact hprev j (by omega) o' hg' hst'⟩) hl0
  obtain ⟨hi1, _, h1, _⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoDueForgetNoSource ms st ∧
        (∀ j < st.nd.own_len.val, ∀ o, st.nd.own.val[j]? = some o → o.state = .Tentative →
          min ms (U64.max - 1) < o.deadline.val ∨ o.dad.sent.val ≠ 1 ∨
          min ms (U64.max - 1) < o.last.val + st.nd.retrans_ms.val))
      ⟨hi0, hx0, h0, hdad0⟩
      (fun st place row hlt8 hget ⟨hi, hx, h0, hdad_all⟩ =>
        ⟨fun _ => ⟨hi, hx, h0, hdad_all⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ NoDueForgetNoSource ms s2 ∧
              s2.nd.own = st.nd.own ∧ s2.nd.own_len = st.nd.own_len ∧ s2.nd.retrans_ms = st.nd.retrans_ms := by
            rcases hstep with ⟨hwn, hdl_le, hs2⟩ | ⟨_, rfl⟩
            · have hmed : st.medium ≠ .Ip := fun hm => hne0 (hx.ip_cache_empty hm place.val hlt8 row hget)
              have h2i := (Top.places_neighbour_timer_inv hi hs2).1
              have h2x := (Top.places_neighbour_timer_extra_inv hx hmed (fun at_ n hpl hgn => by
                obtain rfl := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2).1
              refine ⟨h2i, h2x, ?_⟩
              cases places_neighbour_timer_run hx hlt8 hget hne0 hs2 with
              | noop _ => exact ⟨h0, rfl, rfl, rfl⟩
              | forget _ hfg =>
                obtain ⟨hfrF, _⟩ := places_forget6_cache_frame hlt8 hfg
                exact ⟨places_noDueForgetNoSource_forget6 h0 hlt8 hfg, by rw [hfrF], by rw [hfrF], by rw [hfrF]⟩
              | reachable _ _ _ happ =>
                exact ⟨places_noDueForgetNoSource_apply6 hi h0 (fun _ hae _ _ => by obtain rfl := Option.some.inj hae; simp [LinkEffect.no_actions_eq]) happ,
                  places_apply6_own_ret_eq hi happ⟩
              | delay hff hrc _ happ =>
                exact ⟨places_noDueForgetNoSource_apply6 hi h0 (fun _ _ _ ⟨k0, hk0, hg0⟩ => by
                  have hlt_dl := ((h0 k0 hk0 row.address hg0).2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.2 hrc; omega) happ,
                  places_apply6_own_ret_eq hi happ⟩
              | probeResend hff hrc _ _ happ | probeDrop hff hrc _ _ happ =>
                exact ⟨places_noDueForgetNoSource_apply6 hi h0 (fun _ _ _ ⟨k0, hk0, hg0⟩ =>
                  absurd hrc ((h0 k0 hk0 row.address hg0).2.2.2 row (List.mem_of_getElem? hget) rfl hff (by rw [hrc]; simp)).2.1) happ,
                  places_apply6_own_ret_eq hi happ⟩
              | incompleteResend _ hrc _ _ happ =>
                exact ⟨places_noDueForgetNoSource_apply6 hi h0 (fun _ hae hnr _ => by obtain rfl := Option.some.inj hae; exact absurd hrc hnr) happ,
                  places_apply6_own_ret_eq hi happ⟩
              | incompleteFail _ _ _ _ happ =>
                exact ⟨places_noDueForgetNoSource_apply6 hi h0 (fun _ hae _ _ => by cases hae) happ,
                  places_apply6_own_ret_eq hi happ⟩
            · exact ⟨hi, hx, h0, rfl, rfl, rfl⟩
          have h3i := (Top.places_unsendable6_inv h2.1 huns).1
          have h3x := (Top.places_unsendable6_extra_inv h2.2.1 huns).1
          have h3n : NoDueForgetNoSource ms s1 ∧ s1.nd.own = s2.nd.own ∧ s1.nd.own_len = s2.nd.own_len ∧ s1.nd.retrans_ms = s2.nd.retrans_ms := by
            obtain ⟨row2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
            cases hrun_u with
            | stays _ | full _ _ => exact ⟨h2.2.2.1, rfl, rfl, rfl⟩
            | @ends sG _ huns_cond hns hforg =>
              cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hns with
              | idle _ =>
                obtain ⟨hfrF, _⟩ := places_forget6_cache_frame hlt8 hforg
                exact ⟨places_noDueForgetNoSource_forget6 h2.2.2.1 hlt8 hforg, by rw [hfrF], by rw [hfrF], by rw [hfrF]⟩
              | resolving _ _ hcap hqu =>
                have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s2))
                rw [hcap32] at hqu
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                obtain ⟨_, hpushG⟩ := places_queue_up_push_item h2.1.owed_up_start_lt rfl hqu
                obtain ⟨hfrF, hcacheF⟩ := places_forget6_cache_frame hlt8 hforg
                have hne0_2 : row2.address ≠ 0#u128 := by
                  rcases hstep with ⟨_, _, hs2⟩ | ⟨_, rfl⟩
                  · exact places_neighbour_timer_want_ns_nonzero hx hlt8 hget hne0 hs2 row2 hget2 huns_cond.wants
                  · rw [hget] at hget2; obtain rfl := Option.some.inj hget2; exact hne0
                have hown_eq : s1.nd.own = s2.nd.own := (show s1.nd.own = sG.nd.own by rw [hfrF]).trans hkq.nd_own
                have hownl_eq : s1.nd.own_len = s2.nd.own_len := (show s1.nd.own_len = sG.nd.own_len by rw [hfrF]).trans hkq.nd_own_len
                have hret_eq : s1.nd.retrans_ms = s2.nd.retrans_ms := (show s1.nd.retrans_ms = sG.nd.retrans_ms by rw [hfrF]).trans hkq.nd_retrans_ms
                refine ⟨fun k' hk' addr' hg' => ?_, hown_eq, hownl_eq, hret_eq⟩
                rw [show s1.owed_up = sG.owed_up by rw [hfrF], show s1.owed_up_start = sG.owed_up_start by rw [hfrF]] at hg'
                rw [show s1.owed_up_len = sG.owed_up_len by rw [hfrF]] at hk'
                rcases hpushG k' hk' (.NoSource addr') hg' with ⟨hk0, hg0⟩ | ⟨_, _, hnew⟩
                · obtain ⟨ha0, hasrc, hdad, hc⟩ := h2.2.2.1 k' hk0 addr' hg0
                  refine ⟨ha0, (assigned_source_eq_of_own hown_eq hownl_eq).trans hasrc,
                    by rw [hown_eq, hownl_eq, hret_eq]; exact hdad,
                    fun n hn hna hnf hnr => ?_⟩
                  rw [hcacheF, hkq.nd_cache] at hn
                  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
                  · exact hc n hm hna hnf hnr
                  · simp [LinkEffect.no_neighbour6_eq] at hnr
                · obtain rfl := OwedUp.NoSource.inj hnew
                  refine ⟨hne0_2, (assigned_source_eq_of_own hown_eq hownl_eq).trans huns_cond.source,
                    by rw [hown_eq, hownl_eq, hret_eq, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2]; exact hdad_all,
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
                    exact absurd hna (h2.2.1.cache_nodup j place.val hj8 hlt8 hjp n row2 hgj hget2 (hna.symm ▸ hne0_2))
          exact ⟨h3i, h3x, h3n.1, by rw [h3n.2.1, h3n.2.2.1, h3n.2.2.2, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2]; exact hdad_all⟩⟩) hl1
  rw [places_timers_loop2_eq_self hi1 hl2]; exact noDueForgetNoSource_of_fields h1 rfl rfl rfl rfl rfl rfl rfl

theorem places_noSourceNotInCache_timers {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (h : NoSourceNotInCache s)
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    NoSourceNotInCache s' := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨hi0, hx0, h0⟩ :=
    places_timers_loop0_keeps (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoSourceNotInCache st)
      ⟨hinv, hextra, h⟩
      (fun st _ _ _ _ ⟨hi, hx, hn⟩ => ⟨fun _ => ⟨hi, hx, hn⟩, fun s1 _ _ hs1 => by
        have h1i := Top.places_dad_timer_inv hi hs1
        have h1x := (Top.places_dad_timer_extra_inv hx hs1).1
        obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, _, howe⟩⟩ := places_dad_timer_run hs1
        · exact ⟨h1i.2.2, h1i.1, h1x, hn⟩
        · exact ⟨h1i.2.2, h1i.1, h1x, places_noSourceNotInCache_owe_up
            (Top.placesLinkInv_copy (s' := mid) hi
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]))
            (fun _ hc0 => by cases hc0)
            (noSourceNotInCache_of_fields hn (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])) howe⟩⟩) hl0
  obtain ⟨hi1, _, h1⟩ :=
    places_timers_loop1_keeps (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoSourceNotInCache st)
      ⟨hi0, hx0, h0⟩
      (fun st place row hlt8 hget ⟨hi, hx, hn⟩ =>
        ⟨fun _ => ⟨hi, hx, hn⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ NoSourceNotInCache s2 := by
            rcases hstep with ⟨hwn, _, hs2⟩ | ⟨_, rfl⟩
            · have hmed : st.medium ≠ .Ip := fun hm => hne0 (hx.ip_cache_empty hm place.val hlt8 row hget)
              have h2i := (Top.places_neighbour_timer_inv hi hs2).1
              have h2x := (Top.places_neighbour_timer_extra_inv hx hmed (fun at_ n hpl hgn => by
                obtain rfl := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2).1
              refine ⟨h2i, h2x, ?_⟩
              rcases LinkEffect.neighbour_timer_applies hs2 with rfl | ⟨_, at_, hpl, hfg⟩ | ⟨hff, _, _, happ⟩
              · exact hn
              · have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                exact places_noSourceNotInCache_forget6 hn hlt8 (hpeq ▸ hfg)
              · exact places_noSourceNotInCache_apply6 hi hn (fun _ _ k' hk' hg' => by
                  have hft := (hn k' hk' row.address hg').2 row (List.mem_of_getElem? hget) rfl; rw [hff] at hft; cases hft) happ
            · exact ⟨hi, hx, hn⟩
          have h3i := (Top.places_unsendable6_inv h2.1 huns).1
          have h3x := (Top.places_unsendable6_extra_inv h2.2.1 huns).1
          refine ⟨h3i, h3x, ?_⟩
          obtain ⟨row2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ _ => exact h2.2.2
          | @ends sG _ huns_cond hns hforg =>
            cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hns with
            | idle _ => exact places_noSourceNotInCache_forget6 h2.2.2 hlt8 hforg
            | resolving _ _ hcap hqu =>
              have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s2))
              rw [hcap32] at hqu
              have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
              obtain ⟨_, hpushG⟩ := places_queue_up_push_item h2.1.owed_up_start_lt rfl hqu
              obtain ⟨hfrF, hcacheF⟩ := places_forget6_cache_frame hlt8 hforg
              have hne0_2 : row2.address ≠ 0#u128 := by
                rcases hstep with ⟨_, _, hs2⟩ | ⟨_, rfl⟩
                · exact places_neighbour_timer_want_ns_nonzero hx hlt8 hget hne0 hs2 row2 hget2 huns_cond.wants
                · rw [hget] at hget2; obtain rfl := Option.some.inj hget2; exact hne0
              intro k' hk' addr' hg'
              rw [show s1.owed_up = sG.owed_up by rw [hfrF], show s1.owed_up_start = sG.owed_up_start by rw [hfrF]] at hg'
              rw [show s1.owed_up_len = sG.owed_up_len by rw [hfrF]] at hk'
              rcases hpushG k' hk' (.NoSource addr') hg' with ⟨hk0, hg0⟩ | ⟨_, _, hnew⟩
              · obtain ⟨ha0, hf⟩ := h2.2.2 k' hk0 addr' hg0
                refine ⟨ha0, fun n hn' hna => ?_⟩
                rw [hcacheF, hkq.nd_cache] at hn'
                rcases List.mem_or_eq_of_mem_set hn' with hm | rfl
                · exact hf n hm hna
                · simp [LinkEffect.no_neighbour6_eq] at hna; exact absurd hna.symm ha0
              · obtain rfl := OwedUp.NoSource.inj hnew
                refine ⟨hne0_2, fun n hn' hna => ?_⟩
                obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn'
                have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
                have hgj : (s2.nd.cache.val.set place.val nd.NO_NEIGHBOUR6)[j]? = some n := by
                  rw [← hkq .ndCache (by decide), ← hcacheF, ← hnj]; exact List.getElem?_eq_getElem hj
                by_cases hjp : j = place.val
                · rw [hjp, List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hlt8)] at hgj
                  obtain rfl := Option.some.inj hgj
                  exact absurd (by simp [LinkEffect.no_neighbour6_eq] at hna; exact hna.symm) hne0_2
                · rw [List.getElem?_set_ne (Ne.symm hjp)] at hgj
                  exact absurd hna (h2.2.1.cache_nodup j place.val hj8 hlt8 hjp n row2 hgj hget2 (hna.symm ▸ hne0_2))⟩) hl1
  rw [places_timers_loop2_eq_self hi1 hl2]; exact noSourceNotInCache_of_fields h1 rfl rfl rfl rfl



/-! ## 1. `fail_due_arp`, `prepare`, `emit`, `want` -/

theorem places_noDueForgetNoSource_fail_due_arp {ms : Nat} {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (h : NoDueForgetNoSource ms s)
    (hrun : Link.fail_due_arp placesMem s now = ok s') :
    NoDueForgetNoSource ms s' := by
  obtain ⟨hnd, _, _, _, _, _, _, hpush⟩ := places_fail_due_arp_frame hinv hrun
  intro k hk addr hg
  rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, hc⟩
  · obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk0 addr hg0
    exact ⟨ha0, by rw [hnd]; exact hasrc, by rw [hnd]; exact hdad, by rw [hnd]; exact hc⟩
  · cases hc

theorem places_noSourceNotInCache_fail_due_arp {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (h : NoSourceNotInCache s)
    (hrun : Link.fail_due_arp placesMem s now = ok s') :
    NoSourceNotInCache s' := by
  obtain ⟨hnd, _, _, _, _, _, _, hpush⟩ := places_fail_due_arp_frame hinv hrun
  intro k hk addr hg
  rcases hpush k hk (.NoSource addr) hg with ⟨hk0, hg0⟩ | ⟨_, hc⟩
  · obtain ⟨ha0, hf⟩ := h k hk0 addr hg0; exact ⟨ha0, by rw [hnd]; exact hf⟩
  · cases hc

theorem places_noDueForgetNoSource_prepare {ms : Nat} {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueForgetNoSource ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    NoDueForgetNoSource ms s' :=
  places_prepare_pres hinv hextra h
    (fun h0 e1 e2 e3 _ _ _ _ e8 => noDueForgetNoSource_of_fields h0 e1 e2 e3
      (congrArg nd.Nd.cache e8) (congrArg nd.Nd.own e8) (congrArg nd.Nd.own_len e8) (congrArg nd.Nd.retrans_ms e8))
    (fun hi hx h0 ht htim => places_noDueForgetNoSource_timers hi hx h0
      (by rw [ht, LinkEffect.advancedNow_val]; have := hextra.now_lt_max; omega) htim)
    (fun hi h0 hfail => places_noDueForgetNoSource_fail_due_arp hi h0 hfail)
    hprep

theorem places_noSourceNotInCache_prepare {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (h : NoSourceNotInCache s)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    NoSourceNotInCache s' :=
  places_prepare_pres hinv hextra h
    (fun h0 e1 e2 e3 _ _ _ _ e8 => noSourceNotInCache_of_fields h0 e1 e2 e3 (congrArg nd.Nd.cache e8))
    (fun hi hx h0 _ htim => places_noSourceNotInCache_timers hi hx h0 htim)
    (fun hi h0 hfail => places_noSourceNotInCache_fail_due_arp hi h0 hfail)
    hprep

theorem places_sendGuard_prepare {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : SendGuardOfMode mode ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    SendGuardOfMode mode ms s' := by
  cases mode with
  | normal => exact places_noDueForgetNoSource_prepare hinv hextra h hnow_le hms hprep
  | backed | snapshot _ =>
    exact ⟨places_noSourceNotInCache_prepare hinv hextra h.1 hprep,
      places_noDueForgetNoSource_prepare hinv hextra h.2 hnow_le hms hprep⟩

theorem places_ready_ns_lt_eight_spec {s : PLink} {now : U64} {place : Usize}
    (hns : discovery.Link.ready_ns placesMem s now = ok place) (hlt : place < 8#usize) :
    nd.Nd.assigned_source placesMem s.nd ≠ ok 0#u128 ∧
    ∃ n, s.nd.cache.val[place.val]? = some n ∧ n.want_ns ≠ .Nothing := by
  unfold discovery.Link.ready_ns at hns
  rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hns
  obtain ⟨src, hsrc, hns⟩ := Library.bind_ok_inv hns
  by_cases h0 : src = 0#u128
  · rw [ite_eq_left h0] at hns; obtain rfl := Library.ok_inj hns; exact absurd hlt (by scalar_tac)
  · rw [ite_eq_right h0] at hns
    obtain ⟨cache, hcache, hns⟩ := Library.bind_ok_inv hns
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok cache at hcache
    rw [LinkLayerState.array_as_ref_eq] at hcache; obtain rfl := Library.ok_inj hcache
    refine ⟨fun h => h0 (Library.ok_inj (hsrc.symm.trans h)), ?_⟩
    have hloop : ∀ (k : Nat) (idx : Usize), 8 - idx.val = k → idx.val ≤ 8 →
        discovery.Link.ready_ns_loop placesMem s.medium s.receive_limit s.device_mtu s.address
          s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len
          s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms
          s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms
          s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
          s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next
          s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld
          s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
          s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
          now 8#usize s.nd.cache.to_slice idx = ok place →
        ∃ n, s.nd.cache.val[place.val]? = some n ∧ n.want_ns ≠ .Nothing := by
      intro k; induction k with
      | zero =>
        intro idx _ _ hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr; exact absurd hlt (by scalar_tac)
      | succ k ih =>
        intro idx _ _ hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hn
        obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · rename_i hcond; obtain rfl := Library.ok_inj hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hbf : b = false := Bool.eq_false_iff.mpr hcond.1.2
          have hwn : n.want_ns ≠ .Nothing := by
            intro h0; rw [h0] at hb; rw [← Library.ok_inj hb] at hbf; cases hbf
          exact ⟨n, hget, hwn⟩
        · obtain ⟨idx1, hidx1, hr⟩ := Library.bind_ok_inv hr
          have hidx1v : idx1.val = idx.val + 1 := by rw [Library.add_val hidx1]; rfl
          exact ih idx1 (by omega) (by omega) hr
    exact hloop 8 0#usize rfl (by decide) hns

theorem places_assigned_source_zero_of_own_step {n1 n2 : Effect.Places.PNd}
    (hlen : n1.own_len.val ≤ 8) (heq : n2.own_len = n1.own_len)
    (hstep : ∀ j < n1.own_len.val, ∀ o1 o2,
      n1.own.val[j]? = some o1 → n2.own.val[j]? = some o2 →
      o2.address = o1.address ∧ o2.anycast = o1.anycast ∧ (o2.state = .Assigned ↔ o1.state = .Assigned))
    (h0 : nd.Nd.assigned_source placesMem n1 = ok 0#u128) :
    nd.Nd.assigned_source placesMem n2 = ok 0#u128 := by
  unfold nd.Nd.assigned_source at h0 ⊢
  obtain ⟨sl1, hsl1, hlp1⟩ := Library.bind_ok_inv h0
  obtain ⟨sl2, hsl2⟩ : ∃ sl2, nd.Nd.owned placesMem n2 = ok sl2 := by
    unfold nd.Nd.owned
    change ∃ sl, (do
      let sr ← Array.Insts.CoreConvertAsRefSlice.as_ref n2.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sr
        { «end» := n2.own_len }) = ok sl
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : n2.own_len.val ≤ n2.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, n2.own.property, heq]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  rw [hsl2, Std.bind_ok]
  obtain ⟨hl1, hg1⟩ := Top.places_nd_owned_spec hlen hsl1
  obtain ⟨hl2, hg2⟩ := Top.places_nd_owned_spec (heq.symm ▸ hlen) hsl2
  have hlen1_eq : sl1.length = n1.own_len.val := hl1
  have hlen2_eq : sl2.length = n1.own_len.val := hl2.trans (congrArg UScalar.val heq)
  have hloop : ∀ (k : Nat) (at_ : Usize), n1.own_len.val - at_.val = k → at_.val ≤ n1.own_len.val →
      nd.Nd.assigned_source_loop sl1 at_ = ok 0#u128 →
      nd.Nd.assigned_source_loop sl2 at_ = ok 0#u128 := by
    intro k; induction k with
    | zero =>
      intro at_ _ _ _
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by have := Slice.len_val sl2; scalar_tac)]
    | succ k ih =>
      intro at_ _ _ hr1
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by have := Slice.len_val sl1; scalar_tac)] at hr1
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by have := Slice.len_val sl2; scalar_tac)]
      obtain ⟨o1, ho1, hr1⟩ := Library.bind_ok_inv hr1
      obtain ⟨o1', ho1', ho1v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl1 at_ (by omega))
      obtain rfl := Library.ok_inj (ho1.symm.trans ho1')
      obtain ⟨o2, ho2, ho2v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl2 at_ (by omega))
      rw [ho2, Std.bind_ok]
      have hget1 : n1.own.val[at_.val]? = some o1 := by
        rw [← hg1 at_.val (by omega), List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ho1v]
      have hget2 : n2.own.val[at_.val]? = some o2 := by
        rw [← hg2 at_.val (by omega), List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ho2v]
      obtain ⟨haddr, hany, hst⟩ := hstep at_.val (by omega) o1 o2 hget1 hget2
      cases hs2 : o2.state with
      | Assigned =>
        have hs1 := hst.mp hs2; rw [hs1, ← hany] at hr1
        cases ha2 : o2.anycast with
        | false =>
          rw [ha2] at hr1; simp only [Std.bind_ok] at hr1
          rw [ite_eq_left (by decide)] at hr1
          simp only [Std.bind_ok, haddr]
          rw [ite_eq_left (by decide)]
          exact hr1
        | true =>
          rw [ha2] at hr1; simp only [Std.bind_ok] at hr1
          rw [ite_eq_right (by decide)] at hr1
          obtain ⟨at1, hat1, hr1⟩ := Library.bind_ok_inv hr1
          have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
          simp only [Std.bind_ok]
          rw [ite_eq_right (by decide), hat1, Std.bind_ok]
          exact ih at1 (by omega) (by omega) hr1
      | Tentative | Duplicate =>
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hs1_ne : o1.state ≠ .Assigned := fun hs1 => by have := hst.mpr hs1; rw [hs2] at this; cases this
        cases hs1 : o1.state with
        | Assigned => exact absurd hs1 hs1_ne
        | Tentative | Duplicate =>
          rw [hs1] at hr1; simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr1
          obtain ⟨at1, hat1, hr1⟩ := Library.bind_ok_inv hr1
          have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
          rw [hat1, Std.bind_ok]; exact ih at1 (by omega) (by omega) hr1
  exact hloop n1.own_len.val 0#usize (by scalar_tac) (by scalar_tac) hlp1

theorem places_noDueForgetNoSource_emit {ms : Nat} {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (h : NoDueForgetNoSource ms s) (hms : now.val = ms)
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    NoDueForgetNoSource ms s' :=
  places_emit_pres h
    (fun h0 e1 e2 e3 _ _ _ _ _ e8 e9 e10 e11 => noDueForgetNoSource_of_fields h0 e1 e2 e3 e10 e8 e9 e11)
    (fun {dad _ _} _ hed => by
      obtain ⟨_, _, e1, e2, e3, _, _, _, _, _, e9, e10, e11, hd_lt, tested, dl, i1, hg_t, hback⟩ := places_emit_dad_frame hed
      have hadv_ge : min ms (U64.max - 1) ≤ (LinkEffect.advancedLink s now).now.val := by
        change min ms (U64.max - 1) ≤ (LinkEffect.advancedNow s.now now).val; rw [LinkEffect.advancedNow_val]; omega
      intro k hk addr hg; rw [e1, e2] at hg; rw [e3] at hk
      obtain ⟨ha0, hasrc, hdad, hc⟩ := h k hk addr hg
      refine ⟨ha0, places_assigned_source_zero_of_own_step hinv.own_len_le e9 (fun j _ o1 o2 hg1 hg2 => ?_) hasrc,
        fun j hj o' hg' hst' => ?_, by rw [e10]; exact hc⟩
      · rw [hback] at hg2
        by_cases hja : j = dad.val
        · subst hja; rw [List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.own.property]; exact hd_lt)] at hg2; obtain rfl := Option.some.inj hg2
          obtain rfl : o1 = tested := Option.some.inj (hg1.symm.trans hg_t); exact ⟨rfl, rfl, Iff.rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg2
          obtain rfl : o2 = o1 := Option.some.inj (hg2.symm.trans hg1); exact ⟨rfl, rfl, Iff.rfl⟩
      · rw [e9] at hj; rw [hback] at hg'; rw [e11]
        by_cases hja : j = dad.val
        · subst hja; rw [List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.own.property]; exact hd_lt)] at hg'; obtain rfl := Option.some.inj hg'
          right; right; have := hinv.retrans_pos; dsimp only [LinkEffect.advancedLink] at hadv_ge ⊢; omega
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'; exact hdad j hj o' hg' hst')
    (fun hns hns_lt hens => by
      obtain ⟨hsrc_ne0, _⟩ := places_ready_ns_lt_eight_spec hns hns_lt
      obtain ⟨_, _, e1, e2, e3, _, _, _, _, _, e9, e10, _, _⟩ := places_emit_ns_frame hens
      intro k hk addr hg; rw [e1, e2] at hg; rw [e3] at hk
      have h0 := (h k hk addr hg).2.1
      rw [e9, e10]; exact absurd h0 hsrc_ne0)
    (fun h2 _ hwr => by
      obtain ⟨at', count, _, _, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem hwr
      by_cases heq : at' = count
      · rw [hsame heq]; exact h2
      · have hw := hoth heq
        exact noDueForgetNoSource_of_fields h2 hw.keeps.owed_up hw.keeps.owed_up_start hw.keeps.owed_up_len
          (congrArg nd.Nd.cache hw.keeps.nd) (congrArg nd.Nd.own hw.keeps.nd) (congrArg nd.Nd.own_len hw.keeps.nd)
          (congrArg nd.Nd.retrans_ms hw.keeps.nd))
    hemit

theorem places_noSourceNotInCache_emit {s s' : PLink} {now : U64} {out out' : Slice U8}
    (h : NoSourceNotInCache s)
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    NoSourceNotInCache s' :=
  places_emit_pres h
    (fun h0 e1 e2 e3 _ _ _ _ _ _ _ e10 _ => noSourceNotInCache_of_fields h0 e1 e2 e3 e10)
    (fun _ hed => by
      obtain ⟨_, _, e1, e2, e3, _, _, _, _, _, _, e10, _, _⟩ := places_emit_dad_frame hed
      exact noSourceNotInCache_of_fields h e1 e2 e3 e10)
    (fun _ _ hens => by
      obtain ⟨_, _, e1, e2, e3, _, _, _, _, _, _, _, _, _, en, _, hget, hback, _⟩ := places_emit_ns_frame hens
      intro k hk addr hg; rw [e1, e2] at hg; rw [e3] at hk
      obtain ⟨ha0, hf⟩ := h k hk addr hg
      refine ⟨ha0, fun n hn hna => ?_⟩; rw [hback] at hn
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact hf n hm hna
      · exact hf en (List.mem_of_getElem? hget) hna)
    (fun h2 _ hwr => by
      obtain ⟨at', count, _, _, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem hwr
      by_cases heq : at' = count
      · rw [hsame heq]; exact h2
      · have hw := hoth heq
        exact noSourceNotInCache_of_fields h2 hw.keeps.owed_up hw.keeps.owed_up_start hw.keeps.owed_up_len (congrArg nd.Nd.cache hw.keeps.nd))
    hemit

theorem places_sendGuard_emit {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (h : SendGuardOfMode mode ms s) (hms : now.val = ms)
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    SendGuardOfMode mode ms s' := by
  cases mode with
  | normal => exact places_noDueForgetNoSource_emit hinv h hms hemit
  | backed | snapshot _ =>
    exact ⟨places_noSourceNotInCache_emit h.1 hemit, places_noDueForgetNoSource_emit hinv h.2 hms hemit⟩

theorem places_noDueForgetNoSource_want {ms : Nat} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueForgetNoSource ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    NoDueForgetNoSource ms s' :=
  places_want_pres hinv hextra h
    (fun h0 e1 e2 e3 e4 => noDueForgetNoSource_of_fields h0 e1 e2 e3 (congrArg nd.Nd.cache e4)
      (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4) (congrArg nd.Nd.retrans_ms e4))
    (fun hi h0 hfail => places_noDueForgetNoSource_fail_due_arp hi h0 hfail)
    (fun hi hx h0 ht htim => places_noDueForgetNoSource_timers hi hx h0
      (by rw [ht, LinkEffect.advancedNow_val]; have := hextra.now_lt_max; omega) htim)
    (fun hi _ h0 _ _ _ happ => places_noDueForgetNoSource_apply6 hi h0 (fun _ hae hnr _ => by
      obtain rfl := Option.some.inj hae; exact absurd rfl hnr) happ)
    hwant

theorem places_noSourceNotInCache_want {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (h : NoSourceNotInCache s)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    NoSourceNotInCache s' :=
  places_want_pres hinv hextra h
    (fun h0 e1 e2 e3 e4 => noSourceNotInCache_of_fields h0 e1 e2 e3 (congrArg nd.Nd.cache e4))
    (fun hi h0 hfail => places_noSourceNotInCache_fail_due_arp hi h0 hfail)
    (fun hi hx h0 _ htim => places_noSourceNotInCache_timers hi hx h0 htim)
    (fun hi _ h0 _ _ hwanted happ =>
      places_noSourceNotInCache_apply6 hi h0 (fun _ _ k hk => by
        have ht := hwanted.told
        exact fun hg => places_owes_failure_false_v6_noSource hi ht hk hg (AddressOctets.u128_from_to _).symm) happ)
    hwant

theorem places_sendGuard_want {mode : NoSourceMode} {ms : Nat} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : SendGuardOfMode mode ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    SendGuardOfMode mode ms s' := by
  cases mode with
  | normal => exact places_noDueForgetNoSource_want hinv hextra h hnow_le hms hwant
  | backed | snapshot _ =>
    exact ⟨places_noSourceNotInCache_want hinv hextra h.1 hwant,
      places_noDueForgetNoSource_want hinv hextra h.2 hnow_le hms hwant⟩

end RouterProofs.Contained.Link
