import RouterProofs.Top.GlueSettlePres

/-! # Quiescence preservation for `timers` and `resolve6_now`

Defines `ArpQuietAt` and proves that under `PlacesLinkInv`, `ExtraSettleInv`,
`NdTimersQuiet`, and `ArpQuietAt`, both `discovery::Link::timers` (at `now = ms`)
and `discovery::Link::resolve6_now` preserve `owed_up_len`, `NdTimersQuiet`,
`ArpQuietAt`, and `now`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- ARP failure quiescence at millisecond `ms`: either no IPv4 addresses are
configured and `arp_due` is strictly past `ms` (so `resolve4` and
`request_header` are no-ops), or no pending neighbour is due to fail at `ms`. -/
def ArpQuietAt (ms : Nat) (s : PLink) : Prop :=
  (s.addresses_len = 0#usize ∧ ms < s.arp_due.val) ∨ ArpFailQuiet ms s

/-- `ArpQuietAt` is preserved when `addresses_len`, `arp_due`, and `neighbours` are unchanged. -/
theorem arpQuietAt_of_eq {ms : Nat} {s s' : PLink}
    (hq : ArpQuietAt ms s)
    (ha : s'.addresses_len = s.addresses_len)
    (hd : s'.arp_due = s.arp_due)
    (hn : s'.neighbours = s.neighbours) :
    ArpQuietAt ms s' := by
  rcases hq with ⟨h0, hlt⟩ | hf
  · exact Or.inl ⟨ha.trans h0, hd ▸ hlt⟩
  · exact Or.inr (fun now hnow j hj n hget => hf now hnow j hj n (hn ▸ hget))

/-! ## 1. `discovery::Link::timers` is a no-op on state (except `due`) under `NdTimersQuiet` -/

/-- Under `NdTimersQuiet ms s`, `discovery::Link::timers` at `now.val = ms` leaves
every field other than `due` unchanged. -/
theorem places_timers_noop_of_quiet {s s' : PLink} {now : U64} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hnow : now.val = ms) (hq : NdTimersQuiet ms s)
    (h : discovery.Link.timers Effect.Places.placesMem s now = ok s') :
    ∃ due, s' = { s with due := due } := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem h
  have htr_eq : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  have htr_val : s.nd.dad_transmits.val = 1 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  have hloop0 : ∀ (k : Nat) (at_ : Usize) (res),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      discovery.Link.timers_loop0 Effect.Places.placesMem s now at_ = ok res →
      LinkEffect.linkOfRow49 res = s := by
    intro k; induction k with
    | zero =>
      intro at_ res _ _ hrun
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; rfl
    | succ k ih =>
      intro at_ res _ _ hrun
      have hlt : at_ < s.nd.own_len := by scalar_tac
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hrun
      obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨o, ho, hrun⟩ := Library.bind_ok_inv hrun
      have hlen8 : at_.val < s.nd.own.to_slice.length := by
        have := hinv.own_len_le
        simp only [Slice.length, Array.val_to_slice, s.nd.own.property]; scalar_tac
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice at_ hlen8)
      obtain rfl := Library.ok_inj (ho.symm.trans ho')
      have ho_get : s.nd.own.val[at_.val]? = some o := by
        have hl : at_.val < s.nd.own.val.length := by rw [s.nd.own.property]; have := hinv.own_len_le; scalar_tac
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some ho'v.symm
      obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      have hs1_eq : s1 = s := by
        by_cases hcond : (b && decide (o.deadline ≤ now)) = true
        · rw [ite_eq_left hcond] at hs1
          have hbt : b = true := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hdl_le : o.deadline.val ≤ now.val := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
          have hst : o.state = .Tentative := by
            cases hs : o.state with
            | Tentative => rfl
            | Assigned | Duplicate => rw [hs] at hb; obtain rfl := Library.ok_inj hb; simp at hbt
          unfold discovery.Link.dad_timer at hs1
          obtain ⟨sl', hsl', hs1⟩ := Library.bind_ok_inv hs1
          change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl' at hsl'
          rw [LinkLayerState.array_as_ref_eq] at hsl'; obtain rfl := Library.ok_inj hsl'
          obtain ⟨o2, ho2, hs1⟩ := Library.bind_ok_inv hs1
          obtain rfl := Library.ok_inj (ho'.symm.trans ho2)
          simp only [lift, Std.bind_ok] at hs1
          obtain ⟨verdict, hverd, hs1⟩ := Library.bind_ok_inv hs1
          obtain ⟨bu, hbu, hs1⟩ := Library.bind_ok_inv hs1
          have hnot_u : verdict ≠ .Unique := by
            intro hu; subst hu
            unfold nd.dad_done at hverd; rw [htr_eq] at hverd
            rcases hq.dad_quiet at_.val (by omega) o ho_get hst with hdl_gt | hne_sent | hlt_ret
            · omega
            · have hne1 : o.dad.sent ≠ 1#u32 := fun h => hne_sent (by rw [congrArg UScalar.val h, htr_val]; rfl)
              rw [ite_eq_left (bne_iff_ne.mpr hne1)] at hverd; cases Library.ok_inj hverd
            · by_cases hne1 : o.dad.sent ≠ 1#u32
              · rw [ite_eq_left (bne_iff_ne.mpr hne1)] at hverd; cases Library.ok_inj hverd
              · have hs1' : o.dad.sent = 1#u32 := Classical.not_not.mp hne1
                simp only [hs1', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hverd
                by_cases hltl : now < o.last
                · rw [ite_eq_left hltl] at hverd; cases Library.ok_inj hverd
                · rw [ite_eq_right hltl] at hverd
                  obtain ⟨diff, hdiff, hverd⟩ := Library.bind_ok_inv hverd
                  have hdiffv := Library.sub_val hdiff
                  have hnotge : ¬ diff ≥ s.nd.retrans_ms := by
                    intro hge; have : s.nd.retrans_ms.val ≤ diff.val := hge; omega
                  rw [ite_eq_right hnotge] at hverd; cases Library.ok_inj hverd
          cases verdict with
          | Unique => exact absurd rfl hnot_u
          | Pending | Duplicate =>
            obtain rfl := Library.ok_inj hbu
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            exact (Library.ok_inj hs1).symm
        · rw [ite_eq_right hcond] at hs1; exact (Library.ok_inj hs1).symm
      subst s1
      exact ih at1 res (by omega) (by omega) hrun
  have hown_eq : LinkEffect.linkOfRow49 own = s :=
    hloop0 s.nd.own_len.val 0#usize own (by scalar_tac) (Nat.zero_le _) hl0
  rw [hown_eq] at hl1
  have hloop1 : ∀ (k : Nat) (place : Usize) (res),
      8 - place.val = k → place.val ≤ 8 →
      discovery.Link.timers_loop1 Effect.Places.placesMem s now place = ok res →
      LinkEffect.linkOfRow res = s := by
    intro k; induction k with
    | zero =>
      intro place res _ _ hrun
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; rfl
    | succ k ih =>
      intro place res _ _ hrun
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨row, hrow, hrun⟩ := Library.bind_ok_inv hrun
      have hlen8 : place.val < s.nd.cache.to_slice.length := by
        simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
      obtain ⟨row', hrow', hrow'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
      obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
      have hrow_get : s.nd.cache.val[place.val]? = some row := by
        rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
        simpa [Array.val_to_slice] using congrArg some hrow'v.symm
      obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
      have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
      have hs1_eq : s1 = s := by
        by_cases hne0 : row.address ≠ 0#u128
        · rw [ite_eq_left (bne_iff_ne.mpr hne0)] at hs1
          obtain ⟨⟨s1w, b⟩, hsb, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
          obtain ⟨s2, hs2, huns⟩ := Library.bind_ok_inv hs1
          have hdl_gt : now.val < row.deadline.val := hnow ▸ hq.cache_deadline_gt place.val (by omega) row hrow_get hne0
          have hcond_f : ¬ (b && decide (row.deadline ≤ now)) = true := by
            intro hc
            have : row.deadline.val ≤ now.val := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
            omega
          rw [ite_eq_right hcond_f] at hs2; obtain rfl := Library.ok_inj hs2
          unfold discovery.Link.unsendable6 at huns
          obtain ⟨sl2, hsl2, huns⟩ := Library.bind_ok_inv huns
          change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl2 at hsl2
          rw [LinkLayerState.array_as_ref_eq] at hsl2; obtain rfl := Library.ok_inj hsl2
          obtain ⟨row2, hrow2, huns⟩ := Library.bind_ok_inv huns
          obtain rfl := Library.ok_inj (hrow'.symm.trans hrow2)
          obtain ⟨⟨_, bu⟩, hbu, huns⟩ := Library.bind_ok_inv huns; simp only [Std.uncurry_apply_pair] at huns
          obtain ⟨asrc, hasrc, huns⟩ := Library.bind_ok_inv huns
          obtain ⟨htent, hhtent, huns⟩ := Library.bind_ok_inv huns
          obtain ⟨hnsr, hhnsr, huns⟩ := Library.bind_ok_inv huns
          have hnot_uns : ¬ (((decide (¬ bu = true) && decide (asrc = 0#u128)) && decide (¬ htent = true)) && hnsr) = true := by
            intro hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨hbf, rfl⟩, htf⟩, rfl⟩ := hc
            have hbf' : bu = false := Bool.eq_false_iff.mpr hbf
            have htf' : htent = false := Bool.eq_false_iff.mpr htf
            have hwn : row.want_ns ≠ .Nothing := by
              intro h0; rw [h0] at hbu; obtain ⟨_, htr⟩ := Library.ok_pair_inj hbu
              rw [hbf'] at htr; cases htr
            have hnr := hq.cache_unsendable_quiet now hnow place.val (by omega) row hrow_get hne0 hwn
              hasrc (htf' ▸ hhtent)
            cases Library.ok_inj (hhnsr.symm.trans hnr)
          rw [ite_eq_right hnot_uns] at huns; exact (Library.ok_inj huns).symm
        · have h0 : row.address = 0#u128 := Classical.not_not.mp hne0
          simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
          exact (Library.ok_inj hs1).symm
      subst s1
      exact ih pl1 res (by omega) (by omega) hrun
  have hcache_eq : LinkEffect.linkOfRow cache = s := hloop1 8 0#usize cache rfl (by decide) hl1
  rw [hcache_eq] at hl2
  have hloop2 : ∀ (k : Nat) (r : Usize) (res),
      2 - r.val = k → r.val ≤ 2 →
      discovery.Link.timers_loop2 Effect.Places.placesMem s now r = ok res →
      LinkEffect.linkOfRow res = s := by
    intro k; induction k with
    | zero =>
      intro r res _ _ hrun
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun; rfl
    | succ k ih =>
      intro r res _ _ hrun
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨rt, hrt, hrun⟩ := Library.bind_ok_inv hrun
      have hlen2 : r.val < s.nd.routers.to_slice.length := by
        simp only [Slice.length, Array.val_to_slice, s.nd.routers.property]; scalar_tac
      obtain ⟨rt', hrt', hrt'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.routers.to_slice r hlen2)
      obtain rfl := Library.ok_inj (hrt.symm.trans hrt')
      have hrt0 : rt.address = 0#u128 := by
        have hget := hinv.routers_empty r.val (by omega)
        have hidx : s.nd.routers.val[r.val]? = some rt := by
          rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hrt'v.symm
        rw [hidx] at hget; exact Option.some.inj hget
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
      simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
      obtain rfl := Library.ok_inj hs1
      obtain ⟨r1, hr1, hrun⟩ := Library.bind_ok_inv hrun
      have hr1v := Library.add_val hr1; have hone : (1#usize).val = 1 := rfl
      exact ih r1 res (by omega) (by omega) hrun
  exact ⟨due, by dsimp only; rw [hloop2 2 0#usize routers rfl (by decide) hl2]⟩

/-! ## 2. `claim_of` on router `Places` and `nd::Nd::victim` with `.Send` -/

private theorem places_is_router_loop_false_quiet (addr : U128) (rows : Slice nd.Router6)
    (hemp : ∀ j < rows.length, (rows.val[j]?).map (·.address) = some 0#u128) :
    ∀ (k : Nat) (at_ : Usize) (b : Bool),
      rows.length - at_.val = k → at_.val ≤ rows.length →
      nd.Nd.is_router_loop addr rows at_ = ok b → b = false := by
  intro k; induction k with
  | zero =>
    intro at_ b _ _ hrun
    rw [nd.Nd.is_router_loop.eq_1, ite_eq_right (by scalar_tac)] at hrun
    exact (Library.ok_inj hrun).symm
  | succ k ih =>
    intro at_ b _ _ hrun
    rw [nd.Nd.is_router_loop.eq_1, ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨r, hr, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨r', hr', hr'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows at_ (by omega))
    obtain rfl := Library.ok_inj (hr.symm.trans hr')
    have hr0 : r.address = 0#u128 := by
      have hget := hemp at_.val (by omega)
      rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega), ← hr'v] at hget
      exact Option.some.inj hget
    have hcond : ¬ (((r.address = addr) && (addr != 0#u128)) = true) := by
      rw [hr0]; intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
      exact hc.2 hc.1.symm
    rw [ite_eq_right hcond] at hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    exact ih at1 b (by omega) (by omega) hrun

private theorem places_claim_of_multicast_quiet {s : PLink} {addr : U128} {claim : nd.Claim}
    (hinv : PlacesLinkInv s)
    (h : discovery.Link.claim_of Effect.Places.placesMem s addr .Multicast = ok claim) :
    claim = .Send := by
  unfold discovery.Link.claim_of at h
  obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
  have hbf : b = false := by
    unfold nd.Nd.is_router at hb
    obtain ⟨sl, hsl, hb⟩ := Library.bind_ok_inv hb
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    have hlen2 : s.nd.routers.to_slice.length = 2 := by
      simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
    exact places_is_router_loop_false_quiet addr s.nd.routers.to_slice
      (fun j hj => by simpa [Array.val_to_slice] using hinv.routers_empty j (by omega))
      2 0#usize b (by scalar_tac) (Nat.zero_le _) hb
  rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at h
  exact (Library.ok_inj h).symm

private theorem places_victim_send_not_resolving {s : PLink} {idx : Usize}
    (h : nd.Nd.victim Effect.Places.placesMem s.nd .Send = ok idx)
    (hlt : idx.val < 8) {row : nd.Neighbour6} (hget : s.nd.cache.val[idx.val]? = some row)
    (haddr : row.address ≠ 0#u128) :
    ¬ (row.entry.reach = .Incomplete ∧ row.failed = false) := by
  unfold nd.Nd.victim at h
  rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at h
  obtain ⟨emp, hemp, h⟩ := Library.bind_ok_inv h
  by_cases he : emp < 8#usize
  · rw [ite_eq_left he] at h; obtain rfl := Library.ok_inj h
    have hfe : ∀ (k : Nat) (at_ res : Usize), 8 - at_.val = k → at_.val ≤ 8 →
        nd.Nd.first_empty_loop s.nd.cache.to_slice at_ = ok res →
        res.val < 8 → ∀ r, s.nd.cache.val[res.val]? = some r → r.address = 0#u128 := by
      intro k; induction k with
      | zero =>
        intro at_ res _ _ hr hlt'
        rw [nd.Nd.first_empty_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr
        rw [Slice.len_val] at hlt'
        simp [Slice.length, Array.val_to_slice, s.nd.cache.property] at hlt'
      | succ k ih =>
        intro at_ res _ _ hr hlt' r hgr
        have hlen8 : at_.val < s.nd.cache.to_slice.length := by
          simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
        rw [nd.Nd.first_empty_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice at_ hlen8)
        obtain rfl := Library.ok_inj (hn.symm.trans hn')
        by_cases hz : n.address = 0#u128
        · rw [ite_eq_left hz] at hr; obtain rfl := Library.ok_inj hr
          have hg : s.nd.cache.val[at_.val]? = some n := by
            rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
            simpa [Array.val_to_slice] using congrArg some hn'v.symm
          rw [hg] at hgr; obtain rfl := Option.some.inj hgr; exact hz
        · rw [ite_eq_right hz] at hr
          obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
          have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
          exact ih at1 res (by omega) (by omega) hr hlt' r hgr
    unfold nd.Nd.first_empty at hemp
    change (do let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache; nd.Nd.first_empty_loop sl 0#usize) = ok emp at hemp
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hemp
    exact absurd (hfe 8 0#usize emp rfl (by decide) hemp hlt row hget) haddr
  · rw [ite_eq_right he] at h
    obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    have hv : ∀ (k : Nat) (best at_ : Usize) (br : U8) (ba : U64),
        8 - at_.val = k → at_.val ≤ 8 →
        (best.val < 8 → ∀ r, s.nd.cache.val[best.val]? = some r →
          ¬ (r.entry.reach = .Incomplete ∧ r.failed = false)) →
        nd.Nd.victim_loop Effect.Places.placesMem s.nd.own s.nd.own_len s.nd.cache s.nd.routers
          s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
          s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random
          s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled
          s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next .Send
          8#usize s.nd.cache.to_slice best br ba at_ = ok idx →
        ¬ (row.entry.reach = .Incomplete ∧ row.failed = false) := by
      intro k; induction k with
      | zero =>
        intro best at_ br ba _ _ hbest hr
        rw [nd.Nd.victim_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr
        exact hbest hlt row hget
      | succ k ih =>
        intro best at_ br ba _ _ hbest hr
        rw [nd.Nd.victim_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
        have hlen8 : at_.val < s.nd.cache.to_slice.length := by
          simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
        obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice at_ hlen8)
        obtain rfl := Library.ok_inj (hn.symm.trans hn')
        have hn_get : s.nd.cache.val[at_.val]? = some n := by
          rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hn'v.symm
        obtain ⟨rank, hrank, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨b1, hb1, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨⟨best1, br1, ba1⟩, hpick, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        have hbest1 : best1.val < 8 → ∀ r, s.nd.cache.val[best1.val]? = some r →
            ¬ (r.entry.reach = .Incomplete ∧ r.failed = false) := by
          split at hpick
          · rename_i hc
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpick)
            have hb1t : b1 = true := by
              simp only [Bool.and_eq_true] at hc; exact hc.1.2
            unfold nd.may_take at hb1; obtain rfl := Library.ok_inj hb1
            have hne2 : rank ≠ 2#u8 := bne_iff_ne.mp hb1t
            intro _ r hgr ⟨hinc, hff⟩
            rw [hn_get] at hgr; obtain rfl := Option.some.inj hgr
            unfold nd.place_rank at hrank
            rw [hff] at hrank; simp only [Bool.false_eq_true, ↓reduceIte] at hrank
            obtain ⟨_, _, hrank⟩ := Library.bind_ok_inv hrank
            rw [hinc] at hrank; exact hne2 (Library.ok_inj hrank).symm
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hpick); exact hbest
        exact ih best1 at1 br1 ba1 (by omega) (by omega) hbest1 hr
    exact hv 8 8#usize 0#usize nd.PLACE_RANKS core.num.U64.MAX rfl (by decide) (fun h => absurd h (by decide)) h

/-! ## 3. Quiet preservation across `discovery::Link::resolve6_now` -/

/-- `discovery::Link::resolve6_now` preserves `owed_up_len`, `NdTimersQuiet`, `ArpQuietAt`, and `now`. -/
theorem places_resolve6_now_settled {s s' : PLink} {now : U64} {ms : Nat} {address : U128}
    (hinv : PlacesLinkInv s) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (h : discovery.Link.resolve6_now Effect.Places.placesMem s now address = ok s') :
    s'.owed_up_len = s.owed_up_len ∧ NdTimersQuiet ms s' ∧ ArpQuietAt ms s' ∧ s'.now = s.now := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
  · obtain ⟨i, hplace, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hi1; obtain rfl := Library.ok_inj hi1
    by_cases hilt : i < 8#usize
    · rw [ite_eq_left hilt] at h; obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
    · rw [ite_eq_right hilt] at h
      have hi8 : i = 8#usize := by
        obtain ⟨hle8, _, _⟩ := places_nd_place_spec hplace
        exact UScalar.eq_of_val_eq (by scalar_tac)
      simp only [lift, Std.bind_ok] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
      · obtain ⟨src, hsrc, h⟩ := Library.bind_ok_inv h
        by_cases hsrc0 : src = 0#u128
        · rw [ite_eq_left hsrc0] at h; obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
        · rw [ite_eq_right hsrc0] at h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩
            · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨after1, actions⟩, hnud, happ⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at happ
              cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
              | absent hne => exact absurd rfl (hne _)
              | create hsol =>
                rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
                cases (LinkEffect.apply6_effect Effect.Places.placesMem s now address (some _) _ .No s').mp happ with
                | unreachable _ hunr _ => simp [LinkEffect.no_actions_eq] at hunr
                | @kept s1 pl len hsettle hrest =>
                  have hs1_eq : s1 = s := by
                    cases hsettle.routers with
                    | keep _ => rfl
                    | remove hrem _ => simp [LinkEffect.no_actions_eq] at hrem
                  subst s1
                  have hlen8 : len = 8#usize := by
                    have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs
                    exact (Library.ok_inj hs).symm
                  subst len
                  have hpl8 : pl = 8#usize := (Library.ok_inj (hsettle.place.symm.trans hplace)).trans hi8
                  cases hrest with
                  | full _ _ _ => exact ⟨rfl, hq, harp, rfl⟩
                  | update hne _ => exact absurd hpl8 hne
                  | @evictRefused _ cl v sl before _ _ _ hcl hvic _ hsl hrow _ hne0 hgive =>
                    have hcl_s := places_claim_of_multicast_quiet hinv hcl
                    subst cl
                    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
                    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
                    have hv_lt : v.val < 8 := by
                      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hrow
                      cases hg : s.nd.cache.to_slice.val[v.val]? with
                      | none => rw [hg] at hrow; simp at hrow
                      | some _ =>
                        have hlt' := (List.getElem?_eq_some_iff.mp hg).1
                        rw [Array.val_to_slice, s.nd.cache.property] at hlt'; scalar_tac
                    have hlenv : v.val < s.nd.cache.to_slice.length := by
                      simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
                    obtain ⟨b', hb', hb'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice v hlenv)
                    obtain rfl := Library.ok_inj (hrow.symm.trans hb')
                    have hbef_get : s.nd.cache.val[v.val]? = some before := by
                      rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
                      simpa [Array.val_to_slice] using congrArg some hb'v.symm
                    have hnot_res := places_victim_send_not_resolving hvic hv_lt hbef_get hne0
                    cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s before false s').mp hgive with
                    | resolving hinc hff _ _ => exact absurd ⟨hinc, hff⟩ hnot_res
                  | @fresh _ cl v sl before s2 _ _ _ _ _ _ _ hcl hvic _ hpl =>
                    have hcl_s := places_claim_of_multicast_quiet hinv hcl
                    subst cl
                    have hsl := hpl.slice
                    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
                    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
                    have hv_lt : v.val < 8 := by
                      have hrow := hpl.row
                      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hrow
                      cases hg : s.nd.cache.to_slice.val[v.val]? with
                      | none => rw [hg] at hrow; simp at hrow
                      | some _ =>
                        have hlt' := (List.getElem?_eq_some_iff.mp hg).1
                        rw [Array.val_to_slice, s.nd.cache.property] at hlt'; scalar_tac
                    have hlenv : v.val < s.nd.cache.to_slice.length := by
                      simp only [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
                    obtain ⟨b', hb', hb'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice v hlenv)
                    obtain rfl := Library.ok_inj (hpl.row.symm.trans hb')
                    have hbef_get : s.nd.cache.val[v.val]? = some before := by
                      rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; scalar_tac)]
                      simpa [Array.val_to_slice] using congrArg some hb'v.symm
                    have hs2_parts : s2.owed_up_len = s.owed_up_len ∧ s2.nd.cache = s.nd.cache ∧
                        s2.nd.own = s.nd.own ∧ s2.nd.own_len = s.nd.own_len ∧
                        s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
                        s2.neighbours = s.neighbours ∧ s2.addresses_len = s.addresses_len ∧
                        s2.arp_due = s.arp_due ∧ s2.now = s.now := by
                      cases hpl.evict with
                      | keep _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      | note _ hne0 hgive hnote =>
                        have hnot_res := places_victim_send_not_resolving hvic hv_lt hbef_get hne0
                        cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s before true _).mp hgive with
                        | resolving hinc hff _ _ => exact absurd ⟨hinc, hff⟩ hnot_res
                        | idle _ =>
                          unfold discovery.Link.note_ns_evicted at hnote
                          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote
                          obtain rfl := Library.ok_inj hnote
                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
                      LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
                    change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (rows, back) at hmut
                    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                    have hlen2 : v.val < s2.nd.cache.to_slice.length := by
                      simp only [Slice.length, Array.val_to_slice, s2.nd.cache.property]; scalar_tac
                    have hwr_eq : ∀ {x : nd.Neighbour6}, Slice.update s2.nd.cache.to_slice v x = ok written →
                        written.val = s2.nd.cache.val.set v.val x := by
                      intro x hx
                      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice v x hlen2)
                      obtain rfl := Library.ok_inj (hx.symm.trans hwr')
                      rw [hwr'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
                    have hwrval := hwr_eq hupd
                    have hback : s'.nd.cache.val = (LinkLayerState.arrayMutBack s2.nd.cache written).val := by
                      rw [hkfin.nd_cache]
                    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s2.nd.cache.property),
                      hwrval, hs2_parts.2.1] at hback
                    have hown_eq : s'.nd.own = s.nd.own := hkfin.nd_own.trans hs2_parts.2.2.1
                    have hlen_eq : s'.nd.own_len = s.nd.own_len := hkfin.nd_own_len.trans hs2_parts.2.2.2.1
                    have hret_eq : s'.nd.retrans_ms = s.nd.retrans_ms := hkfin.nd_retrans_ms.trans hs2_parts.2.2.2.2.1
                    have hdt_eq : s'.nd.dad_transmits = s.nd.dad_transmits :=
                      hkfin.nd_dad_transmits.trans hs2_parts.2.2.2.2.2.1
                    refine ⟨hkfin.owed_up_len.trans hs2_parts.1, ?_,
                      arpQuietAt_of_eq harp (hkfin.addresses_len.trans hs2_parts.2.2.2.2.2.2.2.1)
                        (hkfin.arp_due.trans hs2_parts.2.2.2.2.2.2.2.2.1)
                        (hkfin.neighbours.trans hs2_parts.2.2.2.2.2.2.1),
                      hkfin.now.trans hs2_parts.2.2.2.2.2.2.2.2.2⟩
                    refine {
                      dad_quiet := by
                        rw [hown_eq, hlen_eq, hret_eq, hdt_eq]
                        exact hq.dad_quiet
                      cache_deadline_gt := by
                        intro j hj n hget hne
                        rw [hback] at hget
                        by_cases hjs : j = v.val
                        · subst hjs
                          rw [List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hget
                          obtain rfl := Option.some.inj hget
                          cases hpl.stamp with
                          | stamp _ htimer =>
                            cases htimer with
                            | incomplete _ => rw [LinkLayerState.u64_max_val]; omega
                            | reachable hbad _ | stale hbad | delay hbad _ | probe hbad => cases hbad
                          | keep hkept =>
                            simp [LinkEffect.apply6Restamp, LinkEffect.apply6Moved] at hkept
                        · rw [List.getElem?_set_ne (Ne.symm hjs)] at hget
                          exact hq.cache_deadline_gt j hj n hget hne
                      cache_unsendable_quiet := by
                        intro _ _ _ _ _ _ _ _ hasrc' _
                        rw [places_assigned_source_congr hown_eq hlen_eq] at hasrc'
                        exact absurd (Library.ok_inj (hsrc.symm.trans hasrc')) hsrc0 }
          · obtain rfl := Library.ok_inj h; exact ⟨rfl, hq, harp, rfl⟩

end RouterProofs.Top
