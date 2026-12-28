import RouterProofs.Top.GlueSettleApply

/-! # ND6 per-entry timer steps (`neighbour_timer`, `dad_timer`, `unsendable6`)

Proves `ExtraSettleInv` preservation and per-slot postconditions for
`discovery::Link::neighbour_timer`, `discovery::Link::dad_timer`, and
`discovery::Link::unsendable6` on router `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

theorem places_neighbour_timer_extra_inv {s s' : PLink} {now : U64} {row : nd.Neighbour6}
    (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (hwant : ∀ at_ n, nd.Nd.place Effect.Places.placesMem s.nd row.address = ok at_ →
      s.nd.cache.val[at_.val]? = some n → n.want_ns = .Nothing ∧ n.entry.reach = row.entry.reach)
    (h : discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium := by
  unfold discovery.Link.neighbour_timer at h
  by_cases hf : row.failed = true
  · rw [ite_eq_left hf] at h
    obtain ⟨at_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨hx', hup', ho', hol', hret', hrch', hdt', hmed', _⟩ := places_forget6_extra_inv hextra h
      exact ⟨hx', by rw [hup'], ho', hol', hret', hrch', hdt', hmed'⟩
    · obtain rfl := Library.ok_inj h
      exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hf] at h
    cases hr : row.entry.reach with
    | Stale =>
      rw [hr] at h; obtain rfl := Library.ok_inj h
      exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Reachable =>
      rw [hr] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_reachable_timeout hr] at hnud
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
        exact places_apply6_extra_inv hextra hmed (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
          (fun hc => by simp [LinkEffect.no_actions_eq] at hc) h
      · obtain rfl := Library.ok_inj h; exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Delay =>
      rw [hr] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        rw [LinkEffect.nud_step_delay_timeout hr] at hnud
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
        exact places_apply6_extra_inv hextra hmed (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
          (fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inr rfl) h
      · obtain rfl := Library.ok_inj h; exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Incomplete =>
      rw [hr] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
        | retrans hrt =>
          cases (LinkEffect.retrans_timeout_effect _ _ _).mp hrt with
          | incompleteResend _ _ hsol =>
            rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
            exact places_apply6_extra_inv hextra hmed (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
              (fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inl hr) h
          | incompleteUnreachable _ _ =>
            exact places_apply6_extra_inv hextra hmed
              (fun _ at_ n hpl hgn =>
                let ⟨hw, hreq⟩ := hwant at_ n hpl hgn
                ⟨hw, by rw [hreq, hr]; intro hc; cases hc⟩)
              (fun hc => by simp [LinkEffect.no_actions_eq] at hc) h
          | idle hid => rcases hid with hc | hc | hc <;> rw [hr] at hc <;> cases hc
          | probeResend hc _ _ | probeUnreachable hc _ => rw [hr] at hc; cases hc
      · obtain rfl := Library.ok_inj h; exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Probe =>
      rw [hr] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
        | retrans hrt =>
          cases (LinkEffect.retrans_timeout_effect _ _ _).mp hrt with
          | probeResend _ _ hsol =>
            rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
            exact places_apply6_extra_inv hextra hmed (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
              (fun _ en hen => by obtain rfl := Option.some.inj hen; exact Or.inr hr) h
          | probeUnreachable _ _ =>
            exact places_apply6_extra_inv hextra hmed (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
              (fun hc => by simp [LinkEffect.no_actions_eq] at hc) h
          | idle hid => rcases hid with hc | hc | hc <;> rw [hr] at hc <;> cases hc
          | incompleteResend hc _ _ | incompleteUnreachable hc _ => rw [hr] at hc; cases hc
      · obtain rfl := Library.ok_inj h; exact ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem places_dad_timer_extra_inv {s s' : PLink} {now : U64} {at_ : Usize}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧ s'.nd.cache = s.nd.cache ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium ∧
      (∀ j, j ≠ at_.val → s'.nd.own.val[j]? = s.nd.own.val[j]?) ∧
      (∀ o, s'.nd.own.val[at_.val]? = some o → o.state = .Tentative →
        o.dad.sent.val ≠ s.nd.dad_transmits.val ∨ now.val < o.last.val + s.nd.retrans_ms.val) := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨own, hown, h⟩ := Library.bind_ok_inv h
  have hlt : at_.val < s.nd.own.to_slice.length := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hown
    cases hg : s.nd.own.to_slice.val[at_.val]? with
    | none => rw [hg] at hown; simp at hown
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice at_ hlt)
  obtain rfl := Library.ok_inj (hown.symm.trans hown')
  have hown_get : s.nd.own.val[at_.val]? = some own := by
    have hl : at_.val < s.nd.own.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
    rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hown'v.symm
  simp only [lift, Std.bind_ok] at h
  obtain ⟨verdict, hverd, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
  have htr_eq : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  have htr_val : s.nd.dad_transmits.val = 1 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  cases verdict with
  | Pending | Duplicate =>
    obtain rfl := Library.ok_inj hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := Library.ok_inj h
    refine ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun o hget _ => ?_⟩
    rw [hown_get] at hget; obtain rfl := Option.some.inj hget
    unfold nd.dad_done at hverd
    rw [htr_eq] at hverd
    by_cases hne : own.dad.sent ≠ 1#u32
    · left; intro heq; exact hne (UScalar.eq_of_val_eq (by scalar_tac))
    · have hsent1 : own.dad.sent = 1#u32 := Classical.not_not.mp hne
      simp only [hsent1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hverd
      by_cases hltl : now < own.last
      · right; have : now.val < own.last.val := hltl; omega
      · rw [ite_eq_right hltl] at hverd
        obtain ⟨diff, hdiff, hverd⟩ := Library.bind_ok_inv hverd
        have hdiffv := Library.sub_val hdiff
        by_cases hge : diff ≥ s.nd.retrans_ms
        · rw [ite_eq_left hge] at hverd; cases Library.ok_inj hverd
        · right; have : ¬ s.nd.retrans_ms.val ≤ diff.val := hge; omega
  | Unique =>
    obtain rfl := Library.ok_inj hb
    simp only [↓reduceIte] at h
    obtain ⟨⟨_, back1⟩, hmut1, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut1
    rw [LinkLayerState.array_as_mut_eq] at hmut1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut1
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨o1, put1⟩, him1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, back2⟩, hmut2, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok _ at hmut2
    rw [LinkLayerState.array_as_mut_eq] at hmut2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut2
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨o2, put2⟩, him2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨b_owe, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain rfl := Library.ok_inj h
    obtain ⟨⟨_, put1'⟩, him1', _, hput1v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice at_ hlt)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him1.symm.trans him1')
    let t1 := LinkLayerState.arrayMutBack s.nd.own (put1 { o1 with state := .Assigned })
    have ht1_val : t1.val = s.nd.own.val.set at_.val { o1 with state := .Assigned } := by
      have hp : (put1 { o1 with state := .Assigned }).val = s.nd.own.val.set at_.val { o1 with state := .Assigned } := by
        rw [hput1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      dsimp only [t1]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.own.property), hp]
    have hlt2 : at_.val < t1.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, t1.property]
      simpa [Slice.length, Array.val_to_slice, s.nd.own.property] using hlt
    obtain ⟨⟨o2', put2'⟩, him2', ho2'v, hput2v⟩ :=
      LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec t1.to_slice at_ hlt2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him2.symm.trans him2')
    have ho2_st : o2.state = .Assigned := by
      have : o2 = { o1 with state := .Assigned } := by
        simpa [Array.val_to_slice, ht1_val, List.getElem_set_self] using ho2'v
      rw [this]
    let t2 := LinkLayerState.arrayMutBack t1 (put2 { o2 with deadline := core.num.U64.MAX })
    have ht2_val : t2.val = s.nd.own.val.set at_.val { o2 with deadline := core.num.U64.MAX } := by
      have hp : (put2 { o2 with deadline := core.num.U64.MAX }).val =
          (s.nd.own.val.set at_.val { o1 with state := .Assigned }).set at_.val { o2 with deadline := core.num.U64.MAX } := by
        rw [hput2v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice, ht1_val]
      dsimp only [t2]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set, List.length_set]; exact s.nd.own.property),
        hp, List.set_set]
    let midLink : PLink :=
      { s with
        nd := { s.nd with own := t2, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 },
        due := 0#u64 }
    let midNd := midLink.nd
    have hqeff := (LinkEffect.owe_up_effect Effect.Places.placesMem midLink _ b_owe s1).mp howe
    have hmid_own_inv : ∀ j < s.nd.own_len.val, ∀ o,
        t2.val[j]? = some o → o.state = .Tentative →
        o.refused = .Never ∧ o.dad.sent.val ≤ s.nd.dad_transmits.val ∧
          (0 < o.dad.sent.val →
            o.deadline.val = min (o.last.val + s.nd.retrans_ms.val) (U64.max - 1)) := by
      intro j hj o hget hst
      rw [ht2_val] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        dsimp only at hst; rw [ho2_st] at hst; cases hst
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hextra.own_dad_inv j hj o hget hst
    have hmid_zero_dl : ∀ j < s.nd.own_len.val, ∀ o,
        t2.val[j]? = some o → o.state = .Tentative → o.dad.sent = 0#u32 → o.deadline.val ≤ s.now.val := by
      intro j hj o hget hst hz
      rw [ht2_val] at hget
      by_cases hja : j = at_.val
      · subst hja
        rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
        obtain rfl := Option.some.inj hget
        dsimp only at hst; rw [ho2_st] at hst; cases hst
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hextra.own_dad_zero_deadline j hj o hget hst hz
    have hmid : ExtraSettleInv midLink :=
      { enabled_yes := hextra.enabled_yes
        solicit_at_max := hextra.solicit_at_max
        dad_transmits_eq := hextra.dad_transmits_eq
        arp_sent_le := hextra.arp_sent_le
        hint_at_lt := hextra.hint_at_lt
        cache_nodup := hextra.cache_nodup
        own_dad_inv := hmid_own_inv
        cache_deadline_inv := hextra.cache_deadline_inv
        ip_cache_empty := hextra.ip_cache_empty
        own_dad_zero_deadline := hmid_zero_dl
        due_le_dad := fun _ _ _ _ _ => by dsimp only [midLink]; scalar_tac
        due_le_cache := fun _ _ _ _ _ => by dsimp only [midLink]; scalar_tac
        due_le_ns := fun _ _ _ _ _ _ _ =>
          ⟨(fun _ => by dsimp only [midLink]; scalar_tac), (fun _ _ => by dsimp only [midLink]; scalar_tac)⟩
        arp_sent_want := hextra.arp_sent_want
        arp_due_le_pending := hextra.arp_due_le_pending
        now_lt_max := hextra.now_lt_max
        reachable_pos := hextra.reachable_pos }
    have hres_inv : ExtraSettleInv s1 ∧ s.owed_up_len.val ≤ s1.owed_up_len.val ∧ s1.nd = midNd ∧
        s1.medium = s.medium := by
      have hq : ∀ {b' : Bool} {s1' : PLink},
          LinkEffect.QueueUp Effect.Places.placesMem midLink
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned own.address))
            midLink.upward_notices b' s1' →
          ExtraSettleInv s1' ∧ s.owed_up_len.val ≤ s1'.owed_up_len.val ∧ s1'.nd = midNd ∧
            s1'.medium = s.medium := by
        intro b' s1' hq
        cases hq with
        | full => exact ⟨hmid, Nat.le_refl _, rfl, rfl⟩
        | queued _ _ _ _ _ _ hcnt =>
          exact ⟨extraSettleInv_copy hmid (h14 := hmid.now_lt_max),
            by dsimp only [midLink] at hcnt ⊢; omega, rfl, rfl⟩
      exact hq hqeff
    refine ⟨hres_inv.1, hres_inv.2.1, by rw [hres_inv.2.2.1], by rw [hres_inv.2.2.1],
      by rw [hres_inv.2.2.1], by rw [hres_inv.2.2.1], by rw [hres_inv.2.2.1], hres_inv.2.2.2, ?_, ?_⟩
    · intro j hne
      rw [hres_inv.2.2.1]; dsimp only [midNd, midLink]
      rw [ht2_val, List.getElem?_set_ne (Ne.symm hne)]
    · intro o hget hst
      rw [hres_inv.2.2.1] at hget; dsimp only [midNd, midLink] at hget
      rw [ht2_val, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
      obtain rfl := Option.some.inj hget
      dsimp only at hst; rw [ho2_st] at hst; cases hst

theorem places_unsendable6_extra_inv {s s' : PLink} {now : U64} {place : Usize}
    (hextra : ExtraSettleInv s)
    (h : discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.medium = s.medium ∧
      (∀ j, j ≠ place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (s'.owed_up_len.val = 0 →
        (∀ n, s'.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
          nd.Nd.assigned_source Effect.Places.placesMem s'.nd = ok 0#u128 →
          nd.Nd.has_tentative Effect.Places.placesMem s'.nd = ok false →
          discovery.Link.ns_ready Effect.Places.placesMem s' n.ns_spaced_from now = ok false) ∧
        (∀ n, s'.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 →
          s.nd.cache.val[place.val]? = some n)) := by
  unfold discovery.Link.unsendable6 at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨row, hrow, h⟩ := Library.bind_ok_inv h
  have hlt : place.val < s.nd.cache.to_slice.length := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hrow
    cases hg : s.nd.cache.to_slice.val[place.val]? with
    | none => rw [hg] at hrow; simp at hrow
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
  obtain ⟨row', hrow', hrow'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlt)
  obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
  have hrow_get : s.nd.cache.val[place.val]? = some row := by
    have hl : place.val < s.nd.cache.val.length := by simpa [Slice.length, Array.val_to_slice] using hlt
    rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrow'v.symm
  obtain ⟨⟨s1w, b⟩, hsb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have hbw : b = true ↔ row.want_ns = .Nothing := by
    cases hw : row.want_ns <;> rw [hw] at hsb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;> simp
  obtain ⟨asrc, hasrc, h⟩ := Library.bind_ok_inv h
  obtain ⟨htent, hhtent, h⟩ := Library.bind_ok_inv h
  obtain ⟨hnsr, hhnsr, h⟩ := Library.bind_ok_inv h
  by_cases hcond : (decide (¬ b = true) && decide (asrc = 0#u128) && decide (¬ htent = true) && hnsr) = true
  · rw [ite_eq_left hcond] at h
    obtain ⟨⟨b3, s1⟩, hgive, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨hx1, hnd1, hge1, hmed1, _, _⟩ := places_give_up_place_extra_inv hextra hgive
    cases b3 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨hx', hup', ho', hol', hret', hrch', hdt', hmed', hcf⟩ := places_forget6_extra_inv hx1 h
      have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
      refine ⟨hx', by rw [hup']; exact hge1, ho'.trans (congrArg nd.Nd.own hnd1),
        hol'.trans (congrArg nd.Nd.own_len hnd1), hret'.trans (congrArg nd.Nd.retrans_ms hnd1),
        hrch'.trans (congrArg nd.Nd.reachable_ms hnd1),
        by rw [hdt', hx1.dad_transmits_eq, hextra.dad_transmits_eq], hmed'.trans hmed1,
        fun j hne => by rw [hcf, List.getElem?_set_ne (Ne.symm hne), hnd1],
        fun _ => ⟨fun n hng hn0 => ?_, fun n hng hn0 => ?_⟩⟩
      · rw [hcf, List.getElem?_set_self (by rw [hnd1]; simpa [Slice.length, Array.val_to_slice] using hlt)] at hng
        obtain rfl := Option.some.inj hng; exact absurd hno0 hn0
      · rw [hcf, List.getElem?_set_self (by rw [hnd1]; simpa [Slice.length, Array.val_to_slice] using hlt)] at hng
        obtain rfl := Option.some.inj hng; exact absurd hno0 hn0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := Library.ok_inj h
      have h32 : 32 ≤ s1.owed_up_len.val := by
        cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s _ false s1).mp hgive with
        | resolving _ _ hcap hq =>
          rw [Effect.Interface.places_up_capacity_eq] at hcap
          obtain rfl := Library.ok_inj hcap
          cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize false s1).mp hq with
          | full hf => scalar_tac
      exact ⟨hx1, hge1, congrArg nd.Nd.own hnd1, congrArg nd.Nd.own_len hnd1,
        congrArg nd.Nd.retrans_ms hnd1, congrArg nd.Nd.reachable_ms hnd1,
        congrArg nd.Nd.dad_transmits hnd1, hmed1, fun _ _ => by rw [hnd1], fun h0 => by omega⟩
  · rw [ite_eq_right hcond] at h
    obtain rfl := Library.ok_inj h
    refine ⟨hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => ⟨?_, fun n hget _ => hget⟩⟩
    intro n hget _ hw hasrc0 hht0
    rw [hrow_get] at hget; obtain rfl := Option.some.inj hget
    obtain rfl := Library.ok_inj (hasrc.symm.trans hasrc0)
    obtain rfl := Library.ok_inj (hhtent.symm.trans hht0)
    have hbf : b = false := Bool.eq_false_iff.mpr fun ht => hw (hbw.mp ht)
    have hnsrf : hnsr = false := by
      cases hnsr with
      | false => rfl
      | true => simp [hbf] at hcond
    rw [hnsrf] at hhnsr; exact hhnsr

end RouterProofs.Top
