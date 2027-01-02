import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Top.GlueSettleQuiet
import LinkLayer.Lemmas.Arp.Rearm
import LinkLayer.Effect.EmitSteps

/-! # `Link::emit` keeps a settled link settled

Each frame that `Link::emit` writes (a test of an address, a solicitation, an ARP request, an answer owed) keeps
`PlacesLinkInv`, `owed_up_len`, `NdTimersQuiet`, `ArpQuietAt` and the clock. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- The link `s'` is sound and quiet at `ms` as `s` was, and owes its user what `s` did. -/
private def StaysSettled (ms : Nat) (s s' : PLink) : Prop :=
  PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ NdTimersQuiet ms s' ∧ ArpQuietAt ms s' ∧ s'.now.val = ms

private theorem places_assigned_source_set_tentative {s : PLink}
    {own' : Std.Array nd.Own 8#usize} {idx : Nat} {oldO newO : nd.Own}
    (hlen : s.nd.own_len.val ≤ 8) (hidx : idx < s.nd.own_len.val)
    (hback : own'.val = s.nd.own.val.set idx newO)
    (hold : s.nd.own.val[idx]? = some oldO)
    (hold_t : oldO.state = .Tentative) (hnew_t : newO.state = .Tentative)
    (hasrc' : nd.Nd.assigned_source Effect.Places.placesMem { s.nd with own := own' } = ok 0#u128) :
    nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 := by
  unfold nd.Nd.assigned_source at hasrc' ⊢
  obtain ⟨sl', hsl', hloop'⟩ := Library.bind_ok_inv hasrc'
  obtain ⟨hsl'_len, hsl'_get⟩ := places_nd_owned_spec (n := { s.nd with own := own' }) hlen hsl'
  dsimp only at hsl'_len hsl'_get
  have howned1 : ∃ sl1, nd.Nd.owned Effect.Places.placesMem s.nd = ok sl1 := by
    unfold nd.Nd.owned
    change ∃ sl1, (do
      let sr ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sr
        { «end» := s.nd.own_len }) = ok sl1
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  obtain ⟨sl1, hsl1⟩ := howned1
  obtain ⟨hsl1_len, hsl1_get⟩ := places_nd_owned_spec hlen hsl1
  rw [hsl1, Std.bind_ok]
  have hsame : ∀ (k : Nat) (at_ : Usize),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      nd.Nd.assigned_source_loop sl1 at_ = nd.Nd.assigned_source_loop sl' at_ := by
    intro k; induction k with
    | zero =>
      intro at_ _ _
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac),
          nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro at_ _ _
      have hone : (1#usize).val = 1 := rfl
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨o1, ho1, ho1v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl1 at_ (by omega))
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl' at_ (by omega))
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho1, Std.bind_ok,
          nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho', Std.bind_ok]
      have hg1 : s.nd.own.val[at_.val]? = some o1 := by
        have h := hsl1_get at_.val (by omega)
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)] at h
        rw [← h]; exact congrArg some ho1v.symm
      have hg' : own'.val[at_.val]? = some o' := by
        have h := hsl'_get at_.val (by omega)
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)] at h
        rw [← h]; exact congrArg some ho'v.symm
      rw [hback] at hg'
      by_cases hja : at_.val = idx
      · rw [hja, List.getElem?_set_self (by rw [s.nd.own.property]; omega)] at hg'
        obtain rfl := Option.some.inj hg'
        rw [hja, hold] at hg1; obtain rfl := Option.some.inj hg1
        rw [hold_t, hnew_t]
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by omega) (by omega)
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
        rw [hg1] at hg'; obtain rfl := Option.some.inj hg'
        cases o1.state with
        | Assigned =>
          cases o1.anycast with
          | false => simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
          | true =>
            simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
            exact ih at1 (by omega) (by omega)
        | Tentative | Duplicate =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by omega) (by omega)
  rw [hsame s.nd.own_len.val 0#usize (by scalar_tac) (by scalar_tac)]
  exact hloop'

/-- The address that `ready_dad` finds is under test. -/
private theorem places_ready_dad_tentative {s : PLink} {now : U64} {at_ : Usize} (hinv : PlacesLinkInv s)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem s now = ok at_) (inside : at_ < s.nd.own_len) :
    ∃ o, s.nd.own.val[at_.val]? = some o ∧ o.state = .Tentative := by
  have hloop_t : ∀ (owned : Slice nd.Own) (k : Nat) (i res : Usize),
      owned.length - i.val = k → i.val ≤ owned.length →
      discovery.Link.ready_dad_loop now
        (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms owned i = ok res →
      res.val < owned.length → ∃ o, owned.val[res.val]? = some o ∧ o.state = .Tentative := by
    intro owned k; induction k with
    | zero =>
      intro i res _ _ hr hlt'
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; scalar_tac
    | succ k ih =>
      intro i res _ _ hr hlt'
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned i (by omega))
      obtain rfl := Library.ok_inj (ho.symm.trans ho')
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨b2, hb2, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · rename_i hc; obtain rfl := Library.ok_inj hr
        have hb2t : b2 = true := by
          simp only [Bool.and_eq_true] at hc; exact hc.1.1
        have hst : o.state = .Tentative := by
          cases hs : o.state with
          | Tentative => rfl
          | Assigned | Duplicate => rw [hs] at hb2; obtain rfl := Library.ok_inj hb2; cases hb2t
        exact ⟨o, by rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho'v.symm, hst⟩
      · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        exact ih at1 res (by omega) (by omega) hr hlt'
  unfold discovery.Link.ready_dad at hdad
  simp only [lift, Std.bind_ok] at hdad
  obtain ⟨owned, howned, hdad⟩ := Library.bind_ok_inv hdad
  obtain ⟨hown_len, hown_get⟩ := places_nd_owned_spec hinv.own_len_le howned
  obtain ⟨o, ho_get, ho_st⟩ := hloop_t owned owned.length 0#usize at_ (by scalar_tac) (Nat.zero_le _) hdad (by scalar_tac)
  rw [hown_get at_.val (by scalar_tac)] at ho_get
  exact ⟨o, ho_get, ho_st⟩

/-- The test of an address. -/
private theorem places_emit_dad_settled {s s' : PLink} {ms : Nat} {dad_at : Usize} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hnow : s.now.val = ms) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem s s.now = ok dad_at) (hd_lt : dad_at < s.nd.own_len)
    (hemit : discovery.Link.emit_dad Effect.Places.placesMem s s.now dad_at out = ok (s', out')) : StaysSettled ms s s' := by
  unfold discovery.Link.emit_dad at hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  simp only [lift, Std.bind_ok] at hemit
  obtain ⟨dl, hdl, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨_, back⟩, hmut, hemit⟩ := Library.bind_ok_inv hemit
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok _ at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨⟨tested, put⟩, himut, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨i1, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hemit
  have hlt_at : dad_at.val < s.nd.own.to_slice.length := by
    have := hinv.own_len_le
    simp [Slice.length, Array.val_to_slice, s.nd.own.property]; scalar_tac
  obtain ⟨⟨_, put'⟩, him', ht'v, hput'v⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice dad_at hlt_at)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
  have hback : (LinkLayerState.arrayMutBack s.nd.own
      (put { tested with dad := { sent := i1 }, deadline := dl, last := s.now, refused := .Never })).val =
      s.nd.own.val.set dad_at.val { tested with dad := { sent := i1 }, deadline := dl, last := s.now, refused := .Never } := by
    have hp : ∀ x, (put x).val = s.nd.own.val.set dad_at.val x := by
      intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.own.property), hp]
  have hdl_val := places_active_at_sat_add_val hdl
  rw [hnow] at hdl_val
  have hret_pos : 0 < s.nd.retrans_ms.val := hinv.retrans_pos
  obtain ⟨o, ho_get, htent_at⟩ := places_ready_dad_tentative hinv hdad hd_lt
  have ht_get : s.nd.own.val[dad_at.val]? = some tested := by
    rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hlt_at)]
    simpa [Array.val_to_slice] using congrArg some ht'v.symm
  obtain rfl := Option.some.inj (ht_get.symm.trans ho_get)
  let newOwn : nd.Own := { tested with
    dad := { sent := i1 }, deadline := dl,
    last := s.now, refused := .Never }
  refine ⟨placesLinkInv_copy hinv, rfl, ?_, harp, hnow⟩
  refine {
    dad_quiet := by
      intro j hj o hget hst; rw [hback] at hget
      by_cases hja : j = dad_at.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_at)] at hget
        obtain rfl := Option.some.inj hget; exact Or.inl (by dsimp only; omega)
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hq.dad_quiet j hj o hget hst
    cache_deadline_gt := hq.cache_deadline_gt
    cache_unsendable_quiet := by
      intro _ _ _ _ _ _ _ _ _ hht'
      have hht_true := places_has_tentative_of_mem
        (n := { s.nd with own := LinkLayerState.arrayMutBack s.nd.own (put newOwn) })
        (idx := dad_at.val) (o := newOwn)
        hinv.own_len_le hd_lt
        (by rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_at)])
        htent_at
      cases Library.ok_inj (hht_true.symm.trans hht')
    cache_unsendable_tentative_quiet := by
      intro t ht j hj n hget hne hw hasrc' _
      have hht_orig : nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true :=
        places_has_tentative_of_mem hinv.own_len_le hd_lt ht_get htent_at
      have hasrc_orig : nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 :=
        places_assigned_source_set_tentative hinv.own_len_le hd_lt hback ht_get htent_at htent_at hasrc'
      exact hq.cache_unsendable_tentative_quiet t ht j hj n hget hne hw hasrc_orig hht_orig }

/-- A solicitation for a neighbor. -/
private theorem places_emit_ns_settled {s s' : PLink} {ms : Nat} {ns_at : Usize} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s) (hnow : s.now.val = ms) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s) (hns_lt : ns_at < 8#usize)
    (hemit : discovery.Link.emit_ns Effect.Places.placesMem s s.now ns_at out = ok (s', out')) : StaysSettled ms s s' := by
  unfold discovery.Link.emit_ns at hemit
  obtain ⟨sl, hsl, hemit⟩ := Library.bind_ok_inv hemit
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨n, hn, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨e, _, _⟩, he, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  have he_eq : e = n.entry := by
    cases hw : n.want_ns <;> rw [hw] at he
    · exact (Library.ok_pair_inj he).1.symm
    · obtain ⟨_, _, he⟩ := Library.bind_ok_inv he
      obtain ⟨_, _, he⟩ := Library.bind_ok_inv he; exact (Library.ok_pair_inj he).1.symm
    · exact (Library.ok_pair_inj he).1.symm
  subst e
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨_, dl⟩, hdl, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨⟨_, back⟩, hmut, hemit⟩ := Library.bind_ok_inv hemit
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok _ at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  simp only [Std.uncurry_apply_pair] at hemit
  obtain ⟨⟨entry, put⟩, himut, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
  simp only [lift, Std.bind_ok] at hemit
  obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hemit
  have hlt_ns : ns_at.val < s.nd.cache.to_slice.length := by
    simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; scalar_tac
  obtain ⟨⟨en', put'⟩, him', hen'v, hput'v⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.cache.to_slice ns_at hlt_ns)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
  obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice ns_at hlt_ns)
  obtain rfl := Library.ok_inj (hn.symm.trans hn')
  have hen_eq : entry = n := hen'v.trans hn'v.symm
  clear hen'v; subst entry
  have hdl_gt : ms < dl.val := by
    have hret_pos := hinv.retrans_pos
    have hrch_pos := hextra.reachable_pos
    have hdel_pos : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
    cases hr : n.entry.reach <;> rw [hr] at hdl
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      have hv := places_active_at_sat_add_val hd1
      rw [hnow] at hv; omega
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      have hv := places_active_at_sat_add_val hd1
      rw [hnow] at hv; omega
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl; rw [LinkLayerState.u64_max_val]; omega
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      have hv := places_active_at_sat_add_val hd1
      rw [hnow] at hv; omega
    · simp only [lift, Std.bind_ok] at hdl
      obtain ⟨d1, hd1, hdl⟩ := Library.bind_ok_inv hdl; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdl
      have hv := places_active_at_sat_add_val hd1
      rw [hnow] at hv; omega
  have hback : (LinkLayerState.arrayMutBack s.nd.cache
      (put { n with
        since := s.now, deadline := dl,
        sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing,
        ns_spaced_from := .At s.now })).val =
      s.nd.cache.val.set ns_at.val { n with
        since := s.now, deadline := dl,
        sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing,
        ns_spaced_from := .At s.now } := by
    have hp : ∀ x, (put x).val = s.nd.cache.val.set ns_at.val x := by
      intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.nd.cache.property), hp]
  refine ⟨placesLinkInv_copy hinv, rfl, ?_, harp, hnow⟩
  refine {
    dad_quiet := hq.dad_quiet
    cache_deadline_gt := by
      intro j hj m hget hm0; rw [hback] at hget
      by_cases hja : j = ns_at.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
        obtain rfl := Option.some.inj hget; exact hdl_gt
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hq.cache_deadline_gt j hj m hget hm0
    cache_unsendable_quiet := by
      intro t ht j hj m hget hm0 hw hasrc' hht'; rw [hback] at hget
      by_cases hja : j = ns_at.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
        obtain rfl := Option.some.inj hget; exact absurd rfl hw
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hq.cache_unsendable_quiet t ht j hj m hget hm0 hw hasrc' hht'
    cache_unsendable_tentative_quiet := by
      intro t ht j hj m hget hm0 hw hasrc' hht'; rw [hback] at hget
      by_cases hja : j = ns_at.val
      · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_ns)] at hget
        obtain rfl := Option.some.inj hget; exact absurd rfl hw
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
        exact hq.cache_unsendable_tentative_quiet t ht j hj m hget hm0 hw hasrc' hht' }

/-- An ARP request. -/
private theorem places_write_request_settled {s s' : PLink} {ms : Nat} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hnow : s.now.val = ms) (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (h : Link.write_request Effect.Places.placesMem s out = ok (true, s', out')) : StaysSettled ms s s' := by
  unfold Link.write_request at h
  obtain ⟨at_, hwanted, h⟩ := Library.bind_ok_inv h
  obtain ⟨cnt, hcnt, h⟩ := Library.bind_ok_inv h
  rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
  by_cases heq : at_ = 8#usize
  · rw [ite_eq_left heq] at h; cases (Prod.mk.inj (Library.ok_inj h)).1
  · rw [ite_eq_right heq] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨n1, put⟩, himut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hrearm, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj (Library.ok_inj h)).2
    obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem hrearm
    have haddr_ne : s.addresses_len ≠ 0#usize :=
      ((Effect.Interface.places_wanted hwanted).resolve_left fun none_ => heq none_.1).2.1
    have hfq : ArpFailQuiet ms s := by
      rcases harp with ⟨h0, _⟩ | hf
      · exact absurd h0 haddr_ne
      · exact hf
    have hlt_a := slice_index_mut_lt himut
    obtain ⟨⟨_, put'⟩, him', _, hput'v⟩ :=
      LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ hlt_a)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
    have hback : (LinkLayerState.arrayMutBack s.neighbours
        (put { n1 with kept := .Unresolved, sent := i1, asked := .At s.now })).val =
        s.neighbours.val.set at_.val
          { n1 with kept := .Unresolved, sent := i1, asked := .At s.now } := by
      have hp : ∀ x, (put x).val = s.neighbours.val.set at_.val x := by
        intro x; rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s.neighbours.property), hp]
    refine ⟨placesLinkInv_copy hinv, rfl, ndTimersQuiet_of_nd_eq hq rfl, Or.inr ?_, hnow⟩
    intro t ht j hj r hget hp h3 hsp
    rw [hback] at hget
    by_cases hja : j = at_.val
    · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_a)] at hget
      obtain rfl := Option.some.inj hget
      dsimp only at hsp
      have hwe : when_elapsed (.At s.now) t RETRY_MS = ok true := by
        have hs := LinkEffect.spaced_eq (.At s.now) t
        unfold spaced at hs; rw [hsp] at hs; exact hs
      rw [LinkLayerState.when_elapsed_spec] at hwe
      have hel : s.now.val + RETRY_MS.val ≤ t.val :=
        of_decide_eq_true (Library.ok_inj hwe)
      have hret : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
      omega
    · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
      exact hfq t ht j hj r hget hp h3 hsp

/-- An answer owed. -/
private theorem places_pop_owed_settled {s s' : PLink} {ms : Nat} {item : Owed}
    (hinv : PlacesLinkInv s) (hnow : s.now.val = ms) (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (hpop : Link.pop_owed Effect.Places.placesMem s 0#usize = ok (item, s')) : StaysSettled ms s s' := by
  cases (LinkEffect.pop_owed_effect Effect.Places.placesMem s 0#usize _ s').mp hpop with
  | later hne _ _ _ _ _ _ => exact absurd rfl hne
  | @first ring _ start len _ hread _ _ hnext hcnt =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok ring at hread
    rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
    have hstart_lt : start.val < 8 := by
      have hlen8 : (Slice.len s.owed.to_slice).val = 8 := by
        rw [Slice.len_val]; simp only [Slice.length, Array.val_to_slice, s.owed.property]; decide
      unfold after at hnext
      obtain ⟨_, _, hnext⟩ := Library.bind_ok_inv hnext
      split at hnext
      · obtain rfl := Library.ok_inj hnext; scalar_tac
      · obtain rfl := Library.ok_inj hnext; decide
    exact ⟨{ hinv with owed_start_lt := hstart_lt, owed_len_le := by dsimp only; have := hinv.owed_len_le; omega },
      rfl, ndTimersQuiet_of_nd_eq hq rfl, arpQuietAt_of_eq harp rfl rfl rfl, hnow⟩

/-- `Link::emit` preserves `PlacesLinkInv`, `owed_up_len`, `NdTimersQuiet`, and `ArpQuietAt`,
and advances `now` to `ms`. -/
theorem places_emit_inv_and_settled {s s' : PLink} {now : U64} {ms : Nat} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hnow_le : s.now.val ≤ ms) (hnow : now.val = ms) (hlt : ms < U64.max - 1)
    (hq : NdTimersQuiet ms s) (harp : ArpQuietAt ms s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem s now out = ok (s', out')) :
    PlacesLinkInv s' ∧ s'.owed_up_len = s.owed_up_len ∧ NdTimersQuiet ms s' ∧
      ArpQuietAt ms s' ∧ s'.now.val = ms := by
  have hi1 : PlacesLinkInv (LinkEffect.advancedLink s now) := placesLinkInv_copy hinv
  have hs1now : (LinkEffect.advancedLink s now).now.val = ms := by
    rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; omega
  have hq1 : NdTimersQuiet ms (LinkEffect.advancedLink s now) := ndTimersQuiet_of_nd_eq hq rfl
  have harp1 : ArpQuietAt ms (LinkEffect.advancedLink s now) := arpQuietAt_of_eq harp rfl rfl rfl
  have hextra1 := extraSettleInv_advancedLink (now := now) hextra
  suffices settled : StaysSettled ms (LinkEffect.advancedLink s now) s' from settled
  cases LinkEffect.emit_steps _ h with
  | nothing => exact ⟨hi1, rfl, hq1, harp1, hs1now⟩
  | arp _ _ run => exact places_write_request_settled hi1 hs1now hq1 harp1 run
  | owed _ _ _ run => exact places_pop_owed_settled hi1 hs1now hq1 harp1 run
  | nd _ run =>
    unfold discovery.Link.write_nd_ready at run
    obtain ⟨_, dad, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, emit, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact places_emit_dad_settled hi1 hs1now hlt hq1 harp1 dad ‹_› emit
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
      rw [Effect.Interface.places_cache_len_eq] at size; obtain rfl := Library.ok_inj size
      split at run
      · obtain ⟨_, emit, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact places_emit_ns_settled hi1 hextra1 hs1now hlt hq1 harp1 ‹_› emit
      · obtain ⟨_, solicits, run⟩ := Library.bind_ok_inv run
        rw [places_ready_rs_false hextra1] at solicits
        obtain rfl := Library.ok_inj solicits
        cases Library.ok_inj run

end RouterProofs.Top
