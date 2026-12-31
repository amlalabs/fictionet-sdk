import RouterProofs.Contained.Link.PlacesUpClean

/-! # `Link::prepare`, `Link::emit`, and `Link::arrive` upward-clean preservation on `Places`

Proves:
- `places_upCleanPoll_prepare` and `places_upCleanPoll_emit`,
- `places_arrive_upCleanPoll`: `Link::arrive` preserves `LinkUpCleanPoll ms`
  (`OwedUpNoUnreach`, `NoDueFailV6`, `NoDueFailV4`, and `NoDueForgetNoSource`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link::prepare` and `Link::emit` preservation of `LinkUpCleanPoll` -/

theorem places_upCleanPoll_prepare {s s' : PLink} {now : U64} {ms : Nat} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hc : LinkUpCleanPoll ms s)
    (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    LinkUpCleanPoll ms s' := by
  have hndns' := places_noDueForgetNoSource_prepare hinv hextra hc.2.2.2.1 hnow_le hms h
  have huns' := places_noDueUnsendable6_prepare hinv hextra hc.2.2.2.2 hnow_le hms h
  have htim_any : ∀ {t u : PLink} {tNow : U64}, PlacesLinkInv t → Top.ExtraSettleInv t →
      OwedUpNoUnreach placesMem t → NoDueFailV6 placesMem ms t → NoDueFailV4 ms t → tNow.val ≤ ms →
      discovery.Link.timers placesMem t tNow = ok u →
      PlacesLinkInv u ∧ Top.ExtraSettleInv u ∧ OwedUpNoUnreach placesMem u ∧ NoDueFailV6 placesMem ms u ∧ NoDueFailV4 ms u := by
    intro t u tNow hit hxt hnu hndf hv4 htnow htim
    obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_timers_noUnreach hit hxt htnow hnu hndf htim
    exact ⟨(Top.places_timers_inv hit htim).1, (Top.places_timers_extra_inv hit hxt htim).1,
      hnu', hndf', noDueFailV4_of_fields hv4 hnb' had' hdue'⟩
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle placesMem s now s1 s2 s3 →
      PlacesLinkInv s3 ∧ Top.ExtraSettleInv s3 ∧
      (OwedUpNoUnreach placesMem s3 ∧ NoDueFailV6 placesMem ms s3 ∧ NoDueFailV4 ms s3) ∧
      s3.now = s1.now ∧ s3.now.val ≤ ms := by
    intro s1 s2 s3 ps
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (ps.advance.symm.trans (LinkEffect.advance_eq placesMem s now))
    subst hs1_eq
    have hi1 := Effect.Interface.places_advance_inv hinv ps.advance
    have hx1 := Top.places_advance_extra_inv hextra ps.advance
    have hs1_now : (LinkEffect.advancedLink s now).now.val ≤ ms := by
      have hv := LinkEffect.advancedNow_val s.now now
      change (LinkEffect.advancedNow s.now now).val ≤ ms; omega
    have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧
        (OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧ NoDueFailV4 ms s2) ∧
        s2.now = (LinkEffect.advancedLink s now).now ∧ s2.now.val ≤ ms := by
      cases ps.timers with
      | early _ => exact ⟨hi1, hx1, ⟨hc.1, hc.2.1, hc.2.2.1⟩, rfl, hs1_now⟩
      | due _ htim =>
        obtain ⟨hi2, hx2, hnu2, hndf2, hv42⟩ := htim_any hi1 hx1 hc.1 hc.2.1 hc.2.2.1 hs1_now htim
        have hns2 := (Top.places_timers_inv hi1 htim).2
        exact ⟨hi2, hx2, ⟨hnu2, hndf2, hv42⟩, hns2, by rw [hns2]; exact hs1_now⟩
    cases ps.prune with
    | empty _ => exact h2
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv hpr
      have hst' : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧
          (OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧ NoDueFailV4 ms st) ∧
          st.now = (LinkEffect.advancedLink s now).now ∧ st.now.val ≤ ms := by
        split at hst
        · obtain ⟨hi', hx', hnu', hndf', hv4'⟩ := htim_any h2.1 h2.2.1 h2.2.2.1.1 h2.2.2.1.2.1 h2.2.2.1.2.2 hs1_now hst
          have hnst := (Top.places_timers_inv h2.1 hst).2
          exact ⟨hi', hx', ⟨hnu', hndf', hv4'⟩, hnst.trans h2.2.2.2.1, by rw [hnst]; exact h2.2.2.2.2⟩
        · obtain rfl := Library.ok_inj hst; exact h2
      have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
      exact ⟨(Top.places_expire_anycast_owed_inv hst'.1 hexp).1,
        (Top.places_expire_anycast_owed_extra_inv hst'.2.1 hexp).1,
        ⟨owedUpNoUnreach_iff.mpr (by rw [hke.owed_up, hke.owed_up_start, hke.owed_up_len]; exact owedUpNoUnreach_iff.mp hst'.2.2.1.1),
         noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hke.nd]; exact noDueFailV6_iff.mp hst'.2.2.1.2.1),
         noDueFailV4_of_fields hst'.2.2.1.2.2 hke.neighbours hke.addresses_len hke.arp_due⟩,
        hke.now.trans hst'.2.2.2.1, by rw [hke.now]; exact hst'.2.2.2.2⟩
  have harp : ∀ {t u : PLink} {hd}, (OwedUpNoUnreach placesMem t ∧ NoDueFailV6 placesMem ms t ∧ NoDueFailV4 ms t) →
      t.now.val ≤ ms → LinkEffect.PrepareArp placesMem t.now t hd u →
      OwedUpNoUnreach placesMem u ∧ NoDueFailV6 placesMem ms u ∧ NoDueFailV4 ms u := by
    intro t u hd hct htnow ha
    cases ha with
    | quiet _ => exact hct
    | request hge hr =>
      cases (LinkEffect.request_header_effect placesMem t hd u).mp hr with
      | early _ => exact hct
      | scanned _ hfail hscan =>
        have hfn : ∀ n ∈ t.neighbours.val, LinkEffect.isPending n.kept = true →
            n.sent = ARP_ATTEMPTS → ∃ t0, n.asked = .At t0 ∧ ms < t0.val + 1000 := by
          rcases hct.2.2 with ⟨_, hlt⟩ | hfn
          · have : t.arp_due.val ≤ t.now.val := by scalar_tac
            omega
          · exact hfn
        have hnoop := places_fail_due_arp_noop_of_noDueFailV4 htnow hfn hfail
        rw [hnoop] at hscan
        have hfr := hscan.frame
        exact ⟨owedUpNoUnreach_iff.mpr (by rw [show u.owed_up = t.owed_up by rw [hfr], show u.owed_up_start = t.owed_up_start by rw [hfr], show u.owed_up_len = t.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hct.1),
          noDueFailV6_iff.mpr (by rw [show u.nd.cache = t.nd.cache by rw [hfr]]; exact noDueFailV6_iff.mp hct.2.1),
          Or.inr (by rw [show u.neighbours = t.neighbours by rw [hfr]]; exact hfn)⟩
  have h3 : OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧ NoDueFailV4 ms s' := by
    cases (LinkEffect.prepare_effect placesMem s now o s').mp h with
    | owed ps _ _ _ _ _ | nd ps _ _ _ _ _ => exact (hsettle ps).2.2.1
    | held ps _ hh => have hc3 := (hsettle ps).2.2.1; cases hh <;> exact hc3
    | @due _ _ s3 _ _ due _ ps _ _ _ _ _ _ ha =>
      obtain ⟨_, _, hc3, hns3, hn3⟩ := hsettle ps
      rw [← hns3] at ha; exact harp (t := { s3 with due := due }) hc3 hn3 ha
    | idle ps _ _ _ ha =>
      obtain ⟨_, _, hc3, hns3, hn3⟩ := hsettle ps
      rw [← hns3] at ha; exact harp hc3 hn3 ha
  exact ⟨h3.1, h3.2.1, h3.2.2, hndns', huns'⟩

theorem places_upCleanPoll_emit {s s' : PLink} {now : U64} {ms : Nat} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (hc : LinkUpCleanPoll ms s)
    (hnow_le : s.now.val ≤ ms) (hms : now.val = ms) (hms_lt : ms < U64.max - 1)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    LinkUpCleanPoll ms s' := by
  have hndns' := places_noDueForgetNoSource_emit hinv hc.2.2.2.1 hms h
  have huns' := places_noDueUnsendable6_emit hinv hc.2.2.2.2 h
  have hs1_now : (LinkEffect.advancedLink s now).now.val = ms := by
    have hv := LinkEffect.advancedNow_val s.now now
    change (LinkEffect.advancedNow s.now now).val = ms; omega
  have h3 : OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧ NoDueFailV4 ms s' :=
    places_emit_pres (P := fun t => OwedUpNoUnreach placesMem t ∧ NoDueFailV6 placesMem ms t ∧ NoDueFailV4 ms t)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
      (fun h0 e1 e2 e3 e4 e5 e5b _ _ _ _ e10 _ =>
        ⟨owedUpNoUnreach_iff.mpr (by rw [e1, e2, e3]; exact owedUpNoUnreach_iff.mp h0.1),
         noDueFailV6_iff.mpr (by rw [e10]; exact noDueFailV6_iff.mp h0.2.1),
         noDueFailV4_of_fields h0.2.2 e4 e5 e5b⟩)
      (fun _ hed => by
        obtain ⟨_, _, e1, e2, e3, e4, e5, e5b, _, _, _, e10, _, _⟩ := places_emit_dad_frame hed
        exact ⟨owedUpNoUnreach_iff.mpr (by rw [e1, e2, e3]; exact owedUpNoUnreach_iff.mp hc.1),
          noDueFailV6_iff.mpr (by rw [e10]; exact noDueFailV6_iff.mp hc.2.1),
          noDueFailV4_of_fields hc.2.2.1 e4 e5 e5b⟩)
      (fun _ _ hens => by
        obtain ⟨_, _, e1, e2, e3, e4, e5, e5b, _, _, _, _, _, _, en, dl, _, hback, hdl_inc⟩ := places_emit_ns_frame hens
        refine ⟨owedUpNoUnreach_iff.mpr (by rw [e1, e2, e3]; exact owedUpNoUnreach_iff.mp hc.1),
          noDueFailV6_iff.mpr fun n hn ha0 hf hinc hwn h3 => ?_,
          noDueFailV4_of_fields hc.2.2.1 e4 e5 e5b⟩
        rw [hback] at hn
        rcases List.mem_or_eq_of_mem_set hn with hm | rfl
        · exact noDueFailV6_iff.mp hc.2.1 n hm ha0 hf hinc hwn h3
        · have hv := hdl_inc hinc
          have hpos := hinv.retrans_pos; rw [hs1_now] at hv; dsimp only [LinkEffect.advancedLink] at hv ⊢; omega)
      (fun {s2 _ _ _} h2 h2now hwr => by
        obtain ⟨at', count, hwant, hlen, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem hwr
        by_cases heq : at' = count
        · rw [hsame heq]; exact h2
        · have hw := hoth heq
          obtain ⟨_, back, hasMut, n1, put, sent1, him, hrows⟩ := hw.rows
          change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (_, back) at hasMut
          rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
          let n1' : Neighbour := { n1 with kept := .Unresolved, sent := sent1, asked := .At s2.now }
          obtain ⟨_, _, hback⟩ := places_slice_index_mut_set _ him n1'
          refine ⟨owedUpNoUnreach_iff.mpr (by rw [hw.keeps.owed_up, hw.keeps.owed_up_start, hw.keeps.owed_up_len]; exact owedUpNoUnreach_iff.mp h2.1),
            noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hw.keeps.nd]; exact noDueFailV6_iff.mp h2.2.1), ?_⟩
          rcases h2.2.2 with ⟨h0, _⟩ | hfn
          · exfalso
            cases (LinkEffect.wanted_effect placesMem _ _ at').mp hwant with
            | unaddressed hlen2 _ => exact heq (Library.ok_inj (hlen2.symm.trans hlen))
            | scan _ hne0 _ => exact hne0 h0
          · refine Or.inr fun n hn hp h3 => ?_
            rw [hrows, hback] at hn
            rcases List.mem_or_eq_of_mem_set hn with hm | rfl
            · exact hfn n hm hp h3
            · exact ⟨_, rfl, by rw [h2now, hs1_now]; omega⟩)
      h
  exact ⟨h3.1, h3.2.1, h3.2.2, hndns', huns'⟩

/-! ## 2. `Link::arrive` preservation of `LinkUpCleanPoll` -/

private theorem places_owe_upClean {s s' : PLink} {item : Owed} {b : Bool}
    (h : Link.owe placesMem s item = ok (b, s')) :
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  unfold Link.owe at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem places_owe_nd_upClean {s s' : PLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd placesMem s out = ok (b, s')) :
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd = s.nd ∧ s'.neighbours = s.neighbours ∧
    s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  unfold discovery.Link.owe_nd at h; obtain ⟨bw, _, h⟩ := Library.bind_ok_inv h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact places_owe_upClean h
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem places_forget_failure_upClean {s s' : PLink} {addr : U32} {ms : Nat}
    (h : Link.forget_failure placesMem s addr = ok s') :
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd = s.nd ∧ s'.addresses_len = s.addresses_len ∧
    ((∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept = true →
        n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) →
      ∀ n ∈ s'.neighbours.val, LinkEffect.isPending n.kept = true →
        n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) := by
  have hloop : ∀ (k : Nat) (rows left : Slice Neighbour) (i : Usize),
      rows.val.length - i.val = k → i.val ≤ rows.val.length →
      Link.forget_failure_loop addr rows i = ok left →
      left.val.length = rows.val.length ∧
      ((∀ n ∈ rows.val, LinkEffect.isPending n.kept = true →
          n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) →
        ∀ n ∈ left.val, LinkEffect.isPending n.kept = true →
          n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) := by
    intro k; induction k with
    | zero =>
      intro rows left i _ _ hr
      rw [Link.forget_failure_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact ⟨rfl, id⟩
    | succ k ih =>
      intro rows left i _ _ hr
      have hlt : i < Slice.len rows := by scalar_tac
      rw [Link.forget_failure_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · obtain ⟨⟨n1, put⟩, him, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        obtain ⟨⟨r0, put0⟩, him0, hr0v, hput0v⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec rows i (by scalar_tac))
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (him.symm.trans him0)
        let r' : Neighbour := { n1 with failed := NO_NEIGHBOUR.failed }
        have hputval : (put r').val = rows.val.set i.val r' := by rw [hput0v]; simp [Slice.set, Slice.setAtNat]
        have hlen1 : (put r').val.length = rows.val.length := by rw [hputval, List.length_set]
        have hmem_n1 : n1 ∈ rows.val := by rw [hr0v]; exact List.getElem_mem (by omega)
        obtain ⟨hlenL, hfnL⟩ := ih (put r') left i1 (by omega) (by omega) hr
        refine ⟨hlenL.trans hlen1, fun h0 => hfnL fun n hn hp h3 => ?_⟩
        rw [hputval] at hn
        rcases List.mem_or_eq_of_mem_set hn with hm | rfl
        · exact h0 n hm hp h3
        · exact h0 n1 hmem_n1 hp h3
      · obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        exact ih rows left i1 (by omega) (by omega) hr
  cases (LinkEffect.forget_failure_effect placesMem s s' addr).mp h with
  | @ran _ left _ _ asMut hforgets _ =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    obtain ⟨hlenL, hfnL⟩ := hloop _ s.neighbours.to_slice left 0#usize rfl (Nat.zero_le _) hforgets
    have hback : (LinkLayerState.arrayMutBack s.neighbours left).val = left.val :=
      LinkLayerState.arrayMutBack_val _ _ (by rw [hlenL]; simp [Array.val_to_slice, s.neighbours.property])
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun hfn => by rw [hback]; exact hfnL (by simpa [Array.val_to_slice] using hfn)⟩

private theorem places_learn_upClean {s s' : PLink} {addr : U32} {link : Std.Array U8 6#usize}
    {now : U64} {ins : Insert} {ann : Announced} {b : Bool} {ms : Nat}
    (h : Link.merge placesMem s addr link now ins ann = ok (b, s')) :
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd = s.nd ∧ s'.addresses_len = s.addresses_len ∧
    ((∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept = true →
        n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) →
      ∀ n ∈ s'.neighbours.val, LinkEffect.isPending n.kept = true →
        n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000) := by
  cases (LinkEffect.merge_effect placesMem s addr link now ins ann b s').mp h with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, id⟩
  | full _ _ _ _ _ hforg _ _ => exact places_forget_failure_upClean hforg
  | @merged _ _ _ _ _ _ n put _ _ _ _ _ _ _ _ asMut write hrem =>
    change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    let n' : Neighbour := { n with link := link, «until» := LinkEffect.mergeUntil now s.keep_ms, updated := now }
    obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set s.neighbours write n'
    have hfr := ((LinkEffect.remember_neighbour_effect placesMem _ _ _).mp hrem).frame
    refine ⟨by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr], fun hfn nb hnb hp h3 => ?_⟩
    have hnb1 : nb ∈ (LinkLayerState.arrayMutBack s.neighbours (put n')).val := by rw [hfr] at hnb; exact hnb
    rw [hback] at hnb1
    rcases List.mem_or_eq_of_mem_set hnb1 with hm | rfl
    · exact hfn nb hm hp h3
    · exact hfn n (List.mem_of_getElem? hget) hp h3
  | @added _ _ _ _ before _ _ n put s1 _ _ _ _ _ _ hforg _ _ _ _ asMut write hrem =>
    obtain ⟨hou, host, hol, hc, had, hfn1⟩ := places_forget_failure_upClean (ms := ms) hforg
    change Array.Insts.CoreConvertAsMutSlice.as_mut s1.neighbours = ok (_, _) at asMut
    rw [LinkLayerState.array_as_mut_eq] at asMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj asMut
    let n' : Neighbour := LinkEffect.mergedRow n addr link (LinkEffect.mergeUntil now s.keep_ms) now before.1 before.2
    obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s1.neighbours write n'
    have hfr := ((LinkEffect.remember_neighbour_effect placesMem _ _ _).mp hrem).frame
    refine ⟨by rw [hfr]; exact hou, by rw [hfr]; exact host, by rw [hfr]; exact hol,
      by rw [hfr]; exact hc, by rw [hfr]; exact had, fun hfn nb hnb hp h3 => ?_⟩
    have hnb1 : nb ∈ (LinkLayerState.arrayMutBack s1.neighbours (put n')).val := by rw [hfr] at hnb; exact hnb
    rw [hback] at hnb1
    rcases List.mem_or_eq_of_mem_set hnb1 with hm | rfl
    · exact hfn1 hfn nb hm hp h3
    · simp [n', LinkEffect.mergedRow, LinkEffect.isPending] at hp

theorem places_arp_upClean {s s' : PLink} {now : U64} {p : Slice U8} {ms : Nat}
    (h : Link.arp placesMem s now p = ok s') :
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd = s.nd ∧ (NoDueFailV4 ms s → NoDueFailV4 ms s') := by
  have h1 : ∀ {st0 st1 : PLink} {a : U32} {l : Std.Array U8 6#usize} {i : Insert} {an : Announced} {b : Bool},
      st0.addresses_len ≠ 0#usize → Link.merge placesMem st0 a l now i an = ok (b, st1) →
      st1.addresses_len ≠ 0#usize ∧ st1.owed_up = st0.owed_up ∧ st1.owed_up_start = st0.owed_up_start ∧
      st1.owed_up_len = st0.owed_up_len ∧ st1.nd = st0.nd ∧ (NoDueFailV4 ms st0 → NoDueFailV4 ms st1) := by
    intro st0 st1 a l i an b hne0 hlrn
    obtain ⟨hou, host, hol, hca, had, hfn'⟩ := places_learn_upClean (ms := ms) hlrn
    refine ⟨had.symm ▸ hne0, hou, host, hol, hca, fun hv4 => ?_⟩
    rcases hv4 with ⟨h0, _⟩ | hfn
    · exact absurd h0 hne0
    · exact Or.inr (hfn' hfn)
  cases (LinkEffect.arp_effect placesMem s now p s').mp h with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _
  | groupSender _ _ _ _ _ | groupTarget _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, id⟩
  | elsewhere hdr _ _ _ _ _ hmerge _ =>
    obtain ⟨_, e1, e2, e3, e4, hv4⟩ := h1 hdr.addressed hmerge; exact ⟨e1, e2, e3, e4, hv4⟩
  | @toUs _ _ _ _ _ _ _ _ s2 _ hdr _ _ _ _ _ hmerge _ hadd hans =>
    obtain ⟨hne1, e1, e2, e3, e4, hv4_1⟩ := h1 hdr.addressed hmerge
    have h2 : s2.owed_up = s.owed_up ∧ s2.owed_up_start = s.owed_up_start ∧
        s2.owed_up_len = s.owed_up_len ∧ s2.nd = s.nd ∧ (NoDueFailV4 ms s → NoDueFailV4 ms s2) := by
      cases hadd with
      | merged => exact ⟨e1, e2, e3, e4, hv4_1⟩
      | added hlrn =>
        obtain ⟨_, f1, f2, f3, f4, hv4_2⟩ := h1 hne1 hlrn
        exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, fun hv => hv4_2 (hv4_1 hv)⟩
    cases hans with
    | other _ _ => exact h2
    | request _ howe =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := places_owe_upClean howe
      exact ⟨g1.trans h2.1, g2.trans h2.2.1, g3.trans h2.2.2.1, g4.trans h2.2.2.2.1,
        fun hv => noDueFailV4_of_fields (h2.2.2.2.2 hv) g5 g6 g7⟩

private theorem places_prune_owed_noUnreach {s s' : PLink} {now : U64} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (heth : s.medium = .Ethernet)
    (hnow_eq : now.val = min ms (U64.max - 1))
    (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hndns : NoDueForgetNoSource ms s) (huns : NoDueUnsendable6 ms s)
    (h : discovery.Link.prune_owed placesMem s now = ok s') :
    PlacesLinkInv s' ∧ Top.ExtraSettleInv s' ∧ s'.medium = .Ethernet ∧
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    NoDueForgetNoSource ms s' ∧ NoDueUnsendable6 ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  have hnow_le : now.val ≤ ms := by omega
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv h
  have hst' : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium = .Ethernet ∧
      OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧
      NoDueForgetNoSource ms st ∧ NoDueUnsendable6 ms st ∧
      st.neighbours = s.neighbours ∧ st.addresses_len = s.addresses_len ∧ st.arp_due = s.arp_due := by
    split at hst
    · obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_timers_noUnreach hinv hextra hnow_le hnu hndf hst
      have hx := Top.places_timers_extra_inv hinv hextra hst
      exact ⟨(Top.places_timers_inv hinv hst).1, hx.1, hx.2.2.1.trans heth, hnu', hndf',
        places_noDueForgetNoSource_timers hinv hextra hndns hnow_eq hst,
        places_noDueUnsendable6_timers hinv hextra huns hnow_le hst, hnb', had', hdue'⟩
    · obtain rfl := Library.ok_inj hst; exact ⟨hinv, hextra, heth, hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
  have hk := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
  exact ⟨(Top.places_expire_anycast_owed_inv hst'.1 hexp).1,
    (Top.places_expire_anycast_owed_extra_inv hst'.2.1 hexp).1,
    hk.medium.trans hst'.2.2.1,
    owedUpNoUnreach_iff.mpr (by rw [hk.owed_up, hk.owed_up_start, hk.owed_up_len]; exact owedUpNoUnreach_iff.mp hst'.2.2.2.1),
    noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hk.nd]; exact noDueFailV6_iff.mp hst'.2.2.2.2.1),
    noDueForgetNoSource_of_fields hst'.2.2.2.2.2.1 hk.owed_up hk.owed_up_start hk.owed_up_len
      (congrArg nd.Nd.cache hk.nd) (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd)
      (congrArg nd.Nd.retrans_ms hk.nd),
    noDueUnsendable6_of_fields hst'.2.2.2.2.2.2.1 (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd)
      (congrArg nd.Nd.cache hk.nd) (congrArg nd.Nd.retrans_ms hk.nd),
    hk.neighbours.trans hst'.2.2.2.2.2.2.2.1, hk.addresses_len.trans hst'.2.2.2.2.2.2.2.2.1, hk.arp_due.trans hst'.2.2.2.2.2.2.2.2.2⟩

private theorem places_found_duplicate_noUnreach {s s' : PLink} {at_ : Usize} {ms : Nat}
    (hinv : PlacesLinkInv s) (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hndns : NoDueForgetNoSource ms s) (huns : NoDueUnsendable6 ms s)
    (htent : ∃ o, at_.val < s.nd.own_len.val ∧ s.nd.own.val[at_.val]? = some o ∧ o.state = .Tentative)
    (h : discovery.Link.found_duplicate placesMem s at_ = ok s') :
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    NoDueForgetNoSource ms s' ∧ NoDueUnsendable6 ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  obtain ⟨o0, hat_lt, hoget, host⟩ := htent
  have huns' := places_noDueUnsendable6_found_duplicate hinv huns hat_lt
    (fun o hg => by rw [hoget] at hg; obtain rfl := Option.some.inj hg; rw [host]; intro hc; cases hc) h
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, back1⟩, ham1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok (_, back1) at ham1
  rw [LinkLayerState.array_as_mut_eq] at ham1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham1
  obtain ⟨⟨oa1, put1⟩, him1, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨hat8, hg1, hback1⟩ := places_slice_index_mut_set s.nd.own him1 { oa1 with state := .Duplicate }
  let t_own := LinkLayerState.arrayMutBack s.nd.own (put1 { oa1 with state := .Duplicate })
  obtain ⟨⟨_, back2⟩, ham2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  change Array.Insts.CoreConvertAsMutSlice.as_mut t_own = ok (_, back2) at ham2
  rw [LinkLayerState.array_as_mut_eq] at ham2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham2
  obtain ⟨⟨oa2, put2⟩, him2, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, hg2, hback2⟩ := places_slice_index_mut_set t_own him2 { oa2 with deadline := core.num.U64.MAX }
  simp only [lift, Std.bind_ok] at h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
  have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
  have hoa1_eq : oa1 = o0 := Option.some.inj (hg1.symm.trans hoget)
  have hoa2_eq : oa2 = { oa1 with state := .Duplicate } := by
    rw [hback1, List.getElem?_set_self hat8] at hg2; exact (Option.some.inj hg2).symm
  have hown_mid : (LinkLayerState.arrayMutBack t_own (put2 { oa2 with deadline := core.num.U64.MAX })).val =
      s.nd.own.val.set at_.val { o0 with state := .Duplicate, deadline := core.num.U64.MAX } := by
    rw [hback2, hback1, hoa2_eq, hoa1_eq, List.set_set]
  let nd_mid : Effect.Places.PNd :=
    { s.nd with
      own := LinkLayerState.arrayMutBack t_own (put2 { oa2 with deadline := core.num.U64.MAX })
      generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }
  have hndns_mid : NoDueForgetNoSource ms { s with nd := nd_mid } := by
    intro k hk addr hg
    obtain ⟨ha0, hasrc, hdad, hc⟩ := hndns k hk addr hg
    refine ⟨ha0, places_assigned_source_zero_of_own_step hinv.own_len_le rfl (fun j _ o1 o2 h1 h2 => ?_) hasrc,
      fun j hj o' hg' hst' => ?_, hc⟩
    · dsimp only at h2; rw [hown_mid] at h2
      by_cases hja : j = at_.val
      · subst hja; rw [List.getElem?_set_self hat8] at h2; obtain rfl := Option.some.inj h2
        have hoeq : o1 = o0 := Option.some.inj (h1.symm.trans hoget); subst hoeq
        exact ⟨rfl, rfl, ⟨(fun hc => by cases hc), (fun hc => by rw [host] at hc; cases hc)⟩⟩
      · rw [List.getElem?_set_ne (Ne.symm hja)] at h2
        have hoeq : o2 = o1 := Option.some.inj (h2.symm.trans h1); subst hoeq
        exact ⟨rfl, rfl, Iff.rfl⟩
    · dsimp only at hg'; rw [hown_mid] at hg'
      by_cases hja : j = at_.val
      · subst hja; rw [List.getElem?_set_self hat8] at hg'; obtain rfl := Option.some.inj hg'; cases hst'
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'; exact hdad j hj o' hg' hst'
  have hndns1 : NoDueForgetNoSource ms s1 :=
    places_noDueForgetNoSource_owe_up (Top.placesLinkInv_copy hinv) (fun _ hc0 => by cases hc0) hndns_mid howe
  have hnu1 : OwedUpNoUnreach placesMem s1 :=
    (places_owe_up_non_unreach_preserves (Top.placesLinkInv_copy hinv) trivial howe).1 hnu
  exact ⟨owedUpNoUnreach_iff.mpr (owedUpNoUnreach_iff.mp hnu1),
    noDueFailV6_iff.mpr (by dsimp only; rw [hkq .ndCache (by decide)]; exact noDueFailV6_iff.mp hndf),
    noDueForgetNoSource_of_fields hndns1 rfl rfl rfl rfl rfl rfl rfl, huns',
    hkq .neighbours (by decide), hkq .addressesLen (by decide), hkq .arpDue (by decide)⟩

private theorem places_nd_entry_some_mem {s : PLink} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry placesMem s.nd addr = ok (some b)) :
    ∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry = b := by
  unfold nd.Nd.entry at h
  obtain ⟨at_, hpl, h⟩ := Library.bind_ok_inv h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  have hlen8 : Slice.len s.nd.cache.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])
  by_cases h8 : at_ = Slice.len s.nd.cache.to_slice
  · rw [ite_eq_left h8] at h; cases Library.ok_inj h
  · rw [ite_eq_right h8] at h
    obtain ⟨row, hrow, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hrow
    have hlt8 : at_.val < 8 := by
      have := (Top.places_nd_place_spec hpl).1
      rw [hlen8] at h8; have : at_.val ≠ 8 := fun hc => h8 (UScalar.eq_of_val_eq hc); omega
    obtain ⟨_, hmap⟩ := (Top.places_nd_place_spec hpl).2.1 hlt8
    rw [hget] at hmap
    cases hf : row.failed with
    | true => rw [hf, ite_eq_left rfl] at h; cases Library.ok_inj h
    | false =>
      rw [hf, ite_eq_right Bool.false_ne_true] at h
      exact ⟨row, List.mem_of_getElem? hget, Option.some.inj hmap, hf, Option.some.inj (Library.ok_inj h)⟩

private theorem places_solicited_noUnreach {s s' : PLink} {now : U64} {ms : Nat}
    {env : ndwire.Envelope} {target : U128} {rd : ndwire.Read}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (heth : s.medium = .Ethernet)
    (hnow_eq : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hndns : NoDueForgetNoSource ms s) (huns : NoDueUnsendable6 ms s)
    (h : discovery.Link.solicited placesMem s now env target rd = ok s') :
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    NoDueForgetNoSource ms s' ∧ NoDueUnsendable6 ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  unfold discovery.Link.solicited at h
  obtain ⟨at', hown_pl, h⟩ := Library.bind_ok_inv h
  obtain ⟨at0, hown_pl0, hle_own⟩ := Top.places_own_place_ok s.nd target hinv.own_len_le
  obtain rfl := Library.ok_inj (hown_pl.symm.trans hown_pl0)
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left heq] at h; obtain rfl := Library.ok_inj h; exact ⟨hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
  · rw [ite_eq_right heq] at h
    have hat_lt : at'.val < s.nd.own_len.val := by have : at'.val ≠ s.nd.own_len.val := fun hc => heq (UScalar.eq_of_val_eq hc); omega
    obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨own, hown, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hoget⟩ := places_slice_get_eq s.nd.own hown
    obtain ⟨⟨_, b0⟩, hb0, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases b0 with
    | true =>
      have host : own.state = .Tentative := by
        cases hs : own.state with
        | Tentative => rfl
        | Assigned | Duplicate => rw [hs] at hb0; cases (Library.ok_pair_inj hb0).2
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true => simp only [↓reduceIte] at h; exact places_found_duplicate_noUnreach hinv hnu hndf hndns huns ⟨own, hat_lt, hoget, host⟩ h
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact ⟨hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact ⟨hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨b2, s1⟩, hadm, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
        have h1 : PlacesLinkInv s1 ∧ Top.ExtraSettleInv s1 ∧ OwedUpNoUnreach placesMem s1 ∧
            NoDueFailV6 placesMem ms s1 ∧ NoDueForgetNoSource ms s1 ∧ NoDueUnsendable6 ms s1 ∧
            s1.neighbours = s.neighbours ∧ s1.addresses_len = s.addresses_len ∧ s1.arp_due = s.arp_due := by
          cases (LinkEffect.admit_solicited_effect placesMem s now b2 s1).mp hadm with
          | run _ hpr _ =>
            cases hpr with
            | spare _ => exact ⟨hinv, hextra, hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
            | pruned _ hprune =>
              obtain ⟨hi1, hx1, _, hnu1, hndf1, hndns1, huns1, hnb1, had1, hdue1⟩ :=
                places_prune_owed_noUnreach hinv hextra heth (by omega) hnu hndf hndns huns hprune
              exact ⟨hi1, hx1, hnu1, hndf1, hndns1, huns1, hnb1, had1, hdue1⟩
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact h1.2.2
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨before, hentry, h⟩ := Library.bind_ok_inv h; obtain ⟨after1, hlearn, h⟩ := Library.bind_ok_inv h
          obtain ⟨s2, happ, h⟩ := Library.bind_ok_inv h
          obtain ⟨hnu2, hndf2, hnb2, had2, hdue2⟩ :=
            places_apply6_noUnreach h1.1 h1.2.2.1 h1.2.2.2.1 (by simp [LinkEffect.no_actions_eq]) happ
          have hlearn_cases : ∀ en, after1 = some en → en.reach = .Stale ∨ before = some en := by
            intro en hae
            unfold nd.ns_learn at hlearn
            split at hlearn
            · exact Or.inr (hae ▸ Library.ok_inj hlearn)
            · cases hslla : rd.slla with
              | none => rw [hslla] at hlearn; exact Or.inr (hae ▸ Library.ok_inj hlearn)
              | some _ =>
                rw [hslla] at hlearn
                cases hbef : before with
                | none =>
                  rw [hbef] at hlearn
                  exact Or.inl (by have := Option.some.inj (hae.symm.trans (Library.ok_inj hlearn).symm); rw [this])
                | some b =>
                  rw [hbef] at hlearn; dsimp only at hlearn
                  obtain ⟨_, _, hlearn⟩ := Library.bind_ok_inv hlearn
                  split at hlearn
                  · exact Or.inr (hae ▸ Library.ok_inj hlearn)
                  · exact Or.inl (by have := Option.some.inj (hae.symm.trans (Library.ok_inj hlearn).symm); rw [this])
          have hndns2 : NoDueForgetNoSource ms s2 := by
            refine places_noDueForgetNoSource_apply6 h1.1 h1.2.2.2.2.1 (fun en hae hnr ⟨k0, hk0, hg0⟩ => ?_) happ
            refine ⟨by simp [LinkEffect.no_actions_eq], ?_, fun _ => ⟨hnow_eq, hms_lt⟩⟩
            rcases hlearn_cases en hae with hst | hbef
            · rw [hst]; simp
            · obtain ⟨n, hn, hna, hnf, hne⟩ := places_nd_entry_some_mem (hbef ▸ hentry)
              have hnp := ((h1.2.2.2.2.1 k0 hk0 env.source hg0).2.2.2 n hn hna hnf (hne.symm ▸ hnr)).2.1
              rw [hne] at hnp; exact hnp
          have huns2 : NoDueUnsendable6 ms s2 := by
            refine places_noDueUnsendable6_apply6 h1.1 h1.2.1 h1.2.2.2.2.2.1 (fun en hae hinc => Or.inl ⟨by simp [LinkEffect.no_actions_eq], ?_⟩) happ
            rcases hlearn_cases en hae with hst | hbef
            · rw [hinc] at hst; cases hst
            · obtain ⟨n, hn, hna, hnf, hne⟩ := places_nd_entry_some_mem (hbef ▸ hentry)
              exact ⟨n, hn, hna, hnf, hne.symm ▸ hinc⟩
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
          cases o1 with
          | none =>
            obtain rfl := Library.ok_inj h
            exact ⟨hnu2, hndf2, hndns2, huns2, hnb2.trans h1.2.2.2.2.2.2.1, had2.trans h1.2.2.2.2.2.2.2.1, hdue2.trans h1.2.2.2.2.2.2.2.2⟩
          | some _ =>
            dsimp only at h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h <;> (
              obtain ⟨⟨_, _⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
              obtain rfl := Library.ok_inj h
              obtain ⟨hou, host, hol, hnd, hnb, had, hdue⟩ := places_owe_nd_upClean howe
              exact ⟨owedUpNoUnreach_iff.mpr (by rw [hou, host, hol]; exact owedUpNoUnreach_iff.mp hnu2),
                noDueFailV6_iff.mpr (by rw [hnd]; exact noDueFailV6_iff.mp hndf2),
                noDueForgetNoSource_of_fields hndns2 hou host hol (congrArg nd.Nd.cache hnd)
                  (congrArg nd.Nd.own hnd) (congrArg nd.Nd.own_len hnd) (congrArg nd.Nd.retrans_ms hnd),
                noDueUnsendable6_of_fields huns2 (congrArg nd.Nd.own hnd) (congrArg nd.Nd.own_len hnd)
                  (congrArg nd.Nd.cache hnd) (congrArg nd.Nd.retrans_ms hnd),
                hnb.trans (hnb2.trans h1.2.2.2.2.2.2.1),
                had.trans (had2.trans h1.2.2.2.2.2.2.2.1),
                hdue.trans (hdue2.trans h1.2.2.2.2.2.2.2.2)⟩)

private theorem places_advertised_noUnreach {s s' : PLink} {now : U64} {ms : Nat}
    {target : U128} {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hnow_eq : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (hnu : OwedUpNoUnreach placesMem s) (hndf : NoDueFailV6 placesMem ms s)
    (hndns : NoDueForgetNoSource ms s) (huns : NoDueUnsendable6 ms s)
    (h : discovery.Link.advertised placesMem s now target flags tlla = ok s') :
    OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
    NoDueForgetNoSource ms s' ∧ NoDueUnsendable6 ms s' ∧
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed),
      (do
        let before ← nd.Nd.entry placesMem s.nd target
        let (after1, actions) ← nd.na_update r sol ov tlla before
        let confirmed ← hcf
        discovery.Link.apply6 placesMem s now target after1 actions confirmed) = ok s' →
      OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem ms s' ∧
      NoDueForgetNoSource ms s' ∧ NoDueUnsendable6 ms s' ∧
      s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧ s'.arp_due = s.arp_due := by
    intro r sol ov hcf h1
    obtain ⟨before, hentry, h1⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨after1, act⟩, hupd, h1⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
    have hact_props : act.queued ≠ .Unreachable ∧ act.solicit = .Nothing ∧
        ∀ en, after1 = some en →
          en.reach = .Reachable ∨ en.reach = .Stale ∨ ∃ b, before = some b ∧ en.reach = b.reach := by
      unfold nd.na_update at hupd
      cases before with
      | none =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
        exact ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
        obtain ⟨⟨_, _⟩, hrc, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [↓reduceIte] at hupd; unfold nd.na_incomplete at hupd
          cases tlla with
          | none =>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            exact ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq],
              fun en hae => Or.inr (Or.inr ⟨b, rfl, by obtain rfl := Option.some.inj hae; exact hbrc.symm⟩)⟩
          | some _ =>
            dsimp only at hupd; obtain ⟨rc1, hrc1, hupd⟩ := Library.bind_ok_inv hupd
            obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            refine ⟨(by intro hc0; cases hc0), rfl, fun en hae => ?_⟩
            obtain rfl := Option.some.inj hae
            cases sol <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hrc1; obtain rfl := Library.ok_inj hrc1; simp)
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd; unfold nd.na_complete at hupd
          obtain ⟨⟨en1, changed⟩, hen1, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hen1_rc : en1.reach = b.reach := by
            cases tlla with
            | none => rw [← (Library.ok_pair_inj hen1).1, hbrc]
            | some _ => obtain ⟨_, _, hen1⟩ := Library.bind_ok_inv hen1; rw [← (Library.ok_pair_inj hen1).1, hbrc]
          obtain ⟨⟨en2, _⟩, hen2, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hen2_rc : en2.reach = b.reach := by
            cases tlla <;> (rw [← (Library.ok_pair_inj hen2).1]; exact hen1_rc)
          obtain ⟨act1, hact1, hupd⟩ := Library.bind_ok_inv hupd
          have hact1_p : act1.queued ≠ .Unreachable ∧ act1.solicit = .Nothing := by
            split at hact1 <;> (obtain rfl := Library.ok_inj hact1; simp [LinkEffect.no_actions_eq])
          obtain ⟨⟨_, rc1⟩, hrc1, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          have hrc1_p : rc1 = .Reachable ∨ rc1 = .Stale ∨ rc1 = b.reach := by
            split at hrc1
            · obtain ⟨⟨r_0, b_0⟩, hr0, hrc1⟩ := Library.bind_ok_inv hrc1; simp only [Std.uncurry_apply_pair] at hrc1
              obtain ⟨r_1, hr1, hrc1⟩ := Library.bind_ok_inv hrc1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrc1
              rw [hen2_rc] at hr0
              cases hbrc2 : b.reach <;> rw [hbrc2] at hr0 <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hr0 <;>
                simp only [Bool.false_eq_true, ↓reduceIte] at hr1 <;> obtain rfl := Library.ok_inj hr1 <;> simp
            · split at hrc1
              · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrc1; exact Or.inl rfl
              · split at hrc1
                · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrc1; exact Or.inr (Or.inl rfl)
                · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrc1; exact Or.inr (Or.inr hen2_rc)
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          split at hupd
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            exact ⟨hact1_p.1, hact1_p.2, fun en hae => by
              obtain rfl := Option.some.inj hae
              exact hrc1_p.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => Or.inr (Or.inr ⟨b, rfl, h⟩)))⟩
          · obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hupd
            exact ⟨hact1_p.1, hact1_p.2, fun en hae => by
              obtain rfl := Option.some.inj hae
              exact hrc1_p.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h => Or.inr (Or.inr ⟨b, rfl, h⟩)))⟩
    obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_apply6_noUnreach hinv hnu hndf hact_props.1 h1
    refine ⟨hnu', hndf', ?_, ?_, hnb', had', hdue'⟩
    · refine places_noDueForgetNoSource_apply6 hinv hndns (fun en hae hnr ⟨k0, hk0, hg0⟩ => ?_) h1
      refine ⟨hact_props.2.1, ?_, fun _ => ⟨hnow_eq, hms_lt⟩⟩
      rcases hact_props.2.2 en hae with hrc | hst | ⟨b, hbef, hreq⟩
      · rw [hrc]; simp
      · rw [hst]; simp
      · obtain ⟨n, hn, hna, hnf, hne⟩ := places_nd_entry_some_mem (hbef ▸ hentry)
        have hnp := ((hndns k0 hk0 target hg0).2.2.2 n hn hna hnf (by rw [hne, ← hreq]; exact hnr)).2.1
        rw [hreq, ← hne]; exact hnp
    · refine places_noDueUnsendable6_apply6 hinv hextra huns (fun en hae hinc => Or.inl ⟨hact_props.2.1, ?_⟩) h1
      rcases hact_props.2.2 en hae with hrc | hst | ⟨b, hbef, hreq⟩
      · rw [hinc] at hrc; cases hrc
      · rw [hinc] at hst; cases hst
      · obtain ⟨n, hn, hna, hnf, hne⟩ := places_nd_entry_some_mem (hbef ▸ hentry)
        exact ⟨n, hn, hna, hnf, by rw [hne, ← hreq]; exact hinc⟩
  unfold discovery.Link.advertised at h
  obtain ⟨at', _, h⟩ := Library.bind_ok_inv h
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at h
    obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨own, hown, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hoget⟩ := places_slice_get_eq s.nd.own hown
    obtain ⟨⟨_, b0⟩, hb0, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases b0 with
    | true =>
      have host : own.state = .Tentative := by
        cases hs : own.state with
        | Tentative => rfl
        | Assigned | Duplicate => rw [hs] at hb0; cases (Library.ok_pair_inj hb0).2
      simp only [↓reduceIte] at h; exact places_found_duplicate_noUnreach hinv hnu hndf hndns huns ⟨own, hlt, hoget, host⟩ h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
      cases b1 with
      | true => simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact ⟨hnu, hndf, hndns, huns, rfl, rfl, rfl⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hna r sol ov _ h
  · rw [ite_eq_right hlt] at h; exact hna r sol ov _ h

/-- `Link::arrive` preserves `LinkUpCleanPoll ms` whenever `now.val = ms`,
`s.now.val ≤ ms`, and `ms + 5000 < U64.max`. -/
theorem places_arrive_upCleanPoll {s s' : PLink} {now : U64} {ms : Nat}
    {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hc : LinkUpCleanPoll ms s)
    (hnow_le : s.now.val ≤ ms) (hms : now.val = ms) (hms_lt : ms + 5000 < U64.max)
    (hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      placesMem s now below = ok (a, s')) :
    LinkUpCleanPoll ms s' := by
  have hclient : ∀ {s1 : PLink} {src : Std.Array U8 6#usize} {kind : U16}
      {cast : fictionet_interface_packets.LinkCast} {bytes : Slice U8},
      PlacesLinkInv s1 → Top.ExtraSettleInv s1 → s1.medium = .Ethernet →
      s1.now.val = ms → LinkUpCleanPoll ms s1 →
      Link.client placesMem s1 src kind cast bytes = ok (a, s') →
      LinkUpCleanPoll ms s' := by
    intro s1 src kind cast bytes hi1 hx1 hm1 hn1 hc1 hcli
    unfold Link.client at hcli
    obtain ⟨bown, _, hcli⟩ := Library.bind_ok_inv hcli
    cases bown with
    | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcli
      obtain ⟨o, _, hcli⟩ := Library.bind_ok_inv hcli
      cases o with
      | none =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨s2, ha, hcli⟩ := Library.bind_ok_inv hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli
          unfold Link.arp_frame at ha
          obtain ⟨sl0, hsl0, ha⟩ := Library.bind_ok_inv ha
          change Array.Insts.CoreConvertAsRefSlice.as_ref s1.owed = ok sl0 at hsl0
          rw [LinkLayerState.array_as_ref_eq] at hsl0; obtain rfl := Library.ok_inj hsl0
          obtain ⟨sA, hsA, ha⟩ := Library.bind_ok_inv ha
          have hA : LinkUpCleanPoll ms sA := by
            split at hsA
            · obtain ⟨st, hst, hpr⟩ := Library.bind_ok_inv hsA
              have hst' : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium = .Ethernet ∧ LinkUpCleanPoll ms st := by
                split at hst
                · obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_timers_noUnreach hi1 hx1 (by omega) hc1.1 hc1.2.1 hst
                  have hx := Top.places_timers_extra_inv hi1 hx1 hst
                  exact ⟨(Top.places_timers_inv hi1 hst).1, hx.1, hx.2.2.1.trans hm1,
                    hnu', hndf', noDueFailV4_of_fields hc1.2.2.1 hnb' had' hdue',
                    places_noDueForgetNoSource_timers hi1 hx1 hc1.2.2.2.1 (by omega) hst,
                    places_noDueUnsendable6_timers hi1 hx1 hc1.2.2.2.2 (by omega) hst⟩
                · obtain rfl := Library.ok_inj hst; exact ⟨hi1, hx1, hm1, hc1⟩
              obtain ⟨_, _, _, hnuA, hndfA, hndnsA, hunsA, hnbA, hadA, hdueA⟩ :=
                places_prune_owed_noUnreach hst'.1 hst'.2.1 hst'.2.2.1 (by omega)
                  hst'.2.2.2.1 hst'.2.2.2.2.1 hst'.2.2.2.2.2.2.1 hst'.2.2.2.2.2.2.2 hpr
              exact ⟨hnuA, hndfA, noDueFailV4_of_fields hst'.2.2.2.2.2.1 hnbA hadA hdueA, hndnsA, hunsA⟩
            · obtain rfl := Library.ok_inj hsA; exact hc1
          obtain ⟨_, _, ha⟩ := Library.bind_ok_inv ha
          dsimp only at ha
          split at ha
          · obtain ⟨_, _, ha⟩ := Library.bind_ok_inv ha
            split at ha
            · obtain rfl := Library.ok_inj ha; exact hA
            · obtain ⟨e1, e2, e3, e4, hv4'⟩ := places_arp_upClean (ms := ms) ha
              exact ⟨owedUpNoUnreach_iff.mpr (by rw [e1, e2, e3]; exact owedUpNoUnreach_iff.mp hA.1),
                noDueFailV6_iff.mpr (by rw [e4]; exact noDueFailV6_iff.mp hA.2.1), hv4' hA.2.2.1,
                noDueForgetNoSource_of_fields hA.2.2.2.1 e1 e2 e3 (congrArg nd.Nd.cache e4)
                (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4) (congrArg nd.Nd.retrans_ms e4),
                noDueUnsendable6_of_fields hA.2.2.2.2 (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4)
                  (congrArg nd.Nd.cache e4) (congrArg nd.Nd.retrans_ms e4)⟩
          · obtain ⟨e1, e2, e3, e4, hv4'⟩ := places_arp_upClean (ms := ms) ha
            exact ⟨owedUpNoUnreach_iff.mpr (by rw [e1, e2, e3]; exact owedUpNoUnreach_iff.mp hA.1),
              noDueFailV6_iff.mpr (by rw [e4]; exact noDueFailV6_iff.mp hA.2.1), hv4' hA.2.2.1,
              noDueForgetNoSource_of_fields hA.2.2.2.1 e1 e2 e3 (congrArg nd.Nd.cache e4)
                (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4) (congrArg nd.Nd.retrans_ms e4),
              noDueUnsendable6_of_fields hA.2.2.2.2 (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4)
                (congrArg nd.Nd.cache e4) (congrArg nd.Nd.retrans_ms e4)⟩
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
      | some _ =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨bdis, _, hcli⟩ := Library.bind_ok_inv hcli
          cases bdis with
          | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcli
            obtain ⟨⟨_, s2⟩, hd, hcli⟩ := Library.bind_ok_inv hcli; simp only [Std.uncurry_apply_pair] at hcli
            have hdisc : LinkUpCleanPoll ms s2 := by
              unfold discovery.Link.discovery at hd
              obtain ⟨bdis2, _, hd⟩ := Library.bind_ok_inv hd
              cases bdis2 with
              | true => simp only [↓reduceIte] at hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hc1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hd
                obtain ⟨o2, _, hd⟩ := Library.bind_ok_inv hd
                cases o2 with
                | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hc1
                | some _ =>
                  dsimp only at hd; obtain ⟨sA, hsA, hd⟩ := Library.bind_ok_inv hd
                  have hA : PlacesLinkInv sA ∧ Top.ExtraSettleInv sA ∧ sA.medium = .Ethernet ∧ LinkUpCleanPoll ms sA := by
                    split at hsA
                    · obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_timers_noUnreach hi1 hx1 (by omega) hc1.1 hc1.2.1 hsA
                      have hx := Top.places_timers_extra_inv hi1 hx1 hsA
                      exact ⟨(Top.places_timers_inv hi1 hsA).1, hx.1, hx.2.2.1.trans hm1,
                        hnu', hndf', noDueFailV4_of_fields hc1.2.2.1 hnb' had' hdue',
                        places_noDueForgetNoSource_timers hi1 hx1 hc1.2.2.2.1 (by omega) hsA,
                        places_noDueUnsendable6_timers hi1 hx1 hc1.2.2.2.2 (by omega) hsA⟩
                    · obtain rfl := Library.ok_inj hsA; exact ⟨hi1, hx1, hm1, hc1⟩
                  obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                  obtain ⟨⟨_, _⟩, _, hd⟩ := Library.bind_ok_inv hd
                  simp only [Std.uncurry_apply_pair] at hd
                  obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                  split at hd
                  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hA.2.2.2
                  · obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨ord, _, hd⟩ := Library.bind_ok_inv hd
                    cases ord with
                    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hA.2.2.2
                    | some rd =>
                      dsimp only at hd; obtain ⟨sB, hsB, hd⟩ := Library.bind_ok_inv hd
                      have hB : PlacesLinkInv sB ∧ Top.ExtraSettleInv sB ∧ sB.medium = .Ethernet ∧ LinkUpCleanPoll ms sB := by
                        split at hsB
                        · have hk := LinkEffect.expire_anycast_owed_keeps_parts placesMem hsB
                          exact ⟨(Top.places_expire_anycast_owed_inv hA.1 hsB).1,
                            (Top.places_expire_anycast_owed_extra_inv hA.2.1 hsB).1,
                            hk.medium.trans hA.2.2.1,
                            owedUpNoUnreach_iff.mpr (by rw [hk.owed_up, hk.owed_up_start, hk.owed_up_len]; exact owedUpNoUnreach_iff.mp hA.2.2.2.1),
                            noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hk.nd]; exact noDueFailV6_iff.mp hA.2.2.2.2.1),
                            noDueFailV4_of_fields hA.2.2.2.2.2.1 hk.neighbours hk.addresses_len hk.arp_due,
                            noDueForgetNoSource_of_fields hA.2.2.2.2.2.2.1 hk.owed_up hk.owed_up_start hk.owed_up_len
                              (congrArg nd.Nd.cache hk.nd) (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd)
                              (congrArg nd.Nd.retrans_ms hk.nd),
                            noDueUnsendable6_of_fields hA.2.2.2.2.2.2.2 (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd)
                              (congrArg nd.Nd.cache hk.nd) (congrArg nd.Nd.retrans_ms hk.nd)⟩
                        · obtain rfl := Library.ok_inj hsB; exact hA
                      cases hrh : rd.header with
                      | RouterSolicitation =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hrs, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.router_solicited at hrs
                        obtain ⟨_, _, hrs⟩ := Library.bind_ok_inv hrs
                        split at hrs
                        · obtain rfl := Library.ok_inj hrs; exact hB.2.2.2
                        · obtain ⟨before, hentry, hrs⟩ := Library.bind_ok_inv hrs
                          obtain ⟨o1, hlearn, hrs⟩ := Library.bind_ok_inv hrs
                          cases o1 with
                          | none => obtain rfl := Library.ok_inj hrs; exact hB.2.2.2
                          | some entry =>
                            have hlearn_cases : entry.reach = .Stale ∨ before = some entry := by
                              unfold nd.ns_learn at hlearn; split at hlearn
                              · exact Or.inr (Library.ok_inj hlearn)
                              · cases hslla : rd.slla with
                                | none => rw [hslla] at hlearn; exact Or.inr (Library.ok_inj hlearn)
                                | some _ =>
                                  rw [hslla] at hlearn; cases before with
                                  | none => exact Or.inl (by have := Option.some.inj (Library.ok_inj hlearn); rw [← this])
                                  | some _ =>
                                    obtain ⟨_, _, hlearn⟩ := Library.bind_ok_inv hlearn; split at hlearn
                                    · exact Or.inr (Library.ok_inj hlearn)
                                    · exact Or.inl (by have := Option.some.inj (Library.ok_inj hlearn); rw [← this])
                            have hnu2 := places_apply6_noUnreach hB.1 hB.2.2.2.1 hB.2.2.2.2.1 (by simp [LinkEffect.no_actions_eq]) hrs
                            refine ⟨hnu2.1, hnu2.2.1, noDueFailV4_of_fields hB.2.2.2.2.2.1 hnu2.2.2.1 hnu2.2.2.2.1 hnu2.2.2.2.2, ?_, ?_⟩
                            · refine places_noDueForgetNoSource_apply6 hB.1 hB.2.2.2.2.2.2.1 (fun en hae hnr ⟨k0, hk0, hg0⟩ => ?_) hrs
                              obtain rfl := Option.some.inj hae
                              refine ⟨by simp [LinkEffect.no_actions_eq], ?_, fun _ => ⟨by omega, by omega⟩⟩
                              rcases hlearn_cases with hst | hbef
                              · rw [hst]; simp
                              · obtain ⟨n, hn, hna, hnf, hne⟩ := places_nd_entry_some_mem (b := entry) (hbef ▸ hentry)
                                have hnp := ((hB.2.2.2.2.2.2.1 k0 hk0 _ hg0).2.2.2 n hn hna hnf (by rw [hne]; exact hnr)).2.1
                                rw [hne] at hnp; exact hnp
                            · refine places_noDueUnsendable6_apply6 hB.1 hB.2.1 hB.2.2.2.2.2.2.2 (fun en hae hinc => Or.inl ⟨by simp [LinkEffect.no_actions_eq], ?_⟩) hrs
                              obtain rfl := Option.some.inj hae
                              rcases hlearn_cases with hst | hbef
                              · rw [hst] at hinc; cases hinc
                              · exact places_nd_entry_some_mem (b := entry) (hbef ▸ hentry) |>.elim fun n ⟨hn, hna, hnf, hne⟩ => ⟨n, hn, hna, hnf, by rw [hne]; exact hinc⟩
                      | RouterAdvertisement _ _ _ _ _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hra, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.router_advertised at hra
                        rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hra
                        obtain rfl := Library.ok_inj hra; exact hB.2.2.2
                      | Redirect _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hred, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.redirected at hred
                        rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hred
                        obtain rfl := Library.ok_inj hred; exact hB.2.2.2
                      | NeighborSolicitation _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hsol, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        obtain ⟨hnu3, hndf3, hndns3, huns3, hnb3, had3, hdue3⟩ :=
                          places_solicited_noUnreach hB.1 hB.2.1 hB.2.2.1 hn1 hms_lt
                            hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2 hsol
                        exact ⟨hnu3, hndf3, noDueFailV4_of_fields hB.2.2.2.2.2.1 hnb3 had3 hdue3, hndns3, huns3⟩
                      | NeighborAdvertisement _ _ _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hadv, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        obtain ⟨hnu3, hndf3, hndns3, huns3, hnb3, had3, hdue3⟩ :=
                          places_advertised_noUnreach hB.1 hB.2.1 hn1 hms_lt
                            hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2 hadv
                        exact ⟨hnu3, hndf3, noDueFailV4_of_fields hB.2.2.2.2.2.1 hnb3 had3 hdue3, hndns3, huns3⟩
            split at hcli <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hdisc)
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hc1
  have hcall_eq : ∀ {now1 : U64}, fictionet_core.layer.call_time now = ok now1 → now1 = now := fun htime => by
    unfold fictionet_core.layer.call_time at htime
    have hlt_max : now < core.num.U64.MAX := by
      have hm : core.num.U64.MAX.val = 18446744073709551615 := by simp [core.num.U64.MAX, U64.rMax]
      scalar_tac
    rw [ite_eq_left hlt_max] at htime; exact (Library.ok_inj htime).symm
  have hadv_now : (LinkEffect.advancedLink s now).now = now := by
    change LinkEffect.advancedNow s.now now = now
    have hcall : Machines.callNow now = now :=
      UScalar.eq_of_val_eq (by rw [Machines.callNow_val]; omega)
    unfold LinkEffect.advancedNow; rw [hcall]
    by_cases hgt : now > s.now
    · rw [ite_eq_left hgt]
    · rw [ite_eq_right hgt]; exact UScalar.eq_of_val_eq (by scalar_tac)
  cases LinkEffect.arrive_to_run placesMem s now below (a, s') hrun with
  | overLimitIp _ _ _ | ip _ _ _ _ => exact hc
  | overLimitEth _ hmed hadv _ | fast4 _ hmed hadv _ _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy, LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; exact hc
  | @short now1 s1 _ htime hmed hadv _ _ _ hshort =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy] at hadv; obtain rfl := (hcall_eq htime).symm
    have hi1 := Effect.Interface.places_advance_inv hinv hadv
    have hx1 := Top.places_advance_extra_inv hextra hadv
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem s now))
    have hm1 : s1.medium = .Ethernet := by rw [hs1_eq]; exact hmed
    have hn1 : s1.now.val = ms := by rw [hs1_eq, hadv_now]; exact hms
    have hc1 : LinkUpCleanPoll ms s1 := by rw [hs1_eq]; exact hc
    rcases LinkEffect.arrive_short_client_or_drop hshort with heq | ⟨_, _, _, _, hcli⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact hc1
    · exact hclient hi1 hx1 hm1 hn1 hc1 hcli
  | @eth now1 s1 _ htime hmed hadv _ hethRun _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at hmed; subst hmed; rfl
    rw [hcopy] at hadv; obtain rfl := (hcall_eq htime).symm
    have hi1 := Effect.Interface.places_advance_inv hinv hadv
    have hx1 := Top.places_advance_extra_inv hextra hadv
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem s now))
    have hm1 : s1.medium = .Ethernet := by rw [hs1_eq]; exact hmed
    have hn1 : s1.now.val = ms := by rw [hs1_eq, hadv_now]; exact hms
    have hc1 : LinkUpCleanPoll ms s1 := by rw [hs1_eq]; exact hc
    cases hethRun with
    | decodeErr _ | tagged _ _ | otherUnicast _ _ _ _ | llc _ _ _ _ _ _ => exact hc1
    | client _ _ _ _ _ _ _ hcli => exact hclient hi1 hx1 hm1 hn1 hc1 hcli

end RouterProofs.Contained.Link
