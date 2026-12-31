import RouterProofs.Contained.Link.PlacesCredit
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.MarkKept.EveryCall
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.OweParameters
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.Apply6

/-! # Frame and one-slot update lemmas for `discovery::Link::timers` on `Places`

Proves unconditional `now` and field-preservation lemmas across `forget6`,
`fail_resolution6`, `apply6`, `timers`, `prepare`, `emit`, `want`, and
`PrepareSettle`, plus the one-slot cache characterization for `apply6`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem places_forget6_now_and_fields {s s' : PLink} {at_ : Usize}
    (h : discovery.Link.forget6 placesMem s at_ = ok s') :
    s'.now = s.now ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    s'.nd.cache.val = s.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6 := by
  unfold discovery.Link.forget6 at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨ev, hev, h⟩ := Library.bind_ok_inv h
  obtain ⟨hlt, _⟩ := places_slice_get_eq s.nd.cache hev
  obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
  unfold discovery.Link.note_ns_evicted at hnote
  obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
  obtain ⟨⟨_, back⟩, hasMut, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache = ok (_, back) at hasMut
  rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
  obtain ⟨wr, hupd, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at_ nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice]; rw [s.nd.cache.property] at hlt; exact hlt))
  obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, Array.val_to_slice, List.length_set]; exact s.nd.cache.property),
    hwr'v, Slice.set_val_eq, Array.val_to_slice]

theorem places_routers_changed_mono {s s' : PLink} {by_ : U64}
    (h : discovery.Link.routers_changed placesMem s by_ = ok s') :
    s'.now = s.now ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.nd.cache = s.nd.cache ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (LinkEffect.owe_parameters_effect placesMem _ _).mp h with
    | full _ _ => exact ⟨rfl, le_refl _, rfl, rfl, rfl, rfl⟩
    | told _ hqu =>
      cases hqu with
      | @queued _ _ len _ _ _ _ _ _ _ _ hcnt =>
        dsimp only at hcnt
        exact ⟨rfl, by dsimp only; omega, rfl, rfl, rfl, rfl⟩
  · obtain rfl := Library.ok_inj h; exact ⟨rfl, le_refl _, rfl, rfl, rfl, rfl⟩

theorem places_fail_resolution6_fields {s s' : PLink} {now : U64} {addr : U128}
    (hrun : discovery.Link.fail_resolution6 placesMem s now addr = ok s') :
    s'.now = s.now ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (s'.owed_up_len.val < 32 →
      ∃ at' : Usize, nd.Nd.place placesMem s.nd addr = ok at' ∧
        (at'.val < 8 →
          (∀ m, m ≠ at'.val → s'.nd.cache.val[m]? = s.nd.cache.val[m]?) ∧
          ∀ r0 r1, s.nd.cache.val[at'.val]? = some r0 → s'.nd.cache.val[at'.val]? = some r1 →
            r1.failed = true ∧ r1.address = r0.address) ∧
        (¬ at'.val < 8 → s'.nd.cache = s.nd.cache)) ∧
    (∀ m < 8, ∀ r0 r1, s.nd.cache.val[m]? = some r0 → s'.nd.cache.val[m]? = some r1 →
      r1.address = r0.address) ∧
    (∀ m < 8, s'.nd.cache.val[m]? ≠ s.nd.cache.val[m]? →
      ∃ at' : Usize, nd.Nd.place placesMem s.nd addr = ok at' ∧ m = at'.val) := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at', hpl0, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst hcap32
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases b with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hrun; obtain rfl := Library.ok_inj hrun
    cases (LinkEffect.queue_up_effect placesMem s _ 32#usize false s1).mp hqu with
    | full hfull =>
      have h32 : (32#usize).val = 32 := rfl
      exact ⟨rfl, le_refl _, rfl, rfl, rfl, fun hlt => by omega,
        fun _ _ _ _ h0 h1 => by rw [h0] at h1; exact congrArg _ (Option.some.inj h1).symm,
        fun _ _ hd => absurd rfl hd⟩
  | true =>
    rw [ite_eq_left rfl] at hrun
    have hq : s1.now = s.now ∧ s1.owed_up_len.val = s.owed_up_len.val + 1 ∧ s1.nd = s.nd := by
      cases (LinkEffect.queue_up_effect placesMem s _ 32#usize true s1).mp hqu with
      | @queued _ _ len _ _ _ _ _ _ _ _ hcnt => exact ⟨rfl, hcnt, rfl⟩
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkpass := LinkEffect.pass_router_keeps_parts placesMem hpass
    have h2_c : s2.nd.cache = s.nd.cache := hkdrop.nd_cache.trans (congrArg nd.Nd.cache hq.2.2)
    have h2_f : s2.now = s.now ∧ s2.owed_up_len = s1.owed_up_len ∧
        s2.nd.own = s.nd.own ∧ s2.nd.own_len = s.nd.own_len ∧ s2.nd.retrans_ms = s.nd.retrans_ms :=
      ⟨hkdrop.now.trans hq.1, hkdrop.owed_up_len,
       hkdrop.nd_own.trans (congrArg nd.Nd.own hq.2.2),
       hkdrop.nd_own_len.trans (congrArg nd.Nd.own_len hq.2.2),
       hkdrop.nd_retrans_ms.trans (congrArg nd.Nd.retrans_ms hq.2.2)⟩
    have hpass_ow : s3.owed_up_len.val ≤ s'.owed_up_len.val := by
      unfold discovery.Link.pass_router at hpass
      obtain ⟨_, _, hpass⟩ := Library.bind_ok_inv hpass
      obtain ⟨_, _, hpass⟩ := Library.bind_ok_inv hpass
      split at hpass
      · obtain rfl := Library.ok_inj hpass; exact le_refl _
      · obtain ⟨_, _, hpass⟩ := Library.bind_ok_inv hpass
        obtain ⟨_, _, hpass⟩ := Library.bind_ok_inv hpass
        exact (places_routers_changed_mono hpass).2.1
    have hp_f : s'.now = s3.now ∧ s3.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.nd.cache = s3.nd.cache ∧
        s'.nd.own = s3.nd.own ∧ s'.nd.own_len = s3.nd.own_len ∧ s'.nd.retrans_ms = s3.nd.retrans_ms :=
      ⟨hkpass.now, hpass_ow, hkpass.nd_cache, hkpass.nd_own, hkpass.nd_own_len, hkpass.nd_retrans_ms⟩
    by_cases hat8 : at' < 8#usize
    · rw [ite_eq_left hat8] at hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨⟨_, back⟩, hasMut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, back) at hasMut
      rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
      obtain ⟨⟨r0, put⟩, him, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
      let r0' : nd.Neighbour6 := { r0 with deadline := dl, failed := true }
      obtain ⟨_, hget2, hback⟩ := places_slice_index_mut_set s2.nd.cache him r0'
      have hks := LinkEffect.schedule_keeps_parts placesMem hs3
      have hc3 : s3.nd.cache.val = s.nd.cache.val.set at'.val r0' := by
        rw [hks.nd_cache]; dsimp only; rw [hback, h2_c]
      have hatlt : at'.val < 8 := hat8
      refine ⟨hp_f.1.trans (hks.now.trans h2_f.1), by have := hp_f.2.1; rw [hks.owed_up_len, h2_f.2.1] at this; omega,
        hp_f.2.2.2.1.trans (hks.nd_own.trans h2_f.2.2.1),
        hp_f.2.2.2.2.1.trans (hks.nd_own_len.trans h2_f.2.2.2.1),
        hp_f.2.2.2.2.2.trans (hks.nd_retrans_ms.trans h2_f.2.2.2.2),
        fun _ => ⟨at', hpl0, fun _ =>
          ⟨fun m hne => by rw [hp_f.2.2.1, hc3, List.getElem?_set_ne (Ne.symm hne)],
           fun ra rb ha hb => by
             rw [hp_f.2.2.1, hc3, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hatlt)] at hb
             obtain rfl := Option.some.inj hb
             rw [h2_c] at hget2; rw [ha] at hget2; obtain rfl := Option.some.inj hget2
             exact ⟨rfl, rfl⟩⟩, fun hna => absurd hatlt hna⟩,
        fun m _ ra rb ha hb => by
          by_cases hm : m = at'.val
          · subst hm; rw [hp_f.2.2.1, hc3, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hatlt)] at hb
            obtain rfl := Option.some.inj hb
            rw [h2_c] at hget2; rw [ha] at hget2; obtain rfl := Option.some.inj hget2; rfl
          · rw [hp_f.2.2.1, hc3, List.getElem?_set_ne (Ne.symm hm), ha] at hb
            exact congrArg _ (Option.some.inj hb).symm,
        fun m _ hdiff => by
          by_cases hm : m = at'.val
          · exact ⟨at', hpl0, hm⟩
          · exact absurd (by rw [hp_f.2.2.1, hc3, List.getElem?_set_ne (Ne.symm hm)]) hdiff⟩
    · rw [ite_eq_right hat8] at hs3; obtain rfl := Library.ok_inj hs3
      have hc' : s'.nd.cache = s.nd.cache := hp_f.2.2.1.trans h2_c
      refine ⟨hp_f.1.trans h2_f.1, by have := hp_f.2.1; rw [h2_f.2.1] at this; omega,
        hp_f.2.2.2.1.trans h2_f.2.2.1, hp_f.2.2.2.2.1.trans h2_f.2.2.2.1,
        hp_f.2.2.2.2.2.trans h2_f.2.2.2.2,
        fun _ => ⟨at', hpl0, fun hlt => absurd (show at' < 8#usize from hlt) hat8, fun _ => hc'⟩,
        fun m _ ra rb ha hb => by rw [hc', ha] at hb; exact congrArg _ (Option.some.inj hb).symm,
        fun m _ hdiff => absurd (by rw [hc']) hdiff⟩

theorem places_apply6_routers_keeps {s s1 : PLink} {addr : U128} {rs : nd.Routers}
    (hr : LinkEffect.Apply6Routers placesMem s addr rs s1) :
    s1.now = s.now ∧ s.owed_up_len.val ≤ s1.owed_up_len.val ∧ s1.nd.cache = s.nd.cache ∧
    s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧ s1.nd.retrans_ms = s.nd.retrans_ms := by
  cases hr with
  | keep => exact ⟨rfl, le_refl _, rfl, rfl, rfl, rfl⟩
  | remove _ hrem =>
    have hk := LinkEffect.remove_router_keeps_parts placesMem hrem
    have hle : s.owed_up_len.val ≤ s1.owed_up_len.val := by
      unfold discovery.Link.remove_router at hrem
      split at hrem
      · obtain rfl := Library.ok_inj hrem; exact le_refl _
      · obtain ⟨⟨_, _⟩, _, hrem⟩ := Library.bind_ok_inv hrem; simp only [Std.uncurry_apply_pair] at hrem
        obtain ⟨⟨_, _⟩, _, hrem⟩ := Library.bind_ok_inv hrem; simp only [Std.uncurry_apply_pair] at hrem
        obtain ⟨_, _, hrem⟩ := Library.bind_ok_inv hrem
        exact (places_routers_changed_mono hrem).2.1
    exact ⟨hk.now, hle, hk.nd_cache, hk.nd_own, hk.nd_own_len, hk.nd_retrans_ms⟩

private theorem places_apply6_place_mono {s1 s' : PLink} {now : U64} {addr : U128} {en : nd.Entry}
    {actions : nd.Actions} {conf : discovery.Confirmed} {fresh : Bool} {slot : Usize}
    {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {s2 : PLink} {same : Bool}
    {since deadline : U64} {sent : U8} {spacedFrom : When}
    (hpl : LinkEffect.Apply6Place placesMem s1 now addr en actions conf fresh slot
      sl before s2 same since deadline sent spacedFrom s') :
    s'.now = s1.now ∧ s1.owed_up_len.val ≤ s'.owed_up_len.val ∧
    s'.nd.own = s1.nd.own ∧ s'.nd.own_len = s1.nd.own_len ∧ s'.nd.retrans_ms = s1.nd.retrans_ms := by
  have hs2 : s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.retrans_ms = s1.nd.retrans_ms := by
    cases hpl.evict with
    | keep _ => exact ⟨rfl, le_refl _, rfl, rfl, rfl⟩
    | note _ _ hgive hnote =>
      unfold discovery.Link.note_ns_evicted at hnote
      obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
      cases (LinkEffect.give_up_place_effect placesMem s1 before _ _).mp hgive with
      | idle => exact ⟨rfl, le_refl _, rfl, rfl, rfl⟩
      | resolving _ _ _ hqu =>
        cases (LinkEffect.queue_up_effect placesMem s1 _ _ _ _).mp hqu with
        | @queued _ _ len _ _ _ _ _ _ _ _ hcnt => exact ⟨rfl, by dsimp only; omega, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
  exact ⟨hkfin.now.trans hs2.1, by rw [hkfin.owed_up_len]; exact hs2.2.1,
    hkfin.nd_own.trans hs2.2.2.1, hkfin.nd_own_len.trans hs2.2.2.2.1, hkfin.nd_retrans_ms.trans hs2.2.2.2.2⟩

theorem places_apply6_mono_fields {s s' : PLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hrun : discovery.Link.apply6 placesMem s now addr after actions conf = ok s') :
    s'.now = s.now ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  cases (LinkEffect.apply6_effect placesMem s now addr after actions conf s').mp hrun with
  | unreachable hr _ hfail =>
    obtain ⟨h1, h2, _, h3, h4, h5⟩ := places_apply6_routers_keeps hr
    obtain ⟨f1, f2, f3, f4, f5, _, _, _⟩ := places_fail_resolution6_fields hfail
    exact ⟨f1.trans h1, le_trans h2 f2, f3.trans h3, f4.trans h4, f5.trans h5⟩
  | kept hsettle hrest =>
    obtain ⟨h1, h2, _, h3, h4, h5⟩ := places_apply6_routers_keeps hsettle.routers
    cases hrest with
    | absent _ | full _ _ _ => exact ⟨h1, h2, h3, h4, h5⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      cases (LinkEffect.give_up_place_effect placesMem _ _ false s').mp hgive with
      | resolving _ _ _ hqu =>
        cases (LinkEffect.queue_up_effect placesMem _ _ _ false s').mp hqu with
        | full => exact ⟨h1, h2, h3, h4, h5⟩
    | forget _ hforg =>
      obtain ⟨f1, f2, f3, f4, f5, _⟩ := places_forget6_now_and_fields hforg
      exact ⟨f1.trans h1, by rw [f2]; exact h2, f3.trans h3, f4.trans h4, f5.trans h5⟩
    | fresh _ _ _ _ hpl | update _ hpl =>
      obtain ⟨f1, f2, f3, f4, f5⟩ := places_apply6_place_mono hpl
      exact ⟨f1.trans h1, le_trans h2 f2, f3.trans h3, f4.trans h4, f5.trans h5⟩

theorem places_forget6_dad_transmits {s s' : PLink} {at_ : Usize}
    (h : discovery.Link.forget6 placesMem s at_ = ok s') :
    s'.nd.dad_transmits = s.nd.dad_transmits := by
  unfold discovery.Link.forget6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hnote, h⟩ := Library.bind_ok_inv h
  unfold discovery.Link.note_ns_evicted at hnote
  obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h; rfl

theorem places_routers_changed_dad_transmits {s s' : PLink} {by_ : U64}
    (h : discovery.Link.routers_changed placesMem s by_ = ok s') :
    s'.nd.dad_transmits = s.nd.dad_transmits := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (LinkEffect.owe_parameters_effect placesMem _ _).mp h with
    | full _ _ => rfl
    | told _ hqu => cases hqu; rfl
  · obtain rfl := Library.ok_inj h; rfl

theorem places_apply6_dad_transmits {s s' : PLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hrun : discovery.Link.apply6 placesMem s now addr after actions conf = ok s') :
    s'.nd.dad_transmits = s.nd.dad_transmits := by
  have hrouters : ∀ {s1 : PLink}, LinkEffect.Apply6Routers placesMem s addr actions.routers s1 →
      s1.nd.dad_transmits = s.nd.dad_transmits := fun hr => by
    cases hr with
    | keep => rfl
    | remove _ hrem => exact (LinkEffect.remove_router_keeps_parts placesMem hrem).nd_dad_transmits
  cases (LinkEffect.apply6_effect placesMem s now addr after actions conf s').mp hrun with
  | unreachable hr _ hfail =>
    have h1 := hrouters hr
    unfold discovery.Link.fail_resolution6 at hfail
    obtain ⟨_, _, hfail⟩ := Library.bind_ok_inv hfail; obtain ⟨_, _, hfail⟩ := Library.bind_ok_inv hfail
    obtain ⟨⟨b, _⟩, hqu, hfail⟩ := Library.bind_ok_inv hfail; simp only [Std.uncurry_apply_pair] at hfail
    have hqdt := (LinkEffect.queue_up_keeps_parts placesMem hqu).nd_dad_transmits
    cases b with
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hfail; obtain rfl := Library.ok_inj hfail; exact hqdt.trans h1
    | true =>
      rw [ite_eq_left rfl] at hfail
      obtain ⟨s2, hdrop, hfail⟩ := Library.bind_ok_inv hfail
      have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
      obtain ⟨_, _, hfail⟩ := Library.bind_ok_inv hfail
      obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hfail
      have hkpass := LinkEffect.pass_router_keeps_parts placesMem hpass
      have h3dt : s3.nd.dad_transmits = s2.nd.dad_transmits := by
        split at hs3
        · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3; obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          exact (LinkEffect.schedule_keeps_parts placesMem hs3).nd_dad_transmits
        · obtain rfl := Library.ok_inj hs3; rfl
      exact hkpass.nd_dad_transmits.trans (h3dt.trans (hkdrop.nd_dad_transmits.trans (hqdt.trans h1)))
  | kept hsettle hrest =>
    have h1 := hrouters hsettle.routers
    cases hrest with
    | absent _ | full _ _ _ => exact h1
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      cases (LinkEffect.give_up_place_effect placesMem _ _ false s').mp hgive with
      | resolving _ _ _ hqu =>
        exact (LinkEffect.queue_up_keeps_parts placesMem hqu).nd_dad_transmits.trans h1
    | forget _ hforg => exact (places_forget6_dad_transmits hforg).trans h1
    | fresh _ _ _ _ hpl | update _ hpl =>
      obtain ⟨_, _, _, _, _, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      cases hpl.evict with
      | keep _ => exact hkfin.nd_dad_transmits.trans h1
      | note _ _ hgive hnote =>
        unfold discovery.Link.note_ns_evicted at hnote
        obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
        cases (LinkEffect.give_up_place_effect placesMem _ _ _ _).mp hgive with
        | idle => exact hkfin.nd_dad_transmits.trans h1
        | resolving _ _ _ hqu =>
          exact hkfin.nd_dad_transmits.trans ((LinkEffect.queue_up_keeps_parts placesMem hqu).nd_dad_transmits.trans h1)

theorem places_timers_loop2_keeps {s : PLink} {now : U64} {res}
    (hrun : discovery.Link.timers_loop2 placesMem s now 0#usize = ok res) :
    let out : PLink := LinkEffect.linkOfRow res
    out.now = s.now ∧ out.nd.cache = s.nd.cache ∧ out.nd.own = s.nd.own ∧
    out.nd.own_len = s.nd.own_len ∧ out.nd.retrans_ms = s.nd.retrans_ms ∧
    out.nd.dad_transmits = s.nd.dad_transmits ∧ s.owed_up_len.val ≤ out.owed_up_len.val := by
  have hloop : ∀ (k : Nat) (s0 : PLink) (r : Usize) (out), 2 - r.val = k → r.val ≤ 2 →
      discovery.Link.timers_loop2 placesMem s0 now r = ok out →
      let fin : PLink := LinkEffect.linkOfRow out
      fin.now = s0.now ∧ fin.nd.cache = s0.nd.cache ∧ fin.nd.own = s0.nd.own ∧
      fin.nd.own_len = s0.nd.own_len ∧ fin.nd.retrans_ms = s0.nd.retrans_ms ∧
      fin.nd.dad_transmits = s0.nd.dad_transmits ∧ s0.owed_up_len.val ≤ fin.owed_up_len.val := by
    intro k; induction k with
    | zero =>
      intro s0 r out _ _ hr
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    | succ k ih =>
      intro s0 r out _ _ hr
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨m, hm, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨r1, hr1, hr⟩ := Library.bind_ok_inv hr
      have hr1v : r1.val = r.val + 1 := by rw [Library.add_val hr1]; rfl
      have hmk : m.now = s0.now ∧ m.nd.cache = s0.nd.cache ∧ m.nd.own = s0.nd.own ∧
          m.nd.own_len = s0.nd.own_len ∧ m.nd.retrans_ms = s0.nd.retrans_ms ∧
          m.nd.dad_transmits = s0.nd.dad_transmits ∧ s0.owed_up_len.val ≤ m.owed_up_len.val := by
        split at hm
        · obtain ⟨⟨_, _⟩, _, hm⟩ := Library.bind_ok_inv hm; simp only [Std.uncurry_apply_pair] at hm
          obtain ⟨_, _, hm⟩ := Library.bind_ok_inv hm; obtain ⟨n1, hdrop, hm⟩ := Library.bind_ok_inv hm
          have hd1 : n1.cache = s0.nd.cache ∧ n1.own = s0.nd.own ∧ n1.own_len = s0.nd.own_len ∧
              n1.retrans_ms = s0.nd.retrans_ms ∧ n1.dad_transmits = s0.nd.dad_transmits := by
            unfold nd.Nd.drop_router at hdrop
            split at hdrop
            · obtain rfl := Library.ok_inj hdrop; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨⟨_, _⟩, _, hdrop⟩ := Library.bind_ok_inv hdrop; simp only [Std.uncurry_apply_pair] at hdrop
              obtain ⟨_, _, hdrop⟩ := Library.bind_ok_inv hdrop; obtain rfl := Library.ok_inj hdrop
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hk2 := places_routers_changed_mono hm
          exact ⟨hk2.1, hk2.2.2.1.trans hd1.1, hk2.2.2.2.1.trans hd1.2.1, hk2.2.2.2.2.1.trans hd1.2.2.1,
            hk2.2.2.2.2.2.trans hd1.2.2.2.1, (places_routers_changed_dad_transmits hm).trans hd1.2.2.2.2, hk2.2.1⟩
        · obtain rfl := Library.ok_inj hm; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := ih m r1 out (by omega) (by omega) hr
      exact ⟨c1.trans hmk.1, c2.trans hmk.2.1, c3.trans hmk.2.2.1, c4.trans hmk.2.2.2.1,
        c5.trans hmk.2.2.2.2.1, c6.trans hmk.2.2.2.2.2.1, le_trans hmk.2.2.2.2.2.2 c7⟩
  exact hloop 2 s 0#usize res rfl (by decide) hrun

theorem places_timers_now {s s' : PLink} {now : U64}
    (htim : discovery.Link.timers placesMem s now = ok s') : s'.now = s.now := by
  obtain ⟨own, cache, routers, _, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem htim
  have hnow0 : (LinkEffect.linkOfRow49 own : PLink).now = s.now :=
    places_timers_loop0_keeps (P := fun _ st => st.now = s.now) rfl
      (fun st _ _ _ _ hPa => ⟨fun _ => hPa, fun s1 _ _ hdad => by
        obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, mid, told, hmid, _, howe⟩⟩ := places_dad_timer_run hdad
        · exact ⟨rfl, hPa⟩
        · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
          exact ⟨by rw [hkq.nd_own_len, hmid], (hkq.now.trans (by rw [hmid])).trans hPa⟩⟩) hl0
  have hnow1 : (LinkEffect.linkOfRow cache : PLink).now = (LinkEffect.linkOfRow49 own : PLink).now :=
    places_timers_loop1_keeps (P := fun _ st => st.now = (LinkEffect.linkOfRow49 own : PLink).now) rfl
      (fun st _ _ _ _ hPa => ⟨fun _ => hPa, fun s2 s1 _ hstep huns => by
        have hn2 : s2.now = st.now := by
          rcases hstep with ⟨_, _, hnt⟩ | ⟨_, rfl⟩
          · rcases LinkEffect.neighbour_timer_applies hnt with rfl | ⟨_, _, _, hf⟩ | ⟨_, _, _, ha⟩
            · rfl
            · exact (places_forget6_now_and_fields hf).1
            · exact (places_apply6_mono_fields ha).1
          · rfl
        have hnu : s1.now = s2.now := by
          obtain ⟨_, _, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ => rfl
          | @ends s3 _ _ hgive hforg =>
            have hg : s3.now = s2.now := by
              cases (LinkEffect.no_source_place_effect placesMem s2 _ true s3).mp hgive with
              | idle => rfl
              | resolving _ _ _ hqu => exact (LinkEffect.queue_up_keeps_parts placesMem hqu).now
            exact (places_forget6_now_and_fields hforg).1.trans hg
        exact (hnu.trans hn2).trans hPa⟩) hl1
  exact (places_timers_loop2_keeps hl2).1.trans (hnow1.trans hnow0)

theorem places_prepare_settle_now {l0 s1 s2 s3 : PLink} {ms : U64}
    (hs : LinkEffect.PrepareSettle placesMem l0 ms s1 s2 s3) :
    s1.now = LinkEffect.advancedNow l0.now ms ∧
    s3.now = s1.now ∧ s3.deferred = s1.deferred ∧ s1.deferred = l0.deferred := by
  have hadv := hs.advance; rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
  have h12 : s2.now = (LinkEffect.advancedLink l0 ms).now ∧ s2.deferred = (LinkEffect.advancedLink l0 ms).deferred := by
    cases hs.timers with
    | early _ => exact ⟨rfl, rfl⟩
    | due _ htim => exact ⟨places_timers_now htim, LinkMarkKept.timers_mark placesMem htim⟩
  have h23 : s3.now = s2.now ∧ s3.deferred = s2.deferred := by
    cases hs.prune with
    | empty _ => exact ⟨rfl, rfl⟩
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv hpr
      have hk := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
      have hst_eq : st.now = s2.now ∧ st.deferred = s2.deferred := by
        split at hst
        · exact ⟨places_timers_now hst, LinkMarkKept.timers_mark placesMem hst⟩
        · obtain rfl := Library.ok_inj hst; exact ⟨rfl, rfl⟩
      exact ⟨hk.now.trans hst_eq.1, hk.deferred.trans hst_eq.2⟩
  exact ⟨rfl, h23.1.trans h12.1, h23.2.trans h12.2, rfl⟩

theorem places_apply6_existing_slot {s s' : PLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    {place : Nat} {row : nd.Neighbour6} (hpl : place < 8)
    (hget : s.nd.cache.val[place]? = some row) (haddr : row.address = addr) (hne0 : addr ≠ 0#u128)
    (hrun : discovery.Link.apply6 placesMem s now addr after actions conf = ok s') :
    ∃ at' : Usize, nd.Nd.place placesMem s.nd addr = ok at' ∧ at'.val ≤ place ∧
      (∀ m, m ≠ at'.val → s'.nd.cache.val[m]? = s.nd.cache.val[m]?) ∧
      (∀ r, s'.nd.cache.val[at'.val]? = some r → r.address = addr ∨ r.address = 0#u128) ∧
      (s'.owed_up_len.val < 32 → actions.queued = .Unreachable →
        ∀ r, s'.nd.cache.val[at'.val]? = some r → r.failed = true ∧ r.address = addr) ∧
      (actions.queued ≠ .Unreachable → after = none →
        ∀ r, s'.nd.cache.val[at'.val]? = some r → r.address = 0#u128 ∨ r.failed = true) ∧
      (actions.queued ≠ .Unreachable → ∀ en, after = some en →
        ∀ r, s'.nd.cache.val[at'.val]? = some r →
          r.address = addr ∧ r.entry = en ∧ r.failed = false ∧
          (actions.solicit ≠ .Nothing → r.want_ns ≠ .Nothing)) := by
  have h8v : (8#usize).val = 8 := rfl
  have hpl_le : ∀ {s1 : PLink} {at' : Usize}, s1.nd.cache = s.nd.cache →
      nd.Nd.place placesMem s1.nd addr = ok at' → at'.val ≤ place := by
    intro s1 at' hc hplace
    obtain ⟨_, _, hprev⟩ := Top.places_nd_place_spec hplace
    by_contra hgt
    exact hprev hne0 place (by omega) row (hc ▸ hget) haddr
  cases (LinkEffect.apply6_effect placesMem s now addr after actions conf s').mp hrun with
  | @unreachable s1 hr hunrq hfail =>
    obtain ⟨_, _, hc1, _, _, _⟩ := places_apply6_routers_keeps hr
    obtain ⟨_, _, _, _, _, hlt_f, haddr_f, hdiff_f⟩ := places_fail_resolution6_fields hfail
    obtain ⟨at', hpl0, _⟩ := Top.places_nd_place_ok s.nd addr
    have hle_pl := hpl_le rfl hpl0
    have hpl1 : nd.Nd.place placesMem s1.nd addr = ok at' := by
      unfold nd.Nd.place at hpl0 ⊢; rw [hc1]; exact hpl0
    refine ⟨at', hpl0, hle_pl,
      fun m hne => by
        by_contra hdiff
        obtain ⟨at2, hpl2, hmeq⟩ := hdiff_f m (by
          by_cases hm8 : m < 8
          · exact hm8
          · exfalso; apply hdiff
            rw [List.getElem?_eq_none (by rw [s'.nd.cache.property]; omega),
                List.getElem?_eq_none (by rw [s.nd.cache.property]; omega)]) (hc1.symm ▸ hdiff)
        obtain rfl := Library.ok_inj (hpl1.symm.trans hpl2); exact hne hmeq,
      fun r hr => by
        obtain ⟨r0, hr0⟩ : ∃ r0, s.nd.cache.val[at'.val]? = some r0 := by
          have : at'.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; omega
          exact ⟨_, List.getElem?_eq_getElem this⟩
        have ha_eq := haddr_f at'.val (by omega) r0 r (hc1.symm ▸ hr0) hr
        obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl0
        have hmap := (hfound (by omega)).2; rw [hr0] at hmap; dsimp only [Option.map] at hmap
        exact Or.inl (ha_eq.trans (Option.some.inj hmap)),
      fun hlt32 _ r hr => by
        obtain ⟨at2, hpl2, hlt_at, _⟩ := hlt_f hlt32
        obtain rfl := Library.ok_inj (hpl1.symm.trans hpl2)
        obtain ⟨r0, hr0⟩ : ∃ r0, s.nd.cache.val[at'.val]? = some r0 := by
          have : at'.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; omega
          exact ⟨_, List.getElem?_eq_getElem this⟩
        obtain ⟨hf, ha⟩ := (hlt_at (by omega)).2 r0 r (hc1.symm ▸ hr0) hr
        obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl0
        have hmap := (hfound (by omega)).2; rw [hr0] at hmap; dsimp only [Option.map] at hmap
        exact ⟨hf, ha.trans (Option.some.inj hmap)⟩,
      fun hne => absurd hunrq hne, fun hne => absurd hunrq hne⟩
  | @kept s1 at' len hsettle hrest =>
    obtain ⟨_, _, hc1, _, _, _⟩ := places_apply6_routers_keeps hsettle.routers
    have hlen8 : len = 8#usize := by
      have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
    subst hlen8
    have hle_pl := hpl_le hc1 hsettle.place
    have hpl0 : nd.Nd.place placesMem s.nd addr = ok at' := by
      have hp := hsettle.place; unfold nd.Nd.place at hp ⊢; rw [← hc1]; exact hp
    have hne8 : at' ≠ 8#usize := fun h8 => by have := congrArg UScalar.val h8; omega
    cases hrest with
    | full h8 _ _ | evictRefused h8 _ _ _ _ _ _ _ _ | fresh h8 _ _ _ _ =>
      exact absurd h8 hne8
    | absent hmiss =>
      obtain ⟨rows, row1, hasRef, hidx, hfail1⟩ := hmiss (by scalar_tac)
      change Array.Insts.CoreConvertAsRefSlice.as_ref s'.nd.cache = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨_, hget1⟩ := places_slice_get_eq s'.nd.cache hidx
      obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl0
      refine ⟨at', hpl0, hle_pl,
        fun m _ => by rw [hc1],
        fun r hr => by
          have hmap := (hfound (by omega)).2; rw [hc1] at hr; rw [hr] at hmap; dsimp only [Option.map] at hmap
          exact Or.inl (Option.some.inj hmap),
        fun _ hc => absurd hc hsettle.kept,
        fun _ _ r hr => by
          rw [hget1] at hr; obtain rfl := Option.some.inj hr; exact Or.inr hfail1,
        fun _ _ hen => by cases hen⟩
    | forget _ hforg =>
      obtain ⟨_, _, _, _, _, hc'⟩ := places_forget6_now_and_fields hforg
      refine ⟨at', hpl0, hle_pl,
        fun m hne => by rw [hc', List.getElem?_set_ne (Ne.symm hne), hc1],
        fun r hr => by
          rw [hc', List.getElem?_set_self (by rw [s1.nd.cache.property]; omega)] at hr
          obtain rfl := Option.some.inj hr; exact Or.inr (by simp [LinkEffect.no_neighbour6_eq]),
        fun _ hc => absurd hc hsettle.kept,
        fun _ _ r hr => by
          rw [hc', List.getElem?_set_self (by rw [s1.nd.cache.property]; omega)] at hr
          obtain rfl := Option.some.inj hr; exact Or.inl (by simp [LinkEffect.no_neighbour6_eq]),
        fun _ _ hen => by cases hen⟩
    | @update en _ before s2 same since deadline sent spacedFrom _ _ hpl_up =>
      have hs2_c : s2.nd.cache = s1.nd.cache := by
        cases hpl_up.evict with
        | keep _ => rfl
        | note hf _ _ _ => cases hf
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl_up.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (rows, back) at hmut
      rw [hs2_c, LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlen_at : at'.val < s1.nd.cache.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; omega
      let rowNew : nd.Neighbour6 :=
        { address := addr, entry := en, since := since, deadline := deadline, sent := sent, failed := false,
          want_ns := LinkEffect.apply6WantNs actions.solicit (LinkEffect.apply6Moved false before same) before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach false before
            (LinkEffect.apply6Restamp (LinkEffect.apply6Moved false before same) conf en.reach actions.solicit) }
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s1.nd.cache.to_slice at' rowNew hlen_at)
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      have hc' : s'.nd.cache.val = s.nd.cache.val.set at'.val rowNew := by
        rw [hkfin.nd_cache]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, Array.val_to_slice, List.length_set]; exact s1.nd.cache.property),
          hwr'v, Slice.set_val_eq, Array.val_to_slice, hc1]
      refine ⟨at', hpl0, hle_pl,
        fun m hne => by rw [hc', List.getElem?_set_ne (Ne.symm hne)],
        fun r hr => by
          rw [hc', List.getElem?_set_self (by rw [s.nd.cache.property]; omega)] at hr
          obtain rfl := Option.some.inj hr; exact Or.inl rfl,
        (fun _ hc => absurd hc hsettle.kept),
        (fun _ hnone => by cases hnone),
        (fun _ en' hen r hr => by
          obtain rfl := Option.some.inj hen
          rw [hc', List.getElem?_set_self (by rw [s.nd.cache.property]; omega)] at hr
          obtain rfl := Option.some.inj hr
          refine ⟨rfl, rfl, rfl, fun hsol => ?_⟩
          cases hso : actions.solicit with
          | Nothing => exact absurd hso hsol
          | Multicast => simp [rowNew, LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, hso]
          | Unicast => simp [rowNew, LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, hso])⟩

theorem places_neighbour_timer_want_ns_nonzero {st s2 : PLink} {now : U64}
    {place : Usize} {row : nd.Neighbour6}
    (hx : Top.ExtraSettleInv st) (hlt8 : place.val < 8)
    (hget : st.nd.cache.val[place.val]? = some row) (hne0 : row.address ≠ 0#u128)
    (hs2 : discovery.Link.neighbour_timer placesMem st now row = ok s2) :
    ∀ r, s2.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128 := by
  have happly_nz : ∀ {after actions conf},
      discovery.Link.apply6 placesMem st now row.address after actions conf = ok s2 →
      ∀ r, s2.nd.cache.val[place.val]? = some r → r.want_ns ≠ .Nothing → r.address ≠ 0#u128 := by
    intro after actions conf happ r hr hwnr
    by_cases hu : actions.queued = .Unreachable
    · cases (LinkEffect.apply6_effect placesMem st now row.address after actions conf s2).mp happ with
      | unreachable hrout _ hfail =>
        obtain ⟨_, _, hc1, _, _, _⟩ := places_apply6_routers_keeps hrout
        obtain ⟨_, _, _, _, _, _, haddr_f, _⟩ := places_fail_resolution6_fields hfail
        rw [haddr_f place.val hlt8 row r (hc1 ▸ hget) hr]; exact hne0
      | kept hsettle _ => exact absurd hu hsettle.kept
    · cases after with
      | some en =>
        obtain ⟨at', hpl0, _, _, _, _, _, hsome⟩ := places_apply6_existing_slot hlt8 hget rfl hne0 happ
        have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl0
        subst hpeq
        rw [(hsome hu en rfl r hr).1]; exact hne0
      | none =>
        cases (LinkEffect.apply6_effect placesMem st now row.address none actions conf s2).mp happ with
        | unreachable _ hu' _ => exact absurd hu' hu
        | kept hsettle hrest =>
          have hc1 : _ = st.nd.cache := (places_apply6_routers_keeps hsettle.routers).2.2.1
          have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 (by unfold nd.Nd.place; rw [← hc1]; exact hsettle.place)
          cases hrest with
          | absent _ =>
            rw [hc1, hget] at hr; obtain rfl := Option.some.inj hr; exact hne0
          | forget _ hfg =>
            have hcacheF := (places_forget6_now_and_fields hfg).2.2.2.2.2
            rw [hcacheF, hpeq, List.getElem?_set_self (by rw [hc1, st.nd.cache.property]; exact hlt8)] at hr
            obtain rfl := Option.some.inj hr; simp [LinkEffect.no_neighbour6_eq] at hwnr
  rcases LinkEffect.neighbour_timer_applies hs2 with rfl | ⟨_, at_, hpl, hfg⟩ | ⟨_, _, _, happ⟩
  · intro r hr _; rw [hget] at hr; obtain rfl := Option.some.inj hr; exact hne0
  · have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
    have hcacheF := (places_forget6_now_and_fields hfg).2.2.2.2.2
    intro r hr hwnr
    rw [hcacheF, hpeq, List.getElem?_set_self (by rw [st.nd.cache.property]; exact hlt8)] at hr
    obtain rfl := Option.some.inj hr; simp [LinkEffect.no_neighbour6_eq] at hwnr
  · exact happly_nz happ

theorem places_ask_at_frame {s s' : PLink} {at_ : U64}
    (h : Link.ask_at placesMem s at_ = ok s') :
    s' = { s with arp_due := s'.arp_due } := by
  unfold Link.ask_at at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h <;> obtain rfl := Library.ok_inj h <;> rfl

theorem places_fail_due_arp_frame {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hrun : Link.fail_due_arp placesMem s now = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
    s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧
    s'.owed_up_start = s.owed_up_start ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
    ∀ k < s'.owed_up_len.val, ∀ item,
      s'.owed_up.val[(s'.owed_up_start.val + k) % 32]? = some item →
      (k < s.owed_up_len.val ∧ s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some item) ∨
      ∃ a, item = .Unreachable4 a := by
  have hloop : ∀ (k : Nat) (st st' : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 → st.owed_up_start.val < 32 →
      Link.fail_due_arp_loop placesMem st now at_ = ok st' →
      st'.nd = st.nd ∧ st'.now = st.now ∧ st'.addresses_len = st.addresses_len ∧
      st'.ipv4_broadcasts = st.ipv4_broadcasts ∧ st'.broadcasts_len = st.broadcasts_len ∧
      st'.owed_up_start = st.owed_up_start ∧ st.owed_up_len.val ≤ st'.owed_up_len.val ∧
      ∀ k < st'.owed_up_len.val, ∀ item,
        st'.owed_up.val[(st'.owed_up_start.val + k) % 32]? = some item →
        (k < st.owed_up_len.val ∧ st.owed_up.val[(st.owed_up_start.val + k) % 32]? = some item) ∨
        ∃ a, item = .Unreachable4 a := by
    intro k; induction k with
    | zero =>
      intro st st' at_ _ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr; obtain rfl := Library.ok_inj hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
    | succ k ih =>
      intro st st' at_ _ _ hst32 hr
      have hlt : at_ < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left hlt] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨next, hstep, hr⟩ := Library.bind_ok_inv hr; obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have h1 : next.nd = st.nd ∧ next.now = st.now ∧ next.addresses_len = st.addresses_len ∧
          next.ipv4_broadcasts = st.ipv4_broadcasts ∧ next.broadcasts_len = st.broadcasts_len ∧
          next.owed_up_start = st.owed_up_start ∧ st.owed_up_len.val ≤ next.owed_up_len.val ∧
          ∀ k < next.owed_up_len.val, ∀ item,
            next.owed_up.val[(next.owed_up_start.val + k) % 32]? = some item →
            (k < st.owed_up_len.val ∧ st.owed_up.val[(st.owed_up_start.val + k) % 32]? = some item) ∨
            ∃ a, item = .Unreachable4 a := by
        split at hstep
        · split at hstep
          · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
            split at hstep
            · split at hstep
              · obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                cases went with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep
                  cases (LinkEffect.queue_up_effect placesMem st _ 32#usize false queued).mp hqu with
                  | full => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
                | true =>
                  simp only [↓reduceIte] at hstep
                  have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                  obtain ⟨hst_q, hpush⟩ := places_queue_up_push_item hst32 rfl hqu
                  have hlen_le : st.owed_up_len.val ≤ queued.owed_up_len.val := by
                    cases (LinkEffect.queue_up_effect placesMem st _ 32#usize true queued).mp hqu with
                    | @queued _ _ _ _ _ _ _ _ _ _ _ hcnt => dsimp only; omega
                  obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain rfl := Library.ok_inj hstep
                  refine ⟨hkq.nd, hkq.now, hkq.addresses_len, hkq.ipv4_broadcasts, hkq.broadcasts_len,
                    hst_q, hlen_le, fun k' hk' item hg' => ?_⟩
                  rcases hpush k' hk' item hg' with h0 | ⟨_, _, rfl⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨_, rfl⟩
              · obtain rfl := Library.ok_inj hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
            · obtain rfl := Library.ok_inj hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
          · obtain rfl := Library.ok_inj hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
        · obtain rfl := Library.ok_inj hstep; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ hk _ hg => Or.inl ⟨hk, hg⟩⟩
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ih next st' at1 (by omega) (by omega) (h1.2.2.2.2.2.1.symm ▸ hst32) hr
      exact ⟨r1.trans h1.1, r2.trans h1.2.1, r3.trans h1.2.2.1, r4.trans h1.2.2.2.1, r5.trans h1.2.2.2.2.1,
        r6.trans h1.2.2.2.2.2.1, le_trans h1.2.2.2.2.2.2.1 r7,
        fun k' hk' item hg' => (r8 k' hk' item hg').elim (fun ⟨hk1, hg1⟩ => h1.2.2.2.2.2.2.2 k' hk1 item hg1) Or.inr⟩
  exact hloop 8 s s' 0#usize rfl (by decide) hinv.owed_up_start_lt hrun

end RouterProofs.Contained.Link
