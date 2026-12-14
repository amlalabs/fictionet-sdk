import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Ops.PassRouterKeeps
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Discovery.GiveUpPlace

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

private structure FinishApply6CacheSlotPost (s s' : ArrayLink) (now : U64) (at' : Usize)
    (p : nd.Neighbour6) : Prop where
  now_eq : s'.now = s.now
  retrans_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  at_lt : at'.val < 8
  other_slots : ∀ j < 8, j ≠ at'.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?
  updated_slot : ∃ p', s'.nd.cache.val[at'.val]? = some p' ∧ p'.address = p.address ∧
    p'.entry = p.entry ∧ p'.failed = p.failed ∧
    ((p'.want_ns = p.want_ns ∧ p'.since = p.since ∧ p'.sent = p.sent ∧ p'.deadline = p.deadline) ∨
     (p'.since = now ∧ p'.want_ns = .Nothing))

private theorem finish_apply6_cache_slot {s s' : ArrayLink} {now : U64} {at' : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' p = ok s') :
    FinishApply6CacheSlotPost s s' now at' p := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨sw, bw⟩, hsw, h⟩ := result_bind_eq_ok h
  obtain ⟨asrc, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨n, e, i1, i2, i3, s1⟩, hbr, h⟩ := result_bind_eq_ok h
  have hbr_prop : n = s.nd ∧ e = p.entry ∧
      ((s1 = p.want_ns ∧ i1 = p.since ∧ i3 = p.sent ∧ i2 = p.deadline) ∨
       (i1 = now ∧ s1 = .Nothing)) := by
    have hsw_eq : sw = p.want_ns := by
      cases hw : p.want_ns <;> rw [hw] at hsw <;> (simp only [ok.injEq, Prod.mk.injEq] at hsw; exact hsw.1.symm)
    split_ifs at hbr
    · obtain ⟨_, -, hbr⟩ := result_bind_eq_ok hbr
      obtain ⟨⟨r, b1⟩, hrb, hbr⟩ := result_bind_eq_ok hbr
      have hr_eq : r = p.entry.reach := by
        cases hr : p.entry.reach <;> rw [hr] at hrb <;> (simp only [ok.injEq, Prod.mk.injEq] at hrb; exact hrb.1.symm)
      obtain ⟨⟨n1, i5⟩, hn1, hbr⟩ := result_bind_eq_ok hbr
      have hn1_eq : n1 = s.nd := by
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hn1_eq, by cases pe : p.entry; simp only [pe] at hr_eq; rw [hr_eq], Or.inr ⟨rfl, rfl⟩⟩
    · simp only [ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, Or.inl ⟨hsw_eq, rfl, rfl, rfl⟩⟩
  rcases hbr_prop with ⟨rfl, rfl, hfields⟩
  simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨sl3, hsl3, h⟩ := result_bind_eq_ok h
  have hat8 : at'.val < 8 := by
    by_contra hge
    have hfail : s.nd.cache.to_slice.update at'
        { address := p.address, resolution := p.resolution, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from } = fail .arrayOutOfBounds := by
      unfold Slice.update; simp [Array.val_to_slice, hge]
    rw [hfail] at hsl3; simp at hsl3
  obtain ⟨sl3', hsl3', hsl3'v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at'
      { address := p.address, resolution := p.resolution, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from }
      (by simp [Slice.length, Array.val_to_slice]; exact hat8))
  rw [hsl3', ok.injEq] at hsl3; subst hsl3
  let p_new : nd.Neighbour6 := { address := p.address, resolution := p.resolution, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from }
  have hc_val : (arrayMutBack s.nd.cache sl3').val = s.nd.cache.val.set at'.val p_new := by
    have hb : sl3'.val = s.nd.cache.val.set at'.val p_new := by rw [hsl3'v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache sl3' (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  obtain ⟨s_sch, hsch, h⟩ := result_bind_eq_ok h
  rw [schedule_spec, ok.injEq] at hsch; subst hsch
  obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have hs2_eq : s2.nd = { s.nd with cache := arrayMutBack s.nd.cache sl3' } ∧ s2.now = s.now := by
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      rw [schedule_spec, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl⟩
  have hres := resolve_owed_na_preserves_nd_now h
  refine ⟨hres.2.1.trans hs2_eq.2, by rw [hres.1, hs2_eq.1], hat8, ?_, p_new, ?_, rfl, rfl, rfl, hfields⟩
  · intro j hj8 hne
    rw [hres.1, hs2_eq.1]; change (arrayMutBack s.nd.cache sl3').val[j]? = _
    rw [hc_val, List.getElem?_set_ne (Ne.symm hne)]
  · rw [hres.1, hs2_eq.1]; change (arrayMutBack s.nd.cache sl3').val[at'.val]? = some p_new
    rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hat8)]

private theorem apply6_pre_nd {s s1 : ArrayLink} {address : U128} {b : Bool}
    (hs1 : (if b = true then discovery.Link.remove_router Mem s address else ok s) = ok s1) :
    s1.nd.cache = s.nd.cache ∧ s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.now = s.now ∧ s1.due = s.due := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hs1
    unfold discovery.Link.remove_router at hs1
    split at hs1
    · rw [ok.injEq] at hs1
      subst s1
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, -, hs1⟩ := result_bind_eq_ok hs1
      obtain ⟨⟨_, _⟩, -, hs1⟩ := result_bind_eq_ok hs1
      obtain ⟨nd', drop, hs1⟩ := result_bind_eq_ok hs1
      unfold discovery.Link.routers_changed at hs1
      simp only [lift, Std.bind_ok] at hs1
      obtain ⟨_, -, hs1⟩ := result_bind_eq_ok hs1
      obtain ⟨nd'', spec⟩ := drop_router_spec _ address
      rw [spec.run, ok.injEq] at drop
      subst nd'
      split at hs1
      · unfold discovery.Link.owe_parameters at hs1
        obtain ⟨_, -, hs1⟩ := result_bind_eq_ok hs1
        obtain ⟨⟨_, _⟩, up, hs1⟩ := result_bind_eq_ok hs1
        have kept := owe_up_preserves_nd_now up
        simp only [uncurry_apply_pair] at hs1
        split at hs1 <;> rw [ok.injEq] at hs1 <;> rw [← hs1] <;>
          exact ⟨by rw [kept.1, spec.frame], by rw [kept.1, spec.frame], kept.2.1, kept.2.2⟩
      · rw [ok.injEq] at hs1
        rw [← hs1, spec.frame]
        exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fail_resolution6_not_expired {s s' : ArrayLink} {now : U64} {address : U128}
    (hnz : address ≠ 0#u128)
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (s'.nd.cache = s.nd.cache ∨
      ∃ p < 8, (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
        ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ nb'.failed = true) := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨slot, slotRead, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨ndBefore, resolution⟩, hread, h⟩ := result_bind_eq_ok h
  have readNd : ndBefore = s.nd := by
    split at hread
    · obtain ⟨_, _, hread⟩ := result_bind_eq_ok hread
      obtain ⟨_, _, hread⟩ := result_bind_eq_ok hread
      exact (congrArg Prod.fst (Library.ok_inj hread)).symm
    · exact (congrArg Prod.fst (Library.ok_inj hread)).symm
  simp only [uncurry_apply_pair, readNd] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨b, s1⟩, howe, h⟩ := result_bind_eq_ok h
  have ho := queue_up_preserves_nd_now howe
  cases b with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    exact ⟨ho.2.1, by rw [ho.1], Or.inl (by rw [ho.1])⟩
  | true =>
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := result_bind_eq_ok h
    have hd := drop_owed_na_to_preserves_nd_now hdrop
    obtain ⟨pl, place_post⟩ := place_spec s2.nd address
    have hpl := place_post.run
    have hpl_le := place_post.idx_le
    have hpl_lt := place_post.found
    have slotEq : slot = pl := by
      rw [hd.1, ho.1, slotRead] at hpl
      exact Library.ok_inj hpl
    subst slot
    rw [cache_len_eq, Std.bind_ok] at h
    obtain ⟨s3, h3, hpass⟩ := result_bind_eq_ok h
    have keeps := pass_router_keeps_cache hpass
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h3
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h3
      obtain ⟨dl, -, h⟩ := result_bind_eq_ok h
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s2.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hlt))
      rw [hidx_mut, Std.bind_ok, uncurry_apply_pair, schedule_spec, ok.injEq] at h; subst h
      let nb1 : nd.Neighbour6 := { entry with deadline := dl, failed := true }
      have hc_val : (arrayMutBack s2.nd.cache (back_mut nb1)).val = s2.nd.cache.val.set pl.val nb1 := by
        have hb : (back_mut nb1).val = s2.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val s2.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
      obtain ⟨_, nb0, hnb0_get, hnb0_a⟩ := hpl_lt hlt
      refine ⟨keeps.1.trans (hd.2.1.trans ho.2.1),
        keeps.2.1.trans (by change s2.nd.retrans_ms = _; rw [hd.1, ho.1]), Or.inr ⟨pl.val, hlt, ?_, ?_, nb1, ?_, rfl⟩⟩
      · intro j hj8 hne
        rw [keeps.2.2]
        change (arrayMutBack s2.nd.cache (back_mut nb1)).val[j]? = _
        rw [hc_val, List.getElem?_set_ne (Ne.symm hne), hd.1, ho.1]
      · exact ⟨nb0, by rw [hd.1, ho.1] at hnb0_get; exact hnb0_get, hnb0_a ▸ hnz⟩
      · rw [keeps.2.2]
        change (arrayMutBack s2.nd.cache (back_mut nb1)).val[pl.val]? = some nb1
        rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hlt)]
    · rw [ite_eq_right hlt, ok.injEq] at h3; subst h3
      exact ⟨keeps.1.trans (hd.2.1.trans ho.2.1), keeps.2.1.trans (by rw [hd.1, ho.1]),
        Or.inl (keeps.2.2.trans (by rw [hd.1, ho.1]))⟩

private theorem apply6_none_makes_hole {s s' : ArrayLink} {now : U64} {address : U128}
    {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (h : discovery.Link.apply6 Mem s now address none actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ HasHole s'.nd.cache := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hpre := apply6_pre_nd hs1
  obtain ⟨bq, hbq, h⟩ := result_bind_eq_ok h
  have hbq_f : bq = false := by
    cases hq : actions.queued with
    | Keep | Send => simp only [hq, ok.injEq] at hbq; exact hbq.symm
    | Unreachable => exact absurd hq hnu
  subst hbq_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, place_post⟩ := place_spec s1.nd address
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  have hpl_ge := place_post.no_dup
  have hpl_lt : pl < 8#usize := by
    by_contra hge
    have hpl8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; omega
    obtain ⟨k, hk8, nb, hnb, hnba⟩ := hin
    exact hpl_ge hnz k (by omega) nb (hpre.1.symm ▸ hnb) hnba
  rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left hpl_lt] at h
  simp only [array_as_ref_eq, Std.bind_ok] at h
  obtain ⟨ev, -, h⟩ := result_bind_eq_ok h
  simp only [note_ns_evicted_spec, Std.bind_ok, array_as_mut_eq, uncurry_apply_pair] at h
  obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
      (by simp [Slice.length, Array.val_to_slice]; exact hpl_lt))
  rw [hsl2, Std.bind_ok, ok.injEq] at h; subst h
  have hc_val : (arrayMutBack s1.nd.cache sl2).val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
    have hb' : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
  refine ⟨hpre.2.2.1, hpre.2.1, pl.val, hpl_lt, nd.NO_NEIGHBOUR6, ?_, by simp [nd.NO_NEIGHBOUR6]⟩
  change (arrayMutBack s1.nd.cache sl2).val[pl.val]? = some nd.NO_NEIGHBOUR6
  rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl_lt)]

set_option hygiene false in
local macro "read_incomplete_stamp" : tactic => `(tactic| (
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, resolved⟩, allocation, h⟩ := result_bind_eq_ok h
  have allocationState := LinkEffect.resolution_for_state _ allocation
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨stamped, _, _, _⟩, stamp, h⟩ := result_bind_eq_ok h
  have same : stamped = resolved := by
    split at stamp
    · obtain ⟨_, -, stamp⟩ := result_bind_eq_ok stamp
      exact (congrArg Prod.fst (Library.ok_inj stamp)).symm
    · exact (congrArg Prod.fst (Library.ok_inj stamp)).symm
  have frame := same.trans allocationState
  have stampNow := congrArg Link.now frame
  have stampRetrans := congrArg (fun j : ArrayLink => j.nd.retrans_ms) frame
  have stampOwed := congrArg Link.owed_len frame
  dsimp only at stampNow stampRetrans stampOwed h))

theorem apply6_some_inc_makes_inc {s s' : ArrayLink} {now : U64} {address : U128}
    {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hinc : en.reach = .Incomplete)
    (room : s.resolution_serial ≠ core.num.U64.MAX)
    (hrr : actions.routers = .Keep) (hq : actions.queued = .Keep)
    (h : discovery.Link.apply6 Mem s now address (some en) actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.owed_len = s.owed_len ∧
    ((s'.nd.cache = s.nd.cache ∧ s'.due = s.due ∧
        ∀ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v → v = 8#usize) ∨
      HasInc s'.nd.cache) := by
  unfold discovery.Link.apply6 at h
  simp only [hrr, hq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, place_post⟩ := place_spec s.nd address
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at h
  have finish_inc : ∀ (s4 : ArrayLink) (at1 : Usize) (p : nd.Neighbour6),
      s4.now = s.now → s4.nd.retrans_ms = s.nd.retrans_ms → s4.owed_len = s.owed_len →
      p.address = address → p.entry = en → p.failed = false →
      discovery.Link.finish_apply6 Mem s4 now at1 p = ok s' →
      s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.owed_len = s.owed_len ∧
      ((s'.nd.cache = s.nd.cache ∧ s'.due = s.due ∧
          ∀ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v → v = 8#usize) ∨
        HasInc s'.nd.cache) := by
    intro s4 at1 p hs4_now hs4_ret hs4_ol hp_a hp_e hp_f hf
    obtain ⟨hf_now, hf_ret, hat8, _, p', hp'_get, hp'_addr, hp'_en, hp'_f, _⟩ := finish_apply6_cache_slot hf
    have hf_ol : s'.owed_len = s4.owed_len := by
      unfold discovery.Link.finish_apply6 at hf
      obtain ⟨⟨_, _⟩, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨_, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨⟨_, e, _, _, _, _⟩, hbr, hf⟩ := result_bind_eq_ok hf
      have he_inc : e.reach = .Incomplete := by
        split_ifs at hbr
        · obtain ⟨_, -, hbr⟩ := result_bind_eq_ok hbr
          obtain ⟨⟨r, _⟩, hrb, hbr⟩ := result_bind_eq_ok hbr
          obtain ⟨⟨_, _⟩, -, hbr⟩ := result_bind_eq_ok hbr
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
          have hr_eq : r = p.entry.reach := by
            cases hr : p.entry.reach <;> rw [hr] at hrb <;> (simp only [ok.injEq, Prod.mk.injEq] at hrb; exact hrb.1.symm)
          rw [← hbr.2.1, hr_eq, hp_e, hinc]
        · simp only [ok.injEq, Prod.mk.injEq] at hbr; rw [← hbr.2.1, hp_e, hinc]
      obtain ⟨⟨_, _⟩, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨_, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨s_sch, hsch, hf⟩ := result_bind_eq_ok hf
      rw [schedule_spec, ok.injEq] at hsch; subst hsch
      obtain ⟨b1, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨s2, hs2, hf⟩ := result_bind_eq_ok hf
      have hs2_ol : s2.owed_len = s4.owed_len := by
        cases b1 with
        | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
          obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
          rw [schedule_spec, ok.injEq] at hs2; subst hs2; rfl
      unfold discovery.Link.resolve_owed_na at hf
      simp only [he_inc, Std.bind_ok, Bool.true_or, ↓reduceIte, ok.injEq] at hf; subst hf; exact hs2_ol
    exact ⟨hf_now.trans hs4_now, hf_ret.trans hs4_ret, hf_ol.trans hs4_ol,
      Or.inr ⟨at1.val, hat8, p', hp'_get, hp'_addr ▸ hp_a ▸ hnz, hp'_f.trans hp_f, hp'_en ▸ hp_e ▸ hinc⟩⟩
  by_cases hpl8 : pl = 8#usize
  · rw [ite_eq_left hpl8] at h
    rw [claim_of_spec s address actions.solicit, Std.bind_ok] at h
    obtain ⟨v, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s address actions.solicit)
    have hv := victim_post.run
    rw [hv, Std.bind_ok] at h
    by_cases hv8 : v = 8#usize
    · rw [ite_eq_left hv8, ok.injEq] at h; subst h
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, fun v' hv' => by rw [hv, ok.injEq] at hv'; exact hv'.symm.trans hv8⟩⟩
    · rw [ite_eq_right hv8] at h
      have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun e => hv8 (UScalar.eq_of_val_eq e); have := victim_post.idx_le; omega
      simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨before, hbef, h⟩ := result_bind_eq_ok h
      have hbef_get : s.nd.cache.val[v.val]? = some before := by
        obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.cache.to_slice v (by simp [Slice.length, Array.val_to_slice]; exact hv_lt8))
        rw [hx, ok.injEq] at hbef; subst hbef
        rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hv_lt8)]
        simpa [Array.val_to_slice] using congrArg some hxv.symm
      rw [same_reach_spec, Std.bind_ok]
        at h
      simp only [hinc, Std.bind_ok, decide_eq_false room, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, uncurry_apply_pair] at h
      by_cases hcond : ((pl = 8#usize) && (before.address != 0#u128)) = true
      · rw [ite_eq_left hcond] at h
        have hbef_nz : before.address ≠ 0#u128 := by
          simp only [Bool.and_eq_true, bne_iff_ne] at hcond; exact hcond.2
        obtain ⟨⟨b2, s2⟩, hgu, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have hgu_post : (b2 = false → s2 = s ∧ before.entry.reach = .Incomplete ∧ before.failed = false) ∧
            (b2 = true → s2.now = s.now ∧ s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.owed_len = s.owed_len) := by
          cases (LinkEffect.give_up_place_effect Mem s before b2 s2).mp hgu with
          | idle => exact ⟨(fun h => by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
          | @resolving cap _ _ hrc hfl _ hgu =>
            unfold Link.queue_up at hgu
            by_cases hlt : s.owed_up_len < cap
            · rw [ite_eq_left hlt] at hgu
              obtain ⟨_, -, hgu⟩ := result_bind_eq_ok hgu
              obtain ⟨_, -, hgu⟩ := result_bind_eq_ok hgu
              obtain ⟨_, -, hgu⟩ := result_bind_eq_ok hgu
              obtain ⟨⟨_, _⟩, -, hgu⟩ := result_bind_eq_ok hgu; simp only [uncurry_apply_pair] at hgu
              obtain ⟨_, -, hgu⟩ := result_bind_eq_ok hgu
              obtain ⟨_, -, hgu⟩ := result_bind_eq_ok hgu
              simp only [ok.injEq, Prod.mk.injEq] at hgu
              obtain ⟨hb2, hs2⟩ := hgu; subst hb2; subst hs2
              exact ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
            · rw [ite_eq_right hlt, ok.injEq, Prod.mk.injEq] at hgu
              obtain ⟨hb2, hs2⟩ := hgu; subst hb2; subst hs2
              exact ⟨fun _ => ⟨rfl, hrc, hfl⟩, fun h => (by cases h)⟩
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          obtain ⟨rfl, hrc, hfl⟩ := hgu_post.1 rfl
          exact ⟨rfl, rfl, rfl, Or.inr ⟨v.val, hv_lt8, before, hbef_get, hbef_nz, hfl, hrc⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          have hs2_p := hgu_post.2 rfl
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [note_ns_evicted_spec, ok.injEq] at hs3; subst hs3
          read_incomplete_stamp
          exact finish_inc stamped v _ (stampNow.trans hs2_p.1) (stampRetrans.trans hs2_p.2.1)
            (stampOwed.trans hs2_p.2.2) rfl (by cases en; simp only at hinc; subst hinc; rfl) rfl h
      · rw [ite_eq_right hcond] at h
        read_incomplete_stamp
        exact finish_inc stamped v _ stampNow stampRetrans stampOwed rfl
          (by cases en; simp only at hinc; subst hinc; rfl) rfl h
  · rw [ite_eq_right hpl8] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨before, -, h⟩ := result_bind_eq_ok h
    rw [same_reach_spec, Std.bind_ok] at h
    simp only [hinc, Std.bind_ok, decide_eq_false room, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, uncurry_apply_pair] at h
    have hcond_f : ((pl = 8#usize) && (before.address != 0#u128)) = false := by simp [hpl8]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at h
    read_incomplete_stamp
    exact finish_inc stamped pl _ stampNow stampRetrans stampOwed rfl
      (by cases en; simp only at hinc; subst hinc; rfl) rfl h

private theorem apply6_existing_not_expired_gen {s s' : ArrayLink} {now : U64} {address : U128}
    {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable) (hrr : actions.routers = .Keep)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (unchanged : en.reach = .Incomplete → ∀ i row, nd.Nd.place Mem s.nd address = ok i →
      s.nd.cache.val[i.val]? = some row → 0 < s.nd.retrans_ms.val → ¬ HasHole s.nd.cache → NotExpiredProbe now s.nd.retrans_ms row)
    (hgood : en.reach ≠ .Probe ∨ actions.solicit = .Unicast)
    (h : discovery.Link.apply6 Mem s now address (some en) actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    ∃ p < 8,
      (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
      ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ (0 < s.nd.retrans_ms.val → ¬ HasHole s.nd.cache → NotExpiredProbe now s.nd.retrans_ms nb') := by
  cases (LinkEffect.apply6_effect Mem s now address (some en) actions confirmed s').mp h with
  | unreachable _ bad _ => exact (hnu bad).elim
  | @kept s1 pl len settle rest =>
    have state := settle.routers.eq_of_keep hrr
    subst s1
    have lenEq : len = 8#usize := Library.ok_inj (settle.size.symm.trans (cache_len_eq s.nd))
    subst len
    obtain ⟨place, known⟩ := place_spec s.nd address
    have same : place = pl := Library.ok_inj (known.run.symm.trans settle.place)
    subst place
    have within : pl.val < 8 := by
      obtain ⟨i, ib, row, read, addr⟩ := hin
      by_contra outside
      exact known.no_dup hnz i (by omega) row read addr
    obtain ⟨_, before, beforeRead, beforeAddr⟩ := known.found within
    have present : ∃ row, s.nd.cache.val[pl.val]? = some row ∧ row.address ≠ 0#u128 :=
      ⟨before, beforeRead, beforeAddr ▸ hnz⟩
    have found : pl ≠ 8#usize := fun equal => by
      rw [equal] at within
      exact (Nat.lt_irrefl 8) within
    cases rest with
    | full missing _ _ => exact (found missing).elim
    | exhaustedFresh missing _ _ _ _ _ _ _ => exact (found missing).elim
    | evictRefused missing _ _ _ _ _ _ _ _ _ => exact (found missing).elim
    | fresh missing _ _ _ _ => exact (found missing).elim
    | @exhaustedUpdate _ sl old same _ _ _ _ exhausted =>
      have incomplete : en.reach = .Incomplete := by
        by_contra different
        have allowed := (LinkEffect.apply6Exhausted_eq_false s.resolution_serial en.reach
          (LinkEffect.apply6Moved false old same)).2 (fun equal => (different equal).elim)
        rw [allowed] at exhausted
        cases exhausted
      exact ⟨rfl, rfl, pl.val, within, fun _ _ _ => rfl, present, before, beforeRead,
        unchanged incomplete pl before settle.place beforeRead⟩
    | update _ place =>
      have resolvedState := LinkEffect.resolution_for_state _ place.allocation
      rw [place.evict.eq_of_held] at resolvedState
      have ⟨clock, retrans, _, other, row, read, _, entry, _, kept⟩ :=
        finish_apply6_cache_slot place.finish
      have cache := congrArg (fun j : ArrayLink => j.nd.cache) resolvedState
      have oldClock := congrArg (fun j : ArrayLink => j.now) resolvedState
      have oldRetrans := congrArg (fun j : ArrayLink => j.nd.retrans_ms) resolvedState
      refine ⟨clock.trans oldClock, retrans.trans oldRetrans,
        pl.val, within, fun j inside neq => (other j inside neq).trans (by rw [cache]),
        present, row, read, ?_⟩
      intro _ _ _ _ probe quiet _
      rcases hgood with notProbe | unicast
      · exact (notProbe ((congrArg nd.Entry.reach entry).symm.trans probe)).elim
      · rcases kept with ⟨wants, _, _, _⟩ | ⟨since, _⟩
        · rw [unicast] at wants
          simp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, ↓reduceIte] at wants
          rw [wants] at quiet
          cases quiet
        · right
          rw [since]
          omega

theorem timers_loop0_preserves_cache_now :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (at' : Usize),
      at'.val ≤ x.nd.own_len.val → x.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem x now at' = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms,
         y.nd.reachable_ms, y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu,
         y.nd.dad_transmits, y.nd.solicitations, y.nd.solicit_at,
         y.nd.random, y.nd.nonces, y.nd.generation, y.nd.router_told, y.nd.router_next, y.nd.dests, y.nd.enabled, y.nd.enabled_at,
         y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next,
         y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.nd.cache = x.nd.cache ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.now = x.now := by
  intro m; induction m with
  | zero =>
    intro x y now at' hle hm hl
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (at' < x.nd.own_len) by scalar_tac), ok.injEq] at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨cache, retransmit, clock⟩ :
        x.nd.cache = y.nd.cache ∧ x.nd.retrans_ms = y.nd.retrans_ms ∧ x.now = y.now := by
      tauto
    exact ⟨cache.symm, retransmit.symm, clock.symm⟩
  | succ m ih =>
    intro x y now at' hle hm hl
    have hlt : at' < x.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    have hx1_p : x1.nd.cache = x.nd.cache ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧ x1.now = x.now ∧ x1.nd.own_len = x.nd.own_len := by
      split_ifs at hx1
      · unfold discovery.Link.dad_timer at hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        split_ifs at hx1
        · obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, x2⟩, howe, hx1⟩ := result_bind_eq_ok hx1
          simp only [uncurry_apply_pair, ok.injEq] at hx1; subst hx1
          have ho := owe_up_preserves_nd_now howe
          exact ⟨by rw [ho.1], by rw [ho.1], ho.2.1, by rw [ho.1]⟩
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨at1, hat1, hl⟩ := result_bind_eq_ok hl
    have hat1v : at1.val = at'.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hat1; subst hat1; simpa using hrv
    have hrec := ih x1 y now at1 (by rw [hx1_p.2.2.2]; omega) (by rw [hx1_p.2.2.2]; omega) hl
    exact ⟨hrec.1.trans hx1_p.1, hrec.2.1.trans hx1_p.2.1, hrec.2.2.trans hx1_p.2.2.1⟩

theorem timers_loop1_no_expired :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (0 < x.nd.retrans_ms.val →
        HasHole x.nd.cache ∨ ∀ j < pl.val, ∀ n, x.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) →
      discovery.Link.timers_loop1 Mem x now pl = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
      (0 < x.nd.retrans_ms.val →
        HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  intro m; induction m with
  | zero =>
    intro x y now pl hle hm hinv hl
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hl
    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this
    have hpl8 : pl.val = 8 := by omega
    refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun h j hj => h j (by omega))⟩
  | succ m ih =>
    intro x y now pl hle hm hinv hl
    have hpl8 : pl.val < 8 := by omega
    have hlt_pl : pl < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt_pl,
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    rw [hpl1, Std.bind_ok] at hl
    have hstep : x1.now = x.now ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧
        (0 < x.nd.retrans_ms.val →
          HasHole x1.nd.cache ∨ ∀ j < pl1.val, ∀ nb, x1.nd.cache.val[j]? = some nb → NotExpiredProbe now x.nd.retrans_ms nb) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
        simp only [hnz_b, ↓reduceIte] at hx1
        obtain ⟨⟨s_w, b_w⟩, hsw, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨asrc, -, hx1⟩ := result_bind_eq_ok hx1
        by_cases hclear : (decide ¬b_w = true && decide (asrc = 0#u128)) = true
        · simp only [hclear, ↓reduceIte, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hx1
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
          rw [hidx_mut, Std.bind_ok, uncurry_apply_pair] at hx1
          obtain ⟨sent1, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨dl, back⟩, hdl, hx1⟩ := result_bind_eq_ok hx1
          have hback : back = id := by
            split_ifs at hdl
            · obtain ⟨_, -, hdl⟩ := result_bind_eq_ok hdl
              obtain ⟨_, -, hdl⟩ := result_bind_eq_ok hdl
              simp only [ok.injEq, Prod.mk.injEq] at hdl; exact hdl.2.symm
            · simp only [ok.injEq, Prod.mk.injEq] at hdl; exact hdl.2.symm
          subst hback
          simp only [uncurry_apply_pair, id_eq, ok.injEq] at hx1; subst hx1
          have hentry_n : entry = n := by rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
          let nb1 : nd.Neighbour6 := { entry with since := now, deadline := dl, sent := sent1, want_ns := .Nothing }
          have hc_val : (arrayMutBack x.nd.cache (back_mut nb1)).val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          refine ⟨rfl, rfl, fun hret => ?_⟩
          rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
          · left; refine ⟨j, hj8, nj, ?_, hj0⟩
            have hne : j ≠ pl.val := by intro heq; subst heq; rw [hn_get, Option.some.injEq] at hnj; subst hnj; exact hnz hj0
            change (arrayMutBack x.nd.cache (back_mut nb1)).val[j]? = some nj
            rw [hc_val, List.getElem?_set_ne (Ne.symm hne)]; exact hnj
          · right; intro j hj nb hnb
            change (arrayMutBack x.nd.cache (back_mut nb1)).val[j]? = some nb at hnb
            rw [hc_val] at hnb
            by_cases hje : j = pl.val
            · subst hje; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
              intro _ _ _ _ _; right; simp only [nb1]; omega
            · rw [List.getElem?_set_ne (Ne.symm hje)] at hnb
              exact hprev j (by omega) nb hnb
        · simp only [hclear] at hx1
          obtain ⟨b1, hb1, hx1⟩ := result_bind_eq_ok hx1
          have hsw_eq : s_w = n.want_ns ∧ (b_w = true ↔ n.want_ns = .Nothing) := by
            cases hwn : n.want_ns <;> simp [hwn] at hsw <;> exact ⟨hsw.1.symm, by simp [hsw.2.symm]⟩
          have hb1_eq : b1 = true ↔ n.want_ns = .Nothing := by
            cases hwn : n.want_ns <;> rw [hsw_eq.1, hwn] at hb1 <;> simp at hb1 <;> simp [← hb1]
          by_cases hrun : (b1 && decide (n.deadline ≤ now)) = true
          · simp only [hrun, ↓reduceIte] at hx1
            have hwn0 : n.want_ns = .Nothing := hb1_eq.mp (Bool.and_eq_true _ _ |>.mp hrun).1
            have hn_eq : ({
                address := n.address, resolution := n.resolution, entry := n.entry, since := n.since, deadline := n.deadline,
                sent := n.sent, failed := n.failed, want_ns := s_w, ns_spaced_from := n.ns_spaced_from } : nd.Neighbour6) = n := by
              cases n; simp only [hsw_eq.1]
            rw [hn_eq] at hx1
            unfold discovery.Link.neighbour_timer at hx1
            cases hfl : n.failed with
            | true =>
              simp only [hfl, ↓reduceIte] at hx1
              obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp [LinkEffect.no_actions_eq]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx1
              exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
            | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hx1
              cases hrc : n.entry.reach with
              | Stale =>
                simp only [hrc, ok.injEq] at hx1; subst hx1
                refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                by_cases hje : j = pl.val
                · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                · exact hprev j (by omega) nb hnb
              | Reachable =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  obtain ⟨⟨after1, acts⟩, hnud, hx1⟩ := result_bind_eq_ok hx1
                  have hnud_eq : after1 = some { n.entry with reach := .Stale } ∧ acts = nd.NO_ACTIONS := by
                    rw [LinkEffect.nud_step_reachable_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, hnud.2.symm⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, LinkEffect.no_actions_eq] at hx1
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                      (by simp) (Or.inl (by simp)) hx1
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  by_cases hole : HasHole x.nd.cache
                  · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                    left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · have hprev := (hinv hret).resolve_left hole
                    right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Delay =>
                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hx1
                by_cases hel : n.since.val + 5000 ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  obtain ⟨⟨after1, acts⟩, hnud, hx1⟩ := result_bind_eq_ok hx1
                  have hnud_eq : after1 = some { n.entry with reach := .Probe } ∧ acts = { nd.NO_ACTIONS with solicit := .Unicast } := by
                    rw [LinkEffect.nud_step_delay_timeout hrc, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, hnud.2.symm⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, LinkEffect.no_actions_eq] at hx1
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (by simp) (Or.inr rfl) hx1
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  by_cases hole : HasHole x.nd.cache
                  · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                    left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · have hprev := (hinv hret).resolve_left hole
                    right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Incomplete =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx1
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (by
                          intro _ index row read slot positive noHole
                          obtain ⟨first, spec⟩ := place_spec x.nd n.address
                          have same := Library.ok_inj (spec.run.symm.trans read)
                          subst first
                          have le : index.val ≤ pl.val := by
                            by_contra later
                            exact spec.no_dup hnz pl.val (by omega) n hn_get rfl
                          by_cases same : index.val = pl.val
                          · rw [same, hn_get, Option.some.injEq] at slot
                            subst row
                            intro _ _ probe
                            rw [hrc] at probe
                            cases probe
                          · exact ((hinv positive).resolve_left noHole) index.val (by omega) row slot)
                        (Or.inl (by rw [hrc]; intro h; cases h)) hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    by_cases hole : HasHole x.nd.cache
                    · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                      left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · have hprev := (hinv hret).resolve_left hole
                      right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair] at hx1
                    unfold discovery.Link.apply6 at hx1
                    simp only [LinkEffect.no_actions_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hx1
                    obtain ⟨hnow1, hret1, hfail_c⟩ := fail_resolution6_not_expired hnz hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    rcases hfail_c with hceq | ⟨p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_fl⟩
                    · rcases hinv hret with hhole | hprev
                      · exact Or.inl (hceq ▸ hhole)
                      · right; intro j hj nb hnb
                        rw [hceq] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                    · rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                      · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                        have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                        rw [hoth j hj8 hne]; exact hnj
                      · right; intro j hj nb hnb
                        by_cases hjp : j = p
                        · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb
                          intro _ hnf; rw [hnb'_fl] at hnf; cases hnf
                        · rw [hoth j (by omega) hjp] at hnb
                          by_cases hjpl : j = pl.val
                          · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                          · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Probe =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                  · have hsent3 : n.sent.val < 3 := by simpa [nd.MAX_UNICAST_SOLICIT] using hlt3
                    have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx1
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp) (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩
                        (fun impossible => by rw [hrc] at impossible; cases impossible) (Or.inr rfl) hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    by_cases hole : HasHole x.nd.cache
                    · obtain ⟨j, hj8, nj, hnj, hj0⟩ := hole
                      left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · have hprev := (hinv hret).resolve_left hole
                      right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret hole
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; exact Or.inl hsent3
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hx1
                    obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx1
                    exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; right; omega
                  · exact hprev j (by omega) nb hnb
          · simp only [hrun, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
            refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
            by_cases hje : j = pl.val
            · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb
              intro _ _ _ hwn0 hdl
              exfalso; exact hrun (by rw [hb1_eq.mpr hwn0, decide_eq_true hdl]; rfl)
            · exact hprev j (by omega) nb hnb
      · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
        have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
        simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
        exact ⟨rfl, rfl, fun _ => Or.inl ⟨pl.val, hpl8, n, hn_get, hnz_eq⟩⟩
    obtain ⟨hnow1, hret1, hinv1⟩ := hstep
    obtain ⟨hnow2, hret2, hfin⟩ := ih x1 y now pl1 (by omega) (by omega) (fun hret => hret1 ▸ hinv1 (hret1 ▸ hret)) hl
    exact ⟨hnow2.trans hnow1, hret2.trans hret1, fun hret => hret1 ▸ hfin (hret1 ▸ hret)⟩

end LinkLayerNdBridge
