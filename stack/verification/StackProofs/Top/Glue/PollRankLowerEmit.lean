import StackProofs.Top.Glue.PollRankLowerOps

/-! Strict drop of `lowerLinkWork` on `Link.emit` after `Link.prepare = some`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Strict drop on `Link.emit` after `Link.prepare = some` -/

private theorem emit_dad_work_lt {s s' : ArrayLink} {eff : U64} {idx : Usize} {out out' : Slice U8}
    (retransPos : 0 < s.nd.retrans_ms.val)
    (hready : discovery.Link.ready_dad Mem s eff = ok idx)
    (hlt : idx < s.nd.own_len)
    (h : discovery.Link.emit_dad Mem s eff idx out = ok (s', out')) :
    lowerLinkWork eff s' < lowerLinkWork eff s ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  have hownLe : s.nd.own_len.val ≤ 4 := by
    unfold discovery.Link.ready_dad at hready
    obtain ⟨_, -, hready⟩ := Library.bind_ok_inv hready
    obtain ⟨_, howned, _⟩ := Library.bind_ok_inv hready
    unfold nd.Nd.owned at howned
    simp only [array_as_ref_eq, Std.bind_ok] at howned
    change core.slice.index.SliceIndexRangeToUsizeSlice.index
      { «end» := s.nd.own_len } s.nd.own.to_slice = ok _ at howned
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at howned
    split_ifs at howned with hle
    · simpa [Slice.length, Array.val_to_slice, s.nd.own.property] using hle
    · simp at howned
  obtain ⟨ridx, rpost⟩ := LinkLayerNdWire.ready_dad_spec s eff hownLe
  have hidxEq : ridx = idx := Library.ok_inj (rpost.run.symm.trans hready)
  subst hidxEq
  obtain ⟨o0, ho0Get, ho0Tent, ho0SentLt, ho0Spaced, _⟩ := rpost.found hlt
  obtain ⟨tested, back, sent, deadline, due, hidxMut, hinc, hframe⟩ := LinkLayerNdWire.emit_dad_own_update h
  have hb := LinkLayerResCap.slice_index_mut_ok_bounds s.nd.own ridx tested back hidxMut
  have htestedEq : tested = o0 := by
    have hg := hb.2.1
    rw [ho0Get, Option.some.injEq] at hg
    exact hg.symm
  have hsentNz : sent ≠ 0#u32 := by
    have hval : sent.val = tested.dad.sent.val + 1 := by
      have hs := U32.add_spec (x := tested.dad.sent) (y := 1#u32) (by
        rw [htestedEq]
        have hle : s.nd.dad_transmits.val < 256 := s.nd.dad_transmits.hBounds
        scalar_tac)
      rw [hinc] at hs
      simpa using hs
    intro h0
    have : sent.val = 0 := by rw [h0]; rfl
    omega
  have hdadLt : dadAtCount eff s' < dadAtCount eff s := by
    rw [← hframe]
    unfold dadAtCount
    dsimp only
    rw [hb.2.2, List.take_set]
    have htakeGet : (s.nd.own.val.take s.nd.own_len.val)[ridx.val]? = some tested := by
      have hltVal : ridx.val < s.nd.own_len.val := hlt
      rw [List.getElem?_take, ite_eq_left hltVal]
      exact hb.2.1
    refine countP_set_lt (s.nd.own.val.take s.nd.own_len.val) ridx.val htakeGet ?_ ?_
    · rw [htestedEq]
      unfold dadSlotCanSend
      rw [ho0Tent]
      rcases ho0Spaced with h0 | hsp
      · have h0u : o0.dad.sent = 0#u32 := UScalar.eq_of_val_eq h0
        simp [h0u]
      · simp [hsp]
    · unfold dadSlotCanSend
      rw [htestedEq, ho0Tent]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hsentNz, by omega⟩
  refine ⟨?_, by rw [← hframe], by rw [← hframe]⟩
  unfold lowerLinkWork
  have h1 : s'.owed_len = s.owed_len := by rw [← hframe]
  have h2 : nsAtCount eff s' = nsAtCount eff s := by rw [← hframe]; rfl
  have h3 : rsBurst s' = rsBurst s := by rw [← hframe]; rfl
  have h4 : arpAtCount eff s' = arpAtCount eff s := by rw [← hframe]; rfl
  rw [h1, h2, h3, h4]
  omega

private theorem emit_ns_work_lt {s s' : ArrayLink} {eff : U64} {place : Usize} {out out' : Slice U8}
    (retransPos : 0 < s.nd.retrans_ms.val)
    (hready : discovery.Link.ready_ns Mem s eff = ok place)
    (hlt : place.val < 8)
    (h : discovery.Link.emit_ns Mem s eff place out = ok (s', out')) :
    lowerLinkWork eff s' < lowerLinkWork eff s ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  have hownLe : s.nd.own_len.val ≤ 4 := by
    unfold discovery.Link.ready_ns at hready
    obtain ⟨_, -, hready⟩ := Library.bind_ok_inv hready
    obtain ⟨_, hsrc, _⟩ := Library.bind_ok_inv hready
    unfold nd.Nd.assigned_source at hsrc
    obtain ⟨_, howned, _⟩ := Library.bind_ok_inv hsrc
    unfold nd.Nd.owned at howned
    simp only [array_as_ref_eq, Std.bind_ok] at howned
    change core.slice.index.SliceIndexRangeToUsizeSlice.index
      { «end» := s.nd.own_len } s.nd.own.to_slice = ok _ at howned
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at howned
    split_ifs at howned with hle
    · simpa [Slice.length, Array.val_to_slice, s.nd.own.property] using hle
    · simp at howned
  obtain ⟨rpl, _, rpost⟩ := LinkLayerNdWire.ready_ns_spec s eff hownLe
  have hplEq : rpl = place := Library.ok_inj (rpost.run.symm.trans hready)
  subst hplEq
  obtain ⟨_, n0, hn0Get, hn0Pred⟩ := rpost.found hlt
  unfold discovery.Link.emit_ns at h
  simp only [array_as_ref_eq, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at h
  obtain ⟨⟨entry, put⟩, hidx, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  have hframe := (Prod.mk.inj (Library.ok_inj h)).1
  have hb := LinkLayerResCap.slice_index_mut_ok_bounds s.nd.cache rpl entry put hidx
  have hentryEq : entry = n0 := by
    have hg := hb.2.1
    rw [hn0Get, Option.some.injEq] at hg
    exact hg.symm
  have hnsLt : nsAtCount eff s' < nsAtCount eff s := by
    rw [← hframe]
    unfold nsAtCount
    change (arrayMutBack s.nd.cache (put _)).val.countP (nsSlotCanSend eff s) <
      s.nd.cache.val.countP (nsSlotCanSend eff s)
    rw [hb.2.2]
    refine countP_set_lt s.nd.cache.val rpl.val hb.2.1 ?_ ?_
    · rw [hentryEq]
      unfold nsSlotCanSend
      rw [ite_eq_right hn0Pred.1]
      have hsp := hn0Pred.2.2
      cases hw : n0.ns_spaced_from with
      | Never => rfl
      | At t =>
        rw [hw] at hsp
        simp only [whenSpaced, decide_eq_true_eq]
        exact hsp
    · unfold nsSlotCanSend
      rw [hentryEq, ite_eq_right hn0Pred.1]
      exact whenSpaced_at_self retransPos
  refine ⟨?_, by rw [← hframe], by rw [← hframe]⟩
  unfold lowerLinkWork
  have h1 : s'.owed_len = s.owed_len := by rw [← hframe]
  have h2 : dadAtCount eff s' = dadAtCount eff s := by rw [← hframe]; rfl
  have h3 : rsBurst s' = rsBurst s := by rw [← hframe]; rfl
  have h4 : arpAtCount eff s' = arpAtCount eff s := by rw [← hframe]; rfl
  rw [h1, h2, h3, h4]
  omega

private theorem emit_rs_work_lt {s s' : ArrayLink} {eff : U64} {out out' : Slice U8}
    (hready : discovery.Link.ready_rs Mem s eff = ok true)
    (h : discovery.Link.emit_rs Mem s eff out = ok (s', out')) :
    lowerLinkWork eff s' < lowerLinkWork eff s ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  obtain ⟨b, hspec, hiff⟩ := LinkLayerNdWire.ready_rs_spec s eff
  have hb : b = true := Library.ok_inj (hspec.symm.trans hready)
  have hpred := hiff.mp hb
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨sol1, hsol1, h⟩ := Library.bind_ok_inv h
  obtain ⟨solAt1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  have hframe := (Prod.mk.inj (Library.ok_inj h)).1
  have hsolVal : sol1.val = s.nd.solicitations.val + 1 := by
    have hlt3 := hpred.2.1
    have hs := U8.add_spec (x := s.nd.solicitations) (y := 1#u8) (by scalar_tac)
    rw [hsol1] at hs
    simpa using hs
  have hrsLt : rsBurst s' < rsBurst s := by
    rw [← hframe]
    unfold rsBurst
    dsimp only
    have hne : (s.nd.solicit_at == core.num.U64.MAX) = false := by
      simp [hpred.1]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlt3 := hpred.2.1
    split_ifs <;> omega
  refine ⟨?_, by rw [← hframe], by rw [← hframe]⟩
  unfold lowerLinkWork
  have h1 : s'.owed_len = s.owed_len := by rw [← hframe]
  have h2 : dadAtCount eff s' = dadAtCount eff s := by rw [← hframe]; rfl
  have h3 : nsAtCount eff s' = nsAtCount eff s := by rw [← hframe]; rfl
  have h4 : arpAtCount eff s' = arpAtCount eff s := by rw [← hframe]; rfl
  rw [h1, h2, h3, h4]
  omega

private theorem write_nd_ready_work {s s' : ArrayLink} {eff : U64} {out out' : Slice U8} {wrote : Bool}
    (retransPos : 0 < s.nd.retrans_ms.val)
    (h : discovery.Link.write_nd_ready Mem s eff out = ok (wrote, s', out')) :
    (wrote = true → lowerLinkWork eff s' < lowerLinkWork eff s ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms) ∧
    (wrote = false → s' = s ∧ ∀ len, discovery.Link.nd_ready_len Mem s eff = ok len → ¬ (len > 0#usize)) := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨dad, hdad, h⟩ := Library.bind_ok_inv h
  by_cases hdadLt : dad < s.nd.own_len
  · rw [ite_eq_left hdadLt] at h
    obtain ⟨⟨s1, out1⟩, hemit, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have heq := Library.ok_inj h
    cases (Prod.mk.inj heq).1
    have hs1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    subst hs1
    exact ⟨fun _ => emit_dad_work_lt retransPos hdad hdadLt hemit, fun hc => by cases hc⟩
  · rw [ite_eq_right hdadLt] at h
    obtain ⟨ns, hns, h⟩ := Library.bind_ok_inv h
    obtain ⟨clen, hclen, h⟩ := Library.bind_ok_inv h
    have hclen8 : nd.Nd.cache_len Mem s.nd = ok 8#usize := by
      unfold nd.Nd.cache_len
      simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice, s.nd.cache.property]
    rw [hclen8, ok.injEq] at hclen; subst hclen
    by_cases hnsLt : ns < 8#usize
    · rw [ite_eq_left hnsLt] at h
      obtain ⟨⟨s1, out1⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      have heq := Library.ok_inj h
      cases (Prod.mk.inj heq).1
      have hs1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      subst hs1
      exact ⟨fun _ => emit_ns_work_lt retransPos hns hnsLt hemit, fun hc => by cases hc⟩
    · rw [ite_eq_right hnsLt] at h
      obtain ⟨rs, hrs, h⟩ := Library.bind_ok_inv h
      cases rs with
      | true =>
        rw [ite_eq_left rfl] at h
        obtain ⟨⟨s1, out1⟩, hemit, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        have heq := Library.ok_inj h
        cases (Prod.mk.inj heq).1
        have hs1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        subst hs1
        exact ⟨fun _ => emit_rs_work_lt hrs hemit, fun hc => by cases hc⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at h
        have heq := Library.ok_inj h
        cases (Prod.mk.inj heq).1
        have hs1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        subst hs1
        refine ⟨(fun hc => by cases hc), fun _ => ⟨rfl, fun len hlen => ?_⟩⟩
        unfold discovery.Link.nd_ready_len at hlen
        rw [hdad, Std.bind_ok, ite_eq_right hdadLt, hns, Std.bind_ok,
          hclen8, Std.bind_ok, ite_eq_right hnsLt,
          hrs, Std.bind_ok, ite_eq_right Bool.false_ne_true] at hlen
        cases Library.ok_inj hlen
        decide

private theorem write_request_work_lt {s s' : ArrayLink} {eff : U64} {out out' : Slice U8} {idx : Usize}
    (hNow : s.now = eff)
    (hwanted : Link.wanted Mem s eff = ok idx)
    (hne : idx ≠ 8#usize)
    (h : Link.write_request Mem s out = ok (s', out')) :
    lowerLinkWork eff s' < lowerLinkWork eff s ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms := by
  obtain ⟨at', count, hw, hlen, _, hrow⟩ := LinkEffect.write_request_effect Mem h
  rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
  rw [hNow] at hw
  have hatEq : at' = idx := Library.ok_inj (hw.symm.trans hwanted)
  subst hatEq
  have wr := hrow hne
  obtain ⟨s1, back, hasMut, n1, put, sent, hidxMut, hnbEq⟩ := wr.rows
  simp only [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hasMut
  obtain ⟨rfl, rfl⟩ := hasMut
  have hb := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours at' n1 put hidxMut
  -- Extract `asksNow n1 eff = true` from `wanted = ok at'` with `at' ≠ 8`
  have hrun := (LinkEffect.wanted_effect Mem s eff at').mp hwanted
  have hasks : LinkEffect.asksNow n1 eff = true := by
    cases hrun with
    | unaddressed hlen _ =>
      rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
      exact absurd rfl hne
    | scan hlen _ hfirst =>
      rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
      cases hfirst with
      | none _ => exact absurd rfl hne
      | hit _ _ _ hhit =>
        cases hhit with
        | hit hasRef hread hasks' =>
          simp only [array_as_ref_eq, ok.injEq] at hasRef; subst hasRef
          have hget0 := (LinkLayerResCap.slice_index_ok_bounds s.neighbours _ _ hread).2
          rw [hb.2.1, Option.some.injEq] at hget0
          rw [hget0]
          exact hasks'
  have hasksP := LinkEffect.asksNow_eq_true n1 eff |>.mp hasks
  have hsp : whenSpaced eff 1000 n1.asked = true := by
    have hiff := (LinkEffect.spacedNow_iff n1.asked eff).mp hasksP.2.2.2
    cases hw : n1.asked with
    | Never => rfl
    | At t =>
      rw [hw] at hiff
      simp only [whenSpaced, decide_eq_true_eq]
      have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
      omega
  have harpLt : arpAtCount eff s' < arpAtCount eff s := by
    unfold arpAtCount
    rw [hnbEq, hb.2.2]
    refine countP_set_lt s.neighbours.val at'.val hb.2.1 ?_ ?_
    · have waits := hasksP.1
      unfold arpSlotCanAsk
      cases kept : n1.kept <;> rw [kept] at waits <;> first | exact hsp | cases waits
    · unfold arpSlotCanAsk; rw [hNow]
      exact whenSpaced_at_self (by decide)
  have hOwed : s'.owed_len = s.owed_len := by simpa [LinkRecord.Part.Same] using wr.keeps .owedLen (by decide)
  have hOwn : s'.nd.own = s.nd.own := by simpa [LinkRecord.Part.Same] using wr.keeps .ndOwn (by decide)
  have hOwnLen : s'.nd.own_len = s.nd.own_len := by simpa [LinkRecord.Part.Same] using wr.keeps .ndOwnLen (by decide)
  have hCache : s'.nd.cache = s.nd.cache := by simpa [LinkRecord.Part.Same] using wr.keeps .ndCache (by decide)
  have hUnheld : s'.nd.ns_unheld = s.nd.ns_unheld := by simpa [LinkRecord.Part.Same] using wr.keeps .ndNsUnheld (by decide)
  have hSolAt : s'.nd.solicit_at = s.nd.solicit_at := by simpa [LinkRecord.Part.Same] using wr.keeps .ndSolicitAt (by decide)
  have hSols : s'.nd.solicitations = s.nd.solicitations := by simpa [LinkRecord.Part.Same] using wr.keeps .ndSolicitations (by decide)
  have hRet : s'.nd.retrans_ms = s.nd.retrans_ms := by simpa [LinkRecord.Part.Same] using wr.keeps .ndRetransMs (by decide)
  have hNow' : s'.now = s.now := by simpa [LinkRecord.Part.Same] using wr.keeps .now (by decide)
  refine ⟨?_, hNow', hRet⟩
  unfold lowerLinkWork dadAtCount nsAtCount nsSlotCanSend rsBurst
  rw [hOwed, hOwn, hOwnLen, hCache, hUnheld, hSolAt, hSols, hRet]
  omega

/-- **`Link.emit` strictly decreases `lowerLinkWork` after `Link.prepare = some`.** -/
theorem link_emit_after_prepare_lowerLinkWork_lt
    {s s1 s2 : ArrayLink} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {out out' : Slice U8}
    (retransPos : 0 < s.nd.retrans_ms.val)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (some hd, s1))
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s1 now out =
      ok (s2, out')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s2 < lowerLinkWork eff s ∧
    s2.now = eff ∧
    s2.nd.retrans_ms = s.nd.retrans_ms := by
  obtain ⟨hPrepLe, hNow1, hRet1, hReady⟩ := link_prepare_work_le hprep
  have hReady1 := hReady hd rfl
  have hRetPos1 : 0 < s1.nd.retrans_ms.val := by rw [hRet1]; exact retransPos
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
  rw [LinkEffect.advance_eq, Std.bind_ok] at hemit
  have hadv1 : LinkEffect.advancedLink s1 now = s1 := by
    unfold LinkEffect.advancedLink
    have heq : LinkEffect.advancedNow s1.now now = s1.now := by
      rw [hNow1]; exact lowerEffNow_idem now s.now
    rw [heq]
  rw [hadv1] at hemit
  by_cases howed0 : s1.owed_len = 0#usize
  · rw [ite_eq_left howed0] at hemit
    obtain ⟨⟨wrote, sm, outm⟩, hnd, hemit⟩ := Library.bind_ok_inv hemit
    simp only [Std.uncurry_apply_pair] at hemit
    rw [hNow1] at hnd
    obtain ⟨hTrue, hFalse⟩ := write_nd_ready_work hRetPos1 hnd
    cases wrote with
    | true =>
      rw [ite_eq_left rfl] at hemit
      have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
      subst heq
      obtain ⟨hLt, hNow2, hRet2⟩ := hTrue rfl
      exact ⟨Nat.lt_of_lt_of_le hLt hPrepLe, hNow2.trans hNow1, hRet2.trans hRet1⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hemit
      obtain ⟨hEq, hNoNd⟩ := hFalse rfl
      rw [hEq] at hemit
      have hArpReady : ∃ idx, Link.wanted Mem s1 (lowerEffNow now s.now) = ok idx ∧ idx ≠ 8#usize := by
        rcases hReady1 with hO | ⟨len, hNdLen, hPos⟩ | hW
        · exact absurd howed0 hO
        · exact absurd hPos (hNoNd len hNdLen)
        · exact hW
      obtain ⟨idx, hwanted, hne⟩ := hArpReady
      obtain ⟨hLt, hNow2, hRet2⟩ := write_request_work_lt hNow1 hwanted hne hemit
      exact ⟨Nat.lt_of_lt_of_le hLt hPrepLe, hNow2.trans hNow1, hRet2.trans hRet1⟩
  · rw [ite_eq_right howed0] at hemit
    obtain ⟨⟨owed, sPop⟩, hpop, hemit⟩ := Library.bind_ok_inv hemit
    simp only [Std.uncurry_apply_pair] at hemit
    obtain ⟨hPopLe, hPopDrop⟩ := pop_owed_work_le (lowerEffNow now s.now) hpop
    have hs2Eq : s2 = sPop := by
      cases owed with
      | Arp _ =>
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        exact (Prod.mk.inj (Library.ok_inj hemit)).1.symm
      | Nd _ =>
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        exact (Prod.mk.inj (Library.ok_inj hemit)).1.symm
    subst hs2Eq
    have hLt : lowerLinkWork (lowerEffNow now s.now) s2 < lowerLinkWork (lowerEffNow now s.now) s1 := by
      unfold lowerLinkWork
      have := hPopLe.dad; have := hPopLe.ns; have := hPopLe.rs; have := hPopLe.arp
      omega
    exact ⟨Nat.lt_of_lt_of_le hLt hPrepLe, hPopLe.now.trans hNow1, hPopLe.retrans.trans hRet1⟩

end StackGlue.Poll
