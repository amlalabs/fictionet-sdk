import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.ResCap.Nd
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations

This file: `resolve4_preserves_resolution_capacity`, `resolve6_preserves_resolution_capacity`, `wrap_preserves_resolution_capacity`, `emit_preserves_resolution_capacity`, `unsent_preserves_resolution_capacity`, `arrive_preserves_resolution_capacity`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerResCap

private theorem router_advertised_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (hr : ResCapInv s) (h : discovery.Link.router_advertised Mem s now env rd = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.router_advertised at h
  cases hhdr : rd.header with
  | RouterSolicitation | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
    simp only [hhdr, ok.injEq] at h; subst h; exact hr
  | RouterAdvertisement _ _ _ _ _ _ =>
    simp only [hhdr] at h
    obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
    obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
    have hra : ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
      intro en heq hinc
      unfold nd.ra_learn at haft
      cases bef with
      | none =>
        cases hs : rd.slla <;> (simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; try cases hinc)
      | some b =>
        cases hs : rd.slla with
        | none => simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
        | some _ =>
          simp only [hs] at haft
          obtain ⟨_, -, haft⟩ := result_bind_eq_ok haft
          split_ifs at haft
          · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
          · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; cases hinc
    obtain ⟨s1, hap, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hra en heq hinc
      exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r22, hr22, h⟩ := result_bind_eq_ok h
    rcases r22 with ⟨t, i1, t1, t2, i2, i3, i4, i5, i6, i7, l, i8, i9, i10, i11, a, e, i12, i13, w, w1, i14⟩
    have ht1 : t1 = s1.nd.cache := by
      split_ifs at hr22
      · obtain ⟨⟨_, n⟩, hsr, hr22⟩ := result_bind_eq_ok hr22
        have hnc : n.cache = s1.nd.cache := by
          unfold nd.Nd.sample_reachable at hsr
          obtain ⟨⟨_, _⟩, -, hsr⟩ := result_bind_eq_ok hsr
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hsr; rw [← hsr.2]
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hr22
        rw [← hr22.2.2.1]; exact hnc
      · simp only [ok.injEq, Prod.mk.injEq] at hr22; exact hr22.2.2.1.symm
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
    have hr2 : ResCapInv s2 := by
      split_ifs at hs2
      · obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
        obtain ⟨⟨_, s3⟩, howe, hs2⟩ := result_bind_eq_ok hs2
        simp only [uncurry_apply_pair, ok.injEq] at hs2; subst hs2
        exact (owe_up_preserves_resCapInv howe (resCapInv_frame hr1 rfl ht1 (le_refl _))).1
      · rw [ok.injEq] at hs2; subst hs2; exact resCapInv_frame hr1 rfl ht1 (le_refl _)
    obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
    have hrl := router_lifetime_fields hs3
    have hr3 : ResCapInv s3 := resCapInv_frame hr2 hrl.1 hrl.2.1 (by rw [hrl.2.2])
    obtain ⟨s4, hs4, h⟩ := result_bind_eq_ok h
    have hr4 : ResCapInv s4 := by
      split_ifs at hs4 <;> (rw [ok.injEq] at hs4; subst hs4; exact resCapInv_frame hr3 rfl rfl (le_refl _))
    split_ifs at h
    · obtain ⟨s5, hs5, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact resCapInv_frame (refresh_deadlines_resCapInv hs5 hr4) rfl rfl (le_refl _)
    · rw [ok.injEq] at h; subst h; exact hr4

private theorem redirected_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {target dst : U128} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.redirected Mem s now target dst tlla = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.redirected at h
  obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
  obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
  have hred : ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro en heq hinc
    unfold nd.redirect_learn at haft
    cases bef with
    | none =>
      cases tlla with
      | none => rw [ok.injEq] at haft; subst haft; cases heq
      | some _ => split_ifs at haft <;> (rw [ok.injEq] at haft; subst haft; cases heq; cases hinc)
    | some b =>
      dsimp only at haft
      obtain ⟨⟨en1, rtr⟩, hen1, haft1⟩ := result_bind_eq_ok haft
      simp only [uncurry_apply_pair] at haft1
      have hen1_eq : en1 = b := by split_ifs at hen1 <;> (rw [ok.injEq, Prod.mk.injEq] at hen1; exact hen1.1.symm)
      subst en1
      cases tlla with
      | none =>
        dsimp only at haft1
        rw [ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
      | some _ =>
        dsimp only at haft1
        obtain ⟨bh, -, haft1⟩ := result_bind_eq_ok haft1
        cases bh with
        | true => simp only [↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; cases hinc
  obtain ⟨s1, hap, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := (apply6_resCapInv hr (by simp [LinkEffect.no_actions_eq]) (Or.inl fun en heq hinc => by
    obtain ⟨b, hb, hbinc⟩ := hred en heq hinc
    exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
  obtain ⟨n1, hsd, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hr1 rfl (set_dest_cache hsd) (le_refl _)

private theorem discovery_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {src : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (hr : ResCapInv s) (h : discovery.Link.discovery Mem s now src p = ok (b, s')) :
    ResCapInv s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨o, -, h⟩ := result_bind_eq_ok h
  cases o with
  | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
  | some env =>
    dsimp only at h
    obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := by
      split_ifs at hs1
      · exact timers_preserves_resCapInv hr hs1
      · rw [ok.injEq] at hs1; subst hs1; exact hr
    obtain ⟨bl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨bm, -, h⟩ := result_bind_eq_ok h
    by_cases hskip : ((decide ¬bl = true || decide (env.source = 1#u128)) || bm) = true
    · rw [ite_eq_left hskip, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
    · rw [ite_eq_right hskip] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨o1, -, h⟩ := result_bind_eq_ok h
      cases o1 with
      | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
      | some rd =>
        dsimp only at h
        obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
        have hr2 : ResCapInv s2 := by
          split_ifs at hs2
          · have he := expire_anycast_owed_fields hs2
            exact resCapInv_frame hr1 he.1 (congrArg nd.Nd.cache he.2.1) (by rw [he.2.2])
          · rw [ok.injEq] at hs2; subst hs2; exact hr1
        cases hhdr : rd.header with
        | RouterSolicitation => rw [hhdr, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr2
        | RouterAdvertisement _ _ _ _ _ _ =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact router_advertised_preserves_resCapInv hr2 hs3
        | NeighborSolicitation tgt =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact solicited_preserves_resCapInv hr2 hs3
        | NeighborAdvertisement r sol ov tgt =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact advertised_preserves_resCapInv hr2 hs3
        | Redirect tgt dst =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact redirected_preserves_resCapInv hr2 hs3

private theorem learn_preserves_resCapInv {s s' : ArrayLink} {addr : U32}
    {link : Std.Array U8 6#usize} {now : U64} {ins : Insert} {b : Bool}
    (hr : ResCapInv s) (h : Link.learn Mem s addr link now ins = ok (b, s')) :
    ResCapInv s' := by
  unfold Link.learn at h
  obtain ⟨b0, -, h⟩ := result_bind_eq_ok h
  cases b0 with
  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨u_til, -, h⟩ := result_bind_eq_ok h
    obtain ⟨cnt, -, h⟩ := result_bind_eq_ok h
    obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
    cases b1 with
    | true =>
      simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
      obtain ⟨i, -, h⟩ := result_bind_eq_ok h
      have hcap1 : ∀ (nb' : Neighbour), nb'.kept = n.kept →
          ResCapInv { s with neighbours := arrayMutBack s.neighbours (back nb') } := by
        intro nb' hkp
        refine ⟨hr.1.replace_arp hread (hback nb') rfl ?_, hr.2⟩
        have hpeq : isPendingArp nb' = isPendingArp n := by unfold isPendingArp; rw [hkp]
        rw [hpeq]
      by_cases hgt : now > i
      · rw [ite_eq_left hgt] at h
        obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        have huf := unheld_fields hu
        exact resCapInv_frame (hcap1 { n with link := link, «until» := u_til } rfl)
          huf.1 (congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
      · rw [ite_eq_right hgt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact hcap1 { n with link := link, «until» := u_til } rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, -, h⟩ := result_bind_eq_ok h
      cases b2 with
      | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨at1, -, h⟩ := result_bind_eq_ok h
        by_cases hfull : at1 = cnt
        · rw [ite_eq_left hfull] at h
          obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          have huf := unheld_fields hu
          exact resCapInv_frame hr huf.1 (congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
        · rw [ite_eq_right hfull] at h
          simp only [mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s.neighbours at1 n back him
          obtain ⟨i, -, h⟩ := result_bind_eq_ok h
          have hcap1 : ∀ (nb' : Neighbour), nb'.kept = .Resolved →
              ResCapInv { s with neighbours := arrayMutBack s.neighbours (back nb') } :=
            fun nb' hkp => ⟨hr.1.replace_arp hread (hback nb') rfl (by simp [isPendingArp, hkp]), hr.2⟩
          by_cases hgt : now > i
          · rw [ite_eq_left hgt] at h
            obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            have huf := unheld_fields hu
            exact resCapInv_frame (hcap1 _ rfl) (by simpa using huf.1) (by simpa using congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
          · rw [ite_eq_right hgt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hcap1 _ rfl

private theorem arp_preserves_resCapInv {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp Mem s now p = ok s') :
    ResCapInv s' := by
  unfold Link.arp at h
  obtain ⟨r, -, h⟩ := result_bind_eq_ok h
  cases r with
  | Err _ => rw [ok.injEq] at h; subst h; exact hr
  | Ok dec =>
    dsimp only at h
    obtain ⟨i0, -, h⟩ := result_bind_eq_ok h
    obtain ⟨i1, -, h⟩ := result_bind_eq_ok h
    by_cases hbad : (((i0 != 1#u16 || i1 != IPV4) || dec.header.hardware_len != 6#u8) || dec.header.protocol_len != 4#u8) = true
    · rw [ite_eq_left hbad, ok.injEq] at h; subst h; exact hr
    · rw [ite_eq_right hbad] at h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact hr
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        split_ifs at h
        · rw [ok.injEq] at h; subst h; exact hr
        · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact hr
          · obtain ⟨⟨merged, s1⟩, hl1, h⟩ := result_bind_eq_ok h
            have hr1 := learn_preserves_resCapInv hr hl1
            simp only [uncurry_apply_pair] at h
            obtain ⟨b_ours, -, h⟩ := result_bind_eq_ok h
            cases b_ours with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr1
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
              have hr2 : ResCapInv s2 := by
                cases merged with
                | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact hr1
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                  obtain ⟨⟨_, s3⟩, hl3, hs2⟩ := result_bind_eq_ok hs2
                  simp only [uncurry_apply_pair, ok.injEq] at hs2; subst hs2; exact learn_preserves_resCapInv hr1 hl3
              obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              split_ifs at h
              · obtain ⟨⟨_, s3⟩, how, h⟩ := result_bind_eq_ok h
                simp only [uncurry_apply_pair, ok.injEq] at h; subst h
                have ho := owe_fields how
                exact resCapInv_frame hr2 ho.1 (congrArg nd.Nd.cache ho.2.1) (by rw [ho.2.2])
              · rw [ok.injEq] at h; subst h; exact hr2

private theorem arp_frame_preserves_resCapInv {s s' : ArrayLink} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp_frame Mem s p = ok s') :
    ResCapInv s' := by
  unfold Link.arp_frame at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    by_cases hfull : s.owed_len = sl.len
    · rw [ite_eq_left hfull] at hs1
      obtain ⟨s_t, hs_t, hs1⟩ := result_bind_eq_ok hs1
      have hrt : ResCapInv s_t := by
        split_ifs at hs_t
        · exact timers_preserves_resCapInv hr hs_t
        · rw [ok.injEq] at hs_t; subst hs_t; exact hr
      split_ifs at hs1
      · exact prune_owed_preserves_resCapInv hrt hs1
      · rw [ok.injEq] at hs1; subst hs1; exact hrt
    · rw [ite_eq_right hfull, ok.injEq] at hs1; subst hs1; exact hr
  obtain ⟨⟨b, s2⟩, hrec, h⟩ := result_bind_eq_ok h
  have hr2_f := reclaim_unready_owed_fields hrec
  have hr2 : ResCapInv s2 := resCapInv_frame hr1 hr2_f.1 (congrArg nd.Nd.cache hr2_f.2.1) (by rw [hr2_f.2.2])
  simp only [uncurry_apply_pair] at h
  cases b with
  | true => simp only [↓reduceIte] at h; exact arp_preserves_resCapInv hr2 h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr2

/-! ## Section 5: Exported Preservation Theorems (`resolve4`, `resolve6`, `wrap`, `emit`, `unsent`, `arrive`) -/

/-- IPv4 `resolve4` preserves `ResolutionCapacity`. -/
theorem resolve4_preserves_resolution_capacity {s s' : ArrayLink} {now : U64} {addr : U32}
    (cap : ResolutionCapacity s) (h : Link.resolve4 Mem s now addr = ok s') :
    ResolutionCapacity s' := by
  have hwidth : s.owed_up_len.val ≤ 32 := by unfold ResolutionCapacity at cap; omega
  have hslot : ∀ (idx : Usize) (isMiss : Bool) (hstep : (do
      let sl ← Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize sl idx
      let unresolved ←
        if isMiss = true then ok false
        else match before.kept with | .Empty => ok false | .Unresolved => ok true | .Resolved => ok false
      if unresolved = true then
        let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 idx
        let n1 ← if isMiss = true then ok { NO_NEIGHBOUR with address := addr }
                 else if unresolved = true then ok n else ok { n with sent := 0#u8 }
        let s2 := index_mut_back { n1 with kept := .Unresolved, want := .Yes }
        let t := as_mut_back s2
        let ready ← Link.ready_at Mem { s with neighbours := t } idx
        Link.ask_at Mem { s with neighbours := t } ready
      else
        let b2 ← Link.has_resolution_credit Mem s false
        if b2 = true then
          let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 idx
          let n1 ← if isMiss = true then ok { NO_NEIGHBOUR with address := addr }
                   else if unresolved = true then ok n else ok { n with sent := 0#u8 }
          let s2 := index_mut_back { n1 with kept := .Unresolved, want := .Yes }
          let t := as_mut_back s2
          let ready ← Link.ready_at Mem { s with neighbours := t } idx
          Link.ask_at Mem { s with neighbours := t } ready
        else ok s) = ok s'), ResolutionCapacity s' := by
    intro idx isMiss h1
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok] at h1
    obtain ⟨before, hbef, h1⟩ := result_bind_eq_ok h1
    obtain ⟨hidx8, hread_b⟩ := slice_index_ok_bounds s.neighbours idx before hbef
    obtain ⟨unres, hunres, h1⟩ := result_bind_eq_ok h1
    cases unres with
    | true =>
      have hbk : before.kept = .Unresolved := by
        cases isMiss with
        | true => simp at hunres
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hunres
          cases hkp : before.kept <;> simp [hkp] at hunres; rfl
      simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h1
      obtain ⟨⟨n, back⟩, him, h1⟩ := result_bind_eq_ok h1
      obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours idx n back him
      obtain ⟨n1, -, h1⟩ := result_bind_eq_ok h1
      obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
      have ha := ask_at_fields h1
      have hcap1 : ResolutionCapacity { s with neighbours := arrayMutBack s.neighbours (back { n1 with kept := .Unresolved, want := .Yes }) } :=
        cap.replace_arp hread_b (hback _) rfl (by simp [isPendingArp, hbk])
      exact hcap1.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨bcr, hbcr, h1⟩ := result_bind_eq_ok h1
      cases bcr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; subst h1; exact cap
      | true =>
        simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h1
        obtain ⟨⟨n, back⟩, him, h1⟩ := result_bind_eq_ok h1
        obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours idx n back him
        obtain ⟨n1, -, h1⟩ := result_bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
        have ha := ask_at_fields h1
        apply ResolutionCapacity.admitted hwidth hbcr ha.2.2
        unfold pendingArpCount pendingNdCount
        rw [ha.1, congrArg nd.Nd.cache ha.2.1]
        change (arrayMutBack s.neighbours (back { n1 with kept := .Unresolved, want := .Yes })).val.countP isPendingArp +
          s.nd.cache.val.countP isPendingNd ≤ s.neighbours.val.countP isPendingArp + s.nd.cache.val.countP isPendingNd + 1
        rw [hback]
        have := countP_set_le_add_one isPendingArp s.neighbours.val idx.val { n1 with kept := .Unresolved, want := .Yes } hidx8
        omega
  unfold Link.resolve4 at h
  obtain ⟨b0, -, h⟩ := result_bind_eq_ok h
  cases b0 with
  | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact cap
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact cap
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h
      · obtain ⟨b2, -, h⟩ := result_bind_eq_ok h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          have ha := ask_at_fields h; exact cap.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact cap
      · obtain ⟨cnt, -, h⟩ := result_bind_eq_ok h
        obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
        by_cases hmiss : pl = cnt
        · rw [ite_eq_left hmiss] at h
          obtain ⟨at1, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            have ha := ask_at_fields h; exact cap.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
          · exact hslot at1 true (by simpa [hmiss] using h)
        · rw [ite_eq_right hmiss] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact cap
          · simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok] at h
            obtain ⟨before, hbef, h⟩ := result_bind_eq_ok h
            obtain ⟨hpl8, hread_b⟩ := slice_index_ok_bounds s.neighbours pl before hbef
            obtain ⟨unres, hunres, h⟩ := result_bind_eq_ok h
            cases unres with
            | true =>
              have hbk : before.kept = .Unresolved := by
                cases hkp : before.kept <;> simp [hkp] at hunres; rfl
              simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
              obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              have ha := ask_at_fields h
              have hcap1 : ResolutionCapacity { s with neighbours := arrayMutBack s.neighbours (back { n with kept := .Unresolved, want := .Yes }) } :=
                cap.replace_arp hread_b (hback _) rfl (by simp [isPendingArp, hbk])
              exact hcap1.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
              cases bcr with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact cap
              | true =>
                simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
                obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
                simp only [uncurry_apply_pair] at h
                obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
                obtain ⟨_, -, h⟩ := result_bind_eq_ok h
                have ha := ask_at_fields h
                apply ResolutionCapacity.admitted hwidth hbcr ha.2.2
                unfold pendingArpCount pendingNdCount
                rw [ha.1, congrArg nd.Nd.cache ha.2.1]
                change (arrayMutBack s.neighbours (back { n with kept := .Unresolved, sent := 0#u8, want := .Yes })).val.countP isPendingArp +
                  s.nd.cache.val.countP isPendingNd ≤ s.neighbours.val.countP isPendingArp + s.nd.cache.val.countP isPendingNd + 1
                rw [hback]
                have := countP_set_le_add_one isPendingArp s.neighbours.val pl.val { n with kept := .Unresolved, sent := 0#u8, want := .Yes } hpl8
                omega

/-- IPv6 `resolve6` preserves `ResolutionCapacity`. -/
theorem resolve6_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64} {addr : U128}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    ResolutionCapacity s' :=
  (resolve6_preserves_resCapInv ⟨cap, inv.cache_nodup⟩ h).1

/-- `Link.wrap` (IPv4 & IPv6) preserves `ResolutionCapacity`. -/
theorem wrap_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s', out')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup⟩
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
  · obtain ⟨od, -, h⟩ := result_bind_eq_ok h
    cases od with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
    | some _ =>
      dsimp only at h
      unfold Link.wrap_resolved at h
      rw [call_time_eq, Std.bind_ok] at h
      obtain ⟨⟨m1, b1⟩, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
      · obtain ⟨⟨s1, _⟩, hs1, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
        cases hhop : rq.next_hop with
        | V4 _ =>
          simp only [hhop, ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]; exact cap.frame rfl rfl (le_refl _)
        | V6 a =>
          simp only [hhop] at hs1
          obtain ⟨hop, -, hs1⟩ := result_bind_eq_ok hs1
          obtain ⟨s2, hw6, hs1⟩ := result_bind_eq_ok hs1
          rw [ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]
          unfold Link.wrapping6 at hw6
          rw [advance_spec, callNow_callNow, Std.bind_ok] at hw6
          generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at hw6
          obtain ⟨dst, -, hw6⟩ := result_bind_eq_ok hw6
          unfold discovery.Link.sending6 at hw6
          obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
          obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
          obtain ⟨sa, hsa, hw6⟩ := result_bind_eq_ok hw6
          have hra : ResCapInv sa := by
            split_ifs at hsa
            · obtain ⟨n1, hsd, hsa⟩ := result_bind_eq_ok hsa
              rw [ok.injEq] at hsa; subst hsa
              exact resCapInv_frame hr rfl (set_dest_cache hsd) (le_refl _)
            · rw [ok.injEq] at hsa; subst hsa; exact resCapInv_frame hr rfl rfl (le_refl _)
          obtain ⟨pl, hpl, hw6⟩ := result_bind_eq_ok hw6
          rw [cache_len_ok, Std.bind_ok] at hw6
          split_ifs at hw6
          · rw [ok.injEq] at hw6; subst hw6; exact hra.1
          · simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hw6
            obtain ⟨n, hn, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨hpl8, hread_n⟩ := slice_index_ok_bounds sa.nd.cache pl n hn
            rw [cache_len_8] at hpl8
            obtain ⟨⟨r0, b2⟩, hr0, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            obtain ⟨⟨s0, b3⟩, -, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            obtain ⟨sb, hsb, hw6⟩ := result_bind_eq_ok hw6
            have hrb : ResCapInv sb := by
              by_cases hbt : (b2 && b3) = true
              · simp only [hbt, ↓reduceIte] at hsb
                have hr0_eq : r0 = n.entry.reach := by
                  cases hrc : n.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr0 <;> exact hr0.1.symm
                have hpl_nz : n.address ≠ 0#u128 := by
                  obtain ⟨pl', place_post⟩ := place_spec sa.nd hop
                  have hpl' := place_post.run
                  have hpl_lt := place_post.found
                  rw [hpl, ok.injEq] at hpl'; subst hpl'
                  obtain ⟨hnz, nb', hread', haddr'⟩ := hpl_lt hpl8
                  rw [hread_n, Option.some.injEq] at hread'; subst hread'; exact haddr' ▸ hnz
                exact neighbour_timer_preserves_resCapInv
                  (n := { n with entry := { n.entry with reach := r0 }, want_ns := s0 })
                  hra hpl8 hread_n rfl hpl_nz rfl hr0_eq hsb
              · rw [ite_eq_right hbt, ok.injEq] at hsb; subst hsb; exact hra
            obtain ⟨n1, -, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨⟨r1, b4⟩, hr1, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            cases b4 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hw6; subst hw6; exact hrb.1
            | true =>
              simp only [↓reduceIte] at hw6
              have hr1_st : r1 = .Stale := by
                cases hrc : n1.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr1 <;>
                  (rcases hr1 with ⟨rfl, hb4⟩; first | rfl | cases hb4)
              subst hr1_st
              obtain ⟨⟨aft, act⟩, hnud, hw6⟩ := result_bind_eq_ok hw6
              simp only [uncurry_apply_pair] at hw6
              rw [LinkEffect.nud_step_send_stale (en := { n1.entry with reach := .Stale }) _ rfl,
                ok.injEq, Prod.mk.injEq] at hnud
              rcases hnud with ⟨rfl, rfl⟩
              exact (apply6_resCapInv hrb (by simp [LinkEffect.no_actions_eq])
                (Or.inl fun _ heq hinc => by cases heq; cases hinc) hw6).1.1

/-- `Link.emit` preserves `ResolutionCapacity`. -/
theorem emit_preserves_resolution_capacity {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = ok (s', out')) :
    ResolutionCapacity s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : ArrayLink := { s with now := now1 }
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  change (do let ready ← discovery.Link.ready_owed_offset Mem s1; _) = ok (s', out') at h
  obtain ⟨rdy, -, h⟩ := result_bind_eq_ok h
  by_cases hrdy : rdy = s1.owed_len
  · rw [ite_eq_left hrdy] at h
    obtain ⟨⟨b, s2, out1⟩, hwnd, h⟩ := result_bind_eq_ok h
    have cap2 : ResolutionCapacity s2 := by
      unfold discovery.Link.write_nd_ready at hwnd
      obtain ⟨dad, -, hwnd⟩ := result_bind_eq_ok hwnd
      split_ifs at hwnd
      · obtain ⟨⟨s2', _⟩, hed, hwnd⟩ := result_bind_eq_ok hwnd
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
        unfold discovery.Link.emit_dad at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hed; rw [← hed.1]; exact cap1.frame rfl rfl (le_refl _)
      · obtain ⟨ns, -, hwnd⟩ := result_bind_eq_ok hwnd
        obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
        split_ifs at hwnd
        · obtain ⟨⟨s2', _⟩, hens, hwnd⟩ := result_bind_eq_ok hwnd
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
          unfold discovery.Link.emit_ns at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hens
          obtain ⟨⟨entry, back⟩, him, hens⟩ := result_bind_eq_ok hens
          simp only [uncurry_apply_pair] at hens
          obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s1.nd.cache ns entry back him
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hens; rw [← hens.1]
          exact cap1.replace_nd hread rfl (hback _) (le_refl _)
        · obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
          split_ifs at hwnd
          · obtain ⟨⟨s2', _⟩, hers, hwnd⟩ := result_bind_eq_ok hwnd
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
            unfold discovery.Link.emit_rs at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            simp only [ok.injEq, Prod.mk.injEq] at hers; rw [← hers.1]; exact cap1.frame rfl rfl (le_refl _)
          · simp only [ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]; exact cap1
    simp only [uncurry_apply_pair] at h
    cases b with
    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold Link.write_request at h
      obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        simp only [mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
        obtain ⟨⟨n1, back⟩, him, h⟩ := result_bind_eq_ok h
        obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s2.neighbours pl n1 back him
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
        exact cap2.replace_arp hread (hback _) rfl (le_refl _)
  · rw [ite_eq_right hrdy] at h
    obtain ⟨⟨ow, s2⟩, hpop, h⟩ := result_bind_eq_ok h
    have hp := pop_owed_fields hpop
    have cap2 : ResolutionCapacity s2 := cap1.frame hp.1 (congrArg nd.Nd.cache hp.2.1) (by rw [hp.2.2.1])
    cases ow with
    | Arp _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | Nd _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2

/-- `Link.unsent` preserves `ResolutionCapacity`. -/
theorem unsent_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {f : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now f = ok s') :
    ResolutionCapacity s' := by
  have hdrop : ∀ (x : ArrayLink) (qx : _root_.Link.Calls.State) (rdy : Usize),
      StateInv c x qx → ResolutionCapacity x →
      Link.drop_unsent Mem x x.now rdy = ok s' → ResolutionCapacity s' := by
    intro x qx rdy invx capx hd
    unfold Link.drop_unsent at hd
    by_cases hrdy : rdy = x.owed_len
    · rw [ite_eq_left hrdy] at hd
      obtain ⟨nd_len, -, hd⟩ := result_bind_eq_ok hd
      by_cases hpos : nd_len > 0#usize
      · rw [ite_eq_left hpos] at hd
        obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
        by_cases hle : nd_len ≤ s_sc.len
        · simp only [hle, ↓reduceIte] at hd
          obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair] at hd
          obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
          exact emit_preserves_resolution_capacity capx hem
        · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
      · rw [ite_eq_right hpos] at hd
        obtain ⟨⟨o_r, x1⟩, hreq, hd⟩ := result_bind_eq_ok hd
        have capx1 : ResolutionCapacity x1 :=
          request_header_preserves_resolution_capacity invx hreq capx
        simp only [uncurry_apply_pair] at hd
        by_cases hsome : core.option.Option.is_some o_r = true
        · simp only [hsome, ↓reduceIte] at hd
          obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
          by_cases hle : MIN_FRAME ≤ s_sc.len
          · simp only [hle, ↓reduceIte] at hd
            obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair] at hd
            obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
            exact emit_preserves_resolution_capacity capx1 hem
          · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
        · simp only [hsome, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
    · rw [ite_eq_right hrdy] at hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨ow_len, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
      by_cases hle : ow_len ≤ s_sc.len
      · simp only [hle, ↓reduceIte] at hd
        obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair] at hd
        obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
        exact emit_preserves_resolution_capacity capx hem
      · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : ArrayLink := { s with now := now1 }
  have hle : s.now.val ≤ now1.val := by
    rw [← hnow1]; split_ifs with hlt
    · exact Nat.le_of_lt hlt
    · exact le_refl _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  change (do let ready ← discovery.Link.ready_owed_offset Mem s1; _) = ok s' at h
  obtain ⟨rdy, -, h⟩ := result_bind_eq_ok h
  by_cases hrdy : rdy = s1.owed_len
  · rw [ite_eq_left hrdy] at h
    obtain ⟨dad, -, h⟩ := result_bind_eq_ok h
    by_cases hdad : dad < s1.nd.own_len
    · rw [ite_eq_left hdad] at h
      unfold discovery.Link.dad_refused at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq] at h; subst h; exact cap1.frame rfl rfl (le_refl _)
    · rw [ite_eq_right hdad] at h; exact hdrop s1 (q.at now1.val) rdy inv1 cap1 h
  · rw [ite_eq_right hrdy] at h; exact hdrop s1 (q.at now1.val) rdy inv1 cap1 h

/-- `Link.arrive` preserves `ResolutionCapacity`. -/
theorem arrive_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below = ok (a, s')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup⟩
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  rw [call_time_eq, Std.bind_ok] at h
  obtain ⟨⟨m, b⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact cap.frame rfl rfl (le_refl _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [advance_spec, callNow_callNow, Std.bind_ok] at h
    generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
    let s1 : ArrayLink := { s with medium := m, now := now1 }
    have hr1 : ResCapInv s1 := resCapInv_frame hr rfl rfl (le_refl _)
    obtain ⟨r, -, h⟩ := result_bind_eq_ok h
    cases r with
    | Err _ => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
    | Ok frame =>
      dsimp only at h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        split_ifs at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
        · cases hpl : frame.payload with
          | Llc _ => simp only [hpl, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
          | Typed kind _ =>
            simp only [hpl] at h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            unfold Link.client at h
            obtain ⟨b_own, -, h⟩ := result_bind_eq_ok h
            cases b_own with
            | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨o, -, h⟩ := result_bind_eq_ok h
              cases o with
              | none =>
                dsimp only at h
                by_cases harp : kind = ARP
                · rw [ite_eq_left harp] at h
                  obtain ⟨s2, ha, h⟩ := result_bind_eq_ok h
                  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
                  exact (arp_frame_preserves_resCapInv hr1 ha).1
                · rw [ite_eq_right harp, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
              | some _ =>
                dsimp only at h
                by_cases hv6 : kind = IPV6
                · rw [ite_eq_left hv6] at h
                  obtain ⟨⟨_, s2⟩, hd, h⟩ := result_bind_eq_ok h
                  simp only [uncurry_apply_pair] at h
                  split_ifs at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact (discovery_preserves_resCapInv hr1 hd).1)
                · rw [ite_eq_right hv6, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1

#print axioms resolve4_preserves_resolution_capacity
#print axioms resolve6_preserves_resolution_capacity
#print axioms wrap_preserves_resolution_capacity
#print axioms emit_preserves_resolution_capacity
#print axioms unsent_preserves_resolution_capacity
#print axioms arrive_preserves_resolution_capacity

end LinkLayerResCap
