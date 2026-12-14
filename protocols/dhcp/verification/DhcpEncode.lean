import DhcpEncode.ZeroCap

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeInternal

theorem pack_overload_zero_cap (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (af as_ af' as_' : Array U8 256#usize)
    (h : dhcp.pack_overload options f_cap s_cap need af as_ = ok (true, af', as_')) :
    (f_cap.val = 0 → ∀ j, j < 256 → (af'.val.getD j 0#u8).val = 0) ∧
    (s_cap.val = 0 → ∀ j, j < 256 → (as_'.val.getD j 0#u8).val = 0) := by
  have htry : ∀ (skip : Usize) (af0 as0 af1 as1 : Array U8 256#usize),
      dhcp.try_pack_with_skip options skip f_cap s_cap need af0 as0 = ok (true, af1, as1) →
      (f_cap.val = 0 → ∀ j (hj : j < 256), (af1.val.getD j 0#u8).val = 0) ∧
      (s_cap.val = 0 → ∀ j (hj : j < 256), (as1.val.getD j 0#u8).val = 0) := by
    intro skip af0 as0 af1 as1 ht
    unfold dhcp.try_pack_with_skip at ht
    obtain ⟨⟨dp1, next1⟩, -, ht⟩ := bind_eq_ok ht
    obtain ⟨split_len, -, ht⟩ := bind_eq_ok ht
    obtain ⟨ow, hfw, ht⟩ := bind_eq_ok ht
    cases ow with
    | none => simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at ht
    | some cur =>
      have ⟨hfle, hsle⟩ := find_win_bounds dp1 f_cap s_cap need split_len cur hfw
      obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice af0) 0#u8
      obtain ⟨s3, hs3, hs3v⟩ := slice_fill_ok (Array.to_slice as0) 0#u8
      dsimp only at ht
      rw [lift, Array.to_slice_mut, bind_ok₂, hs1, bind_ok, lift, Array.to_slice_mut, bind_ok₂, hs3, bind_ok] at ht
      set af_z := Array.from_slice af0 s1
      set as_z := Array.from_slice as0 s3
      have haf_z : ∀ j (hj : j < 256), (af_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hts : (Array.to_slice af0).val.length = 256 := by simp [Array.to_slice, af0.property]
        have hs1l : s1.val.length = (256#usize).val := by rw [hs1v, List.length_replicate, hts]; rfl
        have hval : af_z.val = List.replicate 256 0#u8 :=
          (Array.from_slice_val af0 s1 hs1l).trans (by rw [hs1v, hts])
        rw [hval, getD_eq _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
      have has_z : ∀ j (hj : j < 256), (as_z.val.getD j 0#u8).val = 0 := by
        intro j hj
        have hts : (Array.to_slice as0).val.length = 256 := by simp [Array.to_slice, as0.property]
        have hs3l : s3.val.length = (256#usize).val := by rw [hs3v, List.length_replicate, hts]; rfl
        have hval : as_z.val = List.replicate 256 0#u8 :=
          (Array.from_slice_val as0 s3 hs3l).trans (by rw [hs3v, hts])
        rw [hval, getD_eq _ j (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
      obtain ⟨af2, as2, hloop, ht⟩ := bind_eq_ok₂ ht
      have hloop_z := try_pack_loop_zero_cap options skip f_cap s_cap (Slice.len options).val
        af_z as_z af2 as2 dp1 next1 cur (Slice.len options) rfl hloop
      obtain ⟨af3, as3, hfin, ht⟩ := bind_eq_ok₂ ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl, rfl⟩ := ht
      -- Unpack finish_alloc
      unfold dhcp.finish_alloc at hfin
      obtain ⟨rf, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := cur.f) hfle)
      obtain ⟨rs, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := cur.s) hsle)
      have hrfv' : rf.val = f_cap.val - cur.f.val := by have h1 := hrfv.1; change rf.val = f_cap.val - cur.f.val at h1; exact h1
      have hrsv' : rs.val = s_cap.val - cur.s.val := by have h1 := hrsv.1; change rs.val = s_cap.val - cur.s.val at h1; exact h1
      rw [hrf, bind_ok, hrs, bind_ok] at hfin
      obtain ⟨af2', as2', rf1, rs1, hsp_ev, hfin⟩ := bind_eq_ok₄ hfin
      have hsp_fs :
          (f_cap.val = 0 → rf1.val = 0 ∧ ∀ j (hj : j < 256), (af2'.val.getD j 0#u8).val = 0) ∧
          (s_cap.val = 0 → rs1.val = 0 ∧ ∀ j (hj : j < 256), (as2'.val.getD j 0#u8).val = 0) := by
        have haf2_0 : f_cap.val = 0 → ∀ j (hj : j < 256), (af2.val.getD j 0#u8).val = 0 := by
          intro hfz; rw [hloop_z.1 (by omega)]; exact haf_z
        have has2_0 : s_cap.val = 0 → ∀ j (hj : j < 256), (as2.val.getD j 0#u8).val = 0 := by
          intro hsz; rw [hloop_z.2 (by omega)]; exact has_z
        by_cases hsk : skip < Slice.len options
        · simp only [hsk, ↓reduceIte] at hsp_ev
          obtain ⟨oe, -, hsp_ev⟩ := bind_eq_ok hsp_ev
          obtain ⟨o, hsi, hsp_ev⟩ := bind_eq_ok hsp_ev
          cases o with
          | none =>
            rw [Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
          | some p =>
            obtain ⟨bf, bs⟩ := p
            have ⟨hbfle, hbsle⟩ := split_item_alloc_bounds oe.len rf rs _ _ bf bs hsi
            simp only [lift, bind_ok] at hsp_ev
            obtain ⟨a, hu1, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨a1, hu2, hsp_ev⟩ := bind_eq_ok hsp_ev
            obtain ⟨rf2, hrf2, hrf2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rf) (y := bf) hbfle)
            obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rs) (y := bs) hbsle)
            have hrf2v' : rf2.val = rf.val - bf.val := by have h1 := hrf2v.1; change rf2.val = rf.val - bf.val at h1; exact h1
            have hrs2v' : rs2.val = rs.val - bs.val := by have h1 := hrs2v.1; change rs2.val = rs.val - bs.val at h1; exact h1
            rw [hrf2, bind_ok, hrs2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
            have hskip_lt : skip.val < 256 := by
              by_contra hge
              have hnone : af2.val[skip.val]? = none := List.getElem?_eq_none (by rw [af2.property]; simp; omega)
              have hnone' : af2[skip]? = none := hnone
              simp only [Array.update, hnone'] at hu1
              exact absurd hu1 (fail_ne_ok _ _)
            obtain ⟨a', ha', ha'v⟩ := array_update_ok af2 skip (UScalar.cast .U8 bf) (by simp; omega)
            rw [ha', Result.ok.injEq] at hu1; subst hu1
            obtain ⟨a1', ha1', ha1'v⟩ := array_update_ok as2 skip (UScalar.cast .U8 bs) (by simp; omega)
            rw [ha1', Result.ok.injEq] at hu2; subst hu2
            constructor
            · intro hfz
              have hbf0 : bf.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha'v, List.length_set, af2.property]; simp; omega)]
              simp only [ha'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbf0]; simp
              · rw [List.getElem_set_ne (Ne.symm hjs), ← getD_eq af2.val j (by rw [af2.property]; simp; omega)]
                exact haf2_0 hfz j hj
            · intro hsz
              have hbs0 : bs.val = 0 := by omega
              refine ⟨by omega, fun j hj => ?_⟩
              rw [getD_eq _ j (by rw [ha1'v, List.length_set, as2.property]; simp; omega)]
              simp only [ha1'v]
              by_cases hjs : j = skip.val
              · subst hjs; rw [List.getElem_set_self, UScalar.cast_val_eq, hbs0]; simp
              · rw [List.getElem_set_ne (Ne.symm hjs), ← getD_eq as2.val j (by rw [as2.property]; simp; omega)]
                exact has2_0 hsz j hj
        · simp only [hsk, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hsp_ev
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp_ev
          exact ⟨fun hfz => ⟨by omega, haf2_0 hfz⟩, fun hsz => ⟨by omega, has2_0 hsz⟩⟩
      obtain ⟨rf2, rs2, af_e, as_e, hexp, hfin⟩ := bind_eq_ok₄ hfin
      have hexp_z := expand_long_zero_cap options options.val.length rf1 rs1 rf2 rs2 af2' as2' af_e as_e 0#usize
        (by simp) (by simp) hexp
      have hgr_z := greedy_fill_zero_cap options options.val.length rf2 rs2 af_e as_e af1 as1 0#usize
        (by simp) (by simp) hfin
      refine ⟨fun hfz => ?_, fun hsz => ?_⟩
      · obtain ⟨hrf1, haf0⟩ := hsp_fs.1 hfz
        obtain ⟨hrf2, rfl⟩ := hexp_z.1 hrf1
        rw [hgr_z.1 (by omega)]; exact haf0
      · obtain ⟨hrs1, has0⟩ := hsp_fs.2 hsz
        obtain ⟨hrs2, rfl⟩ := hexp_z.2 hrs1
        rw [hgr_z.2 (by omega)]; exact has0
  unfold dhcp.pack_overload at h
  obtain ⟨b, af1, as1, h1, h⟩ := bind_eq_ok₃ h
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact htry _ af as_ _ _ h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : (f_cap < 2#usize) || (s_cap < 2#usize)
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · have hge : 2 ≤ f_cap.val ∧ 2 ≤ s_cap.val := by
        have hf : ¬ (f_cap < 2#usize) := fun hf => hlt (by simp [hf])
        have hs : ¬ (s_cap < 2#usize) := fun hs => hlt (by simp [hs])
        exact ⟨by change ¬ f_cap.val < 2 at hf; omega, by change ¬ s_cap.val < 2 at hs; omega⟩
      exact ⟨fun hz => by omega, fun hz => by omega⟩

/-- If `emit_allocated` succeeds with an overloaded message, `out1` has length ≥ 244
(240-byte header + 3-byte option 52 + 1-byte End). -/
private theorem emit_allocated_room244
    (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry) (values out1 out2 : Slice U8)
    (af1 as1 : Array U8 256#usize) (alen : Usize)
    (hov_ne : fixed.overload ≠ .None)
    (hopt_le : options.val.length ≤ 254)
    (hge240 : 240 ≤ out1.val.length)
    (hea : dhcp.emit_allocated fixed options values af1 as1 out1 = ok (.Ok alen, out2)) :
    244 ≤ out1.val.length := by
  by_contra hlt244
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  unfold dhcp.emit_allocated at hea
  have hlim1 : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok (Slice.len out1) := by
    have : ¬ Slice.len out1 > dhcp.MAX_MESSAGE := by
      change ¬ dhcp.MAX_MESSAGE.val < out1.val.length; omega
    simp [this]
  have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
    cases hov : fixed.overload with
    | None => exact absurd hov hov_ne
    | File => rfl | Sname => rfl | Both => rfl
  dsimp only at hea
  rw [hlim1, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok, hb_true] at hea
  simp only [↓reduceIte, overload_octet_spec, bind_ok] at hea
  set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
  have hinit0 : initCur0.val[(0#usize).val]'(by simp [initCur0]) = dhcp.MIN_MESSAGE := rfl
  rw [array_idx initCur0 0#usize (by simp), bind_ok, hinit0, lift, bind_ok] at hea
  have h240lt : out1.val.length = 240 ∨ out1.val.length = 241 ∨ out1.val.length = 242 ∨ out1.val.length = 243 := by omega
  rcases h240lt with hl | hl | hl | hl
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    unfold dhcp.write_tlv at htlv
    obtain ⟨_, hu1, -⟩ := bind_eq_ok htlv
    have hnone : out1.val[240]? = none := List.getElem?_eq_none (by omega)
    simp only [Slice.update, hmin240, hnone] at hu1
    exact absurd hu1 (fail_ne_ok _ _)
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    unfold dhcp.write_tlv at htlv
    obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
    rw [ho1, bind_ok] at htlv
    obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
    have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
    rw [hp1, bind_ok, lift, bind_ok] at htlv
    obtain ⟨_, hu2, -⟩ := bind_eq_ok htlv
    have hnone : o1.val[p1.val]? = none := List.getElem?_eq_none (by rw [ho1v, List.length_set]; omega)
    simp only [Slice.update, hnone] at hu2
    exact absurd hu2 (fail_ne_ok _ _)
  · obtain ⟨_, _, hsub, -⟩ := bind_eq_ok₂ hea
    obtain ⟨_, _, htlv, -⟩ := bind_eq_ok₂ hsub
    have hch_bad : ∀ (ch : Slice U8), ch.val.length = 1 →
        ∀ p' b', dhcp.write_tlv out1 dhcp.MIN_MESSAGE 52#u8 ch = ok (p', b') → False := by
      intro ch hchl p' b' ht
      unfold dhcp.write_tlv at ht
      obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out1 dhcp.MIN_MESSAGE 52#u8 (by omega)
      obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 1#usize) (by rw [hmin240]; scalar_tac))
      have hp1v' : p1.val = 241 := by have h1 : p1.val = dhcp.MIN_MESSAGE.val + 1 := hp1v; omega
      obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 p1 (UScalar.cast .U8 (Slice.len ch)) (by rw [ho1v, List.length_set]; omega)
      obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE) (y := 2#usize) (by rw [hmin240]; scalar_tac))
      have hp2v' : p2.val = 242 := by have h1 : p2.val = dhcp.MIN_MESSAGE.val + 2 := hp2v; omega
      obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := p2) (y := Slice.len ch) (by scalar_tac))
      have hp3v' : p3.val = 243 := by have h1 : p3.val = p2.val + ch.val.length := hp3v; omega
      rw [ho1, bind_ok, hp1, bind_ok, lift, bind_ok, ho2, bind_ok, hp2, bind_ok] at ht
      dsimp only at ht
      rw [hp3, bind_ok] at ht
      obtain ⟨_, hm, -⟩ := bind_eq_ok ht
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
      have hnot : ¬ (p2 ≤ p3 ∧ p3.val ≤ o2.val.length) := by rw [ho2v, List.length_set, ho1v, List.length_set]; omega
      simp only [hnot, ↓reduceIte] at hm
      exact absurd hm (fail_ne_ok _ _)
    exact hch_bad _ (by simp) _ _ htlv
  · have htlv_len : ∀ (b : Slice U8) p c ch p' b', dhcp.write_tlv b p c ch = ok (p', b') → b'.val.length = b.val.length := by
      intro b p c ch p' b' ht
      unfold dhcp.write_tlv at ht
      obtain ⟨b1, hu1, ht⟩ := bind_eq_ok ht
      have hl_1 : b1.val.length = b.val.length := by
        unfold Slice.update at hu1; split at hu1
        · exact absurd hu1 (fail_ne_ok _ _)
        · rw [Result.ok.injEq] at hu1; subst hu1; simp
      obtain ⟨q1, -, ht⟩ := bind_eq_ok ht
      simp only [lift, bind_ok] at ht
      obtain ⟨b2, hu2, ht⟩ := bind_eq_ok ht
      have hl_2 : b2.val.length = b1.val.length := by
        unfold Slice.update at hu2; split at hu2
        · exact absurd hu2 (fail_ne_ok _ _)
        · rw [Result.ok.injEq] at hu2; subst hu2; simp
      obtain ⟨q2, -, ht⟩ := bind_eq_ok ht
      obtain ⟨q3, -, ht⟩ := bind_eq_ok ht
      obtain ⟨s, bk, hm, ht⟩ := bind_eq_ok₂ ht
      obtain ⟨s1, -, ht⟩ := bind_eq_ok ht
      obtain ⟨_, -, ht⟩ := bind_eq_ok ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
      split at hm
      · rw [Result.ok.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, rfl⟩ := hm
        simp [List.length_setSlice!, hl_2, hl_1]
      · exact absurd hm (fail_ne_ok _ _)
    have hcur_mono : ∀ (k : Nat) (buf : Slice U8) (cur : Array Usize 3#usize) (i : Usize) r' out'',
        options.val.length - i.val = k → i.val ≤ options.val.length →
        buf.val.length = 243 → 243 ≤ (cur.val[0]'(by rw [cur.property]; simp)).val →
        dhcp.emit_allocated_loop options values af1 as1 buf (Slice.len out1) cur fixed.overload i = ok (r', out'') →
        ∃ e, r' = .Err e := by
      intro k; induction k with
      | zero =>
        intro buf cur i r' out'' hk hi hbl hc0 hlp
        rw [dhcp.emit_allocated_loop] at hlp
        have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
        simp only [hnot, ↓reduceIte, array_idx cur 0#usize (by simp), bind_ok] at hlp
        obtain ⟨_, hm, -⟩ := bind_eq_ok hlp
        set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
        have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
        have hnone : buf[c0]? = none := List.getElem?_eq_none (by omega)
        simp only [Slice.index_mut_usize, Slice.index_usize, hnone] at hm
        obtain ⟨_, hfail, -⟩ := bind_eq_ok hm
        exact absurd hfail (fail_ne_ok _ _)
      | succ k ih =>
        intro buf cur i r' out'' hk hi hbl hc0 hlp
        have hlt : i.val < options.val.length := by omega
        have hlt_u : i < Slice.len options := hlt
        rw [dhcp.emit_allocated_loop] at hlp
        simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hlp
        split at hlp
        · rw [array_idx af1 i (by simp; omega), bind_ok, lift, bind_ok,
            array_idx as1 i (by simp; omega), bind_ok, lift, bind_ok] at hlp
          obtain ⟨r1, cur1, buf1, h1, hlp⟩ := bind_eq_ok₃ hlp
          cases r1 with
          | Err e =>
            simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
              Result.ok.injEq, Prod.mk.injEq] at hlp
            exact ⟨e, hlp.1.symm⟩
          | Ok u =>
            cases u
            simp only [Library.result_branch_ok, bind_ok] at hlp
            obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
            rw [hi6, bind_ok] at hlp
            have hmono1 : buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
              unfold dhcp.emit_one_allocated at h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨val, -, h1⟩ := bind_eq_ok h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨_, -, h1⟩ := bind_eq_ok h1
              obtain ⟨df, -, h1⟩ := bind_eq_ok h1
              obtain ⟨rem1, -, h1⟩ := bind_eq_ok h1
              obtain ⟨ds, -, h1⟩ := bind_eq_ok h1
              obtain ⟨ol, -, h1⟩ := bind_eq_ok h1
              split at h1
              · obtain ⟨need, -, h1⟩ := bind_eq_ok h1
                obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := Slice.len out1) (y := 1#usize) (by change 1 ≤ out1.val.length; omega))
                have hi2v' : i2.val = 242 := by have h := hi2v.1; change i2.val = out1.val.length - 1 at h; omega
                rw [hi2, bind_ok, array_idx cur 0#usize (by simp), bind_ok] at h1
                obtain ⟨_, hsub, -⟩ := bind_eq_ok h1
                set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
                have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
                have hlt_sub : i2.val < c0.val := by omega
                simp only [HSub.hSub, UScalar.sub, hlt_sub, ↓reduceIte] at hsub
                exact absurd hsub (fail_ne_ok _ _)
              · have hs_step : ∀ (P : Prop) [Decidable P] (b0 : Slice U8) (c0 : Array Usize 3#usize) (off : Usize),
                    b0.val.length = 243 → 243 ≤ (c0.val[0]'(by rw [c0.property]; simp)).val →
                    (if P then do
                       let i8 ← ds + 2#usize
                       let i9 ← dhcp.FILE_AT - 1#usize
                       let i10 ← Array.index_usize c0 2#usize
                       let i11 ← i9 - i10
                       if i8 > i11 then ok ((core.result.Result.Err dhcp.EncodeError.NoRoom : core.result.Result Unit dhcp.EncodeError), c0, b0)
                       else do
                         let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val { start := off, «end» := options.val[i.val].len }
                         let (i12, b_2) ← dhcp.write_tlv b0 i10 options.val[i.val].code s2
                         let c_2 ← Array.update c0 2#usize i12
                         ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c_2, b_2)
                     else ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c0, b0)) =
                      ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), cur1, buf1) →
                    buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
                  intro P _ b0 c0 off hb0 hc0' hs_h
                  split at hs_h
                  · obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    rw [array_idx c0 2#usize (by simp), bind_ok] at hs_h
                    obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
                    split at hs_h
                    · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hs_h
                    · obtain ⟨s2, -, hs_h⟩ := bind_eq_ok hs_h
                      obtain ⟨i12, b_2, ht2, hs_h⟩ := bind_eq_ok₂ hs_h
                      have hlb2 := htlv_len _ _ _ _ _ _ ht2
                      obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok c0 2#usize i12 (by simp)
                      rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hs_h
                      obtain ⟨-, rfl, rfl⟩ := hs_h
                      refine ⟨by omega, ?_⟩
                      simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0'
                  · rw [Result.ok.injEq, Prod.mk.injEq] at hs_h
                    obtain ⟨-, rfl, rfl⟩ := hs_h; exact ⟨hb0, hc0'⟩
                split at h1
                · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  rw [array_idx cur 1#usize (by simp), bind_ok] at h1
                  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                  split at h1
                  · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                  · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                    obtain ⟨s, -, h1⟩ := bind_eq_ok h1
                    obtain ⟨i7, b_1, ht1, h1⟩ := bind_eq_ok₂ h1
                    have hlb1 := htlv_len _ _ _ _ _ _ ht1
                    obtain ⟨_, bk1, hmut1, -, hbk1⟩ := array_index_mut_ok cur 1#usize (by simp)
                    rw [hmut1, bind_ok₂] at h1
                    have hc0_1 : 243 ≤ ((bk1 i7).val[0]'(by rw [(bk1 i7).property]; simp)).val := by
                      simp only [hbk1, List.getElem_set_ne (by show (1#usize).val ≠ 0; decide)]; exact hc0
                    exact hs_step _ b_1 (bk1 i7) i6' (by omega) hc0_1 h1
                · split at h1
                  · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    rw [array_idx cur 2#usize (by simp), bind_ok] at h1
                    obtain ⟨_, -, h1⟩ := bind_eq_ok h1
                    split at h1
                    · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
                    · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
                      obtain ⟨s2, -, h1⟩ := bind_eq_ok h1
                      obtain ⟨i7, b_2, ht2, h1⟩ := bind_eq_ok₂ h1
                      have hlb2 := htlv_len _ _ _ _ _ _ ht2
                      obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok cur 2#usize i7 (by simp)
                      rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h1
                      obtain ⟨-, rfl, rfl⟩ := h1
                      refine ⟨by omega, ?_⟩
                      simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0
                  · rw [Result.ok.injEq, Prod.mk.injEq] at h1
                    obtain ⟨-, rfl, rfl⟩ := h1; exact ⟨hbl, hc0⟩
            exact ih buf1 cur1 i6 r' out'' (by omega) (by omega) hmono1.1 hmono1.2 hlp
        · obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
          rw [hi2, bind_ok] at hlp
          exact ih buf cur i2 r' out'' (by omega) (by omega) hbl hc0 hlp
    obtain ⟨out2_a, cur1, hsub, hlp⟩ := bind_eq_ok₂ hea
    obtain ⟨i3, out2', htlv, hsub⟩ := bind_eq_ok₂ hsub
    have hl2 : out2'.val.length = out1.val.length := htlv_len _ _ _ _ _ _ htlv
    have hi3v : i3.val = 243 := by
      have hch_pos : ∀ (ch : Slice U8), ch.val.length = 1 →
          dhcp.write_tlv out1 dhcp.MIN_MESSAGE 52#u8 ch = ok (i3, out2') → i3.val = 243 := by
        intro ch hchl ht
        obtain ⟨i3', out2'', htlv_sp, hi3'v, -, -, -⟩ :=
          write_tlv_spec out1 dhcp.MIN_MESSAGE 52#u8 ch (by omega) (by rw [hmin240]; omega)
        rw [htlv_sp, Result.ok.injEq, Prod.mk.injEq] at ht
        rw [← ht.1]; omega
      exact hch_pos _ (by simp) htlv
    obtain ⟨cur1', hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
    rw [hcur1, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsub
    obtain ⟨rfl, rfl⟩ := hsub
    have h0u : (0#usize).val = 0 := rfl
    have ⟨e, he⟩ := hcur_mono options.val.length out2' cur1' 0#usize (.Ok alen) out2 (by simp) (by simp)
      (by omega) (by simp only [hcur1v, h0u, List.getElem_set_self]; omega) hlp
    cases he

/-- Main soundness theorem for `encode_message_padded`: whenever it succeeds and returns
`(Ok len, out')`, the prefix `b = wire (out'.val.take len.val)` satisfies:
* `Dhcp.Conforms b m`, `Dhcp.EncodeOk (min out.val.length 65507) m b`, `Dhcp.PadsAfterEnd b`,
  and `Dhcp.DatagramSizeOk b d` for any valid IPv4 header fitting `b.length + d.ipHeaderLength + 8 ≤ 65535`;
* `min_len.val ≤ len.val ≤ min out.val.length 65507`;
* and whenever `fixed.overload = .None` (or `total_cost ≤ opt_cap`, i.e. the direct path),
  `rd.instances = directInsts options.val values`, giving `Dhcp.Whole` for every option of
  length ≤ 255, `Dhcp.SplitsOnlyForced`, and (when `Dhcp.TextNulFree m`) `Dhcp.EncodingShould`. -/
theorem encode_message_padded_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (min_len : Usize) (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message_padded fixed sname file options values min_len out =
      ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ min_len.val ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  intro b m lim
  unfold dhcp.encode_message_padded at hok
  obtain ⟨r0, out1, hwf, hl1, hwf_post⟩ := write_fixed_spec fixed sname file out
  rw [hwf, bind_ok₂] at hok
  cases r0 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
  | Ok u =>
    cases u
    obtain ⟨hf_ok, hhdr1, htail1⟩ := hwf_post
    simp only [Library.result_branch_ok, bind_ok] at hok
    obtain ⟨r1, hvo, hok⟩ := bind_eq_ok hok
    cases r1 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
    | Ok tc =>
      simp only [Library.result_branch_ok, bind_ok] at hok
      obtain ⟨hval, htcv⟩ := validate_options_of_ok fixed options values tc hvo
      have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
      have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
      set limit : Usize := if Slice.len out1 > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else Slice.len out1
      have hlim_ev : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok limit := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE <;> simp [limit, h]
      have hlimv : limit.val = lim := by
        by_cases h : Slice.len out1 > dhcp.MAX_MESSAGE
        · have h1 : 65507 < out.val.length := by
            have := (UScalar.lt_equiv _ _).mp h; rw [hmax65] at this; change 65507 < out1.val.length at this; omega
          simp [limit, h, hmax65, lim]; omega
        · have h1 : out.val.length ≤ 65507 := by
            have : ¬ dhcp.MAX_MESSAGE.val < out1.val.length := fun hc => h ((UScalar.lt_equiv _ _).mpr hc); omega
          simp [limit, h, lim, hl1]; omega
      rw [hlim_ev, bind_ok] at hok
      by_cases hlim_bad : (limit <= dhcp.MIN_MESSAGE) || (min_len > limit)
      · simp only [hlim_bad, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
      have hlim_gt : 240 < lim ∧ min_len.val ≤ lim := by
        have h1 : ¬ (limit <= dhcp.MIN_MESSAGE) := fun h => hlim_bad (by simp [h])
        have h2 : ¬ (min_len > limit) := fun h => hlim_bad (by simp [h])
        exact ⟨by change ¬ limit.val ≤ dhcp.MIN_MESSAGE.val at h1; omega,
          by change ¬ limit.val < min_len.val at h2; omega⟩
      simp only [hlim_bad, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := limit) (y := dhcp.MIN_MESSAGE) (by omega))
      have hi1v' : i1.val = lim - 240 := by have h1 := hi1v.1; change i1.val = limit.val - dhcp.MIN_MESSAGE.val at h1; omega
      obtain ⟨opt_cap, hoc, hocv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 1#usize) (by change 1 ≤ i1.val; omega))
      have hocv' : opt_cap.val = lim - 241 := by have h1 := hocv.1; change opt_cap.val = i1.val - 1 at h1; omega
      rw [hi1, bind_ok, hoc, bind_ok] at hok
      by_cases hdir : tc <= opt_cap
      · -- Direct path!
        have htc_le : tc.val ≤ lim - 241 := by have : tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte] at hok
        obtain ⟨dlen, out2, hed, hdlenv, hl2, hopt2, hf2, hs2, hpres2⟩ :=
          emit_direct_spec fixed.overload options values out1 hval.bounds (by omega)
        rw [hed, bind_ok₂] at hok
        obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
          pad_tail_spec out2 dlen min_len (by omega) (by omega)
        rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hok
        obtain ⟨hreq, ho3⟩ := hok
        subst rlen; subst out3
        have hhdr3 : HeaderWritten fixed sname file out'.val := by
          apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
          intro j hj hcond
          have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
          apply hpres2 j hj
          rcases hcond with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
            (out'.val.slice 108 236).map ofW = 255 :: List.replicate 127 0 := by
          intro hfu
          have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
            apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [hsame]; exact hf2 hfu
        have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
            (out'.val.slice 44 108).map ofW = 255 :: List.replicate 63 0 := by
          intro hsu
          have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
            apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
            intro j hj1 hj2
            have h1 := congrArg (fun l => l[j]?) htake3
            simp only [List.getElem?_take, (by omega : j < dlen.val), ↓reduceIte,
              List.getElem?_eq_getElem (by omega : j < out'.val.length),
              List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
            exact Option.some.inj h1
          rw [hsame]; exact hs2 hsu
        have h52_opt : Dhcp.collect (directInsts options.val values) 52 =
            match ovOf fixed.overload with
            | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
          rw [collect_directInsts options values hval.nodup 52]
          cases hov : fixed.overload with
          | None =>
            have hnone : options.val.find? (fun e => ofW e.code == 52) = none := by
              rw [List.find?_eq_none]
              intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
              simp only [beq_iff_eq]
              intro h; exact hval.ov_52.1 hov j hj ((ofW_eq _ _).mp h)
            simp [hnone, ovOf]
          | File | Sname | Both =>
            have hne : fixed.overload ≠ .None := by rw [hov]; intro h; cases h
            obtain ⟨j, hj, hc52, hentry⟩ := hval.ov_52.2 hne
            have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by rw [hc52]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h
              have hc' : options.val[j'].code = 52#u8 := (ofW_eq _ _).mp h
              have hnd := hval.nodup
              rw [List.nodup_iff_injective_getElem] at hnd
              have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52] using hc')
              simp at heq; omega
            rw [hfind, Option.map_some, hentry, hov]; rfl
        have hopt_ok : ∀ p ∈ directInsts options.val values, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
          intro p hp
          rw [directInsts, List.mem_flatMap] at hp
          obtain ⟨e, he, hp'⟩ := hp
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have ⟨h0, h255⟩ := hval.codes_ne j hj
          have h1 := chunksInsts_codes _ _ p hp'
          exact ⟨h1.1 ▸ fun h => h0 ((ofW_eq _ _).mp h), h1.1 ▸ fun h => h255 ((ofW_eq _ _).mp h), h1.2⟩
        obtain ⟨rd, hrd, hmsg, hinsts, -, hconf, hpads⟩ :=
          conforms_of_encoded_areas fixed sname file options values out' len.val
            (by omega) (by omega) (by omega)
            ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
            (directInsts options.val values) [] [] (len.val - dlen.val)
            (by rw [hopt3, hopt2, List.append_assoc]; rfl)
            hopt_ok
            (fun hfu => ⟨127, by simpa using hf3 hfu, by simp⟩) (fun _ => rfl)
            (fun hsu => ⟨63, by simpa using hs3 hsu, by simp⟩) (fun _ => rfl)
            h52_opt
            (fun c => by simpa [m, targetMessage] using collect_directInsts options values hval.nodup c)
        have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
        refine ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads, fun _ => ?_⟩
        have hinsts' : rd.instances = directInsts options.val values := by simpa using hinsts
        refine ⟨rd, hrd, hmsg, hinsts', ?_, ?_, ?_⟩
        · intro c hle
          exact (direct_path_whole_and_should fixed sname file options values b rd lim false
            hrd hmsg hinsts' hval.nodup hpads).1 c (by simpa [hmsg] using hle)
        · intro peerSplits
          have := (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.1
          simpa [hmsg] using this
        · intro peerSplits hnul
          exact (direct_path_whole_and_should fixed sname file options values b rd lim peerSplits
            hrd hmsg hinsts' hval.nodup hpads).2.2 (by simpa [hmsg] using hnul)
      · -- Overload path!
        have htc_gt : lim - 241 < tc.val := by
          have : ¬ tc.val ≤ opt_cap.val := hdir; omega
        simp only [hdir, ↓reduceIte, overload_file_spec, bind_ok, overload_sname_spec] at hok
        by_cases hsmall : opt_cap < 3#usize
        · simp only [hsmall, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
            false_and] at hok
        simp only [hsmall, ↓reduceIte] at hok
        set f_cap : Usize := if Dhcp.usesFile (ovOf fixed.overload) then 127#usize else 0#usize
        set s_cap : Usize := if Dhcp.usesSname (ovOf fixed.overload) then 63#usize else 0#usize
        have hfcap_ev : (if Dhcp.usesFile (ovOf fixed.overload) = true then ok 127#usize else ok 0#usize) = ok f_cap := by
          dsimp only [f_cap]; split <;> rfl
        have hscap_ev : (if Dhcp.usesSname (ovOf fixed.overload) = true then ok 63#usize else ok 0#usize) = ok s_cap := by
          dsimp only [s_cap]; split <;> rfl
        obtain ⟨need, hneed, hneedv⟩ := Library.ok_of_spec (Usize.sub_spec (x := tc) (y := opt_cap) (by omega))
        have hneedv' : need.val = tc.val - (lim - 241) := by have h1 := hneedv.1; change need.val = tc.val - opt_cap.val at h1; omega
        obtain ⟨cap_sum, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by
          have hf1 : f_cap.val ≤ 127 := by dsimp only [f_cap]; split <;> simp
          have hs1 : s_cap.val ≤ 63 := by dsimp only [s_cap]; split <;> simp
          scalar_tac))
        have hcsv' : cap_sum.val = f_cap.val + s_cap.val := by simpa using hcsv
        rw [hfcap_ev, bind_ok, hscap_ev, bind_ok, hneed, bind_ok, hcs, bind_ok] at hok
        by_cases hgt : need > cap_sum
        · simp only [hgt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        simp only [hgt, ↓reduceIte] at hok
        have hov_ne : fixed.overload ≠ .None := by
          intro hnone
          have hf0 : f_cap.val = 0 := by simp [f_cap, hnone, ovOf, Dhcp.usesFile]
          have hs0 : s_cap.val = 0 := by simp [s_cap, hnone, ovOf, Dhcp.usesSname]
          have : ¬ cap_sum.val < need.val := hgt; omega
        obtain ⟨b2, af1, as1, hpo, hok⟩ := bind_eq_ok₃ hok
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hok
        | true =>
          simp only [↓reduceIte] at hok
          have hpo_z := pack_overload_zero_cap options f_cap s_cap need _ _ af1 as1 hpo
          have hopt_le254 := optionsValid_length_le fixed options values hval
          have helen_le : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507 := by
            intro j hj
            have hmem : minTlvCost options.val[j].len.val ∈ options.val.map (fun e => minTlvCost e.len.val) :=
              List.mem_map.mpr ⟨options.val[j]'hj, List.getElem_mem hj, rfl⟩
            have hle := List.le_sum_of_mem hmem
            have hge := minTlvCost_ge options.val[j].len.val
            have := hval.cost_le; omega
          obtain ⟨r2, out2, hea_raw, hrest⟩ := bind_eq_ok₂ hok
          cases r2 with
          | Err e =>
            simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
              Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hrest
          | Ok alen =>
            have hroom244 : 244 ≤ out1.val.length :=
              emit_allocated_room244 fixed options values out1 out2 af1 as1 alen hov_ne hopt_le254 (by omega) hea_raw
            obtain ⟨r2', out2', hea, hl2, hea_post⟩ :=
              emit_allocated_spec fixed options values out1 af1 as1 (by omega) hval.bounds helen_le
                (by split <;> omega)
                (fun hnf j hj _ => by
                  have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
                  have := hpo_z.1 hf0 j (by omega); omega)
                (fun hns j hj _ => by
                  have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
                  have := hpo_z.2 hs0 j (by omega); omega)
            rw [hea, Result.ok.injEq, Prod.mk.injEq] at hea_raw
            obtain ⟨hreq2, ho2eq⟩ := hea_raw
            subst out2'
            cases hreq2
            simp only [Library.result_branch_ok, bind_ok] at hrest
            obtain ⟨hfit0, hfit1, hfit2, halenv, hopt2, hf2, hs2, hpres2⟩ := hea_post
            have hbase_ge : 240 ≤ (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240) := by split <;> omega
            obtain ⟨rlen, out3, hpad, hrlenv, hl3, htake3, hopt3⟩ :=
              pad_tail_spec out2 alen min_len (by omega) (by omega)
            rw [hpad, Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hrest
            obtain ⟨hreq, ho3⟩ := hrest
            subst rlen; subst out3
            have hhdr3 : HeaderWritten fixed sname file out'.val := by
              apply headerWritten_of_preserved fixed sname file out1.val out'.val hhdr1 (by omega)
              intro j hj hcond
              have ht3 : out'.val[j]'(by omega) = out2.val[j]'(by omega) := by
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              rw [ht3, ← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              apply hpres2 j hj
              rcases hcond with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            set areas := allocatedAreas options values af1 as1 0
            set ovInst : List (UInt8 × Dhcp.Bytes) :=
              match ovOf fixed.overload with
              | none => [] | some .file => [(52, [1])] | some .sname => [(52, [2])] | some .both => [(52, [3])]
            have ⟨ha1_ok, ha2_ok, ha3_ok⟩ :=
              allocatedAreas_ok options values af1 as1 hval.codes_ne options.val.length 0 (by simp) (by simp)
            have h52_opt : Dhcp.collect (ovInst ++ areas.1) 52 =
                match ovOf fixed.overload with
                | none => none | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
              have hareas1_no52 : Dhcp.collect areas.1 52 = none := by
                rw [collect_eq]
                have hf : areas.1.filter (fun p => p.1 == 52) = [] := by
                  apply List.filter_eq_nil_iff.mpr
                  intro p hp; simp only [beq_iff_eq]; exact (ha1_ok p hp).2.2.1
                simp [hf, joinAll]
              rw [collect_append, hareas1_no52, joinO_none_right]
              dsimp only [ovInst, ovOf]
              cases fixed.overload <;> decide
            have hcollect_all : ∀ c : UInt8,
                Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c = m.opts c := by
              intro c
              by_cases hc52 : c = 52
              · subst hc52
                have hno52_f : Dhcp.collect areas.2.1 52 = none := by
                  rw [collect_eq]
                  have hf : areas.2.1.filter (fun p => p.1 == 52) = [] :=
                    List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (ha2_ok p hp).2.2.1)
                  simp [hf, joinAll]
                have hno52_s : Dhcp.collect areas.2.2 52 = none := by
                  rw [collect_eq]
                  have hf : areas.2.2.filter (fun p => p.1 == 52) = [] :=
                    List.filter_eq_nil_iff.mpr (fun p hp => by simp only [beq_iff_eq]; exact (ha3_ok p hp).2.2.1)
                  simp [hf, joinAll]
                rw [collect_append, collect_append, h52_opt, hno52_f, hno52_s, joinO_none_right, joinO_none_right]
                obtain ⟨j, hj, hc52j, hentry⟩ := hval.ov_52.2 hov_ne
                have hfind : options.val.find? (fun e => ofW e.code == 52) = some (options.val[j]'hj) := by
                  rw [List.find?_eq_some_iff_getElem]
                  refine ⟨by rw [hc52j]; rfl, j, hj, rfl, fun j' hj' => ?_⟩
                  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h
                  have hc' : (options.val[j']'(by omega)).code = 52#u8 := (ofW_eq _ 52).mp h
                  have hnd := hval.nodup; rw [List.nodup_iff_injective_getElem] at hnd
                  have heq := @hnd ⟨j', by simp; omega⟩ ⟨j, by simp; omega⟩ (by simpa [hc52j] using hc')
                  simp at heq; omega
                simp only [m, targetMessage, hfind, Option.map_some, hentry]
                cases hov : fixed.overload with
                | None => exact absurd hov hov_ne
                | File => rfl | Sname => rfl | Both => rfl
              · have hov_none : Dhcp.collect ovInst c = none := by
                  have hne52 : ((52 : UInt8) == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hc52)
                  dsimp only [ovInst, ovOf]
                  cases fixed.overload
                  · rfl
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                  · rw [collect_eq]; simp only [List.filter_cons, hne52, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, joinAll]
                have hre : Dhcp.collect ((ovInst ++ areas.1) ++ areas.2.1 ++ areas.2.2) c =
                    Dhcp.collect (areas.1 ++ areas.2.1 ++ areas.2.2) c := by
                  simp [collect_append, hov_none]
                rw [hre]
                simpa [m, targetMessage] using
                  collect_allocatedAreas options values af1 as1 hval.nodup options.val.length 0 (by simp) (by simp) c hc52
            have hf3 : Dhcp.usesFile (ovOf fixed.overload) = true →
                ∃ fPad, (out'.val.slice 108 236).map ofW =
                  areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate fPad 0) ∧
                ∀ p ∈ areas.2.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
              intro hfu
              have hsame : out'.val.slice 108 236 = out2.val.slice 108 236 := by
                apply slice_eq_of_getElem _ _ 108 236 (by omega) (by omega)
                intro j hj1 hj2
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              exact ⟨127 - (allocatedCosts options af1 as1 0).2.1, by rw [hsame]; exact hf2 hfu, ha2_ok⟩
            have hs3 : Dhcp.usesSname (ovOf fixed.overload) = true →
                ∃ sPad, (out'.val.slice 44 108).map ofW =
                  areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate sPad 0) ∧
                ∀ p ∈ areas.2.2, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255 := by
              intro hsu
              have hsame : out'.val.slice 44 108 = out2.val.slice 44 108 := by
                apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
                intro j hj1 hj2
                have h1 := congrArg (fun l => l[j]?) htake3
                simp only [List.getElem?_take, (by omega : j < alen.val), ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < out'.val.length),
                  List.getElem?_eq_getElem (by omega : j < out2.val.length)] at h1
                exact Option.some.inj h1
              exact ⟨63 - (allocatedCosts options af1 as1 0).2.2, by rw [hsame]; exact hs2 hsu, ha3_ok⟩
            have hfile_none : Dhcp.usesFile (ovOf fixed.overload) = false → areas.2.1 = [] := by
              intro hnf
              have hf0 : f_cap.val = 0 := by simp [f_cap, hnf]
              have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                  (allocatedAreas options values af1 as1 i).2.1 = [] := by
                intro k; induction k with
                | zero =>
                  intro i hk hi
                  have hEq : i = options.val.length := by omega
                  rw [hEq]; unfold allocatedAreas; simp
                | succ k ih =>
                  intro i hk hi
                  have hlt : i < options.val.length := by omega
                  rw [allocatedAreas_step options values af1 as1 i hlt]
                  have hfi0 := hpo_z.1 hf0 i (by omega)
                  split
                  · simp [allocFileInsts, ih (i + 1) (by omega) (by omega)]
                    change (af1.val.getD i 0#u8).val ≤ 1; omega
                  · exact ih (i + 1) (by omega) (by omega)
              exact haux options.val.length 0 (by simp) (by simp)
            have hsname_none : Dhcp.usesSname (ovOf fixed.overload) = false → areas.2.2 = [] := by
              intro hns
              have hs0 : s_cap.val = 0 := by simp [s_cap, hns]
              have haux : ∀ k i, options.val.length - i = k → i ≤ options.val.length →
                  (allocatedAreas options values af1 as1 i).2.2 = [] := by
                intro k; induction k with
                | zero =>
                  intro i hk hi
                  have hEq : i = options.val.length := by omega
                  rw [hEq]; unfold allocatedAreas; simp
                | succ k ih =>
                  intro i hk hi
                  have hlt : i < options.val.length := by omega
                  rw [allocatedAreas_step options values af1 as1 i hlt]
                  have hsi0 := hpo_z.2 hs0 i (by omega)
                  split
                  · simp [allocSnameInsts, ih (i + 1) (by omega) (by omega)]
                    change (as1.val.getD i 0#u8).val ≤ 1; omega
                  · exact ih (i + 1) (by omega) (by omega)
              exact haux options.val.length 0 (by simp) (by simp)
            have hopt_ok : ∀ p ∈ ovInst ++ areas.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
              intro p hp
              rcases List.mem_append.mp hp with ho | ha
              · cases hov : fixed.overload <;> simp only [ovInst, ovOf, hov] at ho
                · cases ho
                · simp only [List.mem_singleton] at ho; subst ho; decide
                · simp only [List.mem_singleton] at ho; subst ho; decide
                · simp only [List.mem_singleton] at ho; subst ho; decide
              · have h := ha1_ok p ha; exact ⟨h.1, h.2.1, h.2.2.2⟩
            obtain ⟨_, _, _, _, -, hconf, hpads⟩ :=
              conforms_of_encoded_areas fixed sname file options values out' len.val
                (by omega) (by omega) (by omega)
                ⟨by omega, hf_ok.op, hf_ok.hlen, hf_ok.sname, hf_ok.file⟩ hhdr3 hval
                (ovInst ++ areas.1) areas.2.1 areas.2.2 (len.val - alen.val)
                (by rw [hopt3, hopt2, List.append_assoc]; rfl)
                hopt_ok hf3 hfile_none hs3 hsname_none h52_opt hcollect_all
            have hblen : b.length = len.val := by simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
            exact ⟨by omega, by omega, by omega, by omega, hval, hconf, ⟨hconf, by omega⟩, hpads,
              fun hnone => absurd hnone hov_ne⟩

theorem encode_message_sound
    (fixed : dhcp.Fixed) (sname file : Slice U8)
    (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (out out' : Slice U8) (len : Usize)
    (hok : dhcp.encode_message fixed sname file options values out = ok (.Ok len, out')) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    let lim := min out.val.length 65507
    out'.val.length = out.val.length ∧
    240 ≤ len.val ∧ len.val ≤ lim ∧
    OptionsValid fixed options values ∧
    Dhcp.Conforms b m ∧
    Dhcp.EncodeOk lim m b ∧
    Dhcp.PadsAfterEnd b ∧
    (∀ d : Dhcp.Dest, 20 ≤ d.ipHeaderLength → d.ipHeaderLength ≤ 60 → d.ipHeaderLength % 4 = 0 →
      lim + d.ipHeaderLength + 8 ≤ 65535 → Dhcp.DatagramSizeOk b d) ∧
    (fixed.overload = .None →
      ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ rd.instances = directInsts options.val values ∧
        (∀ c : UInt8, (∀ v, m.opts c = some v → v.length ≤ 255) → Dhcp.Whole b c) ∧
        (∀ peerSplits : Bool, Dhcp.SplitsOnlyForced (Dhcp.EncodeOk lim m) peerSplits b) ∧
        (∀ peerSplits : Bool, Dhcp.TextNulFree m → Dhcp.EncodingShould peerSplits lim b)) := by
  have h := encode_message_padded_sound fixed sname file options values 0#usize out out' len hok
  obtain ⟨hl, h240, -, hlim, hval, hconf, heok, hpads, hdirect⟩ := h
  refine ⟨hl, h240, hlim, hval, hconf, heok, hpads, ?_, hdirect⟩
  intro d h20 h60 h4 htot
  have hblen : ((out'.val.take len.val).map ofW).length = len.val := by
    simp [List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
  exact ⟨h20, h60, h4, by omega⟩

end DhcpEncode
