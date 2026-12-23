import DhcpEncodePackComplete.Greedy
import DhcpEncode.ZeroCap

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodePackCompleteInternal

/-! ### `finish_alloc`, `try_pack_with_skip`, and `pack_overload` completeness -/

theorem finish_alloc_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap : Usize) (win : dhcp.DpWin) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hbt : BacktrackOk options skip.val win af as_ options.val.length)
    (hwf : win.f.val ≤ f_cap.val) (hws : win.s.val ≤ s_cap.val)
    (hskip_ok : ∀ (h : skip.val < options.val.length),
      (options.val[skip.val]'h).code ≠ 52#u8) :
    ∃ af' as_',
      dhcp.finish_alloc options skip win f_cap s_cap af as_ = ok (af', as_') ∧
      (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
      (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
      ((allocatedCosts options af' as_' 0).1 = 0 ∨
        totalSaving options af' as_' options.val.length ≥
          stateTotalGain (win.f.val + win.s.val) win.ef.val win.es.val
            (f_cap.val - win.f.val) (s_cap.val - win.s.val)
            (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none)) := by
  unfold dhcp.finish_alloc
  obtain ⟨rem_f, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := win.f) (by scalar_tac))
  obtain ⟨rem_s, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := win.s) (by scalar_tac))
  have hrfv' : rem_f.val = f_cap.val - win.f.val := by simpa using hrfv.1
  have hrsv' : rem_s.val = s_cap.val - win.s.val := by simpa using hrsv.1
  rw [hrf, bind_ok, hrs, bind_ok]
  -- Initial totalSaving from BacktrackOk equals win.f + win.s!
  have hsav0 : totalSaving options af as_ options.val.length = win.f.val + win.s.val := by
    suffices h : ∀ m (hm : m ≤ options.val.length),
        totalSaving options af as_ m = sumPrefix af m + sumPrefix as_ m by
      rw [h options.val.length (le_refl _), hbt.sum_f, hbt.sum_s]
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : m < options.val.length := by omega
      rw [totalSaving_succ options af as_ m hlt, sumPrefix_succ af m, sumPrefix_succ as_ m, ih (by omega)]
      have hitem := hbt.items m hlt hlt
      by_cases h52 : (options.val[m]'hlt).code = 52#u8
      · have h52b : ((options.val[m]'hlt).code != 52#u8) = false := by simp [h52]
        simp only [h52, or_true, ↓reduceIte] at hitem
        simp only [h52b, Bool.false_eq_true, ↓reduceIte]; omega
      · have h52b : ((options.val[m]'hlt).code != 52#u8) = true := bne_iff_ne.mpr h52
        simp only [h52b, ↓reduceIte]
        by_cases hsk : m = skip.val
        · simp only [hsk, true_or, ↓reduceIte] at hitem
          rw [← hsk] at hitem
          rw [hitem.1, hitem.2, itemSaving_zero]; omega
        · simp only [hsk, h52, or_self, ↓reduceIte] at hitem
          rcases hitem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, itemSaving_zero]; omega
          · rw [h1, h2, itemSaving_dp_file]; omega
          · rw [h1, h2, itemSaving_dp_sname]; omega
  -- Continuation after the optional split item
  set targetGain := stateTotalGain (win.f.val + win.s.val) win.ef.val win.es.val
    (f_cap.val - win.f.val) (s_cap.val - win.s.val)
    (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none)
  have hcont : ∀ (af1 as1 : Array U8 256#usize) (rem_f1 rem_s1 : Usize),
      ExpandInv options af1 as1 rem_f1.val rem_s1.val f_cap.val s_cap.val 0 →
      totalSaving options af1 as1 options.val.length +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
         then rem_f1.val else rem_f1.val - 2) +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
         then rem_s1.val else rem_s1.val - 2) ≥ targetGain →
      ∃ af' as_',
        (do
          let (rem_f2, rem_s2, alloc_f2, alloc_s2) ← dhcp.expand_long options rem_f1 rem_s1 af1 as1
          dhcp.greedy_fill options rem_f2 rem_s2 alloc_f2 alloc_s2) = ok (af', as_') ∧
        (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
        (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
        ((allocatedCosts options af' as_' 0).1 = 0 ∨
          totalSaving options af' as_' options.val.length ≥ targetGain) := by
    intro af1 as1 rem_f1 rem_s1 hinv1 hbound1
    unfold dhcp.expand_long
    obtain ⟨rem_f2, rem_s2, af2, as2, hexp, hinv2, hrf_le, hrs_le, hsav2, hmon2⟩ :=
      expand_long_loop_spec options f_cap.val s_cap.val hn hf_cap hs_cap
        options.val.length rem_f1 rem_s1 af1 as1 0#usize (by simp) (by simp) hinv1
    rw [hexp, bind_ok₄]
    have hphi2 : totalSaving options af2 as2 options.val.length + (rem_f2.val - 2) + (rem_s2.val - 2) ≥ targetGain := by
      have hf_zero : (∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val) →
          rem_f2.val = 0 := by
        rintro ⟨j, hj, hgt, ha⟩
        by_contra hpos
        have h0 := hinv2.no_long_f (by omega) j hj hj hgt
        have hm := (hmon2 j hj).1
        omega
      have hs_zero : (∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val) →
          rem_s2.val = 0 := by
        rintro ⟨j, hj, hgt, ha⟩
        by_contra hpos
        have h0 := hinv2.no_long_s (by omega) j hj hj hgt
        have hm := (hmon2 j hj).2
        omega
      by_cases hf : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val <;>
      by_cases hs : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
      · have h1 := hf_zero hf; have h2 := hs_zero hs
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · have h1 := hf_zero hf
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · have h2 := hs_zero hs
        simp only [hf, hs, ↓reduceIte] at hbound1; omega
      · simp only [hf, hs, ↓reduceIte] at hbound1; omega
    unfold dhcp.greedy_fill
    obtain ⟨af3, as3, rf3, rs3, hgr, hinv3, hsav3⟩ :=
      greedy_fill_loop_spec options f_cap.val s_cap.val hn hf_cap hs_cap
        options.val.length rem_f2 rem_s2 af2 as2 0#usize (by simp) (by simp)
        (greedyInv_of_expandInv options af2 as2 rem_f2.val rem_s2.val f_cap.val s_cap.val hinv2)
    have hrel := allocatedCosts_rel options af3 as3
    refine ⟨af3, as3, hgr, by have := hinv3.sum_f; omega, by have := hinv3.sum_s; omega, ?_⟩
    by_cases h0 : (allocatedCosts options af3 as3 0).1 = 0
    · exact Or.inl h0
    · right
      have hex : ∃ (j : Nat) (hj : j < options.val.length),
          (options.val[j]'hj).code ≠ 52#u8 ∧
          allocOptCost (options.val[j]'hj).len.val (af3.val.getD j 0#u8).val (as3.val.getD j 0#u8).val > 0 := by
        by_contra hall
        push Not at hall
        apply h0
        rw [hrel.2.2.2]
        intro j hj hc
        have := hall j hj hc; omega
      obtain ⟨j, hj, hc, hpos⟩ := hex
      have htight := hinv3.leftover_tight j hj hj hc hpos
      omega
  have hinv_base : ExpandInv options af as_ rem_f.val rem_s.val f_cap.val s_cap.val 0 := by
    refine ⟨fun j hj => ?_, by rw [hbt.sum_f, hrfv']; omega, by rw [hbt.sum_s, hrsv']; omega,
      fun _ j hj => by omega, fun _ j hj => by omega⟩
    have hitem := hbt.items j hj hj
    by_cases h52 : (options.val[j]'hj).code = 52#u8
    · simp only [h52, or_true, ↓reduceIte] at hitem; simp only [h52, ↓reduceIte]; exact hitem
    · simp only [h52, Nat.not_lt_zero, ↓reduceIte]
      by_cases hsk : j = skip.val
      · simp only [hsk, true_or, ↓reduceIte] at hitem; rw [← hsk] at hitem; exact Or.inl hitem
      · simp only [hsk, h52, or_self, ↓reduceIte] at hitem
        rcases hitem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨Or.inr (by omega), Or.inl h2, Or.inl (by omega), by omega⟩
        · exact Or.inr ⟨Or.inl h1, Or.inr (by omega), Or.inr (by omega), by omega⟩
  dsimp only
  by_cases hsk : skip < Slice.len options
  · have hsk' : skip.val < options.val.length := hsk
    have hne52 : (options.val[skip.val]'hsk').code ≠ 52#u8 := hskip_ok hsk'
    simp only [hsk, ↓reduceIte, slice_idx options skip hsk', bind_ok]
    set oe := options.val[skip.val]'hsk'
    have hef_eq : decide (win.ef = 1#usize) = (win.ef.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    have hes_eq : decide (win.es = 1#usize) = (win.es.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    obtain ⟨o, ho, hov⟩ := split_item_alloc_spec oe.len rem_f rem_s
      (decide (win.ef = 1#usize)) (decide (win.es = 1#usize)) (by omega) (by omega)
    rw [hef_eq, hes_eq, hrfv', hrsv'] at hov
    rw [ho, bind_ok]
    cases o with
    | none =>
      simp only [Option.map_none] at hov
      dsimp only [oe] at hov
      have htg0 : targetGain = 0 := by
        simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, ← hov]
      dsimp only
      rw [bind_ok₄]
      exact hcont af as_ rem_f rem_s hinv_base (by omega)
    | some p =>
      obtain ⟨bf, bs⟩ := p
      simp only [Option.map_some] at hov
      have hbd := splitItemAlloc_bounds hov.symm
      have hbf8 : (UScalar.cast .U8 bf).val = bf.val := cast_u8_of_usize_val bf (by omega)
      have hbs8 : (UScalar.cast .U8 bs).val = bs.val := cast_u8_of_usize_val bs (by omega)
      obtain ⟨af1, haf1, haf1v⟩ := array_update_ok af skip (UScalar.cast .U8 bf) (by simp; omega)
      obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ skip (UScalar.cast .U8 bs) (by simp; omega)
      obtain ⟨rf2, hrf2, hrf2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := bf) (by scalar_tac))
      obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := bs) (by scalar_tac))
      have hrf2v' : rf2.val = rem_f.val - bf.val := by simpa using hrf2v.1
      have hrs2v' : rs2.val = rem_s.val - bs.val := by simpa using hrs2v.1
      have hsk_z := hbt.items skip.val hsk' hsk'
      simp only [true_or, ↓reduceIte] at hsk_z
      have haf1_i : (af1.val.getD skip.val 0#u8).val = bf.val := by
        rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]; simp [haf1v, hbf8]
      have has1_i : (as1.val.getD skip.val 0#u8).val = bs.val := by
        rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]; simp [has1v, hbs8]
      have haf1_other : ∀ j < 256, j ≠ skip.val → af1.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf1v]; exact List.getElem_set_ne (Ne.symm hne) _
      have has1_other : ∀ j < 256, j ≠ skip.val → as1.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has1v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum_f1 : sumPrefix af1 options.val.length + rf2.val = f_cap.val := by
        have := sumPrefix_update_lt af af1 skip (UScalar.cast .U8 bf) options.val.length hsk' hn haf1v
        rw [hbt.sum_f] at this; omega
      have hsum_s1 : sumPrefix as1 options.val.length + rs2.val = s_cap.val := by
        have := sumPrefix_update_lt as_ as1 skip (UScalar.cast .U8 bs) options.val.length hsk' hn has1v
        rw [hbt.sum_s] at this; omega
      have hsav1 : totalSaving options af1 as1 options.val.length =
          win.f.val + win.s.val + (chunkRem oe.len.val + 2) := by
        have hdt := totalSaving_update_at options af as_ af1 as1 skip.val options.val.length hsk' (le_refl _) hne52
          (fun j hj hne => ⟨haf1_other j (by omega) hne, has1_other j (by omega) hne⟩)
        rw [hsk_z.1, hsk_z.2, itemSaving_zero, haf1_i, has1_i,
            itemSaving_of_eq_chunkRem hbd.2.2.2.2.1 hbd.2.2.2.2.2, hsav0] at hdt
        omega
      have hlong_f : (win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255)) →
          ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val := by
        rintro (hef1 | ⟨hbf2, hgt255⟩)
        · obtain ⟨j, _, hj, _, hnsk, hl, ha⟩ := hbt.ef_wit hef1
          exact ⟨j, hj, hl, by rw [haf1_other j (by omega) hnsk]; exact ha⟩
        · exact ⟨skip.val, hsk', hgt255, by rw [haf1_i]; exact hbf2⟩
      have hlong_s : (win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255)) →
          ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val := by
        rintro (hes1 | ⟨hbs2, hgt255⟩)
        · obtain ⟨j, _, hj, _, hnsk, hl, ha⟩ := hbt.es_wit hes1
          exact ⟨j, hj, hl, by rw [has1_other j (by omega) hnsk]; exact ha⟩
        · exact ⟨skip.val, hsk', hgt255, by rw [has1_i]; exact hbs2⟩
      dsimp only [oe] at hov
      have htg_eq : targetGain = (win.f.val + win.s.val) + (chunkRem oe.len.val + 2) +
          (if win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255) then rf2.val else rf2.val - 2) +
          (if win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255) then rs2.val else rs2.val - 2) := by
        simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, ← hov, hrf2v', hrs2v', hrfv', hrsv']; rfl
      have hbound : totalSaving options af1 as1 options.val.length +
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
           then rf2.val else rf2.val - 2) +
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
           then rs2.val else rs2.val - 2) ≥ targetGain := by
        rw [hsav1, htg_eq]
        have h1 : (if win.ef.val = 1 ∨ (bf.val ≥ 2 ∧ oe.len.val > 255) then rf2.val else rf2.val - 2) ≤
            (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af1.val.getD j 0#u8).val
             then rf2.val else rf2.val - 2) := by
          split
          · rename_i hc; simp only [hlong_f hc, ↓reduceIte]; omega
          · split <;> omega
        have h2 : (if win.es.val = 1 ∨ (bs.val ≥ 2 ∧ oe.len.val > 255) then rs2.val else rs2.val - 2) ≤
            (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as1.val.getD j 0#u8).val
             then rs2.val else rs2.val - 2) := by
          split
          · rename_i hc; simp only [hlong_s hc, ↓reduceIte]; omega
          · split <;> omega
        omega
      have hinv1 : ExpandInv options af1 as1 rf2.val rs2.val f_cap.val s_cap.val 0 := by
        refine ⟨fun j hj => ?_, hsum_f1, hsum_s1, fun _ j hj => by omega, fun _ j hj => by omega⟩
        by_cases hji : j = skip.val
        · subst hji
          dsimp only [oe] at hne52
          simp only [hne52, Nat.not_lt_zero, ↓reduceIte, haf1_i, has1_i]
          exact Or.inr ⟨hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2.2, hbd.2.2.2.2.1⟩
        · rw [haf1_other j (by omega) hji, has1_other j (by omega) hji]
          exact hinv_base.items j hj
      dsimp only
      simp only [lift, bind_ok]
      change ∃ af' as_',
        (do
          let (alloc_f1, alloc_s1, rem_f1, rem_s1) ← (do
            let a ← Array.update af skip (UScalar.cast .U8 bf)
            let a1 ← Array.update as_ skip (UScalar.cast .U8 bs)
            let rem_f2 ← rem_f - bf
            let rem_s2 ← rem_s - bs
            ok (a, a1, rem_f2, rem_s2))
          let (rem_f2, rem_s2, alloc_f2, alloc_s2) ← dhcp.expand_long options rem_f1 rem_s1 alloc_f1 alloc_s1
          dhcp.greedy_fill options rem_f2 rem_s2 alloc_f2 alloc_s2) = ok (af', as_') ∧ _
      rw [haf1, bind_ok, has1, bind_ok, hrf2, bind_ok, hrs2, bind_ok, bind_ok₄]
      exact hcont af1 as1 rf2 rs2 hinv1 hbound
  · have hsk' : ¬ (skip.val < options.val.length) := hsk
    simp only [hsk, ↓reduceIte]
    have htg_eq : targetGain = (win.f.val + win.s.val) +
        (if win.ef.val = 1 then rem_f.val else rem_f.val - 2) +
        (if win.es.val = 1 then rem_s.val else rem_s.val - 2) := by
      simp only [targetGain, hsk', ↓reduceDIte, stateTotalGain, hrfv', hrsv']
    have hbound : totalSaving options af as_ options.val.length +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
         then rem_f.val else rem_f.val - 2) +
        (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val
         then rem_s.val else rem_s.val - 2) ≥ targetGain := by
      rw [hsav0, htg_eq]
      have h1 : (if win.ef.val = 1 then rem_f.val else rem_f.val - 2) ≤
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
           then rem_f.val else rem_f.val - 2) := by
        split
        · rename_i hc
          obtain ⟨j, _, hj, _, _, hl, ha⟩ := hbt.ef_wit hc
          have hex : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val :=
            ⟨j, hj, hl, ha⟩
          simp only [hex, ↓reduceIte]; omega
        · split <;> omega
      have h2 : (if win.es.val = 1 then rem_s.val else rem_s.val - 2) ≤
          (if ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val
           then rem_s.val else rem_s.val - 2) := by
        split
        · rename_i hc
          obtain ⟨j, _, hj, _, _, hl, ha⟩ := hbt.es_wit hc
          have hex : ∃ (j : Nat) (hj : j < options.val.length), (options.val[j]'hj).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val :=
            ⟨j, hj, hl, ha⟩
          simp only [hex, ↓reduceIte]; omega
        · split <;> omega
      omega
    rw [bind_ok₄]
    exact hcont af as_ rem_f rem_s hinv_base hbound

theorem try_pack_with_skip_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap need : Usize) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hskip_ok : ∀ (h : skip.val < options.val.length),
      (options.val[skip.val]'h).code ≠ 52#u8) :
    ∃ b af' as_',
      dhcp.try_pack_with_skip options skip f_cap s_cap need af as_ = ok (b, af', as_') ∧
      (b = true →
        (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
        (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
        ((allocatedCosts options af' as_' 0).1 = 0 ∨
          (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length)) ∧
      (b = false →
        ∀ ef es f s,
          DpReach options skip.val f_cap.val s_cap.val options.val.length ef es f s →
          stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
            (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none) < need.val) := by
  unfold dhcp.try_pack_with_skip
  set dp0 := Array.repeat 32768#usize 255#u8
  set next0 := Array.repeat 32768#usize 255#u8
  obtain ⟨dp1, next1, hdp1, hm1⟩ := dp_prefix_spec options skip (Slice.len options) f_cap s_cap dp0 next0 (le_refl _) hf_cap hs_cap
  dsimp only
  rw [hdp1, bind_ok₂]
  have hsplit_ok : ∃ sl : Option Usize,
      (if skip < Slice.len options then do
        let oe ← Slice.index_usize options skip
        ok (some oe.len)
      else ok none) = ok sl ∧
      sl.map UScalar.val =
        (if h : skip.val < options.val.length then some (options.val[skip.val]'h).len.val else none) := by
    by_cases hsk : skip < Slice.len options
    · have hsk' : skip.val < options.val.length := hsk
      exact ⟨some (options.val[skip.val]'hsk').len, by simp [hsk, slice_idx options skip hsk'], by simp [hsk']⟩
    · have hsk' : ¬ (skip.val < options.val.length) := hsk
      exact ⟨none, by simp [hsk], by simp [hsk']⟩
  obtain ⟨sl, hsl, hsl_map⟩ := hsplit_ok
  rw [hsl, bind_ok]
  obtain ⟨ow, how, how_spec⟩ := find_win_spec dp1 _ hm1 f_cap s_cap need sl hf_cap hs_cap
  rw [how, bind_ok]
  cases ow with
  | none =>
    refine ⟨false, af, as_, rfl, (fun h => by cases h), ?_⟩
    intro _ ef es f s hreach
    have hbnd := dpReach_bounds options skip.val f_cap.val s_cap.val options.val.length ef es f s hreach
    have hlt := how_spec ef es f s hbnd.1 hbnd.2.1 hbnd.2.2.1 hbnd.2.2.2 hreach
    rwa [hsl_map] at hlt
  | some cur =>
    obtain ⟨hef, hes, hwf, hws, hreach, hcurg, hgain⟩ := how_spec
    rw [hsl_map] at hgain
    obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice af) 0#u8
    obtain ⟨s3, hs3, hs3v⟩ := slice_fill_ok (Array.to_slice as_) 0#u8
    have hsl1 : s1.val.length = (256#usize).val := by
      rw [hs1v, List.length_replicate, Array.val_to_slice, af.property]
    have hsl3 : s3.val.length = (256#usize).val := by
      rw [hs3v, List.length_replicate, Array.val_to_slice, as_.property]
    dsimp only
    rw [Array.to_slice_mut, lift, bind_ok₂, hs1, bind_ok, Array.to_slice_mut, lift, bind_ok₂, hs3, bind_ok]
    set af1 := Array.from_slice af s1
    set as1 := Array.from_slice as_ s3
    have haf1v : af1.val = List.replicate 256 0#u8 := by
      rw [Array.from_slice_val af s1 hsl1, hs1v, Array.val_to_slice, af.property]; rfl
    have has1v : as1.val = List.replicate 256 0#u8 := by
      rw [Array.from_slice_val as_ s3 hsl3, hs3v, Array.val_to_slice, as_.property]; rfl
    have hzero : ∀ j < options.val.length, af1.val.getD j 0#u8 = 0#u8 ∧ as1.val.getD j 0#u8 = 0#u8 := by
      intro j hj
      constructor
      · rw [haf1v, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      · rw [has1v, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
    obtain ⟨af2, as2, hbt_r, -, hbt⟩ := try_pack_with_skip_loop_spec options skip f_cap s_cap hn hf_cap hs_cap
      options.val.length (Slice.len options) af1 as1 dp1 next1 cur rfl (le_refl _) hzero hreach hcurg
    rw [hbt_r, bind_ok₂]
    obtain ⟨af3, as3, hfin, hfc3, hsc3, hor3⟩ := finish_alloc_spec options skip f_cap s_cap cur af2 as2
      hn hf_cap hs_cap hbt hwf hws hskip_ok
    rw [hfin, bind_ok₂]
    refine ⟨true, af3, as3, rfl, fun _ => ?_, fun h => by cases h⟩
    refine ⟨hfc3, hsc3, ?_⟩
    rcases hor3 with h0 | hge
    · exact Or.inl h0
    · right
      have hrel := (allocatedCosts_rel options af3 as3).1
      omega

private theorem pack_overload_loop_spec (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hf2 : 2 ≤ f_cap.val) (hs2 : 2 ≤ s_cap.val) :
    ∀ rem (k : Usize) (af as_ : Array U8 256#usize),
      options.val.length - k.val = rem → k.val ≤ options.val.length →
      ∃ b af' as_',
        dhcp.pack_overload_loop options f_cap s_cap need af as_ (Slice.len options) k = ok (b, af', as_') ∧
        (b = true →
          (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
          (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
          ((allocatedCosts options af' as_' 0).1 = 0 ∨
            (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length)) ∧
        (b = false →
          ∀ j (_hj : k.val ≤ j) (hjo : j < options.val.length),
            (options.val[j]'hjo).code ≠ 52#u8 →
            chunkRem (options.val[j]'hjo).len.val ≤ f_cap.val + s_cap.val - 4 →
            ∀ ef es f s,
              DpReach options j f_cap.val s_cap.val options.val.length ef es f s →
              stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
                (some (options.val[j]'hjo).len.val) < need.val) := by
  intro rem
  induction rem with
  | zero =>
    intro k af as_ hrem hk
    rw [dhcp.pack_overload_loop]
    have hnot : ¬ (k < Slice.len options) := by change ¬ (k.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨false, af, as_, rfl, (fun h => by cases h), fun _ j hj hjo => by omega⟩
  | succ rem ih =>
    intro k af as_ hrem hk
    have hlt : k.val < options.val.length := by omega
    have hlt_u : k < Slice.len options := hlt
    rw [dhcp.pack_overload_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options k hlt, bind_ok]
    set oe := options.val[k.val]'hlt
    obtain ⟨cr, hcr, hcrv⟩ := chunk_rem_spec oe.len
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := f_cap) (y := s_cap) (by scalar_tac))
    have hi1v' : i1.val = f_cap.val + s_cap.val := by simpa using hi1v
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i1) (y := 4#usize) (by scalar_tac))
    have hi2v' : i2.val = f_cap.val + s_cap.val - 4 := by simpa [hi1v'] using hi2v.1
    obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
    rw [hcr, bind_ok, hi1, bind_ok, hi2, bind_ok]
    by_cases hcond : (oe.code != 52#u8) && (cr <= i2)
    · have hcond' : oe.code ≠ 52#u8 ∧ chunkRem oe.len.val ≤ f_cap.val + s_cap.val - 4 := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
        exact ⟨hcond.1, by have : cr.val ≤ i2.val := hcond.2; omega⟩
      simp only [hcond, ↓reduceIte]
      obtain ⟨b, af1, as1, htry, htrue, hfalse⟩ :=
        try_pack_with_skip_spec options k f_cap s_cap need af as_ hn hf_cap hs_cap (fun _ => hcond'.1)
      rw [htry, bind_ok₃]
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact ⟨true, af1, as1, rfl, htrue, fun h => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
        obtain ⟨b', af', as_', hrec, htrue', hfalse'⟩ := ih k1 af1 as1 (by omega) (by omega)
        refine ⟨b', af', as_', hrec, htrue', fun hbf j hj hjo hc hle ef es f s hr => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk
          have := hfalse rfl ef es f s hr
          simpa [hlt] using this
        · exact hfalse' hbf j (by omega) hjo hc hle ef es f s hr
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
      have hnot' : oe.code = 52#u8 ∨ f_cap.val + s_cap.val - 4 < chunkRem oe.len.val := by
        by_contra h; push Not at h
        apply hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨h.1, by change cr.val ≤ i2.val; omega⟩
      obtain ⟨b', af', as_', hrec, htrue', hfalse'⟩ := ih k1 af as_ (by omega) (by omega)
      refine ⟨b', af', as_', hrec, htrue', fun hbf j hj hjo hc hle ef es f s hr => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk
        dsimp only [oe] at hnot'
        rcases hnot' with h52 | hgt
        · exact absurd h52 hc
        · omega
      · exact hfalse' hbf j (by omega) hjo hc hle ef es f s hr

/-- Full completeness theorem for `dhcp.pack_overload`: if either the no-split DP or
any single-split DP has a reachable state achieving total gain `≥ need`, then
`dhcp.pack_overload` succeeds and produces an allocation fitting within `(f_cap, s_cap)`
and reducing the options-area cost by at least `need` (or to `0`). -/
theorem pack_overload_complete (options : Slice dhcp.OptionEntry)
    (f_cap s_cap need : Usize) (af as_ : Array U8 256#usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hwit :
      (∃ ef es f s,
        DpReach options options.val.length f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) none) ∨
      (2 ≤ f_cap.val ∧ 2 ≤ s_cap.val ∧
       ∃ (k : Nat) (hk : k < options.val.length) (ef es f s : Nat),
        (options.val[k]'hk).code ≠ 52#u8 ∧
        chunkRem (options.val[k]'hk).len.val ≤ f_cap.val + s_cap.val - 4 ∧
        DpReach options k f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s)
          (some (options.val[k]'hk).len.val))) :
    ∃ af' as_',
      dhcp.pack_overload options f_cap s_cap need af as_ = ok (true, af', as_') ∧
      (allocatedCosts options af' as_' 0).2.1 ≤ f_cap.val ∧
      (allocatedCosts options af' as_' 0).2.2 ≤ s_cap.val ∧
      ((allocatedCosts options af' as_' 0).1 = 0 ∨
        (allocatedCosts options af' as_' 0).1 + need.val ≤ baseOptCost options options.val.length) := by
  unfold dhcp.pack_overload
  obtain ⟨b1, af1, as1, htry1, htrue1, hfalse1⟩ :=
    try_pack_with_skip_spec options (Slice.len options) f_cap s_cap need af as_ hn hf_cap hs_cap
      (fun h => by simp at h)
  dsimp only
  rw [htry1, bind_ok₃]
  cases b1 with
  | true =>
    simp only [↓reduceIte]
    exact ⟨af1, as1, rfl, htrue1 rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot_nosplit : ¬ ∃ ef es f s,
        DpReach options options.val.length f_cap.val s_cap.val options.val.length ef es f s ∧
        need.val ≤ stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) none := by
      rintro ⟨ef, es, f, s, hr, hge⟩
      have hlt := hfalse1 rfl ef es f s hr
      simp at hlt; omega
    rcases hwit with hns | ⟨hf2, hs2, k, hk, ef, es, f, s, hc, hle, hr, hge⟩
    · exact absurd hns hnot_nosplit
    · have hnot_small : ((f_cap < 2#usize) || (s_cap < 2#usize)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
        rcases ht with h1 | h2
        · have : f_cap.val < 2 := h1; omega
        · have : s_cap.val < 2 := h2; omega
      simp only [hnot_small, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, af2, as2, hloop, htrue2, hfalse2⟩ :=
        pack_overload_loop_spec options f_cap s_cap need hn hf_cap hs_cap hf2 hs2
          options.val.length 0#usize af1 as1 (by simp) (by simp)
      cases b2 with
      | true => exact ⟨af2, as2, hloop, htrue2 rfl⟩
      | false =>
        exfalso
        have hlt := hfalse2 rfl k (by simp) hk hc hle ef es f s hr
        omega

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
      have ⟨hfle, hsle⟩ := DhcpEncodeInternal.find_win_bounds dp1 f_cap s_cap need split_len cur hfw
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
      obtain ⟨af2, as2, hloop, ht⟩ := DhcpEncodeInternal.bind_eq_ok₂ ht
      have hloop_z := DhcpEncodeInternal.try_pack_loop_zero_cap options skip f_cap s_cap (Slice.len options).val
        af_z as_z af2 as2 dp1 next1 cur (Slice.len options) rfl hloop
      obtain ⟨af3, as3, hfin, ht⟩ := DhcpEncodeInternal.bind_eq_ok₂ ht
      rw [Result.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨-, rfl, rfl⟩ := ht
      unfold dhcp.finish_alloc at hfin
      obtain ⟨rf, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := cur.f) hfle)
      obtain ⟨rs, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := cur.s) hsle)
      have hrfv' : rf.val = f_cap.val - cur.f.val := by have h1 := hrfv.1; change rf.val = f_cap.val - cur.f.val at h1; exact h1
      have hrsv' : rs.val = s_cap.val - cur.s.val := by have h1 := hrsv.1; change rs.val = s_cap.val - cur.s.val at h1; exact h1
      rw [hrf, bind_ok, hrs, bind_ok] at hfin
      obtain ⟨af2', as2', rf1, rs1, hsp_ev, hfin⟩ := DhcpEncodeInternal.bind_eq_ok₄ hfin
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
            have ⟨hbfle, hbsle⟩ := DhcpEncodeInternal.split_item_alloc_bounds oe.len rf rs _ _ bf bs hsi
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
      obtain ⟨rf2, rs2, af_e, as_e, hexp, hfin⟩ := DhcpEncodeInternal.bind_eq_ok₄ hfin
      have hexp_z := DhcpEncodeInternal.expand_long_zero_cap options options.val.length rf1 rs1 rf2 rs2 af2' as2' af_e as_e 0#usize
        (by simp) (by simp) hexp
      have hgr_z := DhcpEncodeInternal.greedy_fill_zero_cap options options.val.length rf2 rs2 af_e as_e af1 as1 0#usize
        (by simp) (by simp) hfin
      refine ⟨fun hfz => ?_, fun hsz => ?_⟩
      · obtain ⟨hrf1, haf0⟩ := hsp_fs.1 hfz
        obtain ⟨hrf2, rfl⟩ := hexp_z.1 hrf1
        rw [hgr_z.1 (by omega)]; exact haf0
      · obtain ⟨hrs1, has0⟩ := hsp_fs.2 hsz
        obtain ⟨hrs2, rfl⟩ := hexp_z.2 hrs1
        rw [hgr_z.2 (by omega)]; exact has0
  unfold dhcp.pack_overload at h
  obtain ⟨b, af1, as1, h1, h⟩ := DhcpEncodeInternal.bind_eq_ok₃ h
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

end DhcpEncode
