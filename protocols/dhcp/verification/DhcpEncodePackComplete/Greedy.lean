import DhcpEncodePackComplete.Expand

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodePackCompleteInternal

/-! ### `greedy_fill` specification -/

/-- State invariant preserved by `greedy_fill_loop` up to index `i`. -/
structure GreedyInv (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap i : Nat) : Prop where
  sum_f : sumPrefix af options.val.length + rem_f = f_cap
  sum_s : sumPrefix as_ options.val.length + rem_s = s_cap
  rem_zero_f : rem_f > 0 → ∀ j (_hj : i ≤ j) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val fj sj > 0 → fj = 0
  rem_zero_s : rem_s > 0 → ∀ j (_hj : i ≤ j) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val fj sj > 0 → sj = 0
  leftover_tight : ∀ j (_hj : j < i) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    oe.code ≠ 52#u8 →
      allocOptCost oe.len.val (af.val.getD j 0#u8).val (as_.val.getD j 0#u8).val > 0 →
      rem_f ≤ 2 ∧ rem_s ≤ 2


namespace DhcpEncodePackCompleteInternal
theorem greedyInv_of_expandInv (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (rem_f rem_s f_cap s_cap : Nat)
    (hinv : ExpandInv options af as_ rem_f rem_s f_cap s_cap options.val.length) :
    GreedyInv options af as_ rem_f rem_s f_cap s_cap 0 := by
  refine ⟨hinv.sum_f, hinv.sum_s, ?_, ?_, fun j hj => by omega⟩
  · dsimp only; intro hrf j _ hjo h52 hpos
    by_cases hgt : (options.val[j]'hjo).len.val > 255
    · exact hinv.no_long_f hrf j hjo hjo hgt
    · have hitem := hinv.items j hjo
      simp only [h52, hjo, ↓reduceIte] at hitem
      rcases hitem with h0 | ⟨_, _, h2, hge⟩
      · exact h0.1
      · exfalso
        have hcr : chunkRem (options.val[j]'hjo).len.val = (options.val[j]'hjo).len.val := by
          unfold chunkRem; split <;> omega
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        split at hpos <;> omega
  · dsimp only; intro hrs j _ hjo h52 hpos
    by_cases hgt : (options.val[j]'hjo).len.val > 255
    · exact hinv.no_long_s hrs j hjo hjo hgt
    · have hitem := hinv.items j hjo
      simp only [h52, hjo, ↓reduceIte] at hitem
      rcases hitem with h0 | ⟨_, _, h2, hge⟩
      · exact h0.2
      · exfalso
        have hcr : chunkRem (options.val[j]'hjo).len.val = (options.val[j]'hjo).len.val := by
          unfold chunkRem; split <;> omega
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        split at hpos <;> omega


end DhcpEncodePackCompleteInternal
private theorem greedy_file_step (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap ≤ 127)
    (rem_f rem_s : Usize) (af as_ : Array U8 256#usize) (i : Usize)
    (hlt : i.val < options.val.length)
    (hinv : GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val)
    (hne52 : (options.val[i.val]'hlt).code ≠ 52#u8)
    (used rem_l : Usize)
    (husedv' : used.val = ((af.val.getD i.val 0#u8).val - 2) + ((as_.val.getD i.val 0#u8).val - 2))
    (hremlv : rem_l.val = (options.val[i.val]'hlt).len.val - used.val) :
    let oe := options.val[i.val]'hlt
    let fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
    let si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
    let af_u : Usize := UScalar.cast .Usize fi8
    let as_u : Usize := UScalar.cast .Usize si8
    ∃ (rem_f2 : Usize) (af2 : Array U8 256#usize) (rem_l1 : Usize) (me1 : Bool),
      (if ((af_u = 0#usize) && (rem_f >= 2#usize)) && (((rem_l > 0#usize) &&
        (rem_f >= 3#usize)) || ((oe.len = 0#usize) && (¬ ((oe.len =
        0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))))))
      then do
        let i6 ← rem_f - 2#usize
        if rem_l <= i6 then do
          let i7 ← rem_l + 2#usize
          let a ← Array.update af i (UScalar.cast .U8 i7)
          let rem_f3 ← rem_f - i7
          let b ← if oe.len = 0#usize then ok true
            else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
          ok (rem_f3, a, 0#usize, b)
        else do
          let a ← Array.update af i (UScalar.cast .U8 rem_f)
          let rem_l2 ← rem_l - i6
          ok (0#usize, a, rem_l2, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
      else
        ok (rem_f, af, rem_l, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))) =
        ok (rem_f2, af2, rem_l1, me1) ∧
      rem_f2.val ≤ rem_f.val ∧
      fi8.val ≤ (af2.val.getD i.val 0#u8).val ∧
      sumPrefix af2 options.val.length + rem_f2.val = f_cap ∧
      (∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8) ∧
      rem_l1.val = oe.len.val - ((af2.val.getD i.val 0#u8).val - 2) - (si8.val - 2) ∧
      (oe.len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ si8.val))) ∧
      (allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val > 0 → rem_f2.val ≤ 2) ∧
      totalSaving options af2 as_ options.val.length + (rem_f2.val - 2) ≥
        totalSaving options af as_ options.val.length + (rem_f.val - 2) := by
  dsimp only
  set oe := options.val[i.val]'hlt
  set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
  set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
  have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
  have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
  set af_u : Usize := UScalar.cast .Usize fi8
  set as_u : Usize := UScalar.cast .Usize si8
  have hafuv : af_u.val = fi8.val := cast_usize_of_u8_val fi8
  have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
  have hsum_f := hinv.sum_f
  rw [← hfi8_eq, ← hsi8_eq] at husedv'
  split
  · rename_i hfc
    have hfc' : fi8.val = 0 ∧ 2 ≤ rem_f.val ∧
        ((0 < rem_l.val ∧ 3 ≤ rem_f.val) ∨ (oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2)) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfc
      have hfi0 : fi8.val = 0 := by
        have h1 := (usize_eq_iff _ _).mp hfc.1.1; simp [hafuv] at h1; exact h1
      refine ⟨hfi0, hfc.1.2, ?_⟩
      rcases hfc.2 with h1 | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1.1, h1.2⟩
      · have h0v : oe.len.val = 0 := by have := (usize_eq_iff _ _).mp h0; simpa using this
        refine Or.inr ⟨h0v, by omega, ?_⟩
        by_contra hge
        exact hnot ⟨h0, Or.inr (by change 2 ≤ as_u.val; omega)⟩
    obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := 2#usize) (by scalar_tac))
    have hi6v' : i6.val = rem_f.val - 2 := by simpa using hi6v.1
    rw [hi6, bind_ok]
    by_cases hle : rem_l <= i6
    · have hle' : rem_l.val ≤ rem_f.val - 2 := by have : rem_l.val ≤ i6.val := hle; omega
      simp only [hle, ↓reduceIte]
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec (x := rem_l) (y := 2#usize) (by scalar_tac))
      have hi7v' : i7.val = rem_l.val + 2 := by simpa using hi7v
      have hi8v : (UScalar.cast .U8 i7).val = rem_l.val + 2 := by
        rw [cast_u8_of_usize_val i7 (by omega), hi7v']
      obtain ⟨af2, haf2, haf2v⟩ := array_update_ok af i (UScalar.cast .U8 i7) (by simp; omega)
      obtain ⟨rf3, hrf3, hrf3v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := i7) (by scalar_tac))
      have hrf3v' : rf3.val = rem_f.val - (rem_l.val + 2) := by simpa [hi7v'] using hrf3v.1
      have haf2_i : (af2.val.getD i.val 0#u8).val = rem_l.val + 2 := by
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega)]
        simp [haf2v, hi8v]
      have haf2_other : ∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix af2 options.val.length + rf3.val = f_cap := by
        have := sumPrefix_update_lt af af2 i (UScalar.cast .U8 i7) options.val.length hlt hn haf2v
        rw [← hfi8_eq] at this; omega
      have hdt := totalSaving_update_at options af as_ af2 as_ i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨haf2_other j (by omega) hne, rfl⟩)
      rw [← hfi8_eq, ← hsi8_eq, haf2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (rem_l.val + 2) si8.val ≥
          itemSaving oe.len.val fi8.val si8.val + (rem_l.val + 2) := by
        rw [hfc'.1]
        rcases hfc'.2.2 with ⟨hpos, _⟩ | ⟨h0, _, hsi2⟩
        · have hreml_eq : rem_l.val = oe.len.val - (si8.val - 2) := by omega
          rw [hreml_eq]
          exact itemSaving_greedy_file_full (rf := rem_f.val) (by omega) (by omega)
        · have hr0 : rem_l.val = 0 := by omega
          rw [h0, hr0]; simp only [Nat.zero_add]
          have := itemSaving_greedy_file_empty hsi2; omega
      have hcost0 : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val = 0 := by
        rw [haf2_i]; unfold allocOptCost allocSplit; dsimp only
        split
        · omega
        · rfl
      have hb_ok : ∃ me1 : Bool,
          (if oe.len = 0#usize then ok true
           else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))) = ok me1 ∧
          (oe.len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ si8.val))) := by
        by_cases h0 : oe.len = 0#usize
        · exact ⟨true, by simp [h0], fun _ => by rw [haf2_i]; simp⟩
        · have h0' : oe.len.val ≠ 0 := fun h => h0 ((usize_eq_iff _ _).mpr (by simpa using h))
          exact ⟨((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))), by simp [h0], fun h => absurd h h0'⟩
      obtain ⟨me1, hme1, hme1_iff⟩ := hb_ok
      rw [hi7, bind_ok, haf2, bind_ok, hrf3, bind_ok, hme1, bind_ok]
      dsimp only [oe] at hsav_ge
      refine ⟨rf3, af2, 0#usize, me1, rfl, by omega, by omega, hsum2, haf2_other, by rw [haf2_i]; simp; omega,
        hme1_iff, fun hpos => by omega, by omega⟩
    · have hgt' : rem_f.val - 2 < rem_l.val := by have : ¬ (rem_l.val ≤ i6.val) := hle; omega
      have hrf3 : 3 ≤ rem_f.val := by
        rcases hfc'.2.2 with ⟨_, h3⟩ | ⟨h0, _, _⟩
        · exact h3
        · omega
      simp only [hle, ↓reduceIte]
      have hi7v : (UScalar.cast .U8 rem_f).val = rem_f.val := cast_u8_of_usize_val rem_f (by omega)
      obtain ⟨af2, haf2, haf2v⟩ := array_update_ok af i (UScalar.cast .U8 rem_f) (by simp; omega)
      obtain ⟨rl2, hrl2, hrl2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_l) (y := i6) (by scalar_tac))
      have hrl2v' : rl2.val = rem_l.val - (rem_f.val - 2) := by simpa [hi6v'] using hrl2v.1
      have haf2_i : (af2.val.getD i.val 0#u8).val = rem_f.val := by
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega)]
        simp [haf2v, hi7v]
      have haf2_other : ∀ j < 256, j ≠ i.val → af2.val.getD j 0#u8 = af.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [af2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        simp only [haf2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix af2 options.val.length + 0 = f_cap := by
        have := sumPrefix_update_lt af af2 i (UScalar.cast .U8 rem_f) options.val.length hlt hn haf2v
        rw [← hfi8_eq] at this; omega
      have hdt := totalSaving_update_at options af as_ af2 as_ i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨haf2_other j (by omega) hne, rfl⟩)
      rw [← hfi8_eq, ← hsi8_eq, haf2_i] at hdt
      have hsav_ge : itemSaving oe.len.val rem_f.val si8.val ≥
          itemSaving oe.len.val fi8.val si8.val + (rem_f.val - 2) := by
        rw [hfc'.1]
        exact itemSaving_greedy_file_part hrf3 (by omega)
      dsimp only [oe] at hsav_ge
      rw [haf2, bind_ok, hrl2, bind_ok]
      refine ⟨0#usize, af2, rl2, _, rfl, by simp, by omega, by simpa using hsum2, haf2_other,
        by rw [haf2_i, hrl2v']; omega, fun h0 => by omega, fun _ => by simp, by simp; omega⟩
  · rename_i hfc_not
    refine ⟨rem_f, af, rem_l, _, rfl, le_refl _, by rw [← hfi8_eq], hsum_f, fun _ _ _ => rfl,
      by rw [← hfi8_eq]; omega, ?_, ?_, le_refl _⟩
    · intro h0
      have h0' : oe.len = 0#usize := (usize_eq_iff _ _).mpr h0
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0', true_and, ← hfi8_eq]
      constructor
      · rintro (h | h)
        · exact Or.inl (by change 2 ≤ af_u.val at h; omega)
        · exact Or.inr (by change 2 ≤ as_u.val at h; omega)
      · rintro (h | h)
        · exact Or.inl (by change 2 ≤ af_u.val; omega)
        · exact Or.inr (by change 2 ≤ as_u.val; omega)
    · intro hpos
      by_contra hgt2
      have hrf3 : 3 ≤ rem_f.val := by omega
      have hfi0 : fi8.val = 0 := by
        dsimp only [oe] at hpos
        rw [hfi8_eq]; exact hinv.rem_zero_f (by omega) i.val (le_refl _) hlt hne52 (by rwa [← hsi8_eq])
      apply hfc_not
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨(usize_eq_iff _ _).mpr (by simpa [hafuv] using hfi0), by change 2 ≤ rem_f.val; omega⟩, ?_⟩
      by_cases hreml : 0 < rem_l.val
      · exact Or.inl ⟨hreml, by change 3 ≤ rem_f.val; omega⟩
      · right
        rw [← hfi8_eq] at hpos
        unfold allocOptCost allocSplit at hpos; dsimp only at hpos
        have hcond : oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2 := by
          split at hpos
          · rename_i hor; rcases hor with h1 | h2
            · omega
            · exact h2
          · omega
        refine ⟨(usize_eq_iff _ _).mpr hcond.1, ?_⟩
        intro ht
        rcases ht.2 with h1 | h2
        · have : 2 ≤ af_u.val := h1; omega
        · have : 2 ≤ as_u.val := h2; omega

private theorem greedy_sname_step (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hs_cap : s_cap ≤ 63)
    (rem_f rem_s rem_f2 rem_l1 : Usize) (af af2 as_ : Array U8 256#usize) (i : Usize)
    (me1 : Bool) (hlt : i.val < options.val.length)
    (hinv : GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val)
    (hne52 : (options.val[i.val]'hlt).code ≠ 52#u8)
    (hfi_mono : (af.val.getD i.val 0#u8).val ≤ (af2.val.getD i.val 0#u8).val)
    (hreml1 : rem_l1.val = (options.val[i.val]'hlt).len.val - ((af2.val.getD i.val 0#u8).val - 2) - ((as_.val.getD i.val 0#u8).val - 2))
    (hme1_iff : (options.val[i.val]'hlt).len.val = 0 → (me1 = true ↔ (2 ≤ (af2.val.getD i.val 0#u8).val ∨ 2 ≤ (as_.val.getD i.val 0#u8).val)))
    (htight_f : allocOptCost (options.val[i.val]'hlt).len.val (af2.val.getD i.val 0#u8).val (as_.val.getD i.val 0#u8).val > 0 → rem_f2.val ≤ 2) :
    let oe := options.val[i.val]'hlt
    let si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
    let as_u : Usize := UScalar.cast .Usize si8
    ∃ (rem_s2 : Usize) (as2 : Array U8 256#usize),
      (if ((as_u = 0#usize) && (rem_s >= 2#usize)) && (((rem_l1 > 0#usize) &&
        (rem_s >= 3#usize)) || ((oe.len = 0#usize) && (¬ me1)))
      then do
        let i7 ← rem_s - 2#usize
        if rem_l1 <= i7 then do
          let i8 ← rem_l1 + 2#usize
          let a1 ← Array.update as_ i (UScalar.cast .U8 i8)
          let rem_s2 ← rem_s - i8
          ok (rem_s2, a1)
        else do
          let a1 ← Array.update as_ i (UScalar.cast .U8 rem_s)
          ok (0#usize, a1)
      else ok (rem_s, as_)) = ok (rem_s2, as2) ∧
      rem_s2.val ≤ rem_s.val ∧
      sumPrefix as2 options.val.length + rem_s2.val = s_cap ∧
      (∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8) ∧
      (allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val (as2.val.getD i.val 0#u8).val > 0 →
        rem_f2.val ≤ 2 ∧ rem_s2.val ≤ 2) ∧
      totalSaving options af2 as2 options.val.length + (rem_s2.val - 2) ≥
        totalSaving options af2 as_ options.val.length + (rem_s.val - 2) := by
  dsimp only
  set oe := options.val[i.val]'hlt
  set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
  set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
  have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
  have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
    rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
  set as_u : Usize := UScalar.cast .Usize si8
  have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
  have hsum_s := hinv.sum_s
  rw [← hfi8_eq] at hfi_mono
  rw [← hsi8_eq] at hreml1 hme1_iff htight_f
  split
  · rename_i hsc
    have hsc' : si8.val = 0 ∧ 2 ≤ rem_s.val ∧
        ((0 < rem_l1.val ∧ 3 ≤ rem_s.val) ∨ (oe.len.val = 0 ∧ me1 = false)) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsc
      have hsi0 : si8.val = 0 := by
        have h1 := (usize_eq_iff _ _).mp hsc.1.1; simp [hasuv] at h1; exact h1
      refine ⟨hsi0, hsc.1.2, ?_⟩
      rcases hsc.2 with h1 | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1.1, h1.2⟩
      · have h0v : oe.len.val = 0 := by have := (usize_eq_iff _ _).mp h0; simpa using this
        exact Or.inr ⟨h0v, Bool.eq_false_iff.mpr hnot⟩
    obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := 2#usize) (by scalar_tac))
    have hi7v' : i7.val = rem_s.val - 2 := by simpa using hi7v.1
    rw [hi7, bind_ok]
    by_cases hle : rem_l1 <= i7
    · have hle' : rem_l1.val ≤ rem_s.val - 2 := by have : rem_l1.val ≤ i7.val := hle; omega
      simp only [hle, ↓reduceIte]
      obtain ⟨i8, hi8, hi8v⟩ := Library.ok_of_spec (Usize.add_spec (x := rem_l1) (y := 2#usize) (by scalar_tac))
      have hi8v' : i8.val = rem_l1.val + 2 := by simpa using hi8v
      have hi9v : (UScalar.cast .U8 i8).val = rem_l1.val + 2 := by
        rw [cast_u8_of_usize_val i8 (by omega), hi8v']
      obtain ⟨as2, has2, has2v⟩ := array_update_ok as_ i (UScalar.cast .U8 i8) (by simp; omega)
      obtain ⟨rs2, hrs2, hrs2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := i8) (by scalar_tac))
      have hrs2v' : rs2.val = rem_s.val - (rem_l1.val + 2) := by simpa [hi8v'] using hrs2v.1
      have has2_i : (as2.val.getD i.val 0#u8).val = rem_l1.val + 2 := by
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega)]
        simp [has2v, hi9v]
      have has2_other : ∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix as2 options.val.length + rs2.val = s_cap := by
        have := sumPrefix_update_lt as_ as2 i (UScalar.cast .U8 i8) options.val.length hlt hn has2v
        rw [← hsi8_eq] at this; omega
      have hdt := totalSaving_update_at options af2 as_ af2 as2 i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨rfl, has2_other j (by omega) hne⟩)
      rw [← hsi8_eq, has2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (af2.val.getD i.val 0#u8).val (rem_l1.val + 2) ≥
          itemSaving oe.len.val (af2.val.getD i.val 0#u8).val si8.val + (rem_l1.val + 2) := by
        rw [hsc'.1]
        rcases hsc'.2.2 with ⟨hpos, _⟩ | ⟨h0, hme_f⟩
        · have hreml1_eq : rem_l1.val = oe.len.val - ((af2.val.getD i.val 0#u8).val - 2) := by omega
          rw [hreml1_eq]
          exact itemSaving_greedy_sname_full (rs := rem_s.val) (by omega) (by omega)
        · have hfi2 : (af2.val.getD i.val 0#u8).val < 2 := by
            by_contra hge
            have := (hme1_iff h0).mpr (Or.inl (by omega))
            rw [hme_f] at this; cases this
          have hr0 : rem_l1.val = 0 := by omega
          rw [h0, hr0]; simp only [Nat.zero_add]
          have := itemSaving_greedy_sname_empty hfi2; omega
      have hcost0 : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val (as2.val.getD i.val 0#u8).val = 0 := by
        rw [has2_i]; unfold allocOptCost allocSplit; dsimp only
        split
        · omega
        · rfl
      dsimp only [oe] at hsav_ge
      rw [hi8, bind_ok, has2, bind_ok, hrs2, bind_ok]
      refine ⟨rs2, as2, rfl, by omega, hsum2, has2_other, fun hpos => by omega, by omega⟩
    · have hgt' : rem_s.val - 2 < rem_l1.val := by have : ¬ (rem_l1.val ≤ i7.val) := hle; omega
      have hrs3 : 3 ≤ rem_s.val := by
        rcases hsc'.2.2 with ⟨_, h3⟩ | ⟨h0, _⟩
        · exact h3
        · omega
      simp only [hle, ↓reduceIte]
      have hi8v : (UScalar.cast .U8 rem_s).val = rem_s.val := cast_u8_of_usize_val rem_s (by omega)
      obtain ⟨as2, has2, has2v⟩ := array_update_ok as_ i (UScalar.cast .U8 rem_s) (by simp; omega)
      have has2_i : (as2.val.getD i.val 0#u8).val = rem_s.val := by
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega)]
        simp [has2v, hi8v]
      have has2_other : ∀ j < 256, j ≠ i.val → as2.val.getD j 0#u8 = as_.val.getD j 0#u8 := by
        intro j hj hne
        rw [List.getD_eq_getElem _ _ (by rw [as2.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        simp only [has2v]; exact List.getElem_set_ne (Ne.symm hne) _
      have hsum2 : sumPrefix as2 options.val.length + 0 = s_cap := by
        have := sumPrefix_update_lt as_ as2 i (UScalar.cast .U8 rem_s) options.val.length hlt hn has2v
        rw [← hsi8_eq] at this; omega
      have hdt := totalSaving_update_at options af2 as_ af2 as2 i.val options.val.length hlt (le_refl _) hne52
        (fun j hj hne => ⟨rfl, has2_other j (by omega) hne⟩)
      rw [← hsi8_eq, has2_i] at hdt
      have hsav_ge : itemSaving oe.len.val (af2.val.getD i.val 0#u8).val rem_s.val ≥
          itemSaving oe.len.val (af2.val.getD i.val 0#u8).val si8.val + (rem_s.val - 2) := by
        rw [hsc'.1]
        exact itemSaving_greedy_sname_part hrs3 (by omega)
      have htight_f' : rem_f2.val ≤ 2 := by
        have hpos_pre : allocOptCost oe.len.val (af2.val.getD i.val 0#u8).val si8.val > 0 := by
          unfold allocOptCost allocSplit; dsimp only
          have : 0 < oe.len.val - min oe.len.val ((af2.val.getD i.val 0#u8).val - 2) -
              min (oe.len.val - min oe.len.val ((af2.val.getD i.val 0#u8).val - 2)) (si8.val - 2) := by omega
          simp only [this, true_or, ↓reduceIte]; unfold minTlvCost; split <;> omega
        exact htight_f hpos_pre
      dsimp only [oe] at hsav_ge
      rw [has2, bind_ok]
      refine ⟨0#usize, as2, rfl, by simp, by simpa using hsum2, has2_other,
        fun _ => ⟨htight_f', by simp⟩, by simp; omega⟩
  · rename_i hsc_not
    refine ⟨rem_s, as_, rfl, le_refl _, hsum_s, fun _ _ _ => rfl, ?_, le_refl _⟩
    intro hpos
    rw [← hsi8_eq] at hpos
    refine ⟨htight_f hpos, ?_⟩
    by_contra hgt2
    have hrs3 : 3 ≤ rem_s.val := by omega
    have hpos_orig : allocOptCost oe.len.val fi8.val si8.val > 0 := by
      unfold allocOptCost allocSplit at hpos ⊢; dsimp only at hpos ⊢
      split at hpos
      · rename_i hor
        have hor' : 0 < oe.len.val - min oe.len.val (fi8.val - 2) -
            min (oe.len.val - min oe.len.val (fi8.val - 2)) (si8.val - 2) ∨
            (oe.len.val = 0 ∧ fi8.val < 2 ∧ si8.val < 2) := by
          rcases hor with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr ⟨h2.1, by omega, h2.2.2⟩
        simp only [hor', ↓reduceIte]; unfold minTlvCost; split <;> omega
      · omega
    have hsi0 : si8.val = 0 := by
      dsimp only [oe] at hpos_orig
      rw [hsi8_eq]; exact hinv.rem_zero_s (by omega) i.val (le_refl _) hlt hne52 (by rwa [← hfi8_eq, ← hsi8_eq])
    apply hsc_not
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨(usize_eq_iff _ _).mpr (by simpa [hasuv] using hsi0), by change 2 ≤ rem_s.val; omega⟩, ?_⟩
    by_cases hrl1 : 0 < rem_l1.val
    · exact Or.inl ⟨hrl1, by change 3 ≤ rem_s.val; omega⟩
    · right
      unfold allocOptCost allocSplit at hpos; dsimp only at hpos
      have hcond : oe.len.val = 0 ∧ (af2.val.getD i.val 0#u8).val < 2 ∧ si8.val < 2 := by
        split at hpos
        · rename_i hor; rcases hor with h1 | h2
          · omega
          · exact h2
        · omega
      refine ⟨(usize_eq_iff _ _).mpr hcond.1, ?_⟩
      intro hme_t
      have := (hme1_iff hcond.1).mp hme_t
      omega


namespace DhcpEncodePackCompleteInternal
theorem greedy_fill_loop_spec (options : Slice dhcp.OptionEntry)
    (f_cap s_cap : Nat) (hn : options.val.length ≤ 256)
    (hf_cap : f_cap ≤ 127) (hs_cap : s_cap ≤ 63) :
    ∀ k (rem_f rem_s : Usize) (af as_ : Array U8 256#usize) (i : Usize),
      options.val.length - i.val = k → i.val ≤ options.val.length →
      GreedyInv options af as_ rem_f.val rem_s.val f_cap s_cap i.val →
      ∃ af' as_' rem_f' rem_s',
        dhcp.greedy_fill_loop options rem_f rem_s af as_ i = ok (af', as_') ∧
        GreedyInv options af' as_' rem_f' rem_s' f_cap s_cap options.val.length ∧
        totalSaving options af' as_' options.val.length + (rem_f' - 2) + (rem_s' - 2) ≥
          totalSaving options af as_ options.val.length + (rem_f.val - 2) + (rem_s.val - 2) := by
  intro k
  induction k with
  | zero =>
    intro rem_f rem_s af as_ i hk hi hinv
    rw [dhcp.greedy_fill_loop]
    have heq : i.val = options.val.length := by omega
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨af, as_, rem_f.val, rem_s.val, rfl, heq ▸ hinv, le_refl _⟩
  | succ k ih =>
    intro rem_f rem_s af as_ i hk hi hinv
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.greedy_fill_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    set oe := options.val[i.val]'hlt
    obtain ⟨i_next, hinext, hinextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hinextv' : i_next.val = i.val + 1 := by simpa using hinextv
    have hstep : ∃ rem_f1 rem_s1 af1 as1,
        (if oe.code != 52#u8 then do
          let i2 ← Array.index_usize af i
          let af_u ← lift (UScalar.cast .Usize i2)
          let i3 ← Array.index_usize as_ i
          let as_u ← lift (UScalar.cast .Usize i3)
          let i4 ← dhcp.area_cap af_u
          let i5 ← dhcp.area_cap as_u
          let used ← i4 + i5
          let rem_l ← lift (core.num.Usize.saturating_sub oe.len used)
          let (rem_f2, alloc_f2, rem_l1, moved_empty) ←
            if ((af_u = 0#usize) && (rem_f >= 2#usize)) && (((rem_l > 0#usize) &&
              (rem_f >= 3#usize)) || ((oe.len = 0#usize) && (¬ ((oe.len =
              0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize))))))
            then do
              let i6 ← rem_f - 2#usize
              if rem_l <= i6 then do
                let i7 ← rem_l + 2#usize
                let i8 ← lift (UScalar.cast .U8 i7)
                let a ← Array.update af i i8
                let rem_f3 ← rem_f - i7
                let b ← if oe.len = 0#usize then ok true
                  else ok ((oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
                ok (rem_f3, a, 0#usize, b)
              else do
                let i7 ← lift (UScalar.cast .U8 rem_f)
                let a ← Array.update af i i7
                let rem_l2 ← rem_l - i6
                ok (0#usize, a, rem_l2, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
            else
              ok (rem_f, af, rem_l, (oe.len = 0#usize) && ((af_u >= 2#usize) || (as_u >= 2#usize)))
          let (i6, a) ←
            if ((as_u = 0#usize) && (rem_s >= 2#usize)) && (((rem_l1 > 0#usize) &&
              (rem_s >= 3#usize)) || ((oe.len = 0#usize) && (¬ moved_empty)))
            then do
              let i7 ← rem_s - 2#usize
              if rem_l1 <= i7 then do
                let i8 ← rem_l1 + 2#usize
                let i9 ← lift (UScalar.cast .U8 i8)
                let a1 ← Array.update as_ i i9
                let rem_s2 ← rem_s - i8
                ok (rem_s2, a1)
              else do
                let i8 ← lift (UScalar.cast .U8 rem_s)
                let a1 ← Array.update as_ i i8
                ok (0#usize, a1)
            else ok (rem_s, as_)
          ok (rem_f2, i6, alloc_f2, a)
        else ok (rem_f, rem_s, af, as_)) = ok (rem_f1, rem_s1, af1, as1) ∧
        GreedyInv options af1 as1 rem_f1.val rem_s1.val f_cap s_cap (i.val + 1) ∧
        totalSaving options af1 as1 options.val.length + (rem_f1.val - 2) + (rem_s1.val - 2) ≥
          totalSaving options af as_ options.val.length + (rem_f.val - 2) + (rem_s.val - 2) := by
      cases h52 : (oe.code != 52#u8) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq52 : oe.code = 52#u8 := by
          by_contra h; exact absurd (bne_iff_ne.mpr h) (by rw [h52]; decide)
        refine ⟨rem_f, rem_s, af, as_, rfl, ?_, le_refl _⟩
        refine ⟨hinv.sum_f, hinv.sum_s,
          fun h j hj hjo => hinv.rem_zero_f h j (by omega) hjo,
          fun h j hj hjo => hinv.rem_zero_s h j (by omega) hjo,
          fun j hj hjo hc hp => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact absurd heq52 hc
        · exact hinv.leftover_tight j (by omega) hjo hc hp
      | true =>
        have hne52 : oe.code ≠ 52#u8 := bne_iff_ne.mp h52
        simp only [↓reduceIte, array_idx af i (by simp; omega), array_idx as_ i (by simp; omega), lift, bind_ok]
        set fi8 := af.val[i.val]'(by rw [af.property]; simp; omega)
        set si8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
        have hfi8_eq : fi8 = af.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
        have hsi8_eq : si8 = as_.val.getD i.val 0#u8 := by
          rw [List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
        set af_u : Usize := UScalar.cast .Usize fi8
        set as_u : Usize := UScalar.cast .Usize si8
        have hafuv : af_u.val = fi8.val := cast_usize_of_u8_val fi8
        have hasuv : as_u.val = si8.val := cast_usize_of_u8_val si8
        obtain ⟨i4, hi4, hi4v⟩ := area_cap_spec af_u
        obtain ⟨i5, hi5, hi5v⟩ := area_cap_spec as_u
        have hi4_le : i4.val ≤ 255 := by have := u8_lt fi8; omega
        have hi5_le : i5.val ≤ 255 := by have := u8_lt si8; omega
        obtain ⟨used, hused, husedv⟩ := Library.ok_of_spec (Usize.add_spec (x := i4) (y := i5) (by scalar_tac))
        have husedv' : used.val = (fi8.val - 2) + (si8.val - 2) := by
          have : used.val = i4.val + i5.val := by simpa using husedv
          omega
        set rem_l : Usize := core.num.Usize.saturating_sub oe.len used
        have hremlv : rem_l.val = oe.len.val - used.val := by
          simp only [rem_l, core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
          have hlt_b : oe.len.val - used.val < 2 ^ System.Platform.numBits := by
            have := oe.len.hmax; simp only [UScalarTy.numBits] at this; omega
          exact Nat.mod_eq_of_lt hlt_b
        have hsum_f := hinv.sum_f
        have hsum_s := hinv.sum_s
        rw [hi4, bind_ok, hi5, bind_ok, hused, bind_ok]
        obtain ⟨rem_f2, af2, rem_l1, me1, hf_eq, hrf2_le, hfi_mono, hsum_f2, haf2_other, hreml1, hme1_iff, htight_f, hsav_f⟩ :=
          greedy_file_step options f_cap s_cap hn hf_cap rem_f rem_s af as_ i hlt hinv hne52 used rem_l
            (by rw [← hfi8_eq, ← hsi8_eq]; exact husedv') hremlv
        dsimp only [oe, fi8, si8, af_u, as_u, rem_l] at hf_eq ⊢
        rw [hf_eq, bind_ok₄]
        obtain ⟨rem_s2, as2, hs_eq, hrs2_le, hsum_s2, has2_other, htight_i, hsav_s⟩ :=
          greedy_sname_step options f_cap s_cap hn hs_cap rem_f rem_s rem_f2 rem_l1 af af2 as_ i me1 hlt hinv hne52
            (by rw [← hfi8_eq]; exact hfi_mono)
            (by rw [← hsi8_eq]; exact hreml1)
            (by rw [← hsi8_eq]; exact hme1_iff)
            (by rw [← hsi8_eq]; exact htight_f)
        rw [hs_eq, bind_ok₂]
        refine ⟨rem_f2, rem_s2, af2, as2, rfl, ?_, by omega⟩
        refine ⟨hsum_f2, hsum_s2, ?_, ?_, ?_⟩
        · dsimp only; intro hrf2 j hj hjo hc hp
          rw [haf2_other j (by omega) (by omega), has2_other j (by omega) (by omega)] at hp
          rw [haf2_other j (by omega) (by omega)]
          exact hinv.rem_zero_f (by omega) j (by omega) hjo hc hp
        · dsimp only; intro hrs2 j hj hjo hc hp
          rw [haf2_other j (by omega) (by omega), has2_other j (by omega) (by omega)] at hp
          rw [has2_other j (by omega) (by omega)]
          exact hinv.rem_zero_s (by omega) j (by omega) hjo hc hp
        · dsimp only; intro j hj hjo hc hp
          by_cases hji : j = i.val
          · subst hji; exact htight_i hp
          · rw [haf2_other j (by omega) hji, has2_other j (by omega) hji] at hp
            have hlt_old := hinv.leftover_tight j (by omega) hjo hc hp
            omega
    obtain ⟨rem_f1, rem_s1, af1, as1, hst, hinv1, hsav1⟩ := hstep
    rw [hst, bind_ok₄, hinext, bind_ok]
    obtain ⟨af', as_', rf', rs', hrec, hinv', hsav'⟩ :=
      ih rem_f1 rem_s1 af1 as1 i_next (by omega) (by omega) (by simpa [hinextv'] using hinv1)
    exact ⟨af', as_', rf', rs', hrec, hinv', by omega⟩


end DhcpEncodePackCompleteInternal

end DhcpEncode
