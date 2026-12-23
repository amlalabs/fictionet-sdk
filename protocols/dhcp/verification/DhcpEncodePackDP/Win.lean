import DhcpEncodePackDP.Prefix

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodePackDPInternal

/-! ### `split_item_alloc`, `state_total_gain`, `find_win` -/

def splitItemAlloc (len rem_f rem_s : Nat) (ef es : Bool) : Option (Nat × Nat) :=
  let r := chunkRem len
  if r > (rem_f - 2) + (rem_s - 2) then none
  else if ef && !es then
    if rem_s ≥ r + 2 then some (0, r + 2)
    else if rem_s ≥ 2 ∧ rem_f ≥ 2 then
      let bf := r + 4 - rem_s
      if bf ≤ rem_f then some (bf, rem_s) else none
    else none
  else
    if rem_f ≥ r + 2 then some (r + 2, 0)
    else if rem_f ≥ 2 ∧ rem_s ≥ 2 then
      let bs := r + 4 - rem_f
      if bs ≤ rem_s then some (rem_f, bs) else none
    else none

theorem splitItemAlloc_bounds {len rem_f rem_s bf bs : Nat} {ef es : Bool}
    (h : splitItemAlloc len rem_f rem_s ef es = some (bf, bs)) :
    bf ≤ rem_f ∧ bs ≤ rem_s ∧
    (bf = 0 ∨ 2 ≤ bf) ∧ (bs = 0 ∨ 2 ≤ bs) ∧
    (bf - 2) + (bs - 2) = chunkRem len ∧
    (2 ≤ bf ∨ 2 ≤ bs) := by
  unfold splitItemAlloc at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hle
    split at h
    · split at h
      · injection h with h; cases h; omega
      · split at h
        · split at h
          · injection h with h; cases h; omega
          · cases h
        · cases h
    · split at h
      · injection h with h; cases h; omega
      · split at h
        · split at h
          · injection h with h; cases h; omega
          · cases h
        · cases h

theorem split_item_alloc_spec (len rem_f rem_s : Usize) (ef es : Bool)
    (hrf : rem_f.val ≤ 127) (hrs : rem_s.val ≤ 63) :
    ∃ o, dhcp.split_item_alloc len rem_f rem_s ef es = ok o ∧
      o.map (fun p => (p.1.val, p.2.val)) = splitItemAlloc len.val rem_f.val rem_s.val ef es := by
  rw [split_item_alloc_eq]
  unfold splitItemAlloc
  obtain ⟨r, hr, hrv⟩ := chunk_rem_spec len
  obtain ⟨i, hi, hiv⟩ := area_cap_spec rem_f
  obtain ⟨i1, hi1, hi1v⟩ := area_cap_spec rem_s
  obtain ⟨cs, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := i1) (by scalar_tac))
  have hcsv' : cs.val = (rem_f.val - 2) + (rem_s.val - 2) := by simpa [hiv, hi1v] using hcsv
  rw [hr, bind_ok, hi, bind_ok, hi1, bind_ok, hcs, bind_ok]
  dsimp only
  by_cases hgt : r > cs
  · have hgt' : chunkRem len.val > (rem_f.val - 2) + (rem_s.val - 2) := by
      have : r.val > cs.val := hgt; omega
    simp only [hgt, hgt', ↓reduceIte]
    exact ⟨none, rfl, rfl⟩
  · have hle' : ¬ (chunkRem len.val > (rem_f.val - 2) + (rem_s.val - 2)) := by
      have : ¬ (r.val > cs.val) := hgt; omega
    have hr_small : r.val ≤ 186 := by omega
    simp only [hgt, hle', ↓reduceIte]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 2#usize) (by scalar_tac))
    have hi2v' : i2.val = chunkRem len.val + 2 := by simpa [hrv] using hi2v
    by_cases he : ef = true ∧ es = false
    · obtain ⟨rfl, rfl⟩ := he
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hi2, bind_ok]
      by_cases hge : rem_s >= i2
      · have hge' : rem_s.val ≥ chunkRem len.val + 2 := by have : rem_s.val ≥ i2.val := hge; omega
        simp only [hge, hge', ↓reduceIte]
        exact ⟨some (0#usize, i2), rfl, by simp [hi2v']⟩
      · have hlt' : ¬ (rem_s.val ≥ chunkRem len.val + 2) := by have : ¬ (rem_s.val ≥ i2.val) := hge; omega
        simp only [hge, hlt', ↓reduceIte]
        by_cases h2 : rem_s.val ≥ 2 ∧ rem_f.val ≥ 2
        · have h2b : (decide (rem_s >= 2#usize) && decide (rem_f >= 2#usize)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by change 2 ≤ rem_s.val; omega, by change 2 ≤ rem_f.val; omega⟩
          simp only [h2b, h2, ↓reduceIte]
          obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 4#usize) (by scalar_tac))
          have hi3v' : i3.val = chunkRem len.val + 4 := by simpa [hrv] using hi3v
          obtain ⟨bf, hbf, hbfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i3) (y := rem_s) (by scalar_tac))
          have hbfv' : bf.val = chunkRem len.val + 4 - rem_s.val := by simpa [hi3v'] using hbfv.1
          rw [hi3, bind_ok, hbf, bind_ok]
          by_cases hbfle : bf <= rem_f
          · have hbfle' : chunkRem len.val + 4 - rem_s.val ≤ rem_f.val := by have : bf.val ≤ rem_f.val := hbfle; omega
            simp only [hbfle, hbfle', ↓reduceIte]
            exact ⟨some (bf, rem_s), rfl, by simp [hbfv']⟩
          · have hbfgt' : ¬ (chunkRem len.val + 4 - rem_s.val ≤ rem_f.val) := by have : ¬ (bf.val ≤ rem_f.val) := hbfle; omega
            simp only [hbfle, hbfgt', ↓reduceIte]
            exact ⟨none, rfl, rfl⟩
        · have h2b : (decide (rem_s >= 2#usize) && decide (rem_f >= 2#usize)) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact h2 ⟨ht.1, ht.2⟩
          simp only [h2b, h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩
    · have hef_f : (ef && !es) = false := by
        cases ef <;> cases es <;> simp_all
      have hef_f' : (ef && decide (¬ es = true)) = false := by
        cases ef <;> cases es <;> simp_all
      simp only [hef_f, hef_f', Bool.false_eq_true, ↓reduceIte, hi2, bind_ok]
      by_cases hge : rem_f >= i2
      · have hge' : rem_f.val ≥ chunkRem len.val + 2 := by have : rem_f.val ≥ i2.val := hge; omega
        simp only [hge, hge', ↓reduceIte]
        exact ⟨some (i2, 0#usize), rfl, by simp [hi2v']⟩
      · have hlt' : ¬ (rem_f.val ≥ chunkRem len.val + 2) := by have : ¬ (rem_f.val ≥ i2.val) := hge; omega
        simp only [hge, hlt', ↓reduceIte]
        by_cases h2 : rem_f.val ≥ 2 ∧ rem_s.val ≥ 2
        · have h2b : (decide (rem_f >= 2#usize) && decide (rem_s >= 2#usize)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by change 2 ≤ rem_f.val; omega, by change 2 ≤ rem_s.val; omega⟩
          simp only [h2b, h2, ↓reduceIte]
          obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 4#usize) (by scalar_tac))
          have hi3v' : i3.val = chunkRem len.val + 4 := by simpa [hrv] using hi3v
          obtain ⟨bs, hbs, hbsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i3) (y := rem_f) (by scalar_tac))
          have hbsv' : bs.val = chunkRem len.val + 4 - rem_f.val := by simpa [hi3v'] using hbsv.1
          rw [hi3, bind_ok, hbs, bind_ok]
          by_cases hbsle : bs <= rem_s
          · have hbsle' : chunkRem len.val + 4 - rem_f.val ≤ rem_s.val := by have : bs.val ≤ rem_s.val := hbsle; omega
            simp only [hbsle, hbsle', ↓reduceIte]
            exact ⟨some (rem_f, bs), rfl, by simp [hbsv']⟩
          · have hbsgt' : ¬ (chunkRem len.val + 4 - rem_f.val ≤ rem_s.val) := by have : ¬ (bs.val ≤ rem_s.val) := hbsle; omega
            simp only [hbsle, hbsgt', ↓reduceIte]
            exact ⟨none, rfl, rfl⟩
        · have h2b : (decide (rem_f >= 2#usize) && decide (rem_s >= 2#usize)) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact h2 ⟨ht.1, ht.2⟩
          simp only [h2b, h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩

def stateTotalGain (g ef es rem_f rem_s : Nat) (split_len : Option Nat) : Nat :=
  match split_len with
  | none =>
    let add_f := if ef = 1 then rem_f else rem_f - 2
    let add_s := if es = 1 then rem_s else rem_s - 2
    g + add_f + add_s
  | some len =>
    match splitItemAlloc len rem_f rem_s (ef == 1) (es == 1) with
    | none => 0
    | some (bf, bs) =>
      let left_f := rem_f - bf
      let left_s := rem_s - bs
      let add_f := if ef = 1 ∨ (bf ≥ 2 ∧ len > 255) then left_f else left_f - 2
      let add_s := if es = 1 ∨ (bs ≥ 2 ∧ len > 255) then left_s else left_s - 2
      g + (chunkRem len + 2) + add_f + add_s

theorem state_total_gain_spec (g ef es rem_f rem_s : Usize) (split_len : Option Usize)
    (hg : g.val ≤ 255) (hrf : rem_f.val ≤ 127) (hrs : rem_s.val ≤ 63) :
    ∃ r, dhcp.state_total_gain g ef es rem_f rem_s split_len = ok r ∧
      r.val = stateTotalGain g.val ef.val es.val rem_f.val rem_s.val (split_len.map UScalar.val) := by
  unfold dhcp.state_total_gain stateTotalGain
  cases split_len with
  | none =>
    simp only [Option.map_none]
    have haf : ∃ af, (if ef = 1#usize then ok rem_f else dhcp.area_cap rem_f) = ok af ∧
        af.val = if ef.val = 1 then rem_f.val else rem_f.val - 2 := by
      by_cases h1 : ef = 1#usize
      · have h1' : ef.val = 1 := by simp [h1]
        exact ⟨rem_f, by simp [h1], by simp [h1']⟩
      · have h1' : ef.val ≠ 1 := fun h => h1 ((usize_eq_iff _ _).mpr (by simpa using h))
        obtain ⟨af, haf, hafv⟩ := area_cap_spec rem_f
        exact ⟨af, by simp [h1, haf], by simp [h1', hafv]⟩
    have has : ∃ as_, (if es = 1#usize then ok rem_s else dhcp.area_cap rem_s) = ok as_ ∧
        as_.val = if es.val = 1 then rem_s.val else rem_s.val - 2 := by
      by_cases h1 : es = 1#usize
      · have h1' : es.val = 1 := by simp [h1]
        exact ⟨rem_s, by simp [h1], by simp [h1']⟩
      · have h1' : es.val ≠ 1 := fun h => h1 ((usize_eq_iff _ _).mpr (by simpa using h))
        obtain ⟨as_, has, hasv⟩ := area_cap_spec rem_s
        exact ⟨as_, by simp [h1, has], by simp [h1', hasv]⟩
    obtain ⟨af, haf, hafv⟩ := haf
    obtain ⟨as_, has, hasv⟩ := has
    have haf_le : af.val ≤ 127 := by rw [hafv]; split <;> omega
    have has_le : as_.val ≤ 63 := by rw [hasv]; split <;> omega
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := g) (y := af) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := as_) (by scalar_tac))
    refine ⟨r, by rw [haf, bind_ok, has, bind_ok, hi, bind_ok, hr], ?_⟩
    simp only [hrv, hiv, hafv, hasv]
  | some len =>
    simp only [Option.map_some]
    have hef_eq : decide (ef = 1#usize) = (ef.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    have hes_eq : decide (es = 1#usize) = (es.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    obtain ⟨o, ho, hov⟩ := split_item_alloc_spec len rem_f rem_s (decide (ef = 1#usize)) (decide (es = 1#usize)) hrf hrs
    rw [hef_eq, hes_eq] at hov
    rw [ho, bind_ok]
    cases o with
    | none =>
      simp only [Option.map_none] at hov
      rw [← hov]
      exact ⟨0#usize, rfl, rfl⟩
    | some p =>
      obtain ⟨bf, bs⟩ := p
      simp only [Option.map_some] at hov
      rw [← hov]
      have hbd := splitItemAlloc_bounds hov.symm
      obtain ⟨lf, hlf, hlfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := bf) (by scalar_tac))
      obtain ⟨ls, hls, hlsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := bs) (by scalar_tac))
      have hlfv' : lf.val = rem_f.val - bf.val := by simpa using hlfv.1
      have hlsv' : ls.val = rem_s.val - bs.val := by simpa using hlsv.1
      have haf : ∃ af,
          (if (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true
            then ok lf else dhcp.area_cap lf) = ok af ∧
          af.val = if ef.val = 1 ∨ (bf.val ≥ 2 ∧ len.val > 255) then lf.val else lf.val - 2 := by
        by_cases hc : ef.val = 1 ∨ (bf.val ≥ 2 ∧ len.val > 255)
        · have hcb : (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
            simpa using hc
          exact ⟨lf, by simp only [hcb, ↓reduceIte], by simp only [hc, ↓reduceIte]⟩
        · have hcb : (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff] at ht
            exact hc (by simpa using ht)
          obtain ⟨af, haf, hafv⟩ := area_cap_spec lf
          exact ⟨af, by simp only [hcb, Bool.false_eq_true, ↓reduceIte, haf], by simp only [hc, ↓reduceIte, hafv]⟩
      have has : ∃ as_,
          (if (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true
            then ok ls else dhcp.area_cap ls) = ok as_ ∧
          as_.val = if es.val = 1 ∨ (bs.val ≥ 2 ∧ len.val > 255) then ls.val else ls.val - 2 := by
        by_cases hc : es.val = 1 ∨ (bs.val ≥ 2 ∧ len.val > 255)
        · have hcb : (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
            simpa using hc
          exact ⟨ls, by simp only [hcb, ↓reduceIte], by simp only [hc, ↓reduceIte]⟩
        · have hcb : (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff] at ht
            exact hc (by simpa using ht)
          obtain ⟨as_, has, hasv⟩ := area_cap_spec ls
          exact ⟨as_, by simp only [hcb, Bool.false_eq_true, ↓reduceIte, has], by simp only [hc, ↓reduceIte, hasv]⟩
      obtain ⟨af, haf, hafv⟩ := haf
      obtain ⟨as_, has, hasv⟩ := has
      obtain ⟨cr, hcr, hcrv⟩ := chunk_rem_spec len
      have hcr_le : cr.val ≤ 255 := by rw [hcrv]; exact chunkRem_le _
      have haf_le : af.val ≤ 127 := by rw [hafv]; split <;> omega
      have has_le : as_.val ≤ 63 := by rw [hasv]; split <;> omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := cr) (y := 2#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := g) (y := i1) (by scalar_tac))
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := i2) (y := af) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := as_) (by scalar_tac))
      refine ⟨r, ?_, ?_⟩
      · change (do
          let left_file ← rem_f - bf
          let left_sname ← rem_s - bs
          let add_f ← if (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true
            then ok left_file else dhcp.area_cap left_file
          let add_s ← if (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true
            then ok left_sname else dhcp.area_cap left_sname
          let i ← dhcp.chunk_rem len
          let i1 ← i + 2#usize
          let i2 ← g + i1
          let i3 ← i2 + add_f
          i3 + add_s) = ok r
        rw [hlf, bind_ok, hls, bind_ok, haf, bind_ok, has, bind_ok, hcr, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hr]
      · have hi1v' : i1.val = chunkRem len.val + 2 := by simpa [hcrv] using hi1v
        simp only [hrv, hi3v, hi2v, hi1v', hafv, hasv, hlfv', hlsv']

private theorem find_win_loop_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (f_cap s_cap need : Usize) (split_len : Option Usize)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∀ rem (idx : Usize), 32768 - idx.val = rem → idx.val ≤ 32768 →
      ∃ o, dhcp.find_win_loop dp f_cap s_cap need split_len idx = ok o ∧
        (match o with
         | some w =>
           w.ef.val < 2 ∧ w.es.val < 2 ∧ w.f.val ≤ f_cap.val ∧ w.s.val ≤ s_cap.val ∧
           P w.ef.val w.es.val w.f.val w.s.val ∧
           w.g.val = w.f.val + w.s.val ∧
           need.val ≤ stateTotalGain (w.f.val + w.s.val) w.ef.val w.es.val
             (f_cap.val - w.f.val) (s_cap.val - w.s.val) (split_len.map UScalar.val)
         | none =>
           ∀ ef es f s, ef < 2 → es < 2 → f ≤ f_cap.val → s ≤ s_cap.val →
             idx.val ≤ dpIdx ef es f s → P ef es f s →
             stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) (split_len.map UScalar.val) < need.val) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hrem hle
    rw [find_win_loop_eq]
    have hnot : ¬ (idx < 32768#usize) := by change ¬ (idx.val < (32768#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    intro ef es f s hef hes hf hs hge _
    have := dpIdx_lt ef es f s hef hes (by omega) (by omega); omega
  | succ rem ih =>
    intro idx hrem hle
    have hlt : idx.val < 32768 := by omega
    have hlt_u : idx < 32768#usize := by change idx.val < (32768#usize).val; simp; omega
    rw [find_win_loop_eq]
    simp only [hlt_u, ↓reduceIte, array_idx dp idx (by simp; omega), bind_ok]
    obtain ⟨sname_used, hsu, hsuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨i_div, hidiv, hidivv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨file_used, hfu, hfuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i_div) (y := 128#usize) (by scalar_tac))
    obtain ⟨i1_div, hi1div, hi1divv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 8192#usize) (by scalar_tac))
    obtain ⟨es, hes_ok, hesv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i1_div) (y := 2#usize) (by scalar_tac))
    obtain ⟨ef, hef_ok, hefv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 16384#usize) (by scalar_tac))
    have hsuv' : sname_used.val = idx.val % 64 := by simpa using hsuv
    have hfuv' : file_used.val = (idx.val / 64) % 128 := by simpa [hidivv] using hfuv
    have hesv' : es.val = (idx.val / 8192) % 2 := by simpa [hi1divv] using hesv
    have hefv' : ef.val = idx.val / 16384 := by simpa using hefv
    have hef_lt : ef.val < 2 := by omega
    have hes_lt : es.val < 2 := by omega
    have hf_lt : file_used.val < 128 := by omega
    have hs_lt : sname_used.val < 64 := by omega
    have hidx_eq : dpIdx ef.val es.val file_used.val sname_used.val = idx.val := by
      rw [hefv', hesv', hfuv', hsuv']; exact dpIdx_of_nat idx.val hlt
    rw [hsu, bind_ok, hidiv, bind_ok, hfu, bind_ok, hi1div, bind_ok, hes_ok, bind_ok, hef_ok, bind_ok]
    set gain := dp.val[idx.val]'(by rw [dp.property]; simp; omega)
    have hgain_idx : gain = dp.val[dpIdx ef.val es.val file_used.val sname_used.val]'(by
        rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hef_lt hes_lt hf_lt hs_lt) := by
      simp only [gain, hidx_eq]
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have hidx1v' : idx1.val = idx.val + 1 := by simpa using hidx1v
    by_cases hact : ((gain != 255#u8) && (file_used <= f_cap)) && (sname_used <= s_cap)
    · simp only [hact, ↓reduceIte, lift, bind_ok]
      have hact' : gain ≠ 255#u8 ∧ file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hact
        exact ⟨hact.1.1, hact.1.2, hact.2⟩
      obtain ⟨hP_cur, hgain_val⟩ := dpMatches_of_ne_255 hm hef_lt hes_lt hf_lt hs_lt (hgain_idx ▸ hact'.1)
      have hgain_val' : gain.val = file_used.val + sname_used.val := by rw [hgain_idx]; exact hgain_val
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := file_used) (by scalar_tac))
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := sname_used) (by scalar_tac))
      have hi3v' : i3.val = f_cap.val - file_used.val := by simpa using hi3v.1
      have hi4v' : i4.val = s_cap.val - sname_used.val := by simpa using hi4v.1
      have hg_u : (UScalar.cast .Usize gain).val = file_used.val + sname_used.val := by
        rw [cast_usize_of_u8_val, hgain_val']
      obtain ⟨tot, htot, htotv⟩ := state_total_gain_spec (UScalar.cast .Usize gain) ef es i3 i4 split_len
        (by omega) (by omega) (by omega)
      rw [hg_u, hi3v', hi4v'] at htotv
      rw [hi3, bind_ok, hi4, bind_ok, htot, bind_ok]
      by_cases hwin : tot >= need
      · have hwin' : need.val ≤ tot.val := hwin
        simp only [hwin, ↓reduceIte]
        refine ⟨some { ef, es, f := file_used, s := sname_used, g := gain }, rfl, ?_⟩
        refine ⟨hef_lt, hes_lt, hact'.2.1, hact'.2.2, hP_cur, hgain_val', ?_⟩
        dsimp only; omega
      · have hlt_w : tot.val < need.val := by have : ¬ (tot.val ≥ need.val) := hwin; omega
        simp only [hwin, ↓reduceIte, hidx1, bind_ok]
        obtain ⟨o, ho, hov⟩ := ih idx1 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some w => exact hov
        | none =>
          intro a b c d ha hb hc hd hge hp
          by_cases heq : dpIdx a b c d = idx.val
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := dpIdx_inj ha hb (by omega) (by omega) hef_lt hes_lt hf_lt hs_lt (heq.trans hidx_eq.symm)
            omega
          · exact hov a b c d ha hb hc hd (by omega) hp
    · simp only [hact, Bool.false_eq_true, ↓reduceIte, hidx1, bind_ok]
      have hnot_act : ¬ (P ef.val es.val file_used.val sname_used.val ∧
          file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val) := by
        rintro ⟨hp, hff, hss⟩
        apply hact
        have hgv := (hm ef.val es.val file_used.val sname_used.val hef_lt hes_lt hf_lt hs_lt).1 hp
        have hne : gain ≠ 255#u8 := by
          intro h255; have hv : gain.val = 255 := by simp [h255]
          rw [hgain_idx] at hv; omega
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨⟨hne, hff⟩, hss⟩
      obtain ⟨o, ho, hov⟩ := ih idx1 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some w => exact hov
      | none =>
        intro a b c d ha hb hc hd hge hp
        by_cases heq : dpIdx a b c d = idx.val
        · exfalso
          obtain ⟨rfl, rfl, rfl, rfl⟩ := dpIdx_inj ha hb (by omega) (by omega) hef_lt hes_lt hf_lt hs_lt (heq.trans hidx_eq.symm)
          exact hnot_act ⟨hp, hc, hd⟩
        · exact hov a b c d ha hb hc hd (by omega) hp

theorem find_win_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (f_cap s_cap need : Usize) (split_len : Option Usize)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∃ o, dhcp.find_win dp f_cap s_cap need split_len = ok o ∧
      (match o with
       | some w =>
         w.ef.val < 2 ∧ w.es.val < 2 ∧ w.f.val ≤ f_cap.val ∧ w.s.val ≤ s_cap.val ∧
         P w.ef.val w.es.val w.f.val w.s.val ∧
         w.g.val = w.f.val + w.s.val ∧
         need.val ≤ stateTotalGain (w.f.val + w.s.val) w.ef.val w.es.val
           (f_cap.val - w.f.val) (s_cap.val - w.s.val) (split_len.map UScalar.val)
       | none =>
         ∀ ef es f s, ef < 2 → es < 2 → f ≤ f_cap.val → s ≤ s_cap.val →
           P ef es f s →
           stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) (split_len.map UScalar.val) < need.val) := by
  unfold dhcp.find_win
  obtain ⟨o, ho, hov⟩ := find_win_loop_spec dp P hm f_cap s_cap need split_len hf_cap hs_cap 32768 0#usize (by simp) (by simp)
  refine ⟨o, ho, ?_⟩
  cases o with
  | some w => exact hov
  | none => intro ef es f s hef hes hf hs hp; exact hov ef es f s hef hes hf hs (by simp) hp


end DhcpEncode
