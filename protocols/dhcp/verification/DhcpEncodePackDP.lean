import DhcpEncodePackDP.Win

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodePackDPInternal

/-! ### `find_prev` and `try_pack_with_skip_loop` -/

private theorem find_prev_loop0_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (ef es f s w exp : Usize) (need_g : U8)
    (hes : es.val < 2) (hf : f.val < 128) (hs : s.val < 64)
    (hwf : w.val ≤ f.val) (hexp : exp.val < 2) (hng : need_g.val = (f.val - w.val) + s.val) :
    ∀ rem (ef0 : Usize), 2 - ef0.val = rem → ef0.val ≤ 2 →
      ∃ o, dhcp.find_prev_loop0 dp ef es f s w exp need_g ef0 = ok o ∧
        (match o with
         | some prev =>
           prev.ef.val < 2 ∧ prev.es = es ∧ prev.f.val = f.val - w.val ∧ prev.s = s ∧
           bitOr1 prev.ef.val exp.val = ef.val ∧
           P prev.ef.val es.val (f.val - w.val) s.val ∧
           prev.g.val = prev.f.val + prev.s.val
         | none =>
           ∀ e, ef0.val ≤ e → e < 2 → bitOr1 e exp.val = ef.val →
             ¬ P e es.val (f.val - w.val) s.val) := by
  intro rem
  induction rem with
  | zero =>
    intro ef0 hrem hle
    rw [dhcp.find_prev_loop0]
    have hnot : ¬ (ef0 < 2#usize) := by change ¬ (ef0.val < (2#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨none, rfl, fun e h1 h2 => by omega⟩
  | succ rem ih =>
    intro ef0 hrem hle
    have hlt : ef0.val < 2 := by omega
    have hlt_u : ef0 < 2#usize := by change ef0.val < (2#usize).val; simp; omega
    rw [dhcp.find_prev_loop0]
    simp only [hlt_u, ↓reduceIte, lift, bind_ok]
    obtain ⟨ef01, hef01, hef01v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
    have hef01v' : ef01.val = ef0.val + 1 := by simpa using hef01v
    have hbor : (ef0 ||| exp).val = bitOr1 ef0.val exp.val := bitOr1_usize_val ef0 exp hlt hexp
    by_cases hmatch : (ef0 ||| exp) = ef
    · have hmatch' : bitOr1 ef0.val exp.val = ef.val := by rw [← hbor, hmatch]
      simp only [hmatch, ↓reduceIte]
      obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f) (y := w) (by scalar_tac))
      have hi5v' : i5.val = f.val - w.val := by simpa using hi5v.1
      obtain ⟨i6, hi6, hi6v⟩ := dp_idx_spec ef0 es i5 s hlt hes (by omega) hs
      have hi6_lt : i6.val < 32768 := by rw [hi6v]; exact dpIdx_lt _ _ _ _ hlt hes (by omega) hs
      rw [hi5, bind_ok, hi6, bind_ok, array_idx dp i6 (by simp; omega), bind_ok]
      set pg := dp.val[i6.val]'(by rw [dp.property]; simp; omega)
      have hpg_idx : pg = dp.val[dpIdx ef0.val es.val (f.val - w.val) s.val]'(by
          rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hlt hes (by omega) hs) := by
        simp only [pg, hi6v, hi5v']
      by_cases hok : (pg != 255#u8) && (pg >= need_g)
      · simp only [hok, ↓reduceIte]
        have hne : pg ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok; exact hok.1
        obtain ⟨hp, hpgv⟩ := dpMatches_of_ne_255 hm hlt hes (by omega) hs (hpg_idx ▸ hne)
        refine ⟨some { ef := ef0, es, f := i5, s, g := pg }, rfl, ?_⟩
        refine ⟨hlt, rfl, hi5v', rfl, hmatch', hp, ?_⟩
        rw [hpg_idx, hpgv, hi5v']
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, hef01, bind_ok]
        have hnot_p : ¬ P ef0.val es.val (f.val - w.val) s.val := by
          intro hp
          apply hok
          have hgv := (hm ef0.val es.val (f.val - w.val) s.val hlt hes (by omega) hs).1 hp
          have hpgv : pg.val = (f.val - w.val) + s.val := by rw [hpg_idx]; exact hgv
          have hne : pg ≠ 255#u8 := by
            intro h
            have hv255 : pg.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change need_g.val ≤ pg.val; omega⟩
        obtain ⟨o, ho, hov⟩ := ih ef01 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev => exact hov
        | none =>
          intro e he1 he2 hbe
          by_cases heeq : e = ef0.val
          · subst heeq; exact hnot_p
          · exact hov e (by omega) he2 hbe
    · have hnm : bitOr1 ef0.val exp.val ≠ ef.val := fun h => hmatch ((usize_eq_iff _ _).mpr (by rw [hbor, h]))
      simp only [hmatch, ↓reduceIte, hef01, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih ef01 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some prev => exact hov
      | none =>
        intro e he1 he2 hbe
        by_cases heeq : e = ef0.val
        · subst heeq; exact absurd hbe hnm
        · exact hov e (by omega) he2 hbe

private theorem find_prev_loop1_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (ef es f s w exp : Usize) (need_g : U8)
    (hef : ef.val < 2) (hf : f.val < 128) (hs : s.val < 64)
    (hws : w.val ≤ s.val) (hexp : exp.val < 2) (hng : need_g.val = f.val + (s.val - w.val)) :
    ∀ rem (es0 : Usize), 2 - es0.val = rem → es0.val ≤ 2 →
      ∃ o, dhcp.find_prev_loop1 dp ef es f s w exp need_g es0 = ok o ∧
        (match o with
         | some prev =>
           prev.ef = ef ∧ prev.es.val < 2 ∧ prev.f = f ∧ prev.s.val = s.val - w.val ∧
           bitOr1 prev.es.val exp.val = es.val ∧
           P ef.val prev.es.val f.val (s.val - w.val) ∧
           prev.g.val = prev.f.val + prev.s.val
         | none =>
           ∀ e, es0.val ≤ e → e < 2 → bitOr1 e exp.val = es.val →
             ¬ P ef.val e f.val (s.val - w.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro es0 hrem hle
    rw [dhcp.find_prev_loop1]
    have hnot : ¬ (es0 < 2#usize) := by change ¬ (es0.val < (2#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨none, rfl, fun e h1 h2 => by omega⟩
  | succ rem ih =>
    intro es0 hrem hle
    have hlt : es0.val < 2 := by omega
    have hlt_u : es0 < 2#usize := by change es0.val < (2#usize).val; simp; omega
    rw [dhcp.find_prev_loop1]
    simp only [hlt_u, ↓reduceIte, lift, bind_ok]
    obtain ⟨es01, hes01, hes01v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
    have hes01v' : es01.val = es0.val + 1 := by simpa using hes01v
    have hbor : (es0 ||| exp).val = bitOr1 es0.val exp.val := bitOr1_usize_val es0 exp hlt hexp
    by_cases hmatch : (es0 ||| exp) = es
    · have hmatch' : bitOr1 es0.val exp.val = es.val := by rw [← hbor, hmatch]
      simp only [hmatch, ↓reduceIte]
      obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := s) (y := w) (by scalar_tac))
      have hi5v' : i5.val = s.val - w.val := by simpa using hi5v.1
      obtain ⟨i6, hi6, hi6v⟩ := dp_idx_spec ef es0 f i5 hef hlt hf (by omega)
      have hi6_lt : i6.val < 32768 := by rw [hi6v]; exact dpIdx_lt _ _ _ _ hef hlt hf (by omega)
      rw [hi5, bind_ok, hi6, bind_ok, array_idx dp i6 (by simp; omega), bind_ok]
      set pg := dp.val[i6.val]'(by rw [dp.property]; simp; omega)
      have hpg_idx : pg = dp.val[dpIdx ef.val es0.val f.val (s.val - w.val)]'(by
          rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hef hlt hf (by omega)) := by
        simp only [pg, hi6v, hi5v']
      by_cases hok : (pg != 255#u8) && (pg >= need_g)
      · simp only [hok, ↓reduceIte]
        have hne : pg ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok; exact hok.1
        obtain ⟨hp, hpgv⟩ := dpMatches_of_ne_255 hm hef hlt hf (by omega) (hpg_idx ▸ hne)
        refine ⟨some { ef, es := es0, f, s := i5, g := pg }, rfl, ?_⟩
        refine ⟨rfl, hlt, rfl, hi5v', hmatch', hp, ?_⟩
        rw [hpg_idx, hpgv, hi5v']
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, hes01, bind_ok]
        have hnot_p : ¬ P ef.val es0.val f.val (s.val - w.val) := by
          intro hp
          apply hok
          have hgv := (hm ef.val es0.val f.val (s.val - w.val) hef hlt hf (by omega)).1 hp
          have hpgv : pg.val = f.val + (s.val - w.val) := by rw [hpg_idx]; exact hgv
          have hne : pg ≠ 255#u8 := by
            intro h
            have hv255 : pg.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change need_g.val ≤ pg.val; omega⟩
        obtain ⟨o, ho, hov⟩ := ih es01 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev => exact hov
        | none =>
          intro e he1 he2 hbe
          by_cases heeq : e = es0.val
          · subst heeq; exact hnot_p
          · exact hov e (by omega) he2 hbe
    · have hnm : bitOr1 es0.val exp.val ≠ es.val := fun h => hmatch ((usize_eq_iff _ _).mpr (by rw [hbor, h]))
      simp only [hmatch, ↓reduceIte, hes01, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih es01 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some prev => exact hov
      | none =>
        intro e he1 he2 hbe
        by_cases heeq : e = es0.val
        · subst heeq; exact absurd hbe hnm
        · exact hov e (by omega) he2 hbe

theorem find_prev_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (win : dhcp.DpWin) (len : Usize) (in_file : Bool)
    (hef : win.ef.val < 2) (hes : win.es.val < 2)
    (hf : win.f.val < 128) (hs : win.s.val < 64)
    (hg : win.g.val = win.f.val + win.s.val) :
    ∃ o, dhcp.find_prev dp win len in_file = ok o ∧
      let w := chunkRem len.val + 2
      let exp := if len.val > 255 then 1 else 0
      if in_file then
        match o with
        | some prev =>
          prev.ef.val < 2 ∧ prev.es = win.es ∧ prev.f.val = win.f.val - w ∧ prev.s = win.s ∧
          w ≤ win.f.val ∧ bitOr1 prev.ef.val exp = win.ef.val ∧
          P prev.ef.val win.es.val (win.f.val - w) win.s.val ∧
          prev.g.val = prev.f.val + prev.s.val
        | none =>
          ∀ e, e < 2 → bitOr1 e exp = win.ef.val → w ≤ win.f.val →
            ¬ P e win.es.val (win.f.val - w) win.s.val
      else
        match o with
        | some prev =>
          prev.ef = win.ef ∧ prev.es.val < 2 ∧ prev.f = win.f ∧ prev.s.val = win.s.val - w ∧
          w ≤ win.s.val ∧ bitOr1 prev.es.val exp = win.es.val ∧
          P win.ef.val prev.es.val win.f.val (win.s.val - w) ∧
          prev.g.val = prev.f.val + prev.s.val
        | none =>
          ∀ e, e < 2 → bitOr1 e exp = win.es.val → w ≤ win.s.val →
            ¬ P win.ef.val e win.f.val (win.s.val - w) := by
  unfold dhcp.find_prev
  obtain ⟨r, hr, hrv⟩ := chunk_rem_spec len
  have hr_le : r.val ≤ 255 := by rw [hrv]; exact chunkRem_le _
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 2#usize) (by scalar_tac))
  have hwv' : w.val = chunkRem len.val + 2 := by simpa [hrv] using hwv
  rw [hr, bind_ok, hw, bind_ok]
  simp only [lift, bind_ok]
  have hgu : (UScalar.cast .Usize win.g).val = win.g.val := cast_usize_of_u8_val win.g
  by_cases hlt_g : UScalar.cast .Usize win.g < w
  · have hlt_g' : win.f.val + win.s.val < w.val := by have : (UScalar.cast .Usize win.g).val < w.val := hlt_g; omega
    simp only [hlt_g, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    cases in_file <;> simp <;> intro e _ _ hle <;> omega
  · have hge_g : w.val ≤ win.f.val + win.s.val := by have : ¬ ((UScalar.cast .Usize win.g).val < w.val) := hlt_g; omega
    have hw_u8 : w.val < 256 := by omega
    simp only [hlt_g, ↓reduceIte]
    have hexp_ok : ∃ exp : Usize, (if len > 255#usize then ok 1#usize else ok 0#usize) = ok exp ∧
        exp.val = if len.val > 255 then 1 else 0 := by
      by_cases hgt : len > 255#usize
      · have hgt' : len.val > 255 := hgt
        exact ⟨1#usize, by simp [hgt], by simp [hgt']⟩
      · have hle' : ¬ (len.val > 255) := hgt
        exact ⟨0#usize, by simp [hgt], by simp [hle']⟩
    obtain ⟨exp, hexp_r, hexpv⟩ := hexp_ok
    rw [hexp_r, bind_ok]
    have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
    obtain ⟨ng, hng, hngv⟩ := Library.ok_of_spec (U8.sub_spec (x := win.g) (y := UScalar.cast .U8 w) (by scalar_tac))
    have hngv' : ng.val = win.f.val + win.s.val - w.val := by
      have : ng.val = win.g.val - (UScalar.cast .U8 w).val := by simpa using hngv.1
      omega
    rw [hng, bind_ok]
    cases in_file with
    | true =>
      simp only [↓reduceIte]
      by_cases hlt_f : win.f < w
      · have hlt_f' : win.f.val < w.val := hlt_f
        simp only [hlt_f, ↓reduceIte]
        exact ⟨none, rfl, fun e _ _ hle => by omega⟩
      · have hge_f : w.val ≤ win.f.val := by have : ¬ (win.f.val < w.val) := hlt_f; omega
        simp only [hlt_f, ↓reduceIte]
        obtain ⟨o, ho, hov⟩ := find_prev_loop0_spec dp P hm win.ef win.es win.f win.s w exp ng
          hes hf hs hge_f (by rw [hexpv]; split <;> omega) (by omega) 2 0#usize (by simp) (by simp)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hov
          exact ⟨h1, h2, by omega, h4, by omega, by rwa [← hexpv], by simpa [hwv'] using h6, h7⟩
        | none =>
          intro e he hbe _
          simpa [hwv'] using hov e (by simp) he (by rw [hexpv]; exact hbe)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt_s : win.s < w
      · have hlt_s' : win.s.val < w.val := hlt_s
        simp only [hlt_s, ↓reduceIte]
        exact ⟨none, rfl, fun e _ _ hle => by omega⟩
      · have hge_s : w.val ≤ win.s.val := by have : ¬ (win.s.val < w.val) := hlt_s; omega
        simp only [hlt_s, ↓reduceIte]
        obtain ⟨o, ho, hov⟩ := find_prev_loop1_spec dp P hm win.ef win.es win.f win.s w exp ng
          hef hf hs hge_s (by rw [hexpv]; split <;> omega) (by omega) 2 0#usize (by simp) (by simp)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hov
          exact ⟨h1, h2, h3, by omega, by omega, by rwa [← hexpv], by simpa [hwv'] using h6, h7⟩
        | none =>
          intro e he hbe _
          simpa [hwv'] using hov e (by simp) he (by rw [hexpv]; exact hbe)

/-- Sum of `a[j].val` for `j < n`. -/
def sumPrefix (a : Array U8 256#usize) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + (a.val.getD j 0#u8).val) 0

theorem sumPrefix_zero (a : Array U8 256#usize) : sumPrefix a 0 = 0 := rfl

theorem sumPrefix_succ (a : Array U8 256#usize) (n : Nat) :
    sumPrefix a (n + 1) = sumPrefix a n + (a.val.getD n 0#u8).val := by
  unfold sumPrefix; rw [List.range_succ, List.foldl_append]; rfl

theorem sumPrefix_eq_of_eq (a b : Array U8 256#usize) (n : Nat)
    (h : ∀ j < n, a.val.getD j 0#u8 = b.val.getD j 0#u8) :
    sumPrefix a n = sumPrefix b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix_succ, sumPrefix_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumPrefix_update_lt (a a' : Array U8 256#usize) (k : Usize) (v : U8) (n : Nat)
    (hk : k.val < n) (hn : n ≤ 256)
    (ha' : a'.val = a.val.set k.val v) :
    sumPrefix a' n + (a.val.getD k.val 0#u8).val = sumPrefix a n + v.val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPrefix_succ, sumPrefix_succ]
    by_cases hkn : k.val = n
    · have hget' : a'.val.getD n 0#u8 = v := by
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega)]
        simp [ha', hkn]
      have hpre : sumPrefix a' n = sumPrefix a n := by
        apply sumPrefix_eq_of_eq; intro j hj
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [a.property]; simp; omega)]
        simp only [ha']; exact List.getElem_set_ne (by omega) _
      rw [hpre, hget', hkn]; omega
    · have hget' : a'.val.getD n 0#u8 = a.val.getD n 0#u8 := by
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [a.property]; simp; omega)]
        simp only [ha']; exact List.getElem_set_ne (by omega) _
      have := ih (by omega) (by omega)
      rw [hget']; omega

/-- Postcondition of `try_pack_with_skip_loop` on indices `< n`. -/
structure BacktrackOk (options : Slice dhcp.OptionEntry) (skip : Nat)
    (cur : dhcp.DpWin) (af as_ : Array U8 256#usize) (n : Nat) : Prop where
  items : ∀ j (_hj : j < n) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    if j = skip ∨ oe.code = 52#u8 then fj = 0 ∧ sj = 0
    else
      (fj = 0 ∧ sj = 0) ∨
      (fj = chunkRem oe.len.val + 2 ∧ sj = 0) ∨
      (fj = 0 ∧ sj = chunkRem oe.len.val + 2)
  sum_f : sumPrefix af n = cur.f.val
  sum_s : sumPrefix as_ n = cur.s.val
  ef_wit : cur.ef.val = 1 →
    ∃ (j : Nat) (_hj : j < n) (hjo : j < options.val.length),
      (options.val[j]'hjo).code ≠ 52#u8 ∧ j ≠ skip ∧
      (options.val[j]'hjo).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
  es_wit : cur.es.val = 1 →
    ∃ (j : Nat) (_hj : j < n) (hjo : j < options.val.length),
      (options.val[j]'hjo).code ≠ 52#u8 ∧ j ≠ skip ∧
      (options.val[j]'hjo).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val

theorem try_pack_with_skip_loop_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap : Usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∀ k (i : Usize) (af as_ : Array U8 256#usize) (dp next : Array U8 32768#usize) (cur : dhcp.DpWin),
      i.val = k → k ≤ options.val.length →
      (∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8) →
      DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val →
      cur.g.val = cur.f.val + cur.s.val →
      ∃ af' as_',
        dhcp.try_pack_with_skip_loop options skip f_cap s_cap af as_ dp next cur i = ok (af', as_') ∧
        (∀ j, k ≤ j → j < 256 → af'.val.getD j 0#u8 = af.val.getD j 0#u8 ∧ as_'.val.getD j 0#u8 = as_.val.getD j 0#u8) ∧
        BacktrackOk options skip.val cur af' as_' k := by
  intro k
  induction k with
  | zero =>
    intro i af as_ dp next cur hi _ _ hreach _
    unfold DpReach at hreach
    obtain ⟨hef, hes, hf, hs⟩ := hreach
    rw [dhcp.try_pack_with_skip_loop]
    have hnot : ¬ (i > 0#usize) := by change ¬ (i.val > 0); omega
    simp only [hnot, ↓reduceIte]
    refine ⟨af, as_, rfl, fun j _ _ => ⟨rfl, rfl⟩,
      ⟨fun j hj => by omega, by rw [sumPrefix_zero, hf], by rw [sumPrefix_zero, hs],
       fun h => by omega, fun h => by omega⟩⟩
  | succ k ih =>
    intro i af as_ dp next cur hi hkle hzero hreach hcurg
    have hpos : i > 0#usize := by change 0 < i.val; omega
    have hko : k < options.val.length := by omega
    have hbnd := dpReach_bounds options skip.val f_cap.val s_cap.val (k + 1) _ _ _ _ hreach
    rw [dhcp.try_pack_with_skip_loop]
    simp only [hpos, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1v' : i1.val = k := by have := hi1v.1; simp only [UScalar.ofNatCore_val_eq] at this; omega
    rw [hi1, bind_ok, slice_idx options i1 (by omega), bind_ok]
    set oe := options.val[i1.val]'(by omega)
    have hoe_eq : oe = options.val[k]'hko := by simp only [oe, hi1v']
    have hzero_k : ∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8 :=
      fun j hj => hzero j (by omega)
    have hzero_at_k := hzero k (by omega)
    by_cases hskip_c : (i1 = skip) || (oe.code = 52#u8)
    · simp only [hskip_c, ↓reduceIte]
      have hsk' : k = skip.val ∨ (options.val[k]'hko).code = 52#u8 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, usize_eq_iff] at hskip_c
        simpa [hi1v', hoe_eq] using hskip_c
      have hreach_k : DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
        rcases hreach with h0 | ⟨_, hns, hn52, -⟩
        · exact h0
        · rcases hsk' with h1 | h2
          · exact absurd h1 hns
          · exact absurd h2 hn52
      obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as_ dp next cur hi1v' (by omega) hzero_k hreach_k hcurg
      have hpk := hpres k (by omega) (by omega)
      refine ⟨af', as_', hrec, fun j hj1 hj2 => hpres j (by omega) hj2, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hjo
        by_cases hjk : j = k
        · subst hjk
          dsimp only
          rw [hpk.1, hpk.2, hzero_at_k.1, hzero_at_k.2]
          simp [hsk']
        · exact hbt.items j (by omega) hjo
      · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1]; simp
      · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2]; simp
      · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
      · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
    · simp only [hskip_c, Bool.false_eq_true, ↓reduceIte]
      have hact' : k ≠ skip.val ∧ (options.val[k]'hko).code ≠ 52#u8 := by
        constructor
        · intro he; apply hskip_c; simp [usize_eq_iff, hi1v', he]
        · intro he; apply hskip_c; simp [hoe_eq, he]
      obtain ⟨dp1, next1, hdp1, hm1⟩ := dp_prefix_spec options skip i1 f_cap s_cap dp next (by omega) hf_cap hs_cap
      rw [hdp1, bind_ok₂]
      obtain ⟨i2, hi2, hi2v⟩ := dp_idx_spec cur.ef cur.es cur.f cur.s hbnd.1 hbnd.2.1 (by omega) (by omega)
      have hi2_lt : i2.val < 32768 := by rw [hi2v]; exact dpIdx_lt _ _ _ _ hbnd.1 hbnd.2.1 (by omega) (by omega)
      rw [hi2, bind_ok, array_idx dp1 i2 (by simp; omega), bind_ok]
      set stay := dp1.val[i2.val]'(by rw [dp1.property]; simp; omega)
      have hstay_idx : stay = dp1.val[dpIdx cur.ef.val cur.es.val cur.f.val cur.s.val]'(by
          rw [dp1.property]; simp; exact dpIdx_lt _ _ _ _ hbnd.1 hbnd.2.1 (by omega) (by omega)) := by
        simp only [stay, hi2v]
      by_cases hstay : (stay != 255#u8) && (stay >= cur.g)
      · simp only [hstay, ↓reduceIte]
        have hne : stay ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hstay; exact hstay.1
        have hreach_k : DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
          simpa [hi1v'] using (dpMatches_of_ne_255 hm1 hbnd.1 hbnd.2.1 (by omega) (by omega) (hstay_idx ▸ hne)).1
        obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as_ dp1 next1 cur hi1v' (by omega) hzero_k hreach_k hcurg
        have hpk := hpres k (by omega) (by omega)
        refine ⟨af', as_', hrec, fun j hj1 hj2 => hpres j (by omega) hj2, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j hj hjo
          by_cases hjk : j = k
          · rcases hjk with rfl
            have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
              rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
            dsimp only
            rw [hpk.1, hpk.2, hzero_at_k.1, hzero_at_k.2]
            simp [hnot_sk]
          · exact hbt.items j (by omega) hjo
        · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1]; simp
        · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2]; simp
        · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
        · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
      · simp only [hstay, Bool.false_eq_true, ↓reduceIte]
        have hnot_stay : ¬ DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
          intro hr
          apply hstay
          have hr' : DpReach options skip.val f_cap.val s_cap.val i1.val cur.ef.val cur.es.val cur.f.val cur.s.val := by
            rwa [hi1v']
          have hsv := (hm1 cur.ef.val cur.es.val cur.f.val cur.s.val hbnd.1 hbnd.2.1 (by omega) (by omega)).1 hr'
          have hsv' : stay.val = cur.f.val + cur.s.val := by rw [hstay_idx]; exact hsv
          have hne : stay ≠ 255#u8 := by
            intro h
            have hv255 : stay.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change cur.g.val ≤ stay.val; omega⟩
        obtain ⟨i3, hi3, hi3v⟩ := chunk_rem_spec oe.len
        have hi3_le : i3.val ≤ 255 := by rw [hi3v]; exact chunkRem_le _
        obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := 2#usize) (by scalar_tac))
        have hwv' : w.val = chunkRem oe.len.val + 2 := by simpa [hi3v] using hwv
        rw [hi3, bind_ok, hw, bind_ok]
        obtain ⟨of1, hof1, hof1_spec⟩ := find_prev_spec dp1 _ hm1 cur oe.len true
          hbnd.1 hbnd.2.1 (by omega) (by omega) hcurg
        rw [hof1, bind_ok]
        cases of1 with
        | some prev =>
          simp only [↓reduceIte] at hof1_spec
          obtain ⟨hpef, hpes, hpf, hps, hwf, hbor, hpr, hpg⟩ := hof1_spec
          have hw_u8 : w.val < 256 := by omega
          have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
          obtain ⟨af1, haf1, haf1v⟩ := array_update_ok af i1 (UScalar.cast .U8 w) (by simp; omega)
          simp only [lift, bind_ok, haf1]
          have hzero1 : ∀ j < k, af1.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8 := by
            intro j hj
            refine ⟨?_, (hzero_k j hj).2⟩
            rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]
            simp only [haf1v]
            rw [List.getElem_set_ne (by omega) _, ← List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
            exact (hzero_k j hj).1
          have hpr' : DpReach options skip.val f_cap.val s_cap.val k prev.ef.val prev.es.val prev.f.val prev.s.val := by
            rw [hpes, hpf, hps]; simpa [hi1v'] using hpr
          obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af1 as_ dp1 next1 prev hi1v' (by omega) hzero1 hpr' hpg
          have hpk := hpres k (by omega) (by omega)
          have haf1_k : af1.val.getD k 0#u8 = UScalar.cast .U8 w := by
            rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]
            simp [haf1v, hi1v']
          refine ⟨af', as_', hrec, ?_, ?_⟩
          · intro j hj1 hj2
            have hpj := hpres j (by omega) hj2
            refine ⟨?_, hpj.2⟩
            rw [hpj.1, List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega),
                List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
            simp only [haf1v]; exact List.getElem_set_ne (by omega) _
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j hj hjo
              by_cases hjk : j = k
              · rcases hjk with rfl
                have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
                  rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
                dsimp only
                rw [hpk.1, hpk.2, haf1_k, hzero_at_k.2]
                simp only [hnot_sk, ↓reduceIte, hw8v, hwv', hoe_eq]
                exact Or.inr (Or.inl ⟨trivial, by simp⟩)
              · exact hbt.items j (by omega) hjo
            · rw [sumPrefix_succ, hbt.sum_f, hpk.1, haf1_k, hw8v, hpf, hwv']; omega
            · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2, hps]; simp
            · intro hef1
              by_cases hpef1 : prev.ef.val = 1
              · obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit hpef1
                exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
              · have hgt255 : oe.len.val > 255 := by
                  by_contra hle
                  simp [bitOr1, hle, hpef1, hef1] at hbor
                refine ⟨k, by omega, hko, hact'.2, hact'.1, by rwa [← hoe_eq], ?_⟩
                rw [hpk.1, haf1_k, hw8v, hwv']; omega
            · intro hes1
              obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit (by rwa [hpes])
              exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
        | none =>
          simp only [↓reduceIte] at hof1_spec
          obtain ⟨os1, hos1, hos1_spec⟩ := find_prev_spec dp1 _ hm1 cur oe.len false
            hbnd.1 hbnd.2.1 (by omega) (by omega) hcurg
          dsimp only
          rw [hos1, bind_ok]
          cases os1 with
          | some prev =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hos1_spec
            obtain ⟨hpef, hpes, hpf, hps, hws, hbor, hpr, hpg⟩ := hos1_spec
            have hw_u8 : w.val < 256 := by omega
            have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
            obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ i1 (UScalar.cast .U8 w) (by simp; omega)
            simp only [lift, bind_ok, has1]
            have hzero1 : ∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as1.val.getD j 0#u8 = 0#u8 := by
              intro j hj
              refine ⟨(hzero_k j hj).1, ?_⟩
              rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]
              simp only [has1v]
              rw [List.getElem_set_ne (by omega) _, ← List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
              exact (hzero_k j hj).2
            have hpr' : DpReach options skip.val f_cap.val s_cap.val k prev.ef.val prev.es.val prev.f.val prev.s.val := by
              rw [hpef, hpf, hps]; simpa [hi1v'] using hpr
            obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as1 dp1 next1 prev hi1v' (by omega) hzero1 hpr' hpg
            have hpk := hpres k (by omega) (by omega)
            have has1_k : as1.val.getD k 0#u8 = UScalar.cast .U8 w := by
              rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]
              simp [has1v, hi1v']
            refine ⟨af', as_', hrec, ?_, ?_⟩
            · intro j hj1 hj2
              have hpj := hpres j (by omega) hj2
              refine ⟨hpj.1, ?_⟩
              rw [hpj.2, List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
                  List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
              simp only [has1v]; exact List.getElem_set_ne (by omega) _
            · refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro j hj hjo
                by_cases hjk : j = k
                · rcases hjk with rfl
                  have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
                    rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
                  dsimp only
                  rw [hpk.1, hpk.2, has1_k, hzero_at_k.1]
                  simp only [hnot_sk, ↓reduceIte, hw8v, hwv', hoe_eq]
                  exact Or.inr (Or.inr ⟨by simp, trivial⟩)
                · exact hbt.items j (by omega) hjo
              · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1, hpf]; simp
              · rw [sumPrefix_succ, hbt.sum_s, hpk.2, has1_k, hw8v, hps, hwv']; omega
              · intro hef1
                obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit (by rwa [hpef])
                exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
              · intro hes1
                by_cases hpes1 : prev.es.val = 1
                · obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit hpes1
                  exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
                · have hgt255 : oe.len.val > 255 := by
                    by_contra hle
                    simp [bitOr1, hle, hpes1, hes1] at hbor
                  refine ⟨k, by omega, hko, hact'.2, hact'.1, by rwa [← hoe_eq], ?_⟩
                  rw [hpk.2, has1_k, hw8v, hwv']; omega
          | none =>
            exfalso
            simp only [Bool.false_eq_true, ↓reduceIte] at hos1_spec
            rcases hreach with h0 | ⟨_, -, -, htr⟩
            · exact hnot_stay h0
            · rcases htr with ⟨ef0, hef0, hbor, hwf, -, -, hp⟩ | ⟨es0, hes0, hbor, hws, -, -, hp⟩
              · exact hof1_spec ef0 hef0 (by simpa [hoe_eq] using hbor) (by simpa [hoe_eq] using hwf)
                  (by simpa [hi1v', hoe_eq] using hp)
              · exact hos1_spec es0 hes0 (by simpa [hoe_eq] using hbor) (by simpa [hoe_eq] using hws)
                  (by simpa [hi1v', hoe_eq] using hp)

end DhcpEncode
