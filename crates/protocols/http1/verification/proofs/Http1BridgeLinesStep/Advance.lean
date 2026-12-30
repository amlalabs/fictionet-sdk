import Http1BridgeLinesStep.StartLine

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Bridge (sb)
open Http1ChunkLine (specByte specBytes)
open CodecInputProofs (cnt)
open Http1ChunkLine (if_t if_f)

namespace Http1BridgeLines

set_option autoImplicit false

/-! ## A line ends -/

theorem cast32_val (a : Usize) : (UScalar.cast .U32 a : U32).val = a.val % 4294967296 := by
  rw [UScalar.cast_val_eq]; rfl

theorem rowIs_mk (a b : U32) (c d : Bool) (m : MRow) (ha : a.val = m.start) (hb : b.val = m.stop)
    (hc : c = m.clean) (hd : d = m.bareCr) :
    RowIs { http1.lines.Row.EMPTY with start := a, «end» := b, clean := c, bare_cr := d } m := by
  simp [RowIs, row_EMPTY_eq, ha, hb, hc, hd]

/-- `lines::set_row` as an equation. -/
theorem set_row_eq (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row) :
    http1.lines.set_row rows i r =
      ok (Slice.from (rows.val.set i.val r) (by have := rows.property; simp)) := by
  obtain ⟨out, h, hv⟩ := set_row_spec rows i r
  rw [h]
  congr 1
  apply Slice.ext
  rw [hv, Slice.from_val]

/-- The table with one more row written after the rows found. -/
theorem rows_push {L : Usize} (rows : Array http1.lines.Row L) (sl : Slice http1.lines.Row)
    (hsl : sl.val = rows.val) (ms : List MRow) (k : Nat) (r : http1.lines.Row) (m : MRow)
    (hb : (sl.val.set k r).length ≤ Usize.max)
    (hrows : ∀ i (h : i < ms.length), ∃ hi : i < rows.val.length, RowIs (rows.val[i]'hi) (ms[i]'h))
    (hk : k = ms.length) (hlt : ms.length < L.val) (hr : RowIs r m) :
    ∀ i (h : i < (ms ++ [m]).length),
      ∃ hi : i < (Array.from_slice rows (Slice.from (sl.val.set k r) hb)).val.length,
      RowIs ((Array.from_slice rows (Slice.from (sl.val.set k r) hb)).val[i]'hi)
        ((ms ++ [m])[i]'h) := by
  subst hk
  have hL : rows.val.length = L.val := rows.property
  have hol : (Slice.from (sl.val.set ms.length r) hb).val.length = L.val := by
    rw [Slice.from_val, List.length_set, hsl, hL]
  rw [Array.from_slice_val rows _ hol, Slice.from_val, hsl]
  intro i h
  rw [List.length_append, List.length_singleton] at h
  have hi : i < (rows.val.set ms.length r).length := by rw [List.length_set, hL]; omega
  refine ⟨hi, ?_⟩
  by_cases hm : i < ms.length
  · obtain ⟨hi', hri⟩ := hrows i hm
    have h1 : (rows.val.set ms.length r)[i]'hi = rows.val[i]'hi' := by
      simp only [List.getElem_set]; rw [if_f (by omega)]
    rw [h1, List.getElem_append_left hm]
    exact hri
  · have he : i = ms.length := by omega
    subst he
    have h1 : (rows.val.set ms.length r)[ms.length]'hi = r := by simp
    rw [h1, List.getElem_append_right (by omega)]
    simpa using hr

/-- The scanner after a line's end: at the next line, its state reset. -/
theorem rel_next {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (next : Usize) :
    Rel { st with «at» := next, line := next, phase := .Plain, dirty := false, bare := false } rows
      { s with
        line := next.val, pos := next.val, phase := .plain, dirty := false, bare := false } := by
  obtain ⟨-, -, -, -, -, hfcr, hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp, hstart, hcount,
    hrows⟩ := hrel
  exact ⟨rfl, rfl, rfl, rfl, rfl, hfcr, hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp, hstart,
    hcount, hrows⟩

/-- `Scanner::close`, for a line from `s.line` that ends with a CRLF whose LF
is at `lf`, inside the octets. -/
theorem close_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (lf : Usize)
    (hlf1 : s.line + 1 ≤ lf.val) (hlf2 : lf.val < bytes.val.length)
    (h13 : octet (sb bytes) (lf.val - 1) = 13)
    (hwa : s.started = false → s.wordsAt ≤ lf.val) :
    ∃ f st' rows', http1.lines.Scanner.close st bytes rows bd lf = ok (f, st', rows') ∧
      outOf f = (close (lbOf startLine bd) (sb bytes) L.val s lf.val).1 ∧
      Rel st' rows' (close (lbOf startLine bd) (sb bytes) L.val s lf.val).2 := by
  have hrel0 := hrel
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  have hE : (core.num.Usize.wrapping_sub lf 1#usize).val = lf.val - 1 := by
    rw [wsub _ _ (by simp; omega)]; simp
  have hN : (core.num.Usize.wrapping_add lf 1#usize).val = lf.val + 1 := by
    rw [wadd _ _ (by simp; omega)]; simp
  unfold http1.lines.Scanner.close Http1BridgeLinesModel.close
  simp only [lift, bind_ok]
  generalize core.num.Usize.wrapping_sub lf 1#usize = E at hE ⊢
  generalize core.num.Usize.wrapping_add lf 1#usize = N at hN ⊢
  have hEl : (E = st.line) ↔ (lf.val - 1 = s.line) := by rw [usize_eq, hE, hline]
  obtain ⟨len, hlenE, hlenv⟩ : ∃ len : Usize,
      (if st.bare = true then ok st.first_cr else ok (core.num.Usize.wrapping_sub E st.line)) =
        ok len ∧ len.val = (if s.bare = true then s.firstCr else lf.val - 1 - s.line) := by
    by_cases hb : s.bare = true
    · exact ⟨st.first_cr, by rw [if_t (hbare ▸ hb)], by rw [if_t hb, hfcr]⟩
    · exact ⟨_, by rw [if_f (hbare ▸ hb)], by
        rw [if_f hb, wsub _ _ (by rw [hE, hline]; omega), hE, hline]⟩
  rw [hlenE, bind_ok, Http1Bridge.at_eq, bind_ok, line_over_spec st bd startLine s hprop, bind_ok]
  have hoct : octet (sb bytes) s.line = (Http1Bridge.at16 bytes.val st.line.val).val := by
    rw [← hline, octet_at]
  rw [← hlenv, hoct, hline]
  generalize hF : Http1Bridge.at16 bytes.val s.line = F
  have hrn := rel_next st rows s hrel0 N
  rw [hN] at hrn
  by_cases hs : s.started = true
  · have hst' : st.started = true := hstd ▸ hs
    rw [hst', hs] at hrn
    by_cases hem : lf.val - 1 = s.line
    · have hEq : E = st.line := hEl.mpr hem
      simp only [hst', hEq, hs, hem, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_true]
      by_cases hw : bd.whole = true
      · simp only [hw, ↓reduceIte, lbOf]
        exact ⟨_, _, _, rfl, by simp [outOf, hN], hrn⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, lbOf]
        obtain ⟨sz, hsz, hszv⟩ : ∃ sz : Usize,
            (if bd.counts_end = true then ok N else ok st.line) = ok sz ∧
            sz.val = (if bd.counts_end = true then lf.val + 1 else s.line) := by
          by_cases hc : bd.counts_end = true
          · exact ⟨N, by rw [if_t hc], by rw [if_t hc, hN]⟩
          · exact ⟨st.line, by rw [if_f hc], by rw [if_f hc, hline]⟩
        rw [hsz, bind_ok]
        have hsz2 : (core.num.Usize.wrapping_sub sz st.section).val = sz.val - s.sect := by
          rw [wsub _ _ (by rw [hszv, hsect]; split <;> omega), hsect]
        rw [← hszv]
        by_cases ho : sz.val - s.sect > bd.max_section.val
        · rw [if_t (by rw [gt_iff_lt, UScalar.lt_equiv, hsz2]; exact ho), if_t ho]
          exact ⟨_, _, _, rfl, by simp [outOf, hN], hrn⟩
        · rw [if_f (by rw [gt_iff_lt, UScalar.lt_equiv, hsz2]; exact ho), if_f ho]
          exact ⟨_, _, _, rfl, by simp [outOf, hN], hrn⟩
    · have hEq : ¬ E = st.line := fun h => hem (hEl.mp h)
      have hbq : (lf.val - 1 == s.line) = false := by simpa using hem
      by_cases hlo : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s len.val F.val = true
      · simp only [hst', hEq, hs, hbq, hlo, not_false_eq_true, decide_true, Bool.and_self,
          ↓reduceIte, Bool.not_false]
        exact ⟨_, _, _, rfl, rfl, hrel0⟩
      · have hlo' : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s len.val F.val = false := by
          simpa using hlo
        simp only [hst', hEq, hs, hbq, hlo', not_false_eq_true, decide_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, Bool.not_true]
        have hcP : (decide (¬st.bare = true) && F != UScalar.cast .U16 32#u8 &&
            F != UScalar.cast .U16 9#u8) = (!s.bare && F.val != 32 && F.val != 9) := by
          rw [bne16, bne16, hbare]; simp
        rw [hcP]
        have hcnt : (st.count ≥ L) ↔ s.rows.length ≥ L.val := by
          rw [ge_iff_le, UScalar.le_equiv, hcount]
        by_cases hP : (!s.bare && F.val != 32 && F.val != 9) = true
        · rw [if_t hP, bind_ok]
          simp only [hP, ↓reduceIte]
          by_cases hc : s.rows.length ≥ L.val
          · rw [if_t (hcnt.mpr hc), if_t hc]
            exact ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hsect, rfl, hwa',
              hsp, hfsp, hssp, hstart, hcount, hrows⟩
          · rw [if_f (fun h => hc (hcnt.mp h)), if_f hc]
            simp only [Array.to_slice_mut, set_row_eq, bind_ok]
            have hc' : s.rows.length < L.val := by omega
            refine ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hsect, rfl, hwa',
              hsp, hfsp, hssp, hstart, ?_, ?_⟩
            · dsimp only
              rw [wadd _ _ (by have := usize_le L; simp; omega), hcount]
              simp
            · dsimp only
              refine rows_push rows _ (by simp [Array.to_slice]) s.rows _ _ _ _ hrows hcount hc' ?_
              simp [RowIs, row_EMPTY_eq, cast32_val, hline, hE, hdirty, hbare]
        · rw [if_f hP, bind_ok]
          simp only [hP, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : s.rows.length ≥ L.val
          · rw [if_t (hcnt.mpr hc), if_t hc]
            exact ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hsect, hprop, hwa',
              hsp, hfsp, hssp, hstart, hcount, hrows⟩
          · rw [if_f (fun h => hc (hcnt.mp h)), if_f hc]
            simp only [Array.to_slice_mut, set_row_eq, bind_ok]
            have hc' : s.rows.length < L.val := by omega
            refine ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hsect, hprop, hwa',
              hsp, hfsp, hssp, hstart, ?_, ?_⟩
            · dsimp only
              rw [wadd _ _ (by have := usize_le L; simp; omega), hcount]
              simp
            · dsimp only
              refine rows_push rows _ (by simp [Array.to_slice]) s.rows _ _ _ _ hrows hcount hc' ?_
              simp [RowIs, row_EMPTY_eq, cast32_val, hline, hE, hdirty, hbare]
  · have hs' : s.started = false := by simpa using hs
    have hst' : st.started = false := hstd ▸ hs'
    rw [hst', hs'] at hrn
    simp only [hst', hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hemc : (decide (E = st.line) && decide (st.empties < bd.empties)) =
        ((lf.val - 1 == s.line) && decide (s.empties < (lbOf startLine bd).empties)) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hEl, UScalar.lt_equiv, hemp]
      rfl
    rw [hemc]
    have hrow : ∀ (e : Usize), e.val = lf.val - 1 → RowIs
        { start := UScalar.cast .U32 st.line, «end» := UScalar.cast .U32 e,
          name_end := http1.lines.Row.EMPTY.name_end,
          value_start := http1.lines.Row.EMPTY.value_start,
          value_end := http1.lines.Row.EMPTY.value_end, next := http1.lines.Row.EMPTY.next,
          clean := (decide (¬st.dirty = true) && decide (¬st.bare = true)), bare_cr := st.bare,
          known := http1.lines.Row.EMPTY.known }
        ⟨s.line % 4294967296, (lf.val - 1) % 4294967296, !s.dirty && !s.bare, s.bare⟩ := by
      intro e he
      simp [RowIs, row_EMPTY_eq, cast32_val, hline, he, hdirty, hbare]
    by_cases hB1 :
        ((lf.val - 1 == s.line) && decide (s.empties < (lbOf startLine bd).empties)) = true
    · rw [if_t hB1, if_t hB1]
      have hlt : s.empties < bd.empties.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hB1; exact hB1.2
      refine ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, ?_, rfl, hN, hprop, hN, hsp, hfsp,
        hssp, hstart, hcount, hrows⟩
      dsimp only
      rw [wadd _ _ (by have := usize_le bd.empties; simp; omega), hemp]
      simp
    · rw [if_f hB1, if_f hB1]
      by_cases hw : bd.words = true
      · have hw' : (lbOf startLine bd).words = true := hw
        simp only [hw, hw', ↓reduceIte]
        obtain ⟨st1, hw1, hrel1⟩ := words_spec rows bytes E (by rw [hE]; omega) _ _ hrn
        rw [hw1, bind_ok]
        rw [hE] at hrel1
        generalize hS1 : Http1BridgeLinesModel.words (sb bytes) (lf.val - 1)
          { s with
            line := lf.val + 1, pos := lf.val + 1, phase := .plain, dirty := false,
            bare := false, started := false } = s1 at hrel1 ⊢
        obtain ⟨hl0, -, h10, h20⟩ := hns hs'
        have hWI0 : WI (sb bytes) s.line
            { s with
              line := lf.val + 1, pos := lf.val + 1, phase := .plain, dirty := false,
              bare := false, started := false } :=
          ⟨hl0, hsp2, h10, fun h => h20 (by dsimp only at h; omega)⟩
        obtain ⟨hWI1, -, hwa1⟩ := words_inv (sb bytes) (lf.val - 1) (by rw [sb_length]; omega)
          s.line _ hWI0
        obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape (sb bytes) (lf.val - 1)
          { s with
            line := lf.val + 1, pos := lf.val + 1, phase := .plain, dirty := false,
            bare := false, started := false }
        rw [hS1] at hWI1 hwa1 hsh
        have hwa0 := hwa hs'
        obtain ⟨-, -, hf1, hf2⟩ := hWI1
        have hne : ∀ i, octet (sb bytes) i = 32 → i ≠ lf.val - 1 := by
          intro i hi he; rw [he, h13] at hi; exact absurd hi (by decide)
        have hs1 : 1 ≤ s1.spaces → s.line ≤ s1.firstSp ∧ s1.firstSp < lf.val - 1 := by
          intro h
          obtain ⟨a, b, c⟩ := hf1 h
          have := hne _ c
          dsimp only at hwa1
          exact ⟨a, by omega⟩
        have hs2 : 2 ≤ s1.spaces → s1.firstSp < s1.secondSp ∧ s1.secondSp < lf.val - 1 := by
          intro h
          obtain ⟨a, b, c⟩ := hf2 h
          have := hne _ c
          dsimp only at hwa1
          exact ⟨a, by omega⟩
        have hfc1 : s1.firstCr = s.firstCr := by rw [hsh]
        have hrel1' := hrel1
        obtain ⟨hat1, hline1, hph1, hdirty1, hbare1, hfcr1, hemp1, hstd1, hsect1, hprop1, hwa1',
          hsp1, hfsp1, hssp1, hstart1, hcount1, hrows1⟩ := hrel1'
        have hflaw : ∀ (cr : Usize) (c : Option Nat), cr.val = optMax c →
            ∃ o, http1.lines.Scanner.start_flaw st1 bytes bd st.line E cr = ok o ∧
              o.map flawOf = startFlaw (lbOf startLine bd) (sb bytes) s1 s.line (lf.val - 1) c := by
          intro cr c hcr
          have := start_flaw_spec st1 rows bd startLine bytes s1 hrel1 st.line E cr c hcr
            (by rw [hline, hE]; omega) (by rw [hE]; omega) hlen
            (by rw [hline, hE]; exact hs1) (by rw [hE]; exact hs2)
          rw [hline, hE] at this
          exact this
        obtain ⟨cr, c, hcrE, hcrv, hcv⟩ : ∃ (cr : Usize) (c : Option Nat),
            (if st.bare = true then ok (st1, core.num.Usize.wrapping_add st.line st1.first_cr)
              else ok (st1, core.num.Usize.MAX)) = ok (st1, cr) ∧ cr.val = optMax c ∧
            c = (if s.bare = true then some (s.line + s.firstCr) else none) := by
          by_cases hb : s.bare = true
          · refine ⟨_, _, by rw [if_t (hbare ▸ hb)], ?_, by rw [if_t hb]⟩
            have : s.line + s.firstCr < s.pos := by
              cases hp : s.phase
              · have := hpc (Or.inl hp); simp_all
              · have := hpc (Or.inr hp); simp_all
              · exact (hcr hp).1
              · exact hbr hp
            rw [wadd _ _ (by rw [hline, hfcr1, hfc1]; omega), hline, hfcr1, hfc1]
            rfl
          · refine ⟨_, none, by rw [if_f (hbare ▸ hb)], by simp [optMax], by rw [if_f hb]⟩
        simp only [hcrE, bind_ok, uncurry_apply_pair]
        obtain ⟨o, ho, hov⟩ := hflaw cr c hcrv
        rw [ho, bind_ok]
        rw [← hcv, ← hov]
        rcases o with _ | f
        · simp only [Option.map_none]
          by_cases hwh : bd.whole = true
          · have hwh' : (lbOf startLine bd).whole = true := hwh
            simp only [hwh, hwh', ↓reduceIte]
            exact ⟨_, _, _, rfl, rfl, hat1, hline1, hph1, hdirty1, hbare1, hfcr1, hemp1, rfl,
              hsect1,
              hprop1, hwa1', hsp1, hfsp1, hssp1, hrow E hE, hcount1, hrows1⟩
          · have hwh' : ¬ (lbOf startLine bd).whole = true := hwh
            simp only [hwh, hwh', Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, _, _, rfl, rfl, hat1, hline1, hph1, hdirty1, hbare1, hfcr1, hemp1, rfl, hN,
              hprop1, hwa1', hsp1, hfsp1, hssp1, hrow E hE, hcount1, hrows1⟩
        · simp only [Option.map_some]
          exact ⟨_, _, _, rfl, rfl, hrel1⟩
      · have hw' : ¬ (lbOf startLine bd).words = true := hw
        simp only [hw, hw', Bool.false_eq_true, ↓reduceIte]
        by_cases hwh : bd.whole = true
        · have hwh' : (lbOf startLine bd).whole = true := hwh
          simp only [hwh, hwh', ↓reduceIte]
          exact ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hsect, hprop, hwa', hsp,
            hfsp, hssp, hrow E hE, hcount, hrows⟩
        · have hwh' : ¬ (lbOf startLine bd).whole = true := hwh
          simp only [hwh, hwh', Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, _, _, rfl, rfl, hN, hN, rfl, rfl, rfl, hfcr, hemp, rfl, hN, hprop, hwa', hsp,
            hfsp, hssp, hrow E hE, hcount, hrows⟩


/-! ## One move inside a line -/

/-- Moving the position on, outside the CR phase, inside the octets, keeps `WF`. -/
theorem wf_move (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (hc : s.phase ≠ .cr) (a : Nat)
    (ha : s.pos ≤ a) (hal : a ≤ w.length) : WF w L { s with pos := a } := by
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  refine ⟨hlen, hal, by dsimp only; omega, hsl, fun h => absurd h hc, ?_, hpc, hsp2, ?_, hrl⟩
  · intro h; have := hbr h; dsimp only; omega
  · intro h
    obtain ⟨a1, a2, a3, a4⟩ := hns h
    refine ⟨a1, ?_, a3, a4⟩
    simp only [startLength] at a2 ⊢
    have : (s.phase == Ph.cr) = false := by simpa [ph_beq] using hc
    rw [this] at a2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at a2 ⊢
    omega

/-- The octets a move looks at: those of the window from the position on. -/
theorem rest_spec (bytes : Slice U8) (e at_ : Usize) (he : e.val ≤ bytes.val.length) :
    ∃ rest, (do let s ← http1.class.part bytes 0#usize e; http1.class.tail s at_) = ok rest ∧
      rest.val = (bytes.val.take e.val).drop at_.val := by
  obtain ⟨p, hp, hpv⟩ := Http1Bridge.part_spec bytes 0#usize e
  obtain ⟨t, ht, htv⟩ := Http1Bridge.tail_spec p at_
  refine ⟨t, by rw [hp, bind_ok, ht], ?_⟩
  rw [htv, hpv]
  simp [Http1Bridge.range, he]

/-- `Scanner::advance`, from a position inside the window. -/
theorem advance_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (e : Usize)
    (he : e.val ≤ bytes.val.length) (hpe : s.pos < e.val) :
    ∃ f st' rows', http1.lines.Scanner.advance st bytes rows bd e = ok (f, st', rows') ∧
      outOf f = (advance (lbOf startLine bd) (sb bytes) L.val s e.val).1 ∧
      Rel st' rows' (advance (lbOf startLine bd) (sb bytes) L.val s e.val).2 := by
  have hrel0 := hrel
  have hwf0 := hwf
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.advance advance
  obtain ⟨p, hp, hpv⟩ := Http1Bridge.part_spec bytes 0#usize e
  obtain ⟨rest, hr, hrv⟩ := Http1Bridge.tail_spec p st.at
  rw [hp, bind_ok, hr, bind_ok]
  have hrest : rest.val = (bytes.val.take e.val).drop s.pos := by
    rw [hrv, hpv, hat]; simp [Http1Bridge.range, he]
  have hrange : range (sb bytes) s.pos e.val = specBytes rest.val := by rw [range_sb, hrest]
  rw [hrange, ← hph]
  have hrl : rest.val.length = e.val - s.pos := by rw [hrest]; simp; omega
  revert hph hcr hbr hpc
  cases st.phase <;> intro hph hcr hbr hpc <;> simp only [phOf] at hph ⊢
  · -- Plain
    obtain ⟨i, hi, hiv⟩ := Http1Bridge.scan_spec
      http1.class.FieldByte.Insts.Fictionet_codecAsciiClass _ Http1Bridge.FieldByte_has rest 0#usize
    rw [hi, bind_ok]
    simp only [lift, bind_ok, Http1Bridge.at_eq]
    have hlead : lead Http1Bridge.fieldByte (specBytes rest.val) = i.val := by
      rw [lead_specBytes, hiv]; simp
    rw [hlead]
    have hle : i.val ≤ e.val - s.pos := by
      have := CodecInputProofs.cnt_le (fun b => Http1Bridge.fieldByte (specByte b)) rest.val
      have h0 : (0#usize).val = 0 := by simp
      rw [hiv, h0, List.drop_zero]; omega
    have hi1 : (core.num.Usize.wrapping_add st.at i).val = s.pos + i.val := by
      rw [wadd _ _ (by rw [hat]; have := usize_le e; omega), hat]
    generalize core.num.Usize.wrapping_add st.at i = A at hi1 ⊢
    have hlf : s.pos + i.val < bytes.val.length →
        (core.num.Usize.wrapping_add A 1#usize).val = s.pos + i.val + 1 := by
      intro inside
      rw [wadd _ _ (by rw [hi1]; simp; omega), hi1]; simp
    generalize core.num.Usize.wrapping_add A 1#usize = LF at hlf ⊢
    have hcond : (decide (LF < e) &&
        decide (Http1Bridge.at16 bytes.val A.val = UScalar.cast .U16 13#u8)
        && decide (Http1Bridge.at16 bytes.val LF.val = UScalar.cast .U16 10#u8)) = true ↔
        (s.pos + i.val + 1 < e.val ∧ octet (sb bytes) (s.pos + i.val) = 13 ∧
          octet (sb bytes) (s.pos + i.val + 1) = 10) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, eq16, lit13, lit10,
        octet_sb, ← at16_val, hi1, and_assoc]
      by_cases inside : s.pos + i.val < bytes.val.length
      · rw [hlf inside]
      · rw [Http1Bridge.at16_ge _ _ (by omega)]
        simp
    have hrelA : Rel { st with «at» := A, phase := .Plain } rows
        { s with pos := s.pos + i.val, phase := .plain } :=
      ⟨hi1, hline, rfl, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
        hstart, hcount, hrows⟩
    have hwfA : WF (sb bytes) L.val { s with pos := s.pos + i.val, phase := .plain } := by
      have := wf_move _ _ s hwf0 (by rw [← hph]; decide) (s.pos + i.val) (by omega)
        (by rw [sb_length]; omega)
      rw [← hph] at this
      exact this
    by_cases hc : s.pos + i.val + 1 < e.val ∧ octet (sb bytes) (s.pos + i.val) = 13 ∧
        octet (sb bytes) (s.pos + i.val + 1) = 10
    · rw [if_t (hcond.mpr hc), if_t hc]
      have hlf := hlf (by omega)
      have := close_spec _ rows bd startLine bytes _ hrelA hwfA LF (by rw [hlf]; dsimp only; omega)
        (by rw [hlf]; omega) (by rw [hlf]; simpa using hc.2.1)
        (by
          intro h
          obtain ⟨-, h2, -⟩ := hns h
          simp only [startLength, ← hph, ph_beq] at h2
          rw [hlf]; dsimp only; simp at h2; omega)
      rw [hlf] at this
      exact this
    · rw [if_f (fun h => hc (hcond.mp h)), if_f hc]
      obtain ⟨f, st', hs, h1, h2⟩ := stop_spec _ rows bytes _ hrelA (by dsimp only; omega) e
      simp only [hs, bind_ok, uncurry_apply_pair]
      exact ⟨_, _, _, rfl, h1, h2⟩
  · -- Control
    obtain ⟨i, hi, hiv⟩ := Http1Bridge.scan_spec
      http1.class.NotCrLf.Insts.Fictionet_codecAsciiClass _ Http1Bridge.NotCrLf_has rest 0#usize
    rw [hi, bind_ok]
    simp only [lift, bind_ok]
    have h0 : (0#usize).val = 0 := by simp
    have hlead : lead (fun x => x != bCR && x != bLF) (specBytes rest.val) = i.val := by
      rw [lead_specBytes, hiv, h0, List.drop_zero]
    rw [hlead]
    have hle : i.val ≤ e.val - s.pos := by
      have := CodecInputProofs.cnt_le
        (fun b => specByte b != Http1Spec.bCR && specByte b != Http1Spec.bLF) rest.val
      rw [hiv, h0, List.drop_zero]; omega
    have hi1 : (core.num.Usize.wrapping_add st.at i).val = s.pos + i.val := by
      rw [wadd _ _ (by rw [hat]; have := usize_le e; omega), hat]
    generalize core.num.Usize.wrapping_add st.at i = A at hi1 ⊢
    have hrelA : Rel { st with «at» := A, phase := .Control } rows
        { s with pos := s.pos + i.val, phase := .control } :=
      ⟨hi1, hline, rfl, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
        hstart, hcount, hrows⟩
    obtain ⟨f, st', hs, h1, h2⟩ := stop_spec _ rows bytes _ hrelA (by dsimp only; omega) e
    simp only [hs, bind_ok, uncurry_apply_pair]
    exact ⟨_, _, _, rfl, h1, h2⟩
  · -- Cr
    simp only [lift, bind_ok, Http1Bridge.at_eq]
    have h0 : (0#usize).val = 0 := by simp
    have hoct : octet (specBytes rest.val) 0 = (Http1Bridge.at16 rest.val (0#usize).val).val := by
      rw [octet_specBytes, at16_val, h0]
    rw [hoct]
    have hc := hcr hph.symm
    by_cases h10 : (Http1Bridge.at16 rest.val (0#usize).val).val = 10
    · rw [if_t (by rw [eq16, lit10]; exact h10), if_t h10]
      have := close_spec st rows bd startLine bytes s hrel0 hwf0 st.at (by rw [hat]; omega)
        (by rw [hat]; omega) (by rw [hat]; exact hc.2)
        (by
          intro h
          obtain ⟨-, h2, -⟩ := hns h
          simp only [startLength, ← hph, ph_beq] at h2
          rw [hat]; simp at h2; omega)
      rw [hat] at this
      exact this
    · rw [if_f (by rw [eq16, lit10]; exact h10), if_f h10]
      by_cases h13 : (Http1Bridge.at16 rest.val (0#usize).val).val = 13
      · rw [if_t (by rw [eq16, lit13]; exact h13), if_t h13]
        refine ⟨_, _, _, rfl, rfl, ?_, hline, rfl, hdirty, rfl, hfcr, hemp, hstd, hsect, hprop,
          hwa',
          hsp, hfsp, hssp, hstart, hcount, hrows⟩
        dsimp only
        rw [wadd _ _ (by rw [hat]; have := usize_le e; simp; omega), hat]
        simp
      · rw [if_f (by rw [eq16, lit13]; exact h13), if_f h13]
        by_cases h256 : (Http1Bridge.at16 rest.val (0#usize).val).val ≠ 256
        · have h256' : (Http1Bridge.at16 rest.val (0#usize).val != 256#u16) = true := by
            rw [bne_iff_ne, Ne, u16_eq_iff]; simpa using h256
          rw [if_t h256', if_t h256]
          exact ⟨_, _, _, rfl, rfl, hat, hline, rfl, hdirty, rfl, hfcr, hemp, hstd, hsect, hprop,
            hwa', hsp, hfsp, hssp, hstart, hcount, hrows⟩
        · have h256' : ¬ (Http1Bridge.at16 rest.val (0#usize).val != 256#u16) = true := by
            rw [bne_iff_ne, Ne, u16_eq_iff]; simpa using h256
          rw [if_f h256', if_f h256]
          exact ⟨_, _, _, rfl, rfl, hrel0⟩
  · -- Bare
    obtain ⟨i, hi, hiv⟩ := Http1Bridge.scan_spec
      http1.class.NotLf.Insts.Fictionet_codecAsciiClass _ Http1Bridge.NotLf_has rest 0#usize
    rw [hi, bind_ok]
    simp only [lift, bind_ok]
    have h0 : (0#usize).val = 0 := by simp
    have hlead : lead (· != bLF) (specBytes rest.val) = i.val := by
      rw [lead_specBytes, hiv, h0, List.drop_zero]
    rw [hlead]
    have hle : i.val ≤ e.val - s.pos := by
      have := CodecInputProofs.cnt_le (fun b => specByte b != Http1Spec.bLF) rest.val
      rw [hiv, h0, List.drop_zero]; omega
    have hb := hbr hph.symm
    have hi1 : (core.num.Usize.wrapping_add st.at i).val = s.pos + i.val := by
      rw [wadd _ _ (by rw [hat]; have := usize_le e; omega), hat]
    generalize core.num.Usize.wrapping_add st.at i = A at hi1 ⊢
    have hA1 : (core.num.Usize.wrapping_sub A 1#usize).val = s.pos + i.val - 1 := by
      rw [wsub _ _ (by rw [hi1]; simp; omega), hi1]; simp
    have hrelA : Rel { st with «at» := A, phase := .Bare } rows
        { s with pos := s.pos + i.val, phase := .bare } :=
      ⟨hi1, hline, rfl, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
        hstart, hcount, hrows⟩
    have h13 : (Http1Bridge.at16 bytes.val (core.num.Usize.wrapping_sub A 1#usize).val =
        UScalar.cast .U16 13#u8) ↔ octet (sb bytes) (s.pos + i.val - 1) = 13 := by
      rw [eq16, lit13, octet_sb, ← at16_val, hA1]
    simp only [Http1Bridge.at_eq, bind_ok]
    by_cases hge : s.pos + i.val ≥ e.val
    · rw [if_t (by rw [ge_iff_le, UScalar.le_equiv, hi1]; exact hge), if_t hge]
      by_cases hc : octet (sb bytes) (s.pos + i.val - 1) = 13
      · rw [if_t (h13.mpr hc), if_t hc]
        exact ⟨_, _, _, rfl, rfl, hi1, hline, rfl, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop,
          hwa', hsp, hfsp, hssp, hstart, hcount, hrows⟩
      · rw [if_f (fun h => hc (h13.mp h)), if_f hc]
        exact ⟨_, _, _, rfl, rfl, hrelA⟩
    · rw [if_f (by rw [ge_iff_le, UScalar.le_equiv, hi1]; exact hge), if_f hge]
      by_cases hc : octet (sb bytes) (s.pos + i.val - 1) = 13
      · rw [if_t (h13.mpr hc), if_t hc]
        have hwfA : WF (sb bytes) L.val { s with pos := s.pos + i.val, phase := .bare } := by
          have := wf_move _ _ s hwf0 (by rw [← hph]; decide) (s.pos + i.val) (by omega)
            (by rw [sb_length]; omega)
          rw [← hph] at this
          exact this
        have := close_spec _ rows bd startLine bytes _ hrelA hwfA A (by rw [hi1]; dsimp only; omega)
          (by rw [hi1]; omega) (by rw [hi1]; exact hc)
          (by
            intro h
            obtain ⟨-, h2, -⟩ := hns h
            simp only [startLength, ← hph, ph_beq] at h2
            rw [hi1]; simp at h2; dsimp only; omega)
        rw [hi1] at this
        exact this
      · rw [if_f (fun h => hc (h13.mp h)), if_f hc]
        exact ⟨_, _, _, rfl, rfl, hrelA⟩

/-! ## The model keeps `WF` and moves on -/

/-- A line that ends in the model leaves the scan, when it goes on, at the
next line's first octet, with `WF`. -/
theorem close_wf (B : LB) (w : Bytes) (L : Nat) (s : MS) (lf : Nat) (hwf : WF w L s)
    (hlf1 : s.line + 1 ≤ lf) (hlf2 : lf < w.length) (h13 : octet w (lf - 1) = 13)
    (hwa : s.started = false → s.wordsAt ≤ lf) :
    (close B w L s lf).1 = .more →
      WF w L (close B w L s lf).2 ∧ (close B w L s lf).2.pos = lf + 1 ∧
        (close B w L s lf).2.phase = .plain := by
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  have hb : ∀ (em sect wa sp f1 f2 : Nat) (st pr : Bool) (st0 : MRow) (rs : List MRow),
      sect ≤ lf + 1 → sp ≤ 2 → rs.length ≤ L →
      (st = false → lf + 1 ≤ wa ∧ wa ≤ lf + 1 ∧ sp = 0) →
      WF w L ⟨lf + 1, lf + 1, .plain, false, false, s.firstCr, em, st, sect, pr, wa, sp, f1, f2,
        st0, rs⟩ := by
    intro em sect wa sp f1 f2 st pr st0 rs h1 h2 h3 h4
    refine ⟨hlen, ?_, ?_, h1, ?_, ?_, ?_, h2, ?_, h3⟩ <;> dsimp only
    · omega
    · omega
    · intro h; cases h
    · intro h; cases h
    · intro _; rfl
    · intro h
      obtain ⟨a, b, c⟩ := h4 h
      refine ⟨a, ?_, fun h => by omega, fun h => by omega⟩
      simp only [startLength, ph_beq]; simp; omega
  have hsp0 : s.started = false → lf - 1 = s.line → s.spaces = 0 := by
    intro h he
    obtain ⟨-, -, h1, -⟩ := hns h
    have := hwa h
    by_contra hne
    obtain ⟨a, b, c⟩ := h1 (by omega)
    have : s.firstSp = lf - 1 := by omega
    rw [this, h13] at c
    exact absurd c (by decide)
  unfold close
  dsimp only
  by_cases hs : s.started = true
  · by_cases hem : lf - 1 = s.line
    · simp only [hs, hem, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      split
      · intro h; simp at h
      · split <;> split <;> (intro h; simp at h)
    · have hbq : (lf - 1 == s.line) = false := by simpa using hem
      simp only [hs, hbq, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      by_cases hlo : Http1BridgeLinesModel.lineOver B s
          (if s.bare = true then s.firstCr else lf - 1 - s.line) (octet w s.line) = true
      · simp only [hlo, ↓reduceIte]; intro h; simp at h
      · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
        by_cases hP : (!s.bare && octet w s.line != 32 && octet w s.line != 9) = true
        · simp only [hP, ↓reduceIte]
          by_cases hc : s.rows.length ≥ L
          · simp only [hc, ↓reduceIte]; intro h; simp at h
          · simp only [hc, ↓reduceIte]
            intro _
            refine ⟨hb _ _ _ _ _ _ _ _ _ _ (by omega) hsp2 (by simp; omega) (by simp), by simp,
              by simp⟩
        · simp only [hP, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : s.rows.length ≥ L
          · simp only [hc, ↓reduceIte]; intro h; simp at h
          · simp only [hc, ↓reduceIte]
            intro _
            refine ⟨hb _ _ _ _ _ _ _ _ _ _ (by omega) hsp2 (by simp; omega) (by simp), by simp,
              by simp⟩
  · have hs' : s.started = false := by simpa using hs
    simp only [hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    by_cases hE : ((lf - 1 == s.line) && decide (s.empties < B.empties)) = true
    · rw [if_t hE]
      intro _
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
      refine ⟨hb _ _ _ _ _ _ _ _ _ _ (le_refl _) hsp2 hrl ?_, by simp, by simp⟩
      intro _
      exact ⟨le_refl _, le_refl _, hsp0 hs' hE.1⟩
    · rw [if_f hE]
      have hWI : WI w s.line ⟨lf + 1, lf + 1, .plain, false, false, s.firstCr, s.empties, false,
          s.sect, s.proper, s.wordsAt, s.spaces, s.firstSp, s.secondSp, s.start, s.rows⟩ := by
        obtain ⟨a, -, c, d⟩ := hns hs'
        exact ⟨a, hsp2, c, fun h => d (by dsimp only at h; omega)⟩
      by_cases hw : B.words = true
      · simp only [hw, ↓reduceIte]
        have hsp1 := (words_inv w (lf - 1) (by omega) s.line _ hWI).1.2.1
        obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape w (lf - 1) ⟨lf + 1, lf + 1, .plain, false,
          false, s.firstCr, s.empties, false, s.sect, s.proper, s.wordsAt, s.spaces, s.firstSp,
          s.secondSp, s.start, s.rows⟩
        rw [hsh] at hsp1 ⊢
        by_cases hbr' : s.bare = true
        · simp only [hbr', ↓reduceIte]
          split
          · intro h; simp at h
          · intro _
            refine ⟨hb _ _ _ _ _ _ _ _ _ _ ?_ hsp1 hrl (by simp), by simp, by simp⟩
            split <;> omega
        · simp only [hbr', Bool.false_eq_true, ↓reduceIte]
          split
          · intro h; simp at h
          · intro _
            refine ⟨hb _ _ _ _ _ _ _ _ _ _ ?_ hsp1 hrl (by simp), by simp, by simp⟩
            split <;> omega
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        intro _
        refine ⟨hb _ _ _ _ _ _ _ _ _ _ ?_ hsp2 hrl (by simp), by simp, by simp⟩
        split <;> omega

/-- What is left to read: each octet twice, and a CR whose phase is not left
yet once. Each turn of the loop that goes on takes some of it. -/
def mu (w : Bytes) (s : MS) : Nat := 2 * (w.length - s.pos) + (if s.phase = .cr then 1 else 0)

/-- The model's `stop`, from a run in `Plain` or `Control`: it keeps `WF`,
and takes from `mu` when an octet is left in the window. -/
theorem stop_wf (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s)
    (hph : s.phase = .plain ∨ s.phase = .control) (e : Nat) (he : e ≤ w.length) :
    ((Http1BridgeLinesModel.stop w s e).1 = .more →
      WF w L (Http1BridgeLinesModel.stop w s e).2 ∧
        mu w (Http1BridgeLinesModel.stop w s e).2 + (if s.pos < e then 1 else 0) ≤ mu w s) ∧
    ((Http1BridgeLinesModel.stop w s e).1 = .bareLF →
      WF w L (Http1BridgeLinesModel.stop w s e).2 ∧
        (Http1BridgeLinesModel.stop w s e).2.pos < w.length) := by
  have hwf0 := hwf
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  have hbf := hpc hph
  have hnc : s.phase ≠ .cr := by rcases hph with h | h <;> rw [h] <;> decide
  have hmu : mu w s = 2 * (w.length - s.pos) := by simp [mu, hnc]
  have hsl' : startLength s = s.pos - s.line := by
    have : (s.phase == Ph.cr) = false := by simpa [ph_beq] using hnc
    simp [startLength, this]
  unfold Http1BridgeLinesModel.stop
  by_cases hge : s.pos ≥ e
  · simp only [hge, ↓reduceIte]
    refine ⟨fun _ => ⟨hwf0, ?_⟩, fun h => by simp at h⟩
    simp only [show ¬ s.pos < e from by omega, ↓reduceIte]; omega
  · simp only [hge, ↓reduceIte]
    by_cases h13 : octet w s.pos = 13
    · simp only [h13, ↓reduceIte]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp at h⟩
      · refine ⟨hlen, ?_, ?_, hsl, ?_, ?_, ?_, hsp2, ?_, hrl⟩ <;> dsimp only
        · omega
        · omega
        · intro _; refine ⟨by omega, ?_⟩; simpa using h13
        · intro h; cases h
        · intro h; rcases h with h | h <;> cases h
        · intro h
          obtain ⟨a, b, c, d⟩ := hns h
          refine ⟨a, ?_, c, d⟩
          rw [hsl'] at b
          simp [startLength]; omega
      · simp only [mu, if_t (show s.pos < e from by omega)]; simp; omega
    · simp only [h13, ↓reduceIte]
      by_cases h10 : octet w s.pos = 10
      · simp only [h10, ↓reduceIte]
        exact ⟨fun h => by simp at h, fun _ => ⟨hwf0, by omega⟩⟩
      · simp only [h10, ↓reduceIte]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp at h⟩
        · refine ⟨hlen, ?_, ?_, hsl, ?_, ?_, ?_, hsp2, ?_, hrl⟩ <;> dsimp only
          · omega
          · omega
          · intro h; cases h
          · intro h; cases h
          · intro _; exact hbf
          · intro h
            obtain ⟨a, b, c, d⟩ := hns h
            refine ⟨a, ?_, c, d⟩
            rw [hsl'] at b
            simp [startLength, ph_beq]; omega
        · simp only [mu, if_t (show s.pos < e from by omega)]; simp; omega

/-- A line's end never gives a bare LF. -/
theorem close_ne_bareLF (B : LB) (w : Bytes) (L : Nat) (s : MS) (lf : Nat) :
    (close B w L s lf).1 ≠ .bareLF := by
  unfold close
  dsimp only
  repeat' split
  all_goals simp

theorem octet_lt (w : Bytes) (i : Nat) (h : i < w.length) : octet w i < 256 := by
  unfold octet
  rw [List.getElem?_eq_getElem h]
  exact (w[i]'h).toNat_lt

theorem range_octet0 (w : Bytes) (a e : Nat) (hae : a < e) :
    octet (range w a e) 0 = octet w a := by
  unfold octet range
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
  simp

/-- One move of the model from a `WF` state with an octet left in the
window: when the scan goes on, `WF` holds and `mu` went down; a bare LF
leaves a `WF` state. -/
theorem advance_wf (B : LB) (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (e : Nat)
    (he : e ≤ w.length) (hpe : s.pos < e) :
    ((advance B w L s e).1 = .more →
      WF w L (advance B w L s e).2 ∧ mu w (advance B w L s e).2 < mu w s) ∧
    ((advance B w L s e).1 = .bareLF →
      WF w L (advance B w L s e).2 ∧ (advance B w L s e).2.pos < w.length) := by
  have hwf0 := hwf
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  unfold advance
  dsimp only
  cases hp : s.phase
  · -- Plain
    dsimp only
    have hle := lead_le Http1Bridge.fieldByte (range w s.pos e)
    rw [range_length w _ _ he] at hle
    generalize lead Http1Bridge.fieldByte (range w s.pos e) = k at hle ⊢
    have hwfA := wf_move w L s hwf0 (by rw [hp]; decide) (s.pos + k) (by omega) (by omega)
    rw [hp] at hwfA
    have hmu : mu w s = 2 * (w.length - s.pos) := by simp [mu, hp]
    by_cases hc : s.pos + k + 1 < e ∧ octet w (s.pos + k) = 13 ∧ octet w (s.pos + k + 1) = 10
    · rw [if_t hc]
      have hc2 := close_wf B w L _ (s.pos + k + 1) hwfA (by dsimp only; omega) (by omega)
        (by simpa using hc.2.1)
        (by
          intro h
          obtain ⟨-, h2, -⟩ := hns h
          have : (s.phase == Ph.cr) = false := by rw [hp]; rfl
          simp only [startLength, this] at h2
          dsimp only; simp at h2; omega)
      refine ⟨fun h => ?_, fun h => absurd h (close_ne_bareLF _ _ _ _ _)⟩
      obtain ⟨h1, h2, h3⟩ := hc2 h
      refine ⟨h1, ?_⟩
      simp only [mu, h2, h3]; simp; omega
    · rw [if_f hc]
      obtain ⟨h1, h2⟩ := stop_wf w L _ hwfA (by left; rfl) e he
      refine ⟨fun h => ?_, h2⟩
      obtain ⟨h3, h4⟩ := h1 h
      refine ⟨h3, ?_⟩
      have : mu w { s with pos := s.pos + k, phase := .plain } = 2 * (w.length - (s.pos + k)) := by
        simp [mu]
      rw [this] at h4
      dsimp only at h4
      split at h4 <;> omega
  · -- Control
    dsimp only
    have hle := lead_le (fun x => x != bCR && x != bLF) (range w s.pos e)
    rw [range_length w _ _ he] at hle
    generalize lead (fun x => x != bCR && x != bLF) (range w s.pos e) = k at hle ⊢
    have hwfA := wf_move w L s hwf0 (by rw [hp]; decide) (s.pos + k) (by omega) (by omega)
    rw [hp] at hwfA
    have hmu : mu w s = 2 * (w.length - s.pos) := by simp [mu, hp]
    obtain ⟨h1, h2⟩ := stop_wf w L _ hwfA (by right; rfl) e he
    refine ⟨fun h => ?_, h2⟩
    obtain ⟨h3, h4⟩ := h1 h
    refine ⟨h3, ?_⟩
    have : mu w { s with pos := s.pos + k, phase := .control } = 2 * (w.length - (s.pos + k)) := by
      simp [mu]
    rw [this] at h4
    dsimp only at h4
    split at h4 <;> omega
  · -- Cr
    dsimp only
    obtain ⟨hc1, hc2⟩ := hcr hp
    have hmu : mu w s = 2 * (w.length - s.pos) + 1 := by simp [mu, hp]
    rw [range_octet0 w _ _ hpe]
    have hsl' : startLength s = s.pos - s.line - 1 := by
      have : (s.phase == Ph.cr) = true := by rw [hp]; rfl
      simp [startLength, this]
    by_cases h10 : octet w s.pos = 10
    · rw [if_t h10]
      have hc3 := close_wf B w L s s.pos hwf0 (by omega) (by omega) hc2
        (by intro h; obtain ⟨-, h2, -⟩ := hns h; rw [hsl'] at h2; omega)
      refine ⟨fun h => ?_, fun h => absurd h (close_ne_bareLF _ _ _ _ _)⟩
      obtain ⟨h1, h2, h3⟩ := hc3 h
      refine ⟨h1, ?_⟩
      simp only [mu, h2, h3]; simp; omega
    · rw [if_f h10]
      by_cases h13 : octet w s.pos = 13
      · rw [if_t h13]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp at h⟩
        · refine ⟨hlen, ?_, ?_, hsl, ?_, ?_, ?_, hsp2, ?_, hrl⟩ <;> dsimp only
          · omega
          · omega
          · intro _; exact ⟨by omega, by simpa using h13⟩
          · intro h; cases h
          · intro h; rcases h with h | h <;> cases h
          · intro h
            obtain ⟨a, b, c, d⟩ := hns h
            refine ⟨a, ?_, c, d⟩
            rw [hsl'] at b
            simp [startLength]; omega
        · simp only [mu]; simp; omega
      · rw [if_f h13]
        have h256 : octet w s.pos ≠ 256 := by have := octet_lt w s.pos (by omega); omega
        rw [if_t h256]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp at h⟩
        · refine ⟨hlen, hpos, hlp, hsl, ?_, ?_, ?_, hsp2, ?_, hrl⟩ <;> dsimp only
          · intro h; cases h
          · intro _; omega
          · intro h; rcases h with h | h <;> cases h
          · intro h
            obtain ⟨a, b, c, d⟩ := hns h
            refine ⟨a, ?_, c, d⟩
            rw [hsl'] at b
            simp [startLength]; omega
        · simp [mu, hp]
  · -- Bare
    dsimp only
    have hb := hbr hp
    have hle := lead_le (· != bLF) (range w s.pos e)
    rw [range_length w _ _ he] at hle
    generalize lead (· != bLF) (range w s.pos e) = k at hle ⊢
    have hwfA := wf_move w L s hwf0 (by rw [hp]; decide) (s.pos + k) (by omega) (by omega)
    rw [hp] at hwfA
    have hmu : mu w s = 2 * (w.length - s.pos) := by simp [mu, hp]
    have hsl' : startLength s = s.pos - s.line := by
      have : (s.phase == Ph.cr) = false := by rw [hp]; rfl
      simp [startLength, this]
    by_cases hge : s.pos + k ≥ e
    · rw [if_t hge]
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      by_cases h13 : octet w (s.pos + k - 1) = 13
      · rw [if_t h13]
        refine ⟨?_, ?_⟩
        · refine ⟨hlen, ?_, ?_, hsl, ?_, ?_, ?_, hsp2, ?_, hrl⟩ <;> dsimp only
          · omega
          · omega
          · intro _; exact ⟨by omega, h13⟩
          · intro h; cases h
          · intro h; rcases h with h | h <;> cases h
          · intro h
            obtain ⟨a, b, c, d⟩ := hns h
            refine ⟨a, ?_, c, d⟩
            rw [hsl'] at b
            simp [startLength]; omega
        · simp only [mu]; simp; omega
      · rw [if_f h13]
        refine ⟨hwfA, ?_⟩
        simp only [mu]; simp; omega
    · rw [if_f hge]
      by_cases h13 : octet w (s.pos + k - 1) = 13
      · rw [if_t h13]
        have hc3 := close_wf B w L _ (s.pos + k) hwfA (by dsimp only; omega) (by omega) h13
          (by
            intro h
            obtain ⟨-, h2, -⟩ := hns h
            rw [hsl'] at h2
            dsimp only; omega)
        refine ⟨fun h => ?_, fun h => absurd h (close_ne_bareLF _ _ _ _ _)⟩
        obtain ⟨h1, h2, h3⟩ := hc3 h
        refine ⟨h1, ?_⟩
        simp only [mu, h2, h3]; simp; omega
      · rw [if_f h13]
        exact ⟨fun h => by simp at h, fun _ => ⟨hwfA, by dsimp only; omega⟩⟩


end Http1BridgeLines
