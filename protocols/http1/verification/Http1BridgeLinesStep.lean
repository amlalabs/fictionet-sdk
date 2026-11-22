import Http1BridgeLines

/-! # Bridge: `lines.rs`, each method of `Scanner` computes the model

One theorem per translated method of `Scanner` (and `row`, `set_row`): it
returns `ok`, and under `Rel` (and `WF` where a position is compared or
subtracted) its result is the function of the same name in
`Http1BridgeLinesModel`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Bridge (sb)
open Http1ChunkLine (specByte specBytes)
open CodecInputProofs (cnt)
open Http1ChunkLine (if_t if_f)

namespace Http1BridgeLines

set_option autoImplicit false

/-! ## Numbers -/

theorem sat_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min (a.val + b.val) Usize.max := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]

theorem wadd (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := Http1Bridge.wadd_val a b h

theorem wsub (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := Http1Bridge.wsub_val a b h

theorem usize_le (a : Usize) : a.val ≤ Usize.max := by scalar_tac

theorem len_le (bytes : Slice U8) : bytes.val.length ≤ Usize.max := by scalar_tac

theorem usize_eq (a b : Usize) : (a = b) ↔ a.val = b.val := UScalar.eq_equiv a b

theorem max_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

theorem dec_beq (a b : Nat) : decide (a = b) = (a == b) := rfl

theorem max_val : (core.num.Usize.MAX).val = Usize.max := by
  simp [core.num.Usize.MAX]

/-! ## Octets -/

theorem sb_length (bytes : Slice U8) : (sb bytes).length = bytes.val.length := by
  simp [sb, specBytes]

theorem specByte_toNat (b : U8) : (specByte b).toNat = b.val := by
  have hb : b.val < 256 := by scalar_tac
  simp [specByte, Nat.mod_eq_of_lt hb]

theorem octet_specBytes (l : List U8) (i : Nat) :
    octet (specBytes l) i = Http1Bridge.atVal l i := by
  unfold octet Http1Bridge.atVal
  simp only [specBytes, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some b => simp [specByte_toNat]

theorem octet_sb (bytes : Slice U8) (i : Nat) :
    octet (sb bytes) i = Http1Bridge.atVal bytes.val i :=
  octet_specBytes bytes.val i

theorem at16_val (l : List U8) (i : Nat) : (Http1Bridge.at16 l i).val = Http1Bridge.atVal l i := by
  unfold Http1Bridge.at16 Http1Bridge.atVal
  cases l[i]? with
  | none => rfl
  | some b => exact Http1Bridge.cast16_val b

theorem cast16_lit (k : U8) : ((UScalar.cast .U16 k : U16)).val = k.val := Http1Bridge.cast16_val k

theorem u16_eq_iff (a b : U16) : (a = b) ↔ a.val = b.val := UScalar.eq_equiv a b

theorem lead_specBytes (p : Http1Spec.Byte → Bool) (l : List U8) :
    lead p (specBytes l) = cnt (fun b => p (specByte b)) l := by
  simp only [lead, specBytes, List.takeWhile_map, List.length_map, cnt]
  rfl

theorem range_sb (bytes : Slice U8) (a e : Nat) :
    range (sb bytes) a e = specBytes ((bytes.val.take e).drop a) := by
  simp [range, sb, specBytes, List.map_take, List.map_drop]

theorem all_specBytes (p : Http1Spec.Byte → Bool) (l : List U8) :
    (specBytes l).all p = (cnt (fun b => p (specByte b)) l == l.length) := by
  induction l with
  | nil => simp [specBytes, cnt]
  | cons b t ih =>
    simp only [specBytes, List.map_cons, List.all_cons] at ih ⊢
    rw [ih, CodecInputProofs.cnt_cons]
    have := CodecInputProofs.cnt_le (fun b => p (specByte b)) t
    cases p (specByte b) <;> simp

theorem bne16 (a : U16) (k : U8) : (a != UScalar.cast .U16 k) = (a.val != k.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, u16_eq_iff, cast16_lit]

theorem eq16 (a : U16) (k : U8) : (a = UScalar.cast .U16 k) ↔ a.val = k.val := by
  rw [u16_eq_iff, cast16_lit]

/-! ## Rows -/

/-- `lines::row`: the row at an index, or the empty row past the end. -/
theorem row_spec (rows : Slice http1.lines.Row) (i : Usize) :
    http1.lines.row rows i = ok (rows.val[i.val]?.getD http1.lines.Row.EMPTY) := by
  unfold http1.lines.row
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases rows.val[i.val]? <;> rfl

/-- `lines::set_row`: the row written at an index inside the table, nothing
written past it. -/
theorem set_row_spec (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row) :
    ∃ out, http1.lines.set_row rows i r = ok out ∧ out.val = rows.val.set i.val r := by
  unfold http1.lines.set_row
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  by_cases h : i.val < rows.val.length
  · have hs : rows[i]? = some (rows.val[i.val]'h) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    exact Http1Bridge.set_opt_some _ _ _
  · have hs : rows[i]? = none := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    rw [Http1Bridge.set_opt_none, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

/-! ## The small methods -/

theorem taken_spec (st : http1.lines.Scanner) : http1.lines.Scanner.taken st = ok st.at := rfl

/-- `Scanner::started`. -/
theorem started_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) : http1.lines.Scanner.impl.started st = ok s.started := by
  unfold http1.lines.Scanner.impl.started
  rw [hrel.2.2.2.2.2.2.2.1]

theorem settled_spec (st : http1.lines.Scanner) (e : Usize) (s : MS) (hat : st.at.val = s.pos) :
    http1.lines.Scanner.settled st e = ok (decide (s.pos ≥ e.val)) := by
  unfold http1.lines.Scanner.settled
  simp [← hat]

theorem may_end_fields (st : http1.lines.Scanner) (bd : http1.lines.Bounds) (startLine : Bool)
    (s : MS) (hat : st.at.val = s.pos) (hline : st.line.val = s.line) (hb : st.bare = s.bare)
    (hst : st.started = s.started) (hl : s.line < Usize.max) :
    http1.lines.Scanner.may_end st bd = ok (mayEnd (lbOf startLine bd) s) := by
  unfold http1.lines.Scanner.may_end mayEnd
  rw [← hst, ← hb]
  simp only [lbOf]
  cases st.started
  · simp
  · by_cases hc : bd.counts_end = true
    · simp [hc]
    · have := wadd st.line 1#usize (by simp; omega)
      simp [hc, lift, usize_eq, this, hat, hline, dec_beq]

/-- `Scanner::may_end`. -/
theorem may_end_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (w : Bytes) (s : MS)
    (hrel : Rel st rows s) (hwf : WF w L.val s) :
    http1.lines.Scanner.may_end st bd = ok (mayEnd (lbOf startLine bd) s) := by
  obtain ⟨hat, hline, -, -, hbare, -, -, hstd, -⟩ := hrel
  obtain ⟨hlen, hpos, hlp, -⟩ := hwf
  exact may_end_fields st bd startLine s hat hline hbare hstd (by omega)

/-- `Scanner::length`. -/
theorem length_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (hlp : s.line ≤ s.pos) :
    ∃ n, http1.lines.Scanner.length st = ok n ∧ n.val = Http1BridgeLinesModel.length s := by
  obtain ⟨hat, hline, hph, -, -, hfcr, -⟩ := hrel
  unfold http1.lines.Scanner.length Http1BridgeLinesModel.length
  rw [← hph]
  cases st.phase
  · exact ⟨_, rfl, by rw [wsub _ _ (by omega), hat, hline]; rfl⟩
  · exact ⟨_, rfl, by rw [wsub _ _ (by omega), hat, hline]; rfl⟩
  · exact ⟨_, rfl, hfcr⟩
  · exact ⟨_, rfl, hfcr⟩

/-- `Scanner::line_over`. -/
theorem line_over_spec (st : http1.lines.Scanner) (bd : http1.lines.Bounds) (startLine : Bool)
    (s : MS) (hprop : st.proper = s.proper) (len : Usize) (first : U16) :
    http1.lines.Scanner.line_over st bd len first =
      ok (Http1BridgeLinesModel.lineOver (lbOf startLine bd) s len.val first.val) := by
  unfold http1.lines.Scanner.line_over Http1BridgeLinesModel.lineOver
  simp only [lbOf]
  by_cases h : len.val ≤ bd.max_line.val
  · simp [h]
  · have h' : bd.max_line.val < len.val := by omega
    by_cases hp : s.proper = true
    · simp [h, h', hprop, hp]
    · simp [h, h', lift, bne16, hprop, hp]

/-- `Scanner::section_over`, read as far as a position past the field
section's start. -/
theorem section_over_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (s : MS) (hrel : Rel st rows s) (e : Usize)
    (he : s.sect ≤ e.val) (hsl : s.sect ≤ s.line) (hl : s.line < Usize.max) :
    http1.lines.Scanner.section_over st bd e = ok (sectionOver (lbOf startLine bd) s e.val) := by
  obtain ⟨hat, hline, hph, -, hbare, -, -, -, hsect, -⟩ := hrel
  unfold http1.lines.Scanner.section_over sectionOver
  have hsize := wsub e st.section (by omega)
  have hw : (core.num.Usize.wrapping_add st.line 1#usize).val = st.line.val + 1 := by
    rw [wadd _ _ (by simp; omega)]; simp
  simp only [lift, bind_ok, lbOf]
  rw [← hph, ← hbare, ← hline, ← hsect]
  rw [← hline, ← hsect] at hsl
  rw [← hsect] at he
  by_cases hc : bd.counts_end = true
  · simp [hc, hsize]
  · cases st.phase
    · simp [hc, hsize, phOf]
    · simp [hc, hsize, phOf]
    · by_cases h1 : st.line.val + 1 = e.val
      · by_cases hb : st.bare = true
        · simp [hc, hsize, phOf, hb, usize_eq, hw, h1]
        · have h2 := wsub (core.num.Usize.wrapping_sub e st.section) 1#usize
            (by rw [hsize]; simp; omega)
          simp [hc, hsize, phOf, hb, usize_eq, hw, h1, h2]
      · simp [hc, hsize, phOf, hw, h1]
    · simp [hc, hsize, phOf]

/-- `Scanner::start_length`. -/
theorem start_length_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (hlp : s.line ≤ s.pos) (hcr : s.phase = .cr → s.line < s.pos) :
    ∃ n, http1.lines.Scanner.start_length st = ok n ∧ n.val = startLength s := by
  obtain ⟨hat, hline, hph, -⟩ := hrel
  unfold http1.lines.Scanner.start_length startLength
  rw [← hph] at hcr ⊢
  rw [← hat, ← hline] at hlp hcr
  have h0 := wsub st.at st.line hlp
  revert hcr
  cases st.phase <;> intro hcr <;> simp only [bind_ok, lift, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨_, rfl, by rw [h0, hat, hline]; rfl⟩
  · exact ⟨_, rfl, by rw [h0, hat, hline]; rfl⟩
  · have := hcr rfl
    refine ⟨_, rfl, ?_⟩
    rw [wsub _ _ (by rw [h0]; simp; omega), h0, hat, hline]
    rfl
  · exact ⟨_, rfl, by rw [h0, hat, hline]; rfl⟩

/-- Where `cr_at` puts "no CR": past every position. -/
def optMax : Option Nat → Nat
  | none => Usize.max
  | some n => n

/-- `Scanner::cr_at`. -/
theorem cr_at_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s)
    (hcr : s.phase = .cr ∨ s.phase = .bare → s.line + s.firstCr ≤ Usize.max) :
    ∃ c, http1.lines.Scanner.cr_at st = ok c ∧ c.val = optMax (crAt s) := by
  obtain ⟨hat, hline, hph, -, -, hfcr, -⟩ := hrel
  unfold http1.lines.Scanner.cr_at crAt
  rw [← hph] at hcr ⊢
  revert hcr
  cases st.phase <;> intro hcr
  · exact ⟨_, rfl, by simp [optMax, phOf]⟩
  · exact ⟨_, rfl, by simp [optMax, phOf]⟩
  · exact ⟨_, rfl, by rw [wadd _ _ (by rw [hline, hfcr]; exact hcr (Or.inl rfl)), hline, hfcr]; rfl⟩
  · exact ⟨_, rfl, by rw [wadd _ _ (by rw [hline, hfcr]; exact hcr (Or.inr rfl)), hline, hfcr]; rfl⟩

/-- `Scanner::quiet`: the model's offset, cut at `usize::MAX`. -/
theorem quiet_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (s : MS) (hrel : Rel st rows s) :
    ∃ q, http1.lines.Scanner.quiet st bd = ok q ∧
      q.val = min (quiet (lbOf startLine bd) s) Usize.max := by
  obtain ⟨-, hline, -, -, -, -, -, hstd, hsect, -, -, hsp, hfsp, hssp, -⟩ := hrel
  unfold http1.lines.Scanner.quiet quiet
  simp only [lift, bind_ok, lbOf]
  rw [← hstd, ← hline, ← hsect, ← hsp, ← hfsp, ← hssp]
  by_cases hs : st.started = true
  · simp only [hs, ↓reduceIte]
    by_cases hlt : core.num.Usize.saturating_add st.line bd.max_line <
        core.num.Usize.saturating_add st.section bd.max_section
    · have := (UScalar.lt_equiv _ _).mp hlt
      rw [sat_val, sat_val] at this
      refine ⟨_, by simp only [hlt, ↓reduceIte]; rfl, ?_⟩
      rw [sat_val]
      omega
    · have := hlt
      rw [UScalar.lt_equiv, sat_val, sat_val] at this
      refine ⟨_, by simp only [hlt, ↓reduceIte]; rfl, ?_⟩
      rw [sat_val]
      omega
  · have hs' : st.started = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
    by_cases hw : bd.words = true
    · simp only [hw, ↓reduceIte]
      by_cases h0 : st.spaces.val = 0
      · have h0' : st.spaces = 0#usize := by rw [usize_eq]; simpa using h0
        refine ⟨_, by simp only [h0', ↓reduceIte]; rfl, ?_⟩
        rw [sat_val]
        simp [h0]
      · have h0' : ¬ st.spaces = 0#usize := by rw [usize_eq]; simpa using h0
        by_cases h1 : st.spaces.val = 1
        · have h1' : st.spaces = 1#usize := by rw [usize_eq]; simpa using h1
          refine ⟨_, by simp only [h1', ↓reduceIte]; rfl, ?_⟩
          rw [sat_val, sat_val]
          simp only [h1, ↓reduceIte, Bool.true_eq_false, one_ne_zero]
          have : (1#usize).val = 1 := by simp
          omega
        · have h1' : ¬ st.spaces = 1#usize := by rw [usize_eq]; simpa using h1
          refine ⟨_, by simp only [h0', h1', ↓reduceIte]; rfl, ?_⟩
          rw [sat_val]
          simp [h0, h1]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by rw [sat_val]⟩

theorem ph_beq (a b : Ph) : (a == b) = decide (a = b) := rfl

theorem slice_len (bytes : Slice U8) : (Slice.len bytes).val = bytes.val.length :=
  Slice.len_val bytes

/-- The last step of `window`: the end cut at the slice's length. -/
theorem cut_spec (bytes : Slice U8) (E : Usize) (X : Nat) (hE : E.val = min X Usize.max)
    (hlen : bytes.val.length < Usize.max) :
    ∃ e, (if E.val < bytes.val.length then ok E else ok (Slice.len bytes)) = ok e ∧
      e.val = min X bytes.val.length := by
  by_cases h : E.val < bytes.val.length
  · exact ⟨E, by simp only [h, ↓reduceIte], by omega⟩
  · exact ⟨Slice.len bytes, by simp only [h, ↓reduceIte], by rw [slice_len]; omega⟩

/-- The CR step of `window`: one octet more when the end is at the CR just
read and the CR may end the section. -/
theorem cut_cr_spec (bytes : Slice U8) (E A : Usize) (X pos : Nat) (m : Bool)
    (hE : E.val = min X Usize.max) (hA : A.val = pos) (hpos : pos ≤ bytes.val.length)
    (hlen : bytes.val.length < Usize.max) :
    ∃ e, (do
        let end1 ← if E = A ∧ m = true then ok (core.num.Usize.saturating_add E 1#usize) else ok E
        if end1.val < bytes.val.length then ok end1 else ok (Slice.len bytes)) = ok e ∧
      e.val = min (if X = pos ∧ m = true then X + 1 else X) bytes.val.length := by
  by_cases hx : X = pos ∧ m = true
  · have hc' : E = A ∧ m = true := ⟨by rw [usize_eq, hE, hA]; omega, hx.2⟩
    rw [if_t hc', if_t hx, bind_ok]
    exact cut_spec bytes _ (X + 1) (by rw [sat_val, hE]; simp; omega) hlen
  · have hc' : ¬ (E = A ∧ m = true) := fun ⟨h1, h2⟩ =>
      hx ⟨by have := congrArg UScalar.val h1; omega, h2⟩
    rw [if_f hc', if_f hx, bind_ok]
    exact cut_spec bytes E X hE hlen

/-- `Scanner::window`. -/
theorem window_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) :
    ∃ e, http1.lines.Scanner.window st bytes bd = ok e ∧
      e.val = window (lbOf startLine bd) (sb bytes) s := by
  have hme : ∀ p, http1.lines.Scanner.may_end { st with phase := p } bd =
      ok (mayEnd (lbOf startLine bd) s) := by
    obtain ⟨hat, hline, -, -, hbare, -, -, hstd, -⟩ := hrel
    obtain ⟨hlen, hpos, hlp, -⟩ := hwf
    intro p
    exact may_end_fields _ bd startLine s hat hline hbare hstd (by omega)
  obtain ⟨hat, hline, hph, -, -, -, -, hstd, hsect, -⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, -⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.window window
  generalize mayEnd (lbOf startLine bd) s = m at hme ⊢
  simp only [lbOf, sb_length]
  rw [← hph, ← hstd, ← hsect, ← hline]
  by_cases hc : (st.started || bd.whole) = true
  · simp only [hc, ↓reduceIte, lift, bind_ok]
    have hEv : (core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
        bd.max_section) 1#usize).val =
        min (st.section.val + bd.max_section.val + 1) Usize.max := by
      rw [sat_val, sat_val]; simp; omega
    generalize core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
        bd.max_section) 1#usize = E at hEv ⊢
    generalize st.section.val + bd.max_section.val + 1 = X at hEv ⊢
    revert hph
    cases st.phase <;> intro hph <;> simp [hme, phOf, ph_beq]
    all_goals first
      | exact cut_spec bytes E X hEv hlen
      | exact cut_cr_spec bytes E st.at X s.pos m hEv hat hpos hlen
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    have hEv : (core.num.Usize.saturating_add (core.num.Usize.saturating_add
        (core.num.Usize.saturating_add st.line bd.max_method) bd.max_target) 12#usize).val =
        min (st.line.val + bd.max_method.val + bd.max_target.val + 12) Usize.max := by
      rw [sat_val, sat_val, sat_val]; simp; omega
    generalize core.num.Usize.saturating_add (core.num.Usize.saturating_add
        (core.num.Usize.saturating_add st.line bd.max_method) bd.max_target) 12#usize = E at hEv ⊢
    generalize st.line.val + bd.max_method.val + bd.max_target.val + 12 = X at hEv ⊢
    revert hph
    cases st.phase <;> intro hph <;> simp [hme, phOf, ph_beq]
    all_goals first
      | exact cut_spec bytes E X hEv hlen
      | exact cut_cr_spec bytes E st.at X s.pos m hEv hat hpos hlen

theorem octet_at (bytes : Slice U8) (i : Usize) :
    octet (sb bytes) i.val = (Http1Bridge.at16 bytes.val i.val).val := by
  rw [octet_sb, at16_val]

theorem lit13 : ((13#u8 : U8)).val = 13 := by simp
theorem lit10 : ((10#u8 : U8)).val = 10 := by simp

/-- `Scanner::stop`. -/
theorem stop_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bytes : Slice U8) (s : MS) (hrel : Rel st rows s) (hlp : s.line ≤ s.pos) (e : Usize) :
    ∃ f st', http1.lines.Scanner.stop st bytes e = ok (f, st') ∧
      outOf f = (Http1BridgeLinesModel.stop (sb bytes) s e.val).1 ∧
      Rel st' rows (Http1BridgeLinesModel.stop (sb bytes) s e.val).2 := by
  have hrel0 := hrel
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  unfold http1.lines.Scanner.stop Http1BridgeLinesModel.stop
  by_cases hge : e.val ≤ s.pos
  · have h1 : st.at ≥ e := by rw [ge_iff_le, UScalar.le_equiv, hat]; exact hge
    simp only [h1, ↓reduceIte, ge_iff_le, hge]
    exact ⟨_, _, rfl, rfl, hrel0⟩
  · have h1 : ¬ st.at ≥ e := by rw [ge_iff_le, UScalar.le_equiv, hat]; exact hge
    have hpe : s.pos + 1 ≤ Usize.max := by have := usize_le e; omega
    simp only [h1, ↓reduceIte, ge_iff_le, hge, Http1Bridge.at_eq, bind_ok, lift]
    rw [← hat, octet_at]
    by_cases h13 : (Http1Bridge.at16 bytes.val st.at.val).val = 13
    · have h13' : Http1Bridge.at16 bytes.val st.at.val = UScalar.cast .U16 13#u8 := by
        rw [eq16, lit13]; exact h13
      simp only [h13, ↓reduceIte]
      simp only [h13', ↓reduceIte]
      refine ⟨_, _, rfl, rfl, ?_⟩
      exact ⟨by rw [wadd _ _ (by simp; omega)]; simp [hat], hline, rfl, hdirty, hbare,
        by rw [wsub _ _ (by omega), hat, hline], hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp,
        hstart, hcount, hrows⟩
    · have h13' : ¬ Http1Bridge.at16 bytes.val st.at.val = UScalar.cast .U16 13#u8 := by
        rw [eq16, lit13]; exact h13
      simp only [h13, ↓reduceIte]
      simp only [h13', ↓reduceIte]
      by_cases h10 : (Http1Bridge.at16 bytes.val st.at.val).val = 10
      · have h10' : Http1Bridge.at16 bytes.val st.at.val = UScalar.cast .U16 10#u8 := by
          rw [eq16, lit10]; exact h10
        simp only [h10, ↓reduceIte]
        simp only [h10', ↓reduceIte]
        exact ⟨_, _, rfl, rfl, hrel0⟩
      · have h10' : ¬ Http1Bridge.at16 bytes.val st.at.val = UScalar.cast .U16 10#u8 := by
          rw [eq16, lit10]; exact h10
        simp only [h10, ↓reduceIte]
        simp only [h10', ↓reduceIte]
        refine ⟨_, _, rfl, rfl, ?_⟩
        exact ⟨by rw [wadd _ _ (by simp; omega)]; simp [hat], hline, rfl, rfl, hbare,
          hfcr, hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp, hstart, hcount, hrows⟩

/-! ## The start-line's words -/

theorem take_drop_length (l : List U8) (a e : Nat) (he : e ≤ l.length) :
    ((l.take e).drop a).length = e - a := by
  simp [List.length_drop, List.length_take, Nat.min_eq_left he]

/-- The loop of `Scanner::words`. -/
theorem words_loop_spec {L : Usize} (rows : Array http1.lines.Row L) (bytes : Slice U8)
    (upto : Usize) (line : Slice U8) (hl : line.val = bytes.val.take upto.val)
    (hu : upto.val ≤ bytes.val.length) :
    ∀ (n : Nat) (st : http1.lines.Scanner) (s : MS), upto.val - s.wordsAt = n → Rel st rows s →
      ∃ st' : http1.lines.Scanner, http1.lines.Scanner.words_loop st upto line =
        ok (st'.at, st'.line, st'.phase, st'.dirty, st'.bare, st'.first_cr, st'.empties,
          st'.started, st'.section, st'.proper, st'.words_at, st'.spaces, st'.first_sp,
          st'.second_sp, st'.start, st'.count) ∧
        Rel st' rows (Http1BridgeLinesModel.words (sb bytes) upto.val s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st s hn hrel
  have hrel0 := hrel
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa, hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  rw [http1.lines.Scanner.words_loop, Http1BridgeLinesModel.words]
  by_cases hc : s.spaces < 2 ∧ s.wordsAt < upto.val
  · have hc' : (decide (st.spaces < 2#usize) && decide (st.words_at < upto)) = true := by
      simp [UScalar.lt_equiv, hsp, hwa, hc]
    rw [if_t hc', if_t hc]
    obtain ⟨i, hi, hiv⟩ := Http1Bridge.scan_spec
      http1.class.NotSp.Insts.Fictionet_codecAsciiClass _ Http1Bridge.NotSp_has line st.words_at
    rw [hi, bind_ok]
    have hlead : lead (· != bSP) (range (sb bytes) s.wordsAt upto.val) = i.val := by
      rw [range_sb, lead_specBytes, hiv, hl, hwa]
    have hle : i.val ≤ upto.val - s.wordsAt := by
      have := CodecInputProofs.cnt_le (fun b => specByte b != Http1Spec.bSP)
        (line.val.drop st.words_at.val)
      rw [hl, List.length_drop, List.length_take, Nat.min_eq_left hu, hwa] at this
      rw [hiv, hl, hwa]
      omega
    have hi1 : (core.num.Usize.wrapping_add st.words_at i).val = s.wordsAt + i.val := by
      rw [wadd _ _ (by rw [hwa]; have := len_le bytes; omega), hwa]
    simp only [lift, bind_ok]
    rw [hlead]
    by_cases hlt : s.wordsAt + i.val < upto.val
    · have hlt' : core.num.Usize.wrapping_add st.words_at i < upto := by
        rw [UScalar.lt_equiv, hi1]; exact hlt
      rw [if_t hlt', if_t hlt]
      have hi2 : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add st.words_at i)
          1#usize).val = s.wordsAt + i.val + 1 := by
        have h1 : (1#usize).val = 1 := by simp
        rw [wadd _ _ (by rw [hi1, h1]; have := usize_le upto; omega), hi1, h1]
      have hs1 : (core.num.Usize.wrapping_add st.spaces 1#usize).val = s.spaces + 1 := by
        have h1 : (1#usize).val = 1 := by simp
        rw [wadd _ _ (by rw [hsp, h1]; have := max_ge; omega), hsp, h1]
      by_cases h0 : s.spaces = 0
      · have h0' : st.spaces = 0#usize := by rw [usize_eq, hsp, h0]; simp
        rw [if_t h0', bind_ok]
        simp only [h0, ↓reduceIte]
        exact ih (upto.val - (s.wordsAt + i.val + 1)) (by omega) _ _ (by simp) ⟨hat, hline,
          hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hi2, by dsimp only; rw [hs1, h0], hi1,
          hssp,
          hstart, hcount, hrows⟩
      · have h0' : ¬ st.spaces = 0#usize := by rw [usize_eq, hsp]; simpa using h0
        simp only [h0', ↓reduceIte, bind_ok, h0]
        exact ih (upto.val - (s.wordsAt + i.val + 1)) (by omega) _ _ (by simp) ⟨hat, hline,
          hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hi2, hs1, hfsp, hi1,
          hstart, hcount, hrows⟩
    · have hlt' : ¬ core.num.Usize.wrapping_add st.words_at i < upto := by
        rw [UScalar.lt_equiv, hi1]; exact hlt
      rw [if_f hlt', if_f hlt]
      rw [http1.lines.Scanner.words_loop]
      refine ⟨{ st with words_at := core.num.Usize.wrapping_add st.words_at i }, ?_, ?_⟩
      · simp [UScalar.lt_equiv, hi1, hlt]
      · exact ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hi1, hsp, hfsp,
          hssp, hstart, hcount, hrows⟩
  · have hc' : ¬ (decide (st.spaces < 2#usize) && decide (st.words_at < upto)) = true := by
      intro h
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at h
      rw [hsp, hwa] at h
      simpa using h
    rw [if_f hc', if_f hc]
    exact ⟨st, rfl, hrel0⟩

/-- `Scanner::words`. -/
theorem words_spec {L : Usize} (rows : Array http1.lines.Row L) (bytes : Slice U8) (upto : Usize)
    (hu : upto.val ≤ bytes.val.length) (st : http1.lines.Scanner) (s : MS) (hrel : Rel st rows s) :
    ∃ st', http1.lines.Scanner.words st bytes upto = ok st' ∧
      Rel st' rows (Http1BridgeLinesModel.words (sb bytes) upto.val s) := by
  unfold http1.lines.Scanner.words
  obtain ⟨line, hp, hpv⟩ := Http1Bridge.part_spec bytes 0#usize upto
  rw [hp, bind_ok]
  have hl : line.val = bytes.val.take upto.val := by
    rw [hpv]; simp [Http1Bridge.range, hu]
  obtain ⟨st', h1, h2⟩ := words_loop_spec rows bytes upto line hl hu _ st s rfl hrel
  rw [h1, bind_ok]
  exact ⟨st', rfl, h2⟩

/-- The model's `words` moves only the search: where it stands, and the SP
found. -/
theorem words_shape (w : Bytes) (upto : Nat) (s : MS) :
    ∃ wa sp f1 f2, Http1BridgeLinesModel.words w upto s =
      { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 } := by
  generalize hn : upto - s.wordsAt = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [Http1BridgeLinesModel.words]
    by_cases hc : s.spaces < 2 ∧ s.wordsAt < upto
    · rw [if_t hc]
      simp only []
      split
      · rename_i hlt
        refine ih _ ?_ _ rfl
        dsimp only
        omega
      · exact ⟨_, _, _, _, rfl⟩
    · rw [if_f hc]
      exact ⟨_, _, _, _, rfl⟩

/-! ## The request-line's flaws -/

theorem bne_usize (a b : Usize) : (a != b) = decide (a.val ≠ b.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, usize_eq]; simp

/-- `part` then `leading_short` with the token class: whether every octet of
the range is a tchar. -/
theorem token_all (bytes : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ bytes.val.length) :
    ∃ first, http1.class.part bytes a b = ok first ∧ ∃ n,
      ascii.leading_short ascii.Token.Insts.Fictionet_codecAsciiClass first = ok n ∧
      ((n = Slice.len first) ↔ (range (sb bytes) a.val b.val).all isTchar = true) := by
  obtain ⟨first, hp, hpv⟩ := Http1Bridge.part_spec bytes a b
  obtain ⟨n, hn, hnv⟩ := CodecInputProofs.leading_short_spec
    ascii.Token.Insts.Fictionet_codecAsciiClass (fun b => isTchar (specByte b))
    Http1ChunkLine.token_spec first
  refine ⟨first, hp, n, hn, ?_⟩
  have hr : first.val = (bytes.val.take b.val).drop a.val := by
    rw [hpv]; simp [Http1Bridge.range, hab, hb]
  rw [range_sb, all_specBytes, ← hr, usize_eq, slice_len, hnv]
  simp

/-- `Scanner::start_flaw`, with `cr` where `cr_at` puts the line's first CR
(`usize::MAX` for none), the SP found inside the line before `upto`, and
`upto` inside the octets. -/
theorem start_flaw_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (frm upto cr : Usize) (c : Option Nat) (hcr : cr.val = optMax c)
    (hfu : frm.val ≤ upto.val) (hu : upto.val ≤ bytes.val.length)
    (hlen : bytes.val.length < Usize.max)
    (h1 : 1 ≤ s.spaces → frm.val ≤ s.firstSp ∧ s.firstSp < upto.val)
    (h2 : 2 ≤ s.spaces → s.firstSp < s.secondSp ∧ s.secondSp < upto.val) :
    ∃ o, http1.lines.Scanner.start_flaw st bytes bd frm upto cr = ok o ∧
      o.map flawOf = startFlaw (lbOf startLine bd) (sb bytes) s frm.val upto.val c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsp, hfsp, hssp, -⟩ := hrel
  unfold http1.lines.Scanner.start_flaw startFlaw
  simp only [lift, bind_ok]
  obtain ⟨me, hme, hmev⟩ : ∃ me : Usize,
      (if st.spaces = 0#usize then ok upto else ok st.first_sp) = ok me ∧
      me.val = (if s.spaces = 0 then upto.val else s.firstSp) := by
    by_cases h0 : s.spaces = 0
    · have : st.spaces = 0#usize := by rw [usize_eq, hsp, h0]; simp
      exact ⟨upto, by rw [if_t this], by rw [if_t h0]⟩
    · have : ¬ st.spaces = 0#usize := by rw [usize_eq, hsp]; simpa using h0
      exact ⟨st.first_sp, by rw [if_f this], by rw [if_f h0, hfsp]⟩
  rw [hme, bind_ok, ← hmev]
  have hfme : frm.val ≤ me.val ∧ me.val ≤ upto.val := by
    rw [hmev]
    by_cases h0 : s.spaces = 0
    · rw [if_t h0]; omega
    · rw [if_f h0]; have := h1 (by omega); omega
  have hi : (core.num.Usize.wrapping_sub me frm).val = me.val - frm.val := wsub _ _ hfme.1
  by_cases hm : me.val - frm.val > (lbOf startLine bd).maxMethod
  · rw [if_t (by rw [gt_iff_lt, UScalar.lt_equiv, hi]; exact hm), if_t hm]
    have hm' : me.val - frm.val > bd.max_method.val := hm
    have hp : (core.num.Usize.saturating_add (core.num.Usize.saturating_add frm bd.max_method)
        1#usize).val = frm.val + bd.max_method.val + 1 := by
      rw [sat_val, sat_val]; simp; omega
    obtain ⟨first, hpart, n, hn, hiff⟩ := token_all bytes frm
      (core.num.Usize.saturating_add (core.num.Usize.saturating_add frm bd.max_method) 1#usize)
      (by rw [hp]; omega) (by rw [hp]; omega)
    rw [hpart, bind_ok, hn, bind_ok]
    rw [hp] at hiff
    by_cases ht :
        (range (sb bytes) frm.val (frm.val + (lbOf startLine bd).maxMethod + 1)).all isTchar = true
    · rw [if_t (hiff.mpr ht), if_t ht]
      exact ⟨_, rfl, rfl⟩
    · rw [if_f (fun h => ht (hiff.mp h)), if_f ht]
      exact ⟨_, rfl, rfl⟩
  · rw [if_f (by rw [gt_iff_lt, UScalar.lt_equiv, hi]; exact hm), if_f hm]
    by_cases h0 : s.spaces = 0
    · have h0' : st.spaces = 0#usize := by rw [usize_eq, hsp, h0]; simp
      rw [if_t h0', if_t h0]
      exact ⟨_, rfl, rfl⟩
    · have h0' : ¬ st.spaces = 0#usize := by rw [usize_eq, hsp]; simpa using h0
      rw [if_f h0', if_f h0]
      have hs1 := h1 (by omega)
      obtain ⟨te, hte, htev⟩ : ∃ te : Usize,
          (if st.spaces = 1#usize then ok upto else ok st.second_sp) = ok te ∧
          te.val = (if s.spaces = 1 then upto.val else s.secondSp) := by
        by_cases h1' : s.spaces = 1
        · have : st.spaces = 1#usize := by rw [usize_eq, hsp, h1']; simp
          exact ⟨upto, by rw [if_t this], by rw [if_t h1']⟩
        · have : ¬ st.spaces = 1#usize := by rw [usize_eq, hsp]; simpa using h1'
          exact ⟨st.second_sp, by rw [if_f this], by rw [if_f h1', hssp]⟩
      rw [hte, bind_ok, ← htev]
      have hfte : s.firstSp < te.val ∧ te.val ≤ upto.val := by
        rw [htev]
        by_cases h1' : s.spaces = 1
        · rw [if_t h1']; omega
        · rw [if_f h1']; have := h2 (by omega); omega
      have hi1 : (core.num.Usize.wrapping_sub te st.first_sp).val = te.val - s.firstSp := by
        rw [wsub _ _ (by omega), hfsp]
      have hi2 : (core.num.Usize.wrapping_sub (core.num.Usize.wrapping_sub te st.first_sp)
          1#usize).val = te.val - s.firstSp - 1 := by
        rw [wsub _ _ (by rw [hi1]; simp; omega), hi1]; simp
      by_cases ht : te.val - s.firstSp - 1 > (lbOf startLine bd).maxTarget
      · rw [if_t (by rw [gt_iff_lt, UScalar.lt_equiv, hi2]; exact ht), if_t ht]
        have ht' : te.val - s.firstSp - 1 > bd.max_target.val := ht
        obtain ⟨meth, hpart, n, hn, hiff⟩ := token_all bytes frm st.first_sp
          (by rw [hfsp]; omega) (by rw [hfsp]; omega)
        rw [hpart, bind_ok, hn, bind_ok]
        have hp : (core.num.Usize.saturating_add (core.num.Usize.saturating_add st.first_sp
            bd.max_target) 1#usize).val = s.firstSp + bd.max_target.val + 1 := by
          rw [sat_val, sat_val, hfsp]; simp; omega
        have hc1 : (st.first_sp != frm) = (s.firstSp != frm.val) := by
          rw [bne_usize, hfsp, Bool.eq_iff_iff, bne_iff_ne]; simp
        have hc2 : decide (n = Slice.len meth) =
            (range (sb bytes) frm.val s.firstSp).all isTchar := by
          rw [hfsp] at hiff
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          exact hiff
        have hv : (cr > core.num.Usize.saturating_add (core.num.Usize.saturating_add
            st.first_sp bd.max_target) 1#usize) ↔
            optMax c > s.firstSp + (lbOf startLine bd).maxTarget + 1 := by
          rw [gt_iff_lt, UScalar.lt_equiv, hp, hcr]; exact Iff.rfl
        rw [hc1, hc2]
        clear hcr
        rcases c with _ | c
        · rw [decide_eq_true (hv.mpr (by simp only [optMax]; omega))]
          cases hab : (s.firstSp != frm.val && (range (sb bytes) frm.val s.firstSp).all isTchar)
          · exact ⟨_, rfl, rfl⟩
          · exact ⟨_, rfl, rfl⟩
        · by_cases hcc : c > s.firstSp + (lbOf startLine bd).maxTarget + 1
          · rw [decide_eq_true (hv.mpr hcc)]
            cases hab : (s.firstSp != frm.val && (range (sb bytes) frm.val s.firstSp).all isTchar)
            · exact ⟨_, rfl, by simp [hcc, flawOf]⟩
            · exact ⟨_, rfl, by simp [hcc, flawOf]⟩
          · rw [decide_eq_false (fun h => hcc (hv.mp h))]
            cases hab : (s.firstSp != frm.val && (range (sb bytes) frm.val s.firstSp).all isTchar)
            · exact ⟨_, rfl, by simp [hcc, flawOf]⟩
            · exact ⟨_, rfl, by simp [hcc, flawOf]⟩
      · rw [if_f (by rw [gt_iff_lt, UScalar.lt_equiv, hi2]; exact ht), if_f ht]
        by_cases h1' : s.spaces = 1
        · have : st.spaces = 1#usize := by rw [usize_eq, hsp, h1']; simp
          rw [if_t this, if_t h1']
          exact ⟨_, rfl, rfl⟩
        · have : ¬ st.spaces = 1#usize := by rw [usize_eq, hsp]; simpa using h1'
          rw [if_f this, if_f h1']
          have hs2 := h2 (by omega)
          have hj1 :
              (core.num.Usize.wrapping_sub upto st.second_sp).val = upto.val - s.secondSp := by
            rw [wsub _ _ (by omega), hssp]
          have hj2 : (core.num.Usize.wrapping_sub (core.num.Usize.wrapping_sub upto st.second_sp)
              1#usize).val = upto.val - s.secondSp - 1 := by
            rw [wsub _ _ (by rw [hj1]; simp; omega), hj1]; simp
          by_cases h8 : upto.val - s.secondSp - 1 > 8
          · rw [if_t (by rw [gt_iff_lt, UScalar.lt_equiv, hj2]; simpa using h8), if_t h8]
            exact ⟨_, rfl, rfl⟩
          · rw [if_f (by rw [gt_iff_lt, UScalar.lt_equiv, hj2]; simpa using h8), if_f h8]
            exact ⟨_, rfl, rfl⟩

/-! ## The model's start-line search keeps its SP -/

theorem takeWhile_stop {α : Type} (p : α → Bool) (l : List α)
    (h : (l.takeWhile p).length < l.length) : p (l[(l.takeWhile p).length]'h) = false := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : p x = true
    · simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons] at h ⊢
      exact ih (by omega)
    · have hx' : p x = false := by simpa using hx
      simp only [List.takeWhile_cons, hx', Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.getElem_cons_zero]

theorem lead_le (p : Http1Spec.Byte → Bool) (l : Bytes) : lead p l ≤ l.length :=
  Http1BridgeLinesFacts.takeWhile_length_le p l

theorem range_length (w : Bytes) (a e : Nat) (he : e ≤ w.length) :
    (range w a e).length = e - a := by
  simp [range, List.length_drop, List.length_take, Nat.min_eq_left he]

/-- The octet that stops a run of a class inside a range is outside the class. -/
theorem lead_stops (p : Http1Spec.Byte → Bool) (w : Bytes) (a e : Nat) (he : e ≤ w.length)
    (hk : a + lead p (range w a e) < e) :
    ∃ b, w[a + lead p (range w a e)]? = some b ∧ p b = false := by
  have hlt : lead p (range w a e) < (range w a e).length := by
    rw [range_length w a e he]; omega
  have hs := takeWhile_stop p (range w a e) hlt
  refine ⟨_, ?_, hs⟩
  simp only [range, lead] at hlt hs ⊢
  rw [List.getElem_drop, List.getElem_take]
  exact List.getElem?_eq_getElem _

theorem octet_of_some (w : Bytes) (i : Nat) (b : Http1Spec.Byte) (h : w[i]? = some b) :
    octet w i = b.toNat := by
  simp [octet, h]

/-- What the start-line search keeps true from `l` on: its place, at most two
SP, each at an SP octet before where it stopped. -/
def WI (w : Bytes) (l : Nat) (s : MS) : Prop :=
  l ≤ s.wordsAt ∧ s.spaces ≤ 2 ∧
    (1 ≤ s.spaces → l ≤ s.firstSp ∧ s.firstSp < s.wordsAt ∧ octet w s.firstSp = 32) ∧
    (2 ≤ s.spaces → s.firstSp < s.secondSp ∧ s.secondSp < s.wordsAt ∧ octet w s.secondSp = 32)

theorem words_inv (w : Bytes) (upto : Nat) (hu : upto ≤ w.length) (l : Nat) :
    ∀ s : MS, WI w l s →
      WI w l (Http1BridgeLinesModel.words w upto s) ∧
        s.wordsAt ≤ (Http1BridgeLinesModel.words w upto s).wordsAt ∧
        (Http1BridgeLinesModel.words w upto s).wordsAt ≤ max s.wordsAt upto := by
  intro s
  generalize hn : upto - s.wordsAt = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro hwi
    rw [Http1BridgeLinesModel.words]
    by_cases hc : s.spaces < 2 ∧ s.wordsAt < upto
    · rw [if_t hc]
      simp only []
      have hle := lead_le (· != bSP) (range w s.wordsAt upto)
      rw [range_length w _ _ hu] at hle
      split
      · rename_i hlt
        obtain ⟨b, hb, hpb⟩ := lead_stops (· != bSP) w s.wordsAt upto hu hlt
        have h32 : octet w (s.wordsAt + lead (· != bSP) (range w s.wordsAt upto)) = 32 := by
          rw [octet_of_some w _ b hb]
          have : b = bSP := by simpa using hpb
          rw [this]; rfl
        obtain ⟨hl, hsp, h1, h2⟩ := hwi
        have hW : WI w l { s with
            wordsAt := s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) + 1,
            spaces := s.spaces + 1,
            firstSp := if s.spaces = 0 then s.wordsAt + lead (· != bSP) (range w s.wordsAt upto)
              else s.firstSp,
            secondSp := if s.spaces = 0 then s.secondSp
              else s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) } := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
          · omega
          · omega
          · intro _
            by_cases h0 : s.spaces = 0
            · simp only [h0, ↓reduceIte]; exact ⟨by omega, by omega, h32⟩
            · simp only [h0, ↓reduceIte]
              have := h1 (by omega)
              exact ⟨this.1, by omega, this.2.2⟩
          · intro h2'
            by_cases h0 : s.spaces = 0
            · omega
            · simp only [h0, ↓reduceIte]
              have := h1 (by omega)
              exact ⟨by omega, by omega, h32⟩
        have := ih (upto - (s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) + 1))
          (by omega) _ rfl hW
        dsimp only at this ⊢
        exact ⟨this.1, by omega, by omega⟩
      · obtain ⟨hl, hsp, h1, h2⟩ := hwi
        refine ⟨⟨?_, hsp, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only
        · omega
        · intro h; have := h1 h; exact ⟨this.1, by omega, this.2.2⟩
        · intro h; have := h2 h; exact ⟨this.1, by omega, this.2.2⟩
        · omega
        · omega
    · rw [if_f hc]
      exact ⟨hwi, le_refl _, by omega⟩

/-! ## A line ends -/

theorem cast32_val (a : Usize) : (UScalar.cast .U32 a : U32).val = a.val % 4294967296 := by
  rw [UScalar.cast_val_eq]; rfl

theorem rowIs_mk (a b : U32) (c d : Bool) (m : MRow) (ha : a.val = m.start) (hb : b.val = m.stop)
    (hc : c = m.clean) (hd : d = m.bareCr) :
    RowIs { http1.lines.Row.EMPTY with start := a, «end» := b, clean := c, bare_cr := d } m := by
  simp [RowIs, http1.lines.Row.EMPTY, ha, hb, hc, hd]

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
              simp [RowIs, http1.lines.Row.EMPTY, cast32_val, hline, hE, hdirty, hbare]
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
              simp [RowIs, http1.lines.Row.EMPTY, cast32_val, hline, hE, hdirty, hbare]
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
      simp [RowIs, http1.lines.Row.EMPTY, cast32_val, hline, he, hdirty, hbare]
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
    have hlf : (core.num.Usize.wrapping_add A 1#usize).val = s.pos + i.val + 1 := by
      rw [wadd _ _ (by rw [hi1]; have := usize_le e; simp; omega), hi1]; simp
    generalize core.num.Usize.wrapping_add A 1#usize = LF at hlf ⊢
    have hcond : (decide (LF < e) &&
        decide (Http1Bridge.at16 bytes.val A.val = UScalar.cast .U16 13#u8)
        && decide (Http1Bridge.at16 bytes.val LF.val = UScalar.cast .U16 10#u8)) = true ↔
        (s.pos + i.val + 1 < e.val ∧ octet (sb bytes) (s.pos + i.val) = 13 ∧
          octet (sb bytes) (s.pos + i.val + 1) = 10) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, eq16, lit13, lit10,
        octet_sb, ← at16_val, hi1, hlf, and_assoc]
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
      WF w L (Http1BridgeLinesModel.stop w s e).2) := by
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
        exact ⟨fun h => by simp at h, fun _ => hwf0⟩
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
    ((advance B w L s e).1 = .bareLF → WF w L (advance B w L s e).2) := by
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
        exact ⟨fun h => by simp at h, fun _ => hwfA⟩

/-! ## The judge at the window's end -/

/-- The window reaches the field section's start. -/
theorem window_ge (B : LB) (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) :
    s.sect ≤ window B w s ∧ window B w s ≤ w.length := by
  obtain ⟨hlen, hpos, hlp, hsl, -⟩ := hwf
  unfold window
  dsimp only
  constructor
  · apply Nat.le_min.mpr
    refine ⟨?_, by omega⟩
    split <;> split <;> omega
  · exact Nat.min_le_right _ _

/-- The start-line search from a `WF` state, up to a place between where it
stopped and the octets' end, keeps `WF` and stops at or before that place. -/
theorem words_wf (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (hst : s.started = false)
    (upto : Nat) (h1 : s.wordsAt ≤ upto) (h2 : upto ≤ w.length) :
    WI w s.line (Http1BridgeLinesModel.words w upto s) ∧
      (Http1BridgeLinesModel.words w upto s).wordsAt ≤ upto := by
  obtain ⟨-, -, -, -, -, -, -, hsp2, hns, -⟩ := hwf
  obtain ⟨a, -, c, d⟩ := hns hst
  have := words_inv w upto h2 s.line s ⟨a, hsp2, c, fun h => d (by omega)⟩
  exact ⟨this.1, by have := this.2.2; omega⟩

/-- `Scanner::judge`, with the window's end at or past the field section's
start, inside the octets. -/
theorem judge_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (e : Usize) (he : s.sect ≤ e.val) :
    ∃ f st', http1.lines.Scanner.judge st bytes bd e = ok (f, st') ∧
      outOf f = (judge (lbOf startLine bd) (sb bytes) s e.val).1 ∧
      Rel st' rows (judge (lbOf startLine bd) (sb bytes) s e.val).2 := by
  have hrel0 := hrel
  have hwf0 := hwf
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.judge judge
  have hcond : (decide (¬st.started = true) && bd.words) =
      (!s.started && (lbOf startLine bd).words) := by
    rw [hstd]; simp [lbOf]
  rw [hcond]
  by_cases hc : (!s.started && (lbOf startLine bd).words) = true
  · rw [if_t hc, if_t hc]
    have hst : s.started = false := by simp at hc; exact hc.1
    obtain ⟨n, hn, hnv⟩ := start_length_spec st rows s hrel0 hlp
      (fun h => by have := (hcr h).1; omega)
    rw [hn, bind_ok]
    simp only [lift, bind_ok]
    have hsl2 : startLength s ≤ s.pos - s.line := by
      unfold startLength; split <;> omega
    have hup : (core.num.Usize.wrapping_add st.line n).val = s.line + startLength s := by
      rw [wadd _ _ (by rw [hline, hnv]; omega), hline, hnv]
    generalize core.num.Usize.wrapping_add st.line n = U at hup ⊢
    obtain ⟨st1, hw1, hrel1⟩ := words_spec rows bytes U (by rw [hup]; omega) st s hrel0
    rw [hw1, bind_ok]
    rw [hup] at hrel1
    obtain ⟨hWI, hwa1⟩ := words_wf (sb bytes) L.val s hwf0 hst (s.line + startLength s)
      (hns hst).2.1 (by rw [sb_length]; omega)
    obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape (sb bytes) (s.line + startLength s) s
    generalize Http1BridgeLinesModel.words (sb bytes) (s.line + startLength s) s = s1
      at hrel1 hWI hwa1 hsh ⊢
    subst hsh
    obtain ⟨c, hc1, hcv⟩ := cr_at_spec st1 rows _ hrel1 (by
      intro h
      dsimp only at h ⊢
      rcases h with h | h
      · have := (hcr h).1; omega
      · have := hbr h; omega)
    rw [hc1, bind_ok]
    obtain ⟨-, -, hf1, hf2⟩ := hWI
    have hline1 := hrel1.2.1
    obtain ⟨o, ho, hov⟩ := start_flaw_spec st1 rows bd startLine bytes _ hrel1 st1.line U c
      (crAt { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 }) hcv
      (by rw [hline1, hup]; dsimp only; omega) (by rw [hup]; omega) hlen
      (by
        intro h
        obtain ⟨a, b, -⟩ := hf1 h
        rw [hline1, hup]; dsimp only at a b hwa1 ⊢; omega)
      (by
        intro h
        obtain ⟨a, b, -⟩ := hf2 h
        rw [hup]; dsimp only at a b hwa1 ⊢; omega)
    rw [hline1, hup] at hov
    rw [ho, bind_ok]
    dsimp only at hov ⊢
    rw [← hov]
    rcases o with _ | f
    · exact ⟨_, _, rfl, rfl, hrel1⟩
    · exact ⟨_, _, rfl, rfl, hrel1⟩
  · rw [if_f hc, if_f hc]
    have hsec := section_over_spec st rows bd startLine s hrel0 e he hsl (by omega)
    by_cases hs : s.started = true
    · rw [if_t (hstd ▸ hs : st.started = true), if_f (by simp [hs] : ¬ (!s.started) = true)]
      rw [hsec, bind_ok]
      by_cases ho : sectionOver (lbOf startLine bd) s e.val = true
      · rw [if_t ho, if_t ho]; exact ⟨_, _, rfl, rfl, hrel0⟩
      · rw [if_f ho, if_f ho]
        obtain ⟨n, hn, hnv⟩ := length_spec st rows s hrel0 hlp
        rw [hn, bind_ok, Http1Bridge.at_eq, bind_ok, line_over_spec st bd startLine s hprop,
          bind_ok]
        have hoct : (Http1Bridge.at16 bytes.val st.line.val).val = octet (sb bytes) s.line := by
          rw [← hline, octet_at]
        rw [hnv, hoct]
        by_cases hl : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s
            (Http1BridgeLinesModel.length s) (octet (sb bytes) s.line) = true
        · rw [if_t hl, if_t hl]; exact ⟨_, _, rfl, rfl, hrel0⟩
        · rw [if_f hl, if_f hl]; exact ⟨_, _, rfl, rfl, hrel0⟩
    · rw [if_f (hstd ▸ hs : ¬ st.started = true), if_t (by simpa using hs : (!s.started) = true)]
      rw [hsec, bind_ok]
      by_cases ho : sectionOver (lbOf startLine bd) s e.val = true
      · rw [if_t ho, if_t ho]; exact ⟨_, _, rfl, rfl, hrel0⟩
      · rw [if_f ho, if_f ho]; exact ⟨_, _, rfl, rfl, hrel0⟩

/-- The model's judge keeps `WF` when the scan goes on. -/
theorem judge_wf (B : LB) (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (e : Nat) :
    WF w L (judge B w s e).2 := by
  have hwf0 := hwf
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  unfold judge
  by_cases hc : (!s.started && B.words) = true
  · rw [if_t hc]
    dsimp only
    have hst : s.started = false := by simp at hc; exact hc.1
    have hsl2 : startLength s ≤ s.pos - s.line := by
      unfold startLength; split <;> omega
    obtain ⟨hWI, hwa1⟩ := words_wf w L s hwf0 hst (s.line + startLength s) (hns hst).2.1
      (by omega)
    obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape w (s.line + startLength s) s
    rw [hsh] at hWI hwa1 ⊢
    obtain ⟨a, b, c, d⟩ := hWI
    refine ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, b, ?_, hrl⟩
    intro _
    refine ⟨a, ?_, c, fun h => d (by omega)⟩
    dsimp only at hwa1 ⊢
    have : startLength { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 } =
        startLength s := rfl
    rw [this]; exact hwa1
  · rw [if_f hc]
    split <;> (try split) <;> (try split) <;> exact hwf0

/-! ## The loop -/

theorem lines_loop_stop {L : Usize} (st : http1.lines.Scanner) (bytes : Slice U8)
    (rows : Array http1.lines.Row L) (bd : http1.lines.Bounds) (f : http1.lines.Found) :
    http1.lines.Scanner.lines_loop st bytes rows bd f false = ok (st, rows, f) := by
  rw [http1.lines.Scanner.lines_loop]
  simp

/-- The loop of `Scanner::lines` computes the model's `loop` with any fuel above
`mu`: it ends, and the model never runs out. -/
theorem loop_spec {L : Usize} (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) :
    ∀ (n : Nat) (st : http1.lines.Scanner) (rows : Array http1.lines.Row L) (s : MS),
      Rel st rows s → WF (sb bytes) L.val s → mu (sb bytes) s < n →
      ∃ st' rows' f, http1.lines.Scanner.lines_loop st bytes rows bd .More true =
          ok (st', rows', f) ∧
        outOf f = (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 ∧
        Rel st' rows' (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2 ∧
        ((Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 = .more →
          WF (sb bytes) L.val
            (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2) ∧
        ((Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 = .bareLF →
          WF (sb bytes) L.val
            (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro st rows s hrel hwf hmu
    rw [http1.lines.Scanner.lines_loop]
    simp only [↓reduceIte]
    obtain ⟨E, hE, hEv⟩ := window_spec st rows bd startLine bytes s hrel hwf
    rw [hE, bind_ok, settled_spec st E s hrel.1, bind_ok]
    obtain ⟨hws, hwl⟩ := window_ge (lbOf startLine bd) (sb bytes) L.val s hwf
    rw [← hEv] at hws hwl
    rw [sb_length] at hwl
    simp only [Http1BridgeLinesModel.loop]
    rw [← hEv]
    by_cases hge : s.pos ≥ E.val
    · simp only [hge, decide_true, ↓reduceIte]
      obtain ⟨f, st', hj, h1, h2⟩ := judge_spec st rows bd startLine bytes s hrel hwf E hws
      simp only [hj, bind_ok, uncurry_apply_pair, lines_loop_stop]
      have := judge_wf (lbOf startLine bd) (sb bytes) L.val s hwf E.val
      exact ⟨_, _, _, rfl, h1, h2, fun _ => this, fun _ => this⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨f, st', rows', ha, h1, h2⟩ := advance_spec st rows bd startLine bytes s hrel hwf E
        hwl (by omega)
      obtain ⟨hw1, hw2⟩ := advance_wf (lbOf startLine bd) (sb bytes) L.val s hwf E.val
        (by rw [sb_length]; exact hwl) (by omega)
      simp only [ha, bind_ok, uncurry_apply_pair]
      generalize advance (lbOf startLine bd) (sb bytes) L.val s E.val = A at h1 h2 hw1 hw2 ⊢
      obtain ⟨o, s'⟩ := A
      dsimp only at h1 h2 hw1 hw2 ⊢
      subst h1
      cases f with
      | More =>
        obtain ⟨hw, hm⟩ := hw1 rfl
        simp only [outOf]
        exact ih st' rows' s' h2 hw (by omega)
      | End k =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | EndOver k =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | BareLf =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun _ => hw2 rfl⟩
      | Start g =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | TooLarge =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | BareLfOver =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩

/-- `Scanner::lines`, with fuel above `mu`. -/
theorem lines_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (n : Nat) (hn : mu (sb bytes) s < n) :
    ∃ f st' rows', http1.lines.Scanner.lines st bytes rows bd = ok (f, st', rows') ∧
      outOf f = (linesF (lbOf startLine bd) (sb bytes) L.val n s).1 ∧
      Rel st' rows' (linesF (lbOf startLine bd) (sb bytes) L.val n s).2 ∧
      ((linesF (lbOf startLine bd) (sb bytes) L.val n s).1 = .more →
        WF (sb bytes) L.val (linesF (lbOf startLine bd) (sb bytes) L.val n s).2) := by
  unfold http1.lines.Scanner.lines linesF
  obtain ⟨st1, rows1, f, hl, h1, h2, hw1, hw2⟩ :=
    loop_spec bd startLine bytes n st rows s hrel hwf hn
  simp only [hl, bind_ok, uncurry_apply_pair]
  generalize Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s = A
    at h1 h2 hw1 hw2 ⊢
  obtain ⟨o, s1⟩ := A
  dsimp only at h1 h2 hw1 hw2 ⊢
  subst h1
  cases f with
  | More => exact ⟨_, _, _, rfl, rfl, h2, hw1⟩
  | End k => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | EndOver k => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | Start g => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | TooLarge => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | BareLfOver => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | BareLf =>
    have hw := hw2 rfl
    have hw0 := hw
    have hrel1 := h2
    simp only [outOf]
    obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
      hstart, hcount, hrows⟩ := h2
    obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hw
    rw [sb_length] at hlen hpos
    simp only [lift, bind_ok]
    have hE : (core.num.Usize.wrapping_add st1.at 1#usize).val = s1.pos + 1 := by
      rw [wadd _ _ (by rw [hat]; simp; omega), hat]; simp
    generalize core.num.Usize.wrapping_add st1.at 1#usize = E at hE ⊢
    rw [← hE]
    have hcond : (decide (¬st1.started = true) && bd.words) =
        (!s1.started && (lbOf startLine bd).words) := by
      rw [hstd]; simp [lbOf]
    rw [hcond]
    by_cases hc : (!s1.started && (lbOf startLine bd).words) = true
    · rw [if_t hc, if_t hc]
      have hst : s1.started = false := by simp at hc; exact hc.1
      have hsl2 : startLength s1 ≤ s1.pos - s1.line := by
        unfold startLength; split <;> omega
      obtain ⟨st2, hw2', hrel2⟩ := words_spec rows1 bytes st1.at (by rw [hat]; omega) st1 s1 hrel1
      rw [hw2', bind_ok]
      rw [hat] at hrel2
      obtain ⟨hWI, hwa2⟩ := words_wf (sb bytes) L.val s1 hw0 hst s1.pos
        (by have := (hns hst).2.1; omega) (by rw [sb_length]; omega)
      obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape (sb bytes) s1.pos s1
      generalize Http1BridgeLinesModel.words (sb bytes) s1.pos s1 = s2 at hrel2 hWI hwa2 hsh ⊢
      subst hsh
      obtain ⟨c, hc1, hcv⟩ := cr_at_spec st2 rows1 _ hrel2 (by
        intro h
        dsimp only at h ⊢
        rcases h with h | h
        · have := (hcr h).1; omega
        · have := hbr h; omega)
      rw [hc1, bind_ok]
      obtain ⟨-, -, hf1, hf2⟩ := hWI
      have hline2 := hrel2.2.1
      have hat2 := hrel2.1
      obtain ⟨o, ho, hov⟩ := start_flaw_spec st2 rows1 bd startLine bytes _ hrel2 st2.line st2.at c
        (crAt { s1 with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 }) hcv
        (by rw [hline2, hat2]; dsimp only; omega) (by rw [hat2]; dsimp only; omega) hlen
        (by
          intro h
          obtain ⟨a, b, -⟩ := hf1 h
          rw [hline2, hat2]; dsimp only at a b hwa2 ⊢; omega)
        (by
          intro h
          obtain ⟨a, b, -⟩ := hf2 h
          rw [hat2]; dsimp only at a b hwa2 ⊢; omega)
      rw [ho, bind_ok]
      rw [hline2, hat2] at hov
      dsimp only at hov ⊢
      rw [← hov]
      rcases o with _ | f
      · have hs2 : st2.started = false := by
          have := hrel2.2.2.2.2.2.2.2.1
          dsimp only at this; rw [this, hst]
        simp only [Option.map_none, hs2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, _, rfl, rfl, hrel2, fun h => by simp at h⟩
      · exact ⟨_, _, _, rfl, rfl, hrel2, fun h => by simp at h⟩
    · rw [if_f hc, if_f hc]
      have hcond2 : (st1.started && decide (¬bd.lf_first = true)) =
          (s1.started && !(lbOf startLine bd).lfFirst) := by
        rw [hstd]; simp [lbOf]
      rw [hcond2]
      by_cases hc2 : (s1.started && !(lbOf startLine bd).lfFirst) = true
      · rw [if_t hc2, if_t hc2]
        rw [section_over_spec st1 rows1 bd startLine s1 hrel1 E (by rw [hE]; omega) hsl (by omega),
          bind_ok]
        by_cases ho : sectionOver (lbOf startLine bd) s1 E.val = true
        · rw [if_t ho, if_t ho]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
        · rw [if_f ho, if_f ho]
          obtain ⟨m, hm, hmv⟩ := length_spec st1 rows1 s1 hrel1 hlp
          rw [hm, bind_ok, Http1Bridge.at_eq, bind_ok, line_over_spec st1 bd startLine s1 hprop,
            bind_ok]
          have hoct : (Http1Bridge.at16 bytes.val st1.line.val).val = octet (sb bytes) s1.line := by
            rw [← hline, octet_at]
          rw [hmv, hoct]
          by_cases hl : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s1
              (Http1BridgeLinesModel.length s1) (octet (sb bytes) s1.line) = true
          · rw [if_t hl, if_t hl]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
          · rw [if_f hl, if_f hl]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
      · rw [if_f hc2, if_f hc2]
        exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩

/-! ## The scan -/

/-- The fuel the model is run with is more than `mu` of any `WF` state. -/
theorem mu_lt_fuel (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) : mu w s < fuel w := by
  have := hwf.2.1
  unfold mu fuel
  split <;> omega

theorem with_phase (st : http1.lines.Scanner) (p : http1.lines.Phase) (h : st.phase = p) :
    { st with phase := p } = st := by
  subst h; rfl

/-- `Scanner::scan`: the translation returns `ok` with the model's `scan`, run
with `fuel`, on the spec octets of the slice. The model's loop never runs out
of that fuel (`mu_lt_fuel`, `loop_spec`), so the translated loop ends with the
model's result. When the scan goes on, its state is `WF` again. -/
theorem scan_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) :
    ∃ f st' rows', http1.lines.Scanner.scan st bytes rows bd = ok (f, st', rows') ∧
      outOf f = (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).1 ∧
      Rel st' rows' (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).2 ∧
      ((scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).1 = .more →
        WF (sb bytes) L.val (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).2) := by
  have hwf0 := hwf
  have hmu := mu_lt_fuel (sb bytes) L.val s hwf
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.scan scan
  revert hph
  cases hp : st.phase <;> intro hph <;> simp only [bind_ok, uncurry_apply_pair]
  all_goals
    have hrelP : Rel st rows s :=
      ⟨hat, hline, by rw [hp]; exact hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp,
        hfsp, hssp, hstart, hcount, hrows⟩
    rw [with_phase st _ hp]
    obtain ⟨q, hq, hqv⟩ := quiet_spec _ rows bd startLine s hrelP
    rw [hq, bind_ok]
  · -- Plain
    have hph' : s.phase = .plain := by rw [← hph]; rfl
    have hqv' : (Slice.len bytes ≤ q) ↔ (sb bytes).length ≤ quiet (lbOf startLine bd) s := by
      rw [UScalar.le_equiv, slice_len, hqv, sb_length]
      have := len_le bytes
      omega
    by_cases hQ : (sb bytes).length ≤ quiet (lbOf startLine bd) s
    · have hc : (true && decide (Slice.len bytes ≤ q)) = true := by simp [hqv'.mpr hQ]
      rw [if_t hc, if_t (And.intro hph' hQ)]
      have hsw : (st.started || decide (¬bd.words = true)) =
          (s.started || !(lbOf startLine bd).words) := by
        rw [hstd]; simp [lbOf]
      rw [hsw]
      obtain ⟨r, hr, hrv⟩ : ∃ r : Usize,
          (if (s.started || !(lbOf startLine bd).words) = true then
            http1.class.scan http1.class.FieldByte.Insts.Fictionet_codecAsciiClass bytes st.at
          else http1.class.scan http1.class.WordByte.Insts.Fictionet_codecAsciiClass bytes st.at) =
            ok r ∧
          r.val = (if (s.started || !(lbOf startLine bd).words) = true then
            lead Http1Bridge.fieldByte ((sb bytes).drop s.pos)
          else lead Http1Bridge.wordByte ((sb bytes).drop s.pos)) := by
        by_cases hsw' : (s.started || !(lbOf startLine bd).words) = true
        · obtain ⟨n, hn, hnv⟩ := Http1Bridge.scan_spec
            http1.class.FieldByte.Insts.Fictionet_codecAsciiClass _ Http1Bridge.FieldByte_has bytes
            st.at
          refine ⟨n, by rw [if_t hsw', hn], ?_⟩
          rw [if_t hsw', hnv, hat, sb, ← Http1ChunkLine.specBytes_drop, lead_specBytes]
        · obtain ⟨n, hn, hnv⟩ := Http1Bridge.scan_spec
            http1.class.WordByte.Insts.Fictionet_codecAsciiClass _ Http1Bridge.WordByte_has bytes
            st.at
          refine ⟨n, by rw [if_f hsw', hn], ?_⟩
          rw [if_f hsw', hnv, hat, sb, ← Http1ChunkLine.specBytes_drop, lead_specBytes]
      rw [hr, bind_ok]
      simp only [lift, bind_ok]
      rw [← hrv]
      have hrle : r.val ≤ (sb bytes).length - s.pos := by
        rw [hrv]
        split
        · have := lead_le Http1Bridge.fieldByte ((sb bytes).drop s.pos); simpa using this
        · have := lead_le Http1Bridge.wordByte ((sb bytes).drop s.pos); simpa using this
      rw [sb_length] at hrle
      have hi2 : (core.num.Usize.wrapping_add st.at r).val = s.pos + r.val := by
        rw [wadd _ _ (by rw [hat]; omega), hat]
      generalize core.num.Usize.wrapping_add st.at r = A at hi2 ⊢
      have hrelA :
          Rel { st with «at» := A, phase := .Plain } rows { s with pos := s.pos + r.val } :=
        ⟨hi2, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
          hstart, hcount, hrows⟩
      have hwfA := wf_move (sb bytes) L.val s hwf0 (by rw [hph']; decide) (s.pos + r.val) (by omega)
        (by rw [sb_length]; omega)
      by_cases hge : s.pos + r.val ≥ (sb bytes).length
      · have hge' : A ≥ Slice.len bytes := by
          rw [ge_iff_le, UScalar.le_equiv, slice_len, hi2]; rw [sb_length] at hge; exact hge
        rw [if_t hge', if_t hge]
        exact ⟨_, _, _, rfl, rfl, hrelA, fun _ => hwfA⟩
      · have hge' : ¬ A ≥ Slice.len bytes := by
          rw [ge_iff_le, UScalar.le_equiv, slice_len, hi2]; rw [sb_length] at hge; exact hge
        rw [if_f hge', if_f hge]
        exact lines_spec _ rows bd startLine bytes _ hrelA hwfA _
          (mu_lt_fuel (sb bytes) L.val _ hwfA |>.trans_le (le_refl _))
    · have hc : ¬ (true && decide (Slice.len bytes ≤ q)) = true := by
        simpa [hqv'] using hQ
      rw [if_f hc, if_f (fun h => hQ h.2)]
      obtain ⟨f, st', rows', hl, h1, h2, h3⟩ := lines_spec _ rows bd startLine bytes s hrelP hwf0 _
        hmu
      exact ⟨f, st', rows', hl, h1, h2, h3⟩
  all_goals
    have hnp : ¬ (s.phase = .plain ∧ (sb bytes).length ≤ quiet (lbOf startLine bd) s) := by
      rw [← hph]; simp [phOf]
    rw [if_f hnp]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, st', rows', hl, h1, h2, h3⟩ :=
      lines_spec _ rows bd startLine bytes s hrelP hwf0 _ hmu
    exact ⟨f, st', rows', hl, h1, h2, h3⟩

end Http1BridgeLines

#print axioms Http1BridgeLines.sat_val
#print axioms Http1BridgeLines.octet_sb
#print axioms Http1BridgeLines.row_spec
#print axioms Http1BridgeLines.set_row_spec
#print axioms Http1BridgeLines.taken_spec
#print axioms Http1BridgeLines.started_spec
#print axioms Http1BridgeLines.settled_spec
#print axioms Http1BridgeLines.may_end_spec
#print axioms Http1BridgeLines.length_spec
#print axioms Http1BridgeLines.line_over_spec
#print axioms Http1BridgeLines.section_over_spec
#print axioms Http1BridgeLines.start_length_spec
#print axioms Http1BridgeLines.cr_at_spec
#print axioms Http1BridgeLines.quiet_spec
#print axioms Http1BridgeLines.window_spec
#print axioms Http1BridgeLines.stop_spec
#print axioms Http1BridgeLines.words_loop_spec
#print axioms Http1BridgeLines.words_spec
#print axioms Http1BridgeLines.words_shape
#print axioms Http1BridgeLines.start_flaw_spec
#print axioms Http1BridgeLines.words_inv
#print axioms Http1BridgeLines.close_spec
#print axioms Http1BridgeLines.advance_spec
#print axioms Http1BridgeLines.close_wf
#print axioms Http1BridgeLines.stop_wf
#print axioms Http1BridgeLines.advance_wf
#print axioms Http1BridgeLines.judge_spec
#print axioms Http1BridgeLines.judge_wf
#print axioms Http1BridgeLines.loop_spec
#print axioms Http1BridgeLines.lines_spec
#print axioms Http1BridgeLines.mu_lt_fuel
#print axioms Http1BridgeLines.scan_spec
