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


end Http1BridgeLines
