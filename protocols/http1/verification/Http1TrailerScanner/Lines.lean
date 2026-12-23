import Http1BridgeLinesScan
import Http1TrailerOctets
import Http1BridgeFieldLine
import Http1RfcLinesServer5

/-! # The trailer section's scanner, as the decoder reads it

`decoder.rs` reads a trailer section with the lines scanner (`fn bounds`
with `head` false: no start-line, the limit `max_trailer` on the octets
before the closing CRLF, the line limit `max_field_line`). After a scan it
reads the scanner's unfinished line (`Scanner::tail`) and, when a limit was
passed, how far it had read then (`Scanner::over_at`). This file gives both,
on the state the model of the scanner stands for (`Rel`), and what the
bounds say in the reference's terms (`trLB`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1ChunkLine (specByte specBytes)

namespace Http1TrailerScanner

set_option autoImplicit false

/-! ## The bounds -/

/-- The bounds of a trailer section: a limit of `mt` octets on the section, of
`ml` on each line, and for a client an LF with no CR before it reported
whatever limit it passes. -/
def trLB (server : Bool) (mt ml : Nat) : LB :=
  ⟨false, 0, false, 0, 0, false, mt, false, ml, !server⟩

/-- The decoder's trailer bounds are `trLB`. -/
theorem lbOf_trailer (limits : http1.head.Limits) (server : Bool) (bd : http1.lines.Bounds)
    (h : http1.decoder.bounds limits server false = ok bd) :
    lbOf false bd = trLB server limits.max_trailer.val limits.max_field_line.val := by
  rw [Http1DecoderBody.bounds_eq] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
  subst h
  simp [lbOf, trLB]

variable {server : Bool} {mt ml : Nat}

@[simp] theorem tr_startLine : (trLB server mt ml).startLine = false := rfl
@[simp] theorem tr_words : (trLB server mt ml).words = false := rfl
@[simp] theorem tr_whole : (trLB server mt ml).whole = false := rfl
@[simp] theorem tr_maxSection : (trLB server mt ml).maxSection = mt := rfl
@[simp] theorem tr_countsEnd : (trLB server mt ml).countsEnd = false := rfl
@[simp] theorem tr_maxLine : (trLB server mt ml).maxLine = ml := rfl
@[simp] theorem tr_lfFirst : (trLB server mt ml).lfFirst = !server := rfl

theorem tr_skipped (ls : List Bytes) : skipped (trLB server mt ml) ls = 0 := by
  simp [skipped]

theorem tr_started (ls : List Bytes) : started (trLB server mt ml) ls = true := by
  simp [started]

theorem tr_fieldLines (ls : List Bytes) : fieldLines (trLB server mt ml) ls = ls := by
  simp [fieldLines]

theorem tr_sec (ls : List Bytes) : sec (trLB server mt ml) ls = 0 := by
  simp [sec, fieldStart]

theorem tr_size (ls : List Bytes) (t : Bytes) :
    size (trLB server mt ml) ls t = off ls ls.length + t.length - (if t == [bCR] then 1 else 0) := by
  simp [size, tr_sec]

theorem tr_proper (ls : List Bytes) :
    proper (trLB server mt ml) ls = ls.any Http1Rfc.Lines.proper1 := by
  simp only [proper, tr_fieldLines]
  rfl

theorem tr_lineOver (ls : List Bytes) (l : Bytes) :
    Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls l =
      Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) l := by
  simp [Http1BridgeLinesFacts.lineOver, Http1Rfc.Lines.lineOverS, tr_proper]

theorem tr_shape : Shape (trLB server mt ml) := by
  refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
  simp at h

/-! ## The unfinished line -/

/-- What `Scanner::tail` gives, on the model's fields: the line's start; its
end, before a last CR that can still begin its CRLF; whether there is such a
CR; whether the line holds a control character or a bare CR. -/
theorem tail_spec {L : Usize} (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (hlim : s.phase = .cr → s.line + s.firstCr ≤ Usize.max) :
    ∃ tl, http1.lines.Scanner.tail st = ok tl ∧ tl.start.val = s.line ∧
      tl.pending = decide (s.phase = .cr ∧ s.bare = false) ∧
      tl.end.val = (if s.phase = .cr ∧ s.bare = false then s.line + s.firstCr else s.pos) ∧
      tl.flawed = (s.dirty || s.bare) := by
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, -⟩ := hrel
  unfold http1.lines.Scanner.tail
  rw [← hph, ← hbare, ← hdirty]
  cases hp : st.phase <;> cases hb : st.bare <;> simp [phOf, hat, hline]
  have hl := hlim (by rw [← hph, hp]; rfl)
  rw [hfcr]
  have : s.line + s.firstCr < Usize.size := by
    have := Http1Bridge.usize_size; omega
  exact Nat.mod_eq_of_lt this

/-! ## Where a limit was passed -/

/-- How many octets of the section had been read when a limit was first
passed, on the model's state, as `Scanner::over_at` computes it (`overAt`): the section
limit at `sect + maxSection + 1` octets, once read (one octet later when that
octet is a CR that starts the line, which a section not counting its closing
CRLF does not count yet), and the unfinished line's limit at
`line + maxLine + 1`; past every count (`Usize.max`) when neither. -/
def secAt (B : LB) (w : Bytes) (s : MS) : Nat :=
  if s.sect + B.maxSection + 1 ≤ s.pos then
    (if B.countsEnd = false ∧ s.line + 1 = s.sect + B.maxSection + 1 ∧ octet w s.line = 13 then
      s.sect + B.maxSection + 1 + 1
    else s.sect + B.maxSection + 1)
  else Usize.max

@[inherit_doc secAt]
def overAt (B : LB) (w : Bytes) (s : MS) : Nat :=
  if Http1BridgeLinesModel.lineOver B s (length s) (octet w s.line) = true then
    min (s.line + B.maxLine + 1) (secAt B w s)
  else secAt B w s

theorem length_le (s : MS) (hlp : s.line ≤ s.pos)
    (hcr : (s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos) :
    length s ≤ s.pos - s.line := by
  unfold length
  cases hp : s.phase <;> simp only
  · omega
  · omega
  · have := hcr (Or.inl hp); omega
  · have := hcr (Or.inr hp); omega

/-- `Scanner::over_at` on the scanner the model's state `s` stands for. -/
theorem over_at_spec {L : Usize} (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (bytes : Slice U8) (bd : http1.lines.Bounds)
    (startLine : Bool) (hpos : s.pos < Usize.max) (hlp : s.line ≤ s.pos)
    (hcr : (s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos) :
    ∃ v, http1.lines.Scanner.over_at st bytes bd = ok v ∧
      v.val = overAt (lbOf startLine bd) (sb bytes) s := by
  have hrel' := hrel
  obtain ⟨hat, hline, -, -, -, -, -, -, hsect, hprop, -⟩ := hrel'
  obtain ⟨n, hn, hnv⟩ := length_spec st rows s hrel hlp
  have hlen := length_le s hlp hcr
  have hS := sat_val st.section bd.max_section
  have hoct : (Http1Bridge.at16 bytes.val st.line.val).val = octet (sb bytes) s.line := by
    rw [← octet_at, hline]
  have hsec1 : (core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
      bd.max_section) 1#usize).val = min (s.sect + bd.max_section.val + 1) Usize.max := by
    rw [sat_val, hS, hsect]; simp; omega
  have hw1 : (core.num.Usize.wrapping_add st.line 1#usize).val = s.line + 1 := by
    rw [wadd _ _ (by simp; omega), hline]; simp
  have hlo := line_over_spec st bd startLine s hprop n (Http1Bridge.at16 bytes.val st.line.val)
  rw [hoct, hnv] at hlo
  -- the section's limit
  obtain ⟨first, hfirst, hfv⟩ : ∃ first : Usize,
      (if core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section bd.max_section)
          1#usize ≤ st.at then
        (if (decide ¬bd.counts_end = true && decide (core.num.Usize.wrapping_add st.line 1#usize =
            core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section bd.max_section)
              1#usize) && decide (Http1Bridge.at16 bytes.val st.line.val =
                UScalar.cast UScalarTy.U16 13#u8)) = true then
          ok (core.num.Usize.saturating_add (core.num.Usize.saturating_add
            (core.num.Usize.saturating_add st.section bd.max_section) 1#usize) 1#usize)
        else ok (core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
          bd.max_section) 1#usize))
      else ok core.num.Usize.MAX) = ok first ∧
      first.val = secAt (lbOf startLine bd) (sb bytes) s := by
    unfold secAt
    simp only [lbOf]
    by_cases hS1 : s.sect + bd.max_section.val + 1 ≤ s.pos
    · have hsl : core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
          bd.max_section) 1#usize ≤ st.at := by
        rw [UScalar.le_equiv, hsec1, hat]; omega
      rw [ite_t hsl]
      simp only [hS1, ↓reduceIte]
      have hcv : (decide ¬bd.counts_end = true && decide (core.num.Usize.wrapping_add st.line 1#usize =
            core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section bd.max_section)
              1#usize) && decide (Http1Bridge.at16 bytes.val st.line.val =
                UScalar.cast UScalarTy.U16 13#u8)) =
          decide (bd.counts_end = false ∧ s.line + 1 = s.sect + bd.max_section.val + 1 ∧
            octet (sb bytes) s.line = 13) := by
        have e1 : (core.num.Usize.wrapping_add st.line 1#usize =
            core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section bd.max_section)
              1#usize) ↔ s.line + 1 = s.sect + bd.max_section.val + 1 := by
          rw [usize_eq, hw1, hsec1]; omega
        have e2 : (Http1Bridge.at16 bytes.val st.line.val = UScalar.cast UScalarTy.U16 13#u8) ↔
            octet (sb bytes) s.line = 13 := by
          rw [u16_eq_iff, hoct, cast16_lit]; simp
        simp only [decide_not, e1, e2]
        cases bd.counts_end <;> simp
      rw [hcv]
      by_cases hc : bd.counts_end = false ∧ s.line + 1 = s.sect + bd.max_section.val + 1 ∧
          octet (sb bytes) s.line = 13
      · rw [ite_t (by simpa using hc)]
        simp only [hc.1, hc.2.1, hc.2.2, and_self, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        rw [sat_val, hsec1]; simp; omega
      · rw [ite_f (by simpa using hc)]
        simp only [hc, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        rw [hsec1]; omega
    · have hsl : ¬ core.num.Usize.saturating_add (core.num.Usize.saturating_add st.section
          bd.max_section) 1#usize ≤ st.at := by
        rw [UScalar.le_equiv, hsec1, hat]; omega
      rw [ite_f hsl]
      simp only [hS1, ↓reduceIte]
      exact ⟨_, rfl, max_val⟩
  unfold http1.lines.Scanner.over_at
  simp only [lift, bind_ok, hn, Http1Bridge.at_eq, hfirst, hlo]
  unfold overAt
  by_cases hov : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s
      (Http1BridgeLinesModel.length s) (octet (sb bytes) s.line) = true
  · have hov' := hov
    simp only [lbOf] at hov'
    simp only [hov, ↓reduceIte]
    -- the line's limit is passed within the octets read
    have hml : s.line + bd.max_line.val + 1 ≤ s.pos := by
      unfold Http1BridgeLinesModel.lineOver at hov'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hov'
      omega
    have hlv : (core.num.Usize.saturating_add (core.num.Usize.saturating_add st.line bd.max_line)
        1#usize).val = s.line + bd.max_line.val + 1 := by
      rw [sat_val, sat_val, hline]; simp; omega
    by_cases hlt : core.num.Usize.saturating_add (core.num.Usize.saturating_add st.line bd.max_line)
        1#usize < first
    · rw [ite_t hlt]
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.lt_equiv, hlv, hfv] at hlt
      rw [hlv]
      show s.line + bd.max_line.val + 1 =
        min (s.line + bd.max_line.val + 1) (secAt (lbOf startLine bd) (sb bytes) s)
      omega
    · rw [ite_f hlt]
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.lt_equiv, hlv, hfv] at hlt
      rw [hfv]
      show secAt (lbOf startLine bd) (sb bytes) s =
        min (s.line + bd.max_line.val + 1) (secAt (lbOf startLine bd) (sb bytes) s)
      omega
  · simp only [Bool.not_eq_true] at hov
    simp only [hov, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hfv⟩

/-! ## A finished trailer line -/

theorem tchar_fieldByte : ∀ x : Http1Spec.Byte, isTchar x = true → Http1Bridge.fieldByte x = true := by
  decide

theorem colon_fieldByte : Http1Bridge.fieldByte bColon = true := by decide

/-- The field-line parser's shape of a line, read as `trailer_line_ok` reads
it, is the reference's `trailerLineOk`: a field line, or after another line a
continuation of value octets. -/
theorem lineShape_trailer (prev : Bool) (L : Bytes) :
    (match Http1Bridge.Field.lineShape (L.all Http1Bridge.fieldByte) (L.contains bCR) L with
      | .Field => true
      | .WsBeforeColon => false
      | .Continuation => prev && L.all Http1Bridge.fieldByte
      | .Bad => false) = trailerLineOk prev L := by
  unfold Http1Bridge.Field.lineShape trailerLineOk
  by_cases hws : startsWs L = true
  · simp only [hws, ↓reduceIte]
    rfl
  · simp only [hws, Bool.false_eq_true, ↓reduceIte]
    unfold fieldHeadOk
    by_cases hn : (L.takeWhile isTchar).isEmpty = true
    · simp [hn]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have hL := List.takeWhile_append_dropWhile (p := isTchar) (l := L)
      cases hd : L.dropWhile isTchar with
      | nil => rfl
      | cons x r =>
        rw [hd] at hL
        by_cases hx : x = bColon
        · subst hx
          have hall : L.all Http1Bridge.fieldByte = r.all isValueOctet := by
            rw [← hL, List.all_append, List.all_cons]
            have h1 : (L.takeWhile isTchar).all Http1Bridge.fieldByte = true := by
              rw [List.all_eq_true]
              intro y hy
              exact tchar_fieldByte y (List.all_eq_true.mp (List.all_takeWhile) y hy)
            rw [h1, colon_fieldByte]
            simp only [Bool.true_and]
            rfl
          rw [hall]
          cases h : r.all isValueOctet <;> simp only [h, ↓reduceIte, beq_self_eq_true,
            Bool.true_and, Bool.false_eq_true] <;> rfl
        · have hx' : (x == bColon) = false := by simpa using hx
          simp only [hx', Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          split
          · rename_i h; split at h <;> cases h
          · rfl
          · rename_i h; split at h <;> cases h
          · rfl

/-- `trailer_line_ok` on a row the scanner wrote for a line of the section:
the reference's `trailerLineOk`, with a line before it when the row is not
the first. -/
theorem trailer_line_ok_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (i : Usize)
    (row : http1.lines.Row) (hr : rows.val[i.val]? = some row)
    (hse : row.start.val ≤ row.end.val) (he : row.end.val ≤ bytes.val.length)
    (hclean : row.clean = (Http1Bridge.Field.seg bytes.val row.start.val row.end.val).all
      Http1Bridge.fieldByte)
    (hbare : row.bare_cr = (Http1Bridge.Field.seg bytes.val row.start.val row.end.val).contains bCR) :
    http1.decoder.trailer_line_ok bytes rows i =
      ok (trailerLineOk (i.val ≠ 0) (Http1Bridge.Field.seg bytes.val row.start.val row.end.val)) := by
  obtain ⟨row', hfl, hsame, -⟩ := Http1Bridge.Field.field_line_spec bytes row hse he
  unfold http1.decoder.trailer_line_ok
  rw [Http1BridgeLines.row_spec, hr, Option.getD_some]
  simp only [bind_ok, hfl]
  rw [← lineShape_trailer, ← hclean, ← hbare]
  generalize hsh : Http1Bridge.Field.lineShape row.clean row.bare_cr
    (Http1Bridge.Field.seg bytes.val row.start.val row.end.val) = sh at hsame
  cases sh with
  | Continuation =>
    rw [hsame (by simp), Http1BridgeLines.bne_usize]
    simp
  | _ => simp

/-! ## The lines checked so far -/

/-- The finished lines `ls` can be those of a trailer section: each is a field
line or, after the first, a continuation. -/
theorem linesOk_iff : ∀ (prev : Bool) (ls : List Bytes), trailerLinesOk prev ls = true ↔
    ∀ i (h : i < ls.length), trailerLineOk (prev || i ≠ 0) ls[i] = true
  | _, [] => by simp [trailerLinesOk]
  | prev, l :: ls => by
    rw [trailerLinesOk, Bool.and_eq_true, linesOk_iff true ls]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa using h1 i (by simpa using hi)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have h0 := h 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        simpa using h0
      · have h1 := h (i + 1) (by simpa using hi)
        rw [List.getElem_cons_succ] at h1
        simpa using h1

/-- `trailer_flaw`'s loop over the rows not yet checked: it stops at the first
row that is no field line or continuation, past it, or checks every row. -/
theorem flaw_loop (st : http1.lines.Scanner) (rows : Slice http1.lines.Row) (bytes : Slice U8)
    (okLine : Nat → Bool)
    (hline : ∀ i : Usize, i.val < st.count.val →
      http1.decoder.trailer_line_ok bytes rows i = ok (okLine i.val)) :
    ∀ (n : Nat) (check : http1.decoder.TrailerCheck), st.count.val - check.rows.val ≤ n →
      check.rows.val ≤ st.count.val →
      ∃ r f, http1.decoder.trailer_flaw_loop check st rows bytes false =
          ok (r, check.line, check.name_at, check.named, st.at, st.line, st.phase, st.dirty,
            st.bare, st.first_cr, st.empties, st.started, st.section, st.proper, st.words_at,
            st.spaces, st.first_sp, st.second_sp, st.start, st.count, f) ∧
        check.rows.val ≤ r.val ∧ r.val ≤ st.count.val ∧
        (f = false ↔ ∀ i, check.rows.val ≤ i → i < st.count.val → okLine i = true) ∧
        (f = false → r.val = st.count.val) := by
  intro n
  induction n with
  | zero =>
    intro check hn hle
    have heq : check.rows.val = st.count.val := by omega
    refine ⟨check.rows, false, ?_, le_rfl, hle, ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩,
      fun _ => heq⟩
    rw [http1.decoder.trailer_flaw_loop.eq_1]
    have : ¬ check.rows < st.count := by rw [UScalar.lt_equiv]; omega
    simp [this]
  | succ n ih =>
    intro check hn hle
    by_cases hlt : check.rows.val < st.count.val
    · have hlt' : check.rows < st.count := by rw [UScalar.lt_equiv]; exact hlt
      rw [http1.decoder.trailer_flaw_loop.eq_1]
      simp only [decide_eq_true hlt', hline check.rows hlt, bind_ok, lift]
      have hw : (core.num.Usize.wrapping_add check.rows 1#usize).val = check.rows.val + 1 := by
        rw [Http1BridgeLines.wadd _ _ (by have := Http1BridgeLines.usize_le st.count; simp; omega)]
        simp
      generalize hc1 : ({ check with rows := core.num.Usize.wrapping_add check.rows 1#usize } :
        http1.decoder.TrailerCheck) = c1
      have hc1r : c1.rows.val = check.rows.val + 1 := by rw [← hc1]; exact hw
      have hc1o : c1.line = check.line ∧ c1.name_at = check.name_at ∧ c1.named = check.named := by
        rw [← hc1]; exact ⟨rfl, rfl, rfl⟩
      cases hok : okLine check.rows.val with
      | true =>
        obtain ⟨r, f, hr, h1, h2, h3, h4⟩ := ih c1 (by omega) (by omega)
        rw [hc1o.1, hc1o.2.1, hc1o.2.2] at hr
        refine ⟨r, f, hr, by omega, h2, ?_, h4⟩
        rw [h3]
        constructor
        · intro h i hi1 hi2
          by_cases he : i = check.rows.val
          · rw [he]; exact hok
          · exact h i (by omega) hi2
        · intro h i hi1 hi2
          exact h i (by omega) hi2
      | false =>
        rw [http1.decoder.trailer_flaw_loop.eq_1]
        simp only [Bool.false_eq_true]
        rw [← hc1o.1, ← hc1o.2.1, ← hc1o.2.2]
        refine ⟨_, true, rfl, by omega, by omega, ⟨fun h => ?_, ?_⟩,
          fun h => by cases h⟩
        · cases h
        · intro h
          have := h check.rows.val le_rfl hlt
          rw [hok] at this; cases this
    · have heq : check.rows.val = st.count.val := by omega
      refine ⟨check.rows, false, ?_, le_rfl, hle, ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩,
        fun _ => heq⟩
      rw [http1.decoder.trailer_flaw_loop.eq_1]
      have : ¬ check.rows < st.count := by rw [UScalar.lt_equiv]; omega
      simp [this]

/-! ## The rows of the finished lines -/

theorem tr_placed (ls : List Bytes) :
    (placed (trLB server mt ml) ls).2 = Http1Rfc.Lines.fieldsFrom ls 0 := by
  dsimp only [placed, Http1Rfc.Lines.fieldsFrom]
  simp [tr_fieldLines]

theorem seg_take (bytes : Slice U8) (p a b : Nat) (hab : a ≤ b) (hbp : b ≤ p)
    (hp : p ≤ bytes.val.length) :
    Http1Bridge.Field.seg bytes.val a b = (((sb bytes).take p).drop a).take (b - a) := by
  rw [Http1Bridge.Field.seg, Http1Bridge.Field.range_eq _ hab (by omega)]
  simp only [sb, Http1ChunkLine.specBytes, List.map_drop, List.map_take]
  rw [List.take_drop, List.take_take, Nat.min_eq_left (by omega)]
  congr 2; omega

/-- Row `i` of the table the scanner keeps, after it looked at octets whose
finished lines are `ls`: where line `i` is, its octets, and its flags. -/
theorem row_line {L : Usize} (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L)
    (s : MS) (hrel : Rel st rows s) (bytes : Slice U8) (h32 : s.pos < 4294967296)
    (ls : List Bytes) (X : Bytes) (hq : (sb bytes).take s.pos = joinLines ls ++ X)
    (hpos : s.pos ≤ bytes.val.length)
    (hrows : s.rows = (placed (trLB server mt ml) ls).2.map (fun p => rowM p.1 p.2))
    (i : Nat) (hi : i < ls.length) :
    ∃ row, (Array.to_slice rows).val[i]? = some row ∧ row.start.val = off ls i ∧
      row.end.val = off ls i + ls[i].length ∧
      Http1Bridge.Field.seg bytes.val row.start.val row.end.val = ls[i] ∧
      row.clean = ls[i].all Http1Bridge.fieldByte ∧ row.bare_cr = ls[i].contains bCR := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt, hrr⟩ := hrel
  have hlen : ((sb bytes).take s.pos).length = s.pos := by
    rw [List.length_take, sb_length]; omega
  have hfl : (Http1Rfc.Lines.fieldsFrom ls 0).length = ls.length := by
    rw [Http1Rfc.Lines.fieldsFrom_length]; simp
  have hri : i < s.rows.length := by rw [hrows, tr_placed, List.length_map, hfl]; exact hi
  obtain ⟨hix, hR⟩ := hrr i hri
  obtain ⟨hii, hfi⟩ := Http1Rfc.Lines.fieldsFrom_get ls 0 i (by rw [hfl]; exact hi)
  have hsr : s.rows[i] = rowM (off ls i) ls[i] := by
    simp only [hrows, tr_placed, List.getElem_map, hfi, Nat.zero_add]
  rw [hsr] at hR
  obtain ⟨hla, hlb, hlc⟩ := Http1Rfc.Lines.line_at ls X i hi
  rw [← hq, hlen] at hla
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  have hlo : off ls i < 4294967296 := by omega
  have hle : off ls i + ls[i].length < 4294967296 := by omega
  refine ⟨rows.val[i]'hix, by simp [Array.to_slice], ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp [rowM, Nat.mod_eq_of_lt hlo]
  · rw [h2]; simp [rowM, Nat.mod_eq_of_lt hle]
  · rw [h1, h2]
    simp only [rowM, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hle]
    rw [seg_take bytes s.pos _ _ (by omega) (by omega) hpos, hq]
    rw [show off ls i + ls[i].length - off ls i = ls[i].length by omega]
    exact hlb
  · rw [h3]; rfl
  · rw [h4]; rfl


end Http1TrailerScanner
