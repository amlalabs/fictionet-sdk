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
  unfold http1.decoder.bounds at h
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
    (s : MS) (hrel : Rel st rows s) (bytes : Slice U8) (h32 : bytes.val.length < 4294967296)
    (ls : List Bytes) (t : Bytes) (hsplit : split ((sb bytes).take s.pos) = some (ls, t))
    (hpos : s.pos ≤ bytes.val.length) (hls : LsOk (trLB server mt ml) ls s)
    (i : Nat) (hi : i < ls.length) :
    ∃ row, (Array.to_slice rows).val[i]? = some row ∧ row.start.val = off ls i ∧
      row.end.val = off ls i + ls[i].length ∧
      Http1Bridge.Field.seg bytes.val row.start.val row.end.val = ls[i] ∧
      row.clean = ls[i].all Http1Bridge.fieldByte ∧ row.bare_cr = ls[i].contains bCR := by
  obtain ⟨-, -, -, -, -, hrows⟩ := hls
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt, hrr⟩ := hrel
  have hsp := split_shape _ _ _ hsplit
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
  obtain ⟨hla, hlb, hlc⟩ := Http1Rfc.Lines.line_at ls t i hi
  rw [← hsp.1, hlen] at hla
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  have hlo : off ls i < 4294967296 := by omega
  have hle : off ls i + ls[i].length < 4294967296 := by omega
  refine ⟨rows.val[i]'hix, by simp [Array.to_slice], ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp [rowM, Nat.mod_eq_of_lt hlo]
  · rw [h2]; simp [rowM, Nat.mod_eq_of_lt hle]
  · rw [h1, h2]
    simp only [rowM, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hle]
    rw [seg_take bytes s.pos _ _ (by omega) (by omega) hpos, hsp.1]
    rw [show off ls i + ls[i].length - off ls i = ls[i].length by omega]
    exact hlb
  · rw [h3]; rfl
  · rw [h4]; rfl

/-! ## The unfinished line, in the reference's terms -/

theorem fieldByte_valueOctet (x : Http1Spec.Byte) : Http1Bridge.fieldByte x = isValueOctet x := rfl

/-- An unfinished line of value octets that does not start with whitespace,
with a CR after it that can begin its CRLF when `pending`: it can still be a
field line exactly when it holds only token octets and no CR follows, or its
token octets are a name followed by a colon. -/
theorem tailOk_name (prev pending : Bool) (c : Bytes) (hc : c.all Http1Bridge.fieldByte = true)
    (hcr : bCR ∉ c) (hws : startsWs c = false) (hne : c ≠ []) :
    trailerTailOk prev (if pending then c ++ [bCR] else c) =
      (if (c.takeWhile isTchar).length < c.length then
        (decide (0 < (c.takeWhile isTchar).length) &&
          c[(c.takeWhile isTchar).length]? == some bColon)
      else !pending) := by
  have hs := List.takeWhile_append_dropWhile (p := isTchar) (l := c)
  have hfh : fieldHeadOk c = (match c.dropWhile isTchar with
      | [] => false
      | x :: _ => !(c.takeWhile isTchar).isEmpty && x == bColon) := by
    unfold fieldHeadOk
    cases hd : c.dropWhile isTchar with
    | nil => cases (c.takeWhile isTchar).isEmpty <;> rfl
    | cons x r =>
      have hr : r.all isValueOctet = true := by
        rw [List.all_eq_true]
        intro y hy
        have : y ∈ c := by rw [← hs, hd]; simp [hy]
        rw [← fieldByte_valueOctet]
        exact List.all_eq_true.mp hc y this
      simp [hr]
  have hfp : fieldHeadPrefixOk c = (match c.dropWhile isTchar with
      | [] => true
      | x :: _ => !(c.takeWhile isTchar).isEmpty && x == bColon) := by
    unfold fieldHeadPrefixOk
    cases hd : c.dropWhile isTchar with
    | nil => rfl
    | cons x r =>
      have hr : r.all isValueOctet = true := by
        rw [List.all_eq_true]
        intro y hy
        have : y ∈ c := by rw [← hs, hd]; simp [hy]
        rw [← fieldByte_valueOctet]
        exact List.all_eq_true.mp hc y this
      simp [hr]
  have hk : ∀ x r, c.dropWhile isTchar = x :: r →
      (c.takeWhile isTchar).length < c.length ∧ c[(c.takeWhile isTchar).length]? = some x := by
    intro x r hd
    rw [hd] at hs
    have hl := congrArg List.length hs
    simp only [List.length_append, List.length_cons] at hl
    refine ⟨by omega, ?_⟩
    have e := congrArg (fun l : Bytes => l[(c.takeWhile isTchar).length]?) hs
    rw [← e, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hk0 : c.dropWhile isTchar = [] → (c.takeWhile isTchar).length = c.length := by
    intro hd
    rw [hd, List.append_nil] at hs
    conv => rhs; rw [← hs]
  cases pending with
  | true =>
    simp only [↓reduceIte, Http1Spec.Ref.ChunkedFacts.tailOk_cr]
    have hen : c.isEmpty = false := by simpa using hne
    rw [hen, Bool.false_or, trailerLineOk, ite_eq_right (by rw [hws]; decide), hfh]
    cases hd : c.dropWhile isTchar with
    | nil => rw [ite_eq_right (by rw [hk0 hd]; omega)]; rfl
    | cons x r =>
      obtain ⟨h1, h2⟩ := hk x r hd
      rw [ite_eq_left h1, h2]
      cases hw : c.takeWhile isTchar <;> simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Http1Spec.Ref.ChunkedFacts.tailOk_noCR hcr, ite_eq_right (by rw [hws]; decide), hfp]
    cases hd : c.dropWhile isTchar with
    | nil => rw [ite_eq_right (by rw [hk0 hd]; omega)]; rfl
    | cons x r =>
      obtain ⟨h1, h2⟩ := hk x r hd
      rw [ite_eq_left h1, h2]
      cases hw : c.takeWhile isTchar <;> simp

/-- A line holding an octet that is no field-value octet is no line of a
trailer section, finished or not. -/
theorem bad_octet {l : Bytes} {x : Http1Spec.Byte} (hx : x ∈ l) (hb : Http1Bridge.fieldByte x = false)
    (prev : Bool) :
    fieldHeadPrefixOk l = false ∧ trailerLineOk prev l = false ∧ contOk l = false := by
  have hall : l.all Http1Bridge.fieldByte = false := by
    cases h : l.all Http1Bridge.fieldByte with
    | false => rfl
    | true => have := List.all_eq_true.mp h x hx; rw [hb] at this; cases this
  have hc : contOk l = false := hall
  have hfh : fieldHeadOk l = false := by
    cases h : fieldHeadOk l with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨n, v, rfl, -, hnt, hv⟩ := (Http1Spec.Ref.ChunkedFacts.fieldHeadOk_iff _).mp h
      have : (n ++ bColon :: v).all Http1Bridge.fieldByte = true := by
        rw [List.all_append, List.all_cons, colon_fieldByte, Bool.true_and, Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun y hy => tchar_fieldByte y (List.all_eq_true.mp hnt y hy), hv⟩
      rw [hall] at this; cases this
  have hfp : fieldHeadPrefixOk l = false := by
    cases h : fieldHeadPrefixOk l with
    | false => rfl
    | true =>
      exfalso
      rcases (Http1Spec.Ref.ChunkedFacts.fieldHeadPrefixOk_iff l).mp h with ht | ht
      · have := tchar_fieldByte x (List.all_eq_true.mp ht x hx); rw [hb] at this; cases this
      · rw [hfh] at ht; cases ht
  refine ⟨hfp, ?_, hc⟩
  unfold trailerLineOk
  split
  · rw [hc, Bool.and_false]
  · exact hfh

/-- An unfinished line with an octet that is no field-value octet, before any
last CR, is ruled out. -/
theorem tail_bad {t : Bytes} {x : Http1Spec.Byte} (hx : x ∈ t) (hb : Http1Bridge.fieldByte x = false)
    (hlast : t.getLast? = some bCR → x ∈ t.dropLast) (prev : Bool) :
    trailerTailOk prev t = false := by
  unfold trailerTailOk
  by_cases hc : t.getLast? = some bCR
  · rw [ite_eq_left (by simp [hc])]
    have hx' := hlast hc
    have hne : t.dropLast.isEmpty = false := by
      cases h : t.dropLast with
      | nil => rw [h] at hx'; cases hx'
      | cons _ _ => rfl
    rw [hne, Bool.false_or]
    exact (bad_octet hx' hb prev).2.1
  · rw [ite_eq_right (by simpa using hc)]
    obtain ⟨h1, -, h3⟩ := bad_octet hx hb prev
    split
    · rw [h3, Bool.and_false]
    · exact h1

theorem mem_beforeCr_dropLast {t : Bytes} {x : Http1Spec.Byte} (hx : x ∈ beforeCr t)
    (hl : t.getLast? = some bCR) : x ∈ t.dropLast := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  rw [List.dropLast_concat]
  by_cases hu : bCR ∈ u
  · rw [beforeCr_append _ _ hu] at hx
    exact (beforeCr_prefix u).subset hx
  · rw [beforeCr_cr _ hu] at hx
    exact hx

/-- A line the scanner marked as holding a control character is ruled out. -/
theorem dirty_tail {t : Bytes} {s : MS} (hph : PhaseOk t s) (hd : s.dirty = true) (prev : Bool) :
    trailerTailOk prev t = false := by
  unfold PhaseOk at hph
  cases hp : s.phase <;> rw [hp] at hph
  · rw [hph.2.1] at hd; cases hd
  · obtain ⟨hcr, hall, -, -⟩ := hph
    obtain ⟨x, hx, hb⟩ : ∃ x ∈ t, Http1Bridge.fieldByte x = false := by
      simpa using hall
    refine tail_bad hx hb (fun hl => ?_) prev
    exact absurd (List.mem_of_getLast? hl) hcr
  · obtain ⟨hl, -, hdi, -⟩ := hph
    rw [hd] at hdi
    obtain ⟨x, hx, hb⟩ : ∃ x ∈ beforeCr t, Http1Bridge.fieldByte x = false := by
      simpa using hdi.symm
    exact tail_bad ((beforeCr_prefix t).subset hx) hb (fun hl' => mem_beforeCr_dropLast hx hl') prev
  · obtain ⟨-, -, -, hdi⟩ := hph
    rw [hd] at hdi
    obtain ⟨x, hx, hb⟩ : ∃ x ∈ beforeCr t, Http1Bridge.fieldByte x = false := by
      simpa using hdi.symm
    exact tail_bad ((beforeCr_prefix t).subset hx) hb (fun hl' => mem_beforeCr_dropLast hx hl') prev

theorem takeWhile_len_drop (p : Http1Spec.Byte → Bool) (l : Bytes) (m : Nat)
    (h : (l.take m).all p = true) (hm : m ≤ l.length) :
    (l.takeWhile p).length = m + ((l.drop m).takeWhile p).length := by
  conv => lhs; rw [← List.take_append_drop m l]
  rw [List.takeWhile_append_of_pos (fun x hx => List.all_eq_true.mp h x hx)]
  simp only [List.length_append, List.length_take]
  omega

/-! ## `trailer_flaw` -/

/-- What the decoder's `TrailerCheck` keeps, about octets `W` whose finished
lines are `ls`, with the unfinished line starting at `line`, read to `pos`:
the rows checked are field lines or continuations; and when it is about the
unfinished line, its name was read to `name_at` (token octets), and when
`named`, a colon follows the name there. -/
def CheckOk (W : Bytes) (ls : List Bytes) (line pos : Nat) (c : http1.decoder.TrailerCheck) :
    Prop :=
  c.rows.val ≤ ls.length ∧
    (∀ i (h : i < ls.length), i < c.rows.val → trailerLineOk (i ≠ 0) ls[i] = true) ∧
    (c.line.val ≤ line ∨ c.line.val = Usize.max) ∧
    (c.line.val = line → line ≤ c.name_at.val ∧ c.name_at.val ≤ pos ∧
      ((W.take c.name_at.val).drop line).all isTchar = true ∧
      (c.named = true → line < c.name_at.val ∧ c.name_at.val < pos ∧
        W[c.name_at.val]? = some bColon))

/-- `TrailerCheck::NEW` checks nothing yet. -/
theorem checkOk_new (W : Bytes) (ls : List Bytes) (line pos : Nat) (hl : line < Usize.max) :
    CheckOk W ls line pos http1.decoder.TrailerCheck.NEW := by
  refine ⟨by simp [http1.decoder.TrailerCheck.NEW], fun i _ h => by
    simp [http1.decoder.TrailerCheck.NEW] at h, Or.inr (by simp [http1.decoder.TrailerCheck.NEW]),
    fun h => ?_⟩
  simp [http1.decoder.TrailerCheck.NEW] at h
  omega

/-- `trailer_flaw`: whether the octets read so far rule out every trailer
section (the reference's `trailerLinesOk` and `trailerTailOk` of the
unfinished line), or the unfinished line holds a bare CR. When they do not,
every row is checked and the check is kept for the next octets. -/
theorem trailer_flaw_spec {L : Usize} (check : http1.decoder.TrailerCheck)
    (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (bytes : Slice U8) (h32 : bytes.val.length < 4294967296)
    (hpos : s.pos ≤ bytes.val.length) (ls : List Bytes) (t : Bytes)
    (hsplit : split ((sb bytes).take s.pos) = some (ls, t)) (hline : s.line = s.pos - t.length)
    (hph : PhaseOk t s) (hls : LsOk (trLB server mt ml) ls s)
    (hck : CheckOk (sb bytes) ls s.line s.pos check) :
    ∃ flaw check', http1.decoder.trailer_flaw check st (Array.to_slice rows) bytes =
        ok (flaw, check') ∧
      flaw = (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) ∧
      (flaw = false → CheckOk (sb bytes) ls s.line s.pos check' ∧ check'.rows.val = ls.length) := by
  have hrel' := hrel
  obtain ⟨hat, hlin, hphs, hdirty, hbare, hfcr, -, -, -, -, -, -, -, -, -, hcnt, -⟩ := hrel'
  have hrows := hls.2.2.2.2.2
  have hsp := split_shape _ _ _ hsplit
  have hlenq : ((sb bytes).take s.pos).length = s.pos := by rw [List.length_take, sb_length]; omega
  have hcntls : st.count.val = ls.length := by
    rw [hcnt, hrows, tr_placed, List.length_map, Http1Rfc.Lines.fieldsFrom_length]; simp
  -- the rows
  let okLine : Nat → Bool := fun i => if h : i < ls.length then trailerLineOk (i ≠ 0) ls[i] else true
  have hlineok : ∀ i : Usize, i.val < st.count.val →
      http1.decoder.trailer_line_ok bytes (Array.to_slice rows) i = ok (okLine i.val) := by
    intro i hi
    rw [hcntls] at hi
    obtain ⟨row, hr, h1, h2, h3, h4, h5⟩ :=
      row_line st rows s hrel bytes h32 ls t hsplit hpos hls i.val hi
    have hle := (Http1Rfc.Lines.line_at ls t i.val hi).1
    rw [← hsp.1, hlenq] at hle
    rw [trailer_line_ok_spec bytes _ i row hr (by omega) (by omega) (by rw [h3]; exact h4)
      (by rw [h3]; exact h5), h3]
    simp [okLine, hi]
  obtain ⟨r, f, hloop, hr1, hr2, hf, hfr⟩ :=
    flaw_loop st (Array.to_slice rows) bytes okLine hlineok _ check le_rfl
      (by rw [hcntls]; exact hck.1)
  have hlinesOk : f = false ↔ trailerLinesOk false ls = true := by
    rw [hf, linesOk_iff]
    constructor
    · intro h i hi
      by_cases hc : i < check.rows.val
      · simpa using hck.2.1 i hi hc
      · have := h i (by omega) (by rw [hcntls]; exact hi)
        simpa [okLine, hi] using this
    · intro h i _ hi
      rw [hcntls] at hi
      simpa [okLine, hi] using h i hi
  unfold http1.decoder.trailer_flaw
  rw [hloop]
  simp only [bind_ok]
  cases f with
  | true =>
    have hno : trailerLinesOk false ls = false := by
      cases h : trailerLinesOk false ls with
      | false => rfl
      | true => have := hlinesOk.mpr h; cases this
    refine ⟨true, _, rfl, by simp [hno], fun h => by cases h⟩
  | false =>
    have hyes : trailerLinesOk false ls = true := hlinesOk.mp rfl
    have hrc : r.val = ls.length := by rw [hfr rfl, hcntls]
    have heta : (⟨st.«at», st.line, st.phase, st.dirty, st.bare, st.first_cr, st.empties,
        st.started, st.section, st.proper, st.words_at, st.spaces, st.first_sp, st.second_sp,
        st.start, st.count⟩ : http1.lines.Scanner) = st := rfl
    simp only [Std.uncurry_apply_pair]
    rw [heta]
    have hlen := split_length _ _ _ hsplit
    rw [hlenq] at hlen
    have htle : t.length ≤ s.pos := by omega
    have hcrlt : (s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos := by
      intro hp
      have hfc : s.firstCr < t.length := by
        unfold PhaseOk at hph
        rcases hp with hp | hp <;> rw [hp] at hph
        · rw [hph.2.1]
          exact Http1BridgeLinesModel.beforeCr_length_lt t (List.mem_of_getLast? hph.1)
        · rw [hph.2.2.1]
          exact Http1BridgeLinesModel.beforeCr_length_lt t hph.2.1
      omega
    obtain ⟨tl, htl, hts, htp, hte, htf⟩ := tail_spec st rows s hrel (fun hp => by
      have := hcrlt (Or.inl hp); have := Http1BridgeLines.usize_le st.at; omega)
    rw [htl]
    simp only [bind_ok]
    have hckr : CheckOk (sb bytes) ls s.line s.pos
        { rows := r, line := check.line, name_at := check.name_at, named := check.named } := by
      refine ⟨by simp only; omega, fun i hi _ => ?_, hck.2.2⟩
      have := (linesOk_iff false ls).mp hyes i hi
      simpa using this
    by_cases hfl : tl.flawed = true
    · -- a control character or a bare CR
      rw [ite_t hfl]
      refine ⟨true, _, rfl, ?_, fun h => by cases h⟩
      rw [htf] at hfl
      cases hb : s.bare
      · rw [hb, Bool.or_false] at hfl
        rw [dirty_tail hph hfl, Bool.and_false]; rfl
      · simp
    · rw [ite_f hfl]
      rw [htf, Bool.or_eq_true, not_or] at hfl
      have hd : s.dirty = false := by simpa using hfl.1
      have hb : s.bare = false := by simpa using hfl.2
      rw [hb, Bool.or_false]
      -- the line before any CR, and whether a CR follows it
      obtain ⟨c, hc, hcall, hccr, hcend, hpend⟩ : ∃ c : Bytes,
          t = (if s.phase = .cr then c ++ [bCR] else c) ∧ c.all Http1Bridge.fieldByte = true ∧
          bCR ∉ c ∧ tl.end.val = s.line + c.length ∧ tl.pending = decide (s.phase = .cr) := by
        unfold PhaseOk at hph
        cases hp : s.phase <;> rw [hp] at hph
        · refine ⟨t, by simp, hph.1, fun h => ?_, by rw [hte]; simp [hp]; omega,
            by rw [htp]; simp [hp]⟩
          have := List.all_eq_true.mp hph.1 bCR h
          exact absurd this (by decide)
        · rw [hph.2.2.1] at hd; cases hd
        · obtain ⟨hl, hfc, hdi, hba⟩ := hph
          obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hl
          have hnu : bCR ∉ u := by
            have : t.dropLast.contains bCR = false := by rw [← hba, hb]
            rw [hu, List.dropLast_concat] at this
            simpa using this
          have hbc : beforeCr t = u := by rw [hu]; exact beforeCr_cr u hnu
          refine ⟨u, by simp [hu], ?_, hnu, ?_, by rw [htp]; simp [hp, hb]⟩
          · rw [← hbc]; simpa [hd] using hdi.symm
          · rw [hte]; simp [hp, hb]; rw [hfc, hbc]
        · rw [hph.1] at hb; cases hb
      -- where the line's octets are
      have hlinepos : s.line = (joinLines ls).length := by
        have := congrArg List.length hsp.1
        rw [hlenq, List.length_append] at this
        omega
      have htW : ((sb bytes).take s.pos).drop s.line = t := by
        rw [hsp.1, hlinepos, List.drop_left]
      have hcW : ∀ j, j < c.length → (sb bytes)[s.line + j]? = c[j]? := by
        intro j hj
        have h1 : t[j]? = c[j]? := by
          rw [hc]; split
          · rw [List.getElem?_append_left hj]
          · rfl
        rw [← h1, ← htW, List.getElem?_drop, List.getElem?_take]
        have : s.line + j < s.pos := by
          have : c.length ≤ t.length := by rw [hc]; split <;> simp
          omega
        rw [ite_t this]
      have hcpos : s.line + c.length ≤ s.pos := by
        have : c.length ≤ t.length := by rw [hc]; split <;> simp
        omega
      have hcseg : ∀ a b, s.line ≤ a → a ≤ b → b ≤ s.line + c.length →
          ((sb bytes).take b).drop a = (c.take (b - s.line)).drop (a - s.line) := by
        intro a b ha hab hb'
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_drop, List.getElem?_take, List.getElem?_drop, List.getElem?_take]
        by_cases hj : a + j < b
        · rw [ite_t hj, ite_t (by omega)]
          have := hcW (a - s.line + j) (by omega)
          rw [show s.line + (a - s.line + j) = a + j by omega] at this
          exact this
        · rw [ite_f hj, ite_f (by omega)]
      have hprev : (!ls.isEmpty) = decide (ls.length ≠ 0) := by
        cases ls <;> simp
      by_cases hemp : tl.end = tl.start
      · -- nothing of the line but a CR that can end the section
        rw [ite_t hemp]
        have hc0 : c = [] := by
          rw [UScalar.eq_equiv, hcend, hts] at hemp
          exact List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨false, _, rfl, ?_, fun _ => ⟨hckr, hrc⟩⟩
        rw [hc, hc0]
        split
        · rw [List.nil_append, show [bCR] = ([] : Bytes) ++ [bCR] from rfl,
            Http1Spec.Ref.ChunkedFacts.tailOk_cr]
          simp [hyes]
        · simp [Http1Spec.Ref.ChunkedFacts.tailOk_nil, hyes]
      · rw [ite_f hemp]
        have hcne : c ≠ [] := by
          intro h0
          apply hemp
          rw [UScalar.eq_equiv, hcend, hts, h0]; simp
        obtain ⟨x0, c', hx0⟩ := List.exists_cons_of_ne_nil hcne
        have hfirst : (sb bytes)[s.line]? = some x0 := by
          have := hcW 0 (by rw [hx0]; simp); rw [Nat.add_zero, hx0] at this; exact this
        simp only [Http1Bridge.at_eq, bind_ok, lift]
        have hat0 : (Http1Bridge.at16 bytes.val tl.start.val).val = x0.toNat := by
          rw [← octet_at, hts, octet_some _ _ _ hfirst]
        by_cases hws : isWsp x0 = true
        · -- a continuation line
          have hwsb : ((Http1Bridge.at16 bytes.val tl.start.val = UScalar.cast UScalarTy.U16 32#u8) ||
              (Http1Bridge.at16 bytes.val tl.start.val = UScalar.cast UScalarTy.U16 9#u8)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, u16_eq_iff, hat0, cast16_lit]
            simp [isWsp, bSP, bHTAB] at hws
            rcases hws with h | h <;> subst h <;> simp
          rw [ite_t hwsb]
          refine ⟨_, _, rfl, ?_, fun _ => ⟨hckr, hrc⟩⟩
          have hsw : startsWs c = true := by rw [hx0]; exact hws
          have hct : contOk c = true := hcall
          have hcz : decide (st.count = 0#usize) = decide (ls.length = 0) := by
            simp [UScalar.eq_equiv, hcntls]
          rw [hcz, hc, hprev]
          have hce : c.isEmpty = false := by simpa using hcne
          split
          · rw [Http1Spec.Ref.ChunkedFacts.tailOk_cr]
            simp [hce, trailerLineOk, hsw, hct, hyes]
          · rw [Http1Spec.Ref.ChunkedFacts.tailOk_noCR hccr]
            simp [hsw, hct, hyes]
        · have hwsb : ¬ ((Http1Bridge.at16 bytes.val tl.start.val = UScalar.cast UScalarTy.U16 32#u8) ||
              (Http1Bridge.at16 bytes.val tl.start.val = UScalar.cast UScalarTy.U16 9#u8)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, u16_eq_iff, hat0, cast16_lit]
            simp only [isWsp, bSP, bHTAB, Bool.or_eq_true, beq_iff_eq, not_or] at hws
            intro h
            rcases h with h | h
            · apply hws.1; apply UInt8.toNat_inj.mp; simpa using h
            · apply hws.2; apply UInt8.toNat_inj.mp; simpa using h
          rw [ite_f hwsb]
          have hsw : startsWs c = false := by rw [hx0]; simpa [startsWs] using hws
          have hsem := tailOk_name (!ls.isEmpty) (decide (s.phase = .cr)) c hcall hccr hsw hcne
          have htc : t = (if decide (s.phase = .cr) = true then c ++ [bCR] else c) := by
            rw [hc]; simp
          rw [htc, hsem, hyes, Bool.true_and]
          -- where the name was read to
          generalize hk : (c.takeWhile isTchar).length = k at hsem ⊢
          have hkc : k ≤ c.length := by rw [← hk]; exact Http1BridgeLinesFacts.takeWhile_length_le _ _
          obtain ⟨a, nm, hsel, hla, hac, htch, hnm⟩ : ∃ (a : Usize) (nm : Bool),
              (if check.line != tl.start then ok (tl.start, tl.start, false)
                else ok (check.line, check.name_at, check.named)) =
                (ok (tl.start, a, nm) : Result (Usize × Usize × Bool)) ∧
              s.line ≤ a.val ∧ a.val ≤ s.line + k ∧
              ((c.take (a.val - s.line)).all isTchar = true) ∧
              (nm = true → s.line < a.val ∧ a.val = s.line + k ∧ k < c.length ∧
                c[k]? = some bColon) := by
            by_cases hcl : (check.line != tl.start) = true
            · refine ⟨tl.start, false, by rw [ite_t hcl], by omega, by omega,
                by rw [hts, Nat.sub_self]; simp, fun h => by cases h⟩
            · rw [ite_f hcl]
              have hcleq : check.line = tl.start := by
                rw [UScalar.eq_equiv]; simpa [bne_iff_ne] using hcl
              have hcl' : check.line.val = s.line := by rw [hcleq, hts]
              obtain ⟨h1, h2, h3, h4⟩ := hck.2.2.2 hcl'
              -- the octet after the line's clean part is no token octet, or is past what was read
              have hafter : s.line + c.length < s.pos → (sb bytes)[s.line + c.length]? = some bCR := by
                intro hlt
                have hpc : s.phase = .cr := by
                  by_contra hp
                  have : t = c := by rw [hc, ite_f hp]
                  rw [this] at hline htle; omega
                have : t[c.length]? = some bCR := by rw [hc, ite_t hpc]; simp
                rw [← this, ← htW, List.getElem?_drop, List.getElem?_take, ite_t hlt]
              have hac : check.name_at.val ≤ s.line + c.length := by
                by_contra hgt
                have hin : s.line + c.length < check.name_at.val := by omega
                have hcr := hafter (by omega)
                have hmem : bCR ∈ ((sb bytes).take check.name_at.val).drop s.line := by
                  rw [List.mem_iff_getElem?]
                  refine ⟨c.length, ?_⟩
                  rw [List.getElem?_drop, List.getElem?_take, ite_t hin, hcr]
                have := List.all_eq_true.mp h3 bCR hmem
                exact absurd this (by decide)
              have hpre : (c.take (check.name_at.val - s.line)).all isTchar = true := by
                have := hcseg _ _ le_rfl h1 hac
                rw [Nat.sub_self, List.drop_zero] at this
                rw [← this]; exact h3
              have hkge : check.name_at.val - s.line ≤ k := by
                have := takeWhile_len_drop isTchar c (check.name_at.val - s.line) hpre (by omega)
                rw [hk] at this; omega
              refine ⟨check.name_at, check.named, by rw [hcleq], h1, by omega, hpre, fun hn => ?_⟩
              obtain ⟨h5, h6, h7⟩ := h4 hn
              have hlt : check.name_at.val < s.line + c.length := by
                by_contra hge
                have heq : check.name_at.val = s.line + c.length := by omega
                have := hafter (by omega)
                rw [← heq, h7] at this
                cases this
              have hcy : c[check.name_at.val - s.line]? = some bColon := by
                rw [← hcW _ (by omega), show s.line + (check.name_at.val - s.line) =
                  check.name_at.val by omega, h7]
              have hkeq : k = check.name_at.val - s.line := by
                have := takeWhile_len_drop isTchar c (check.name_at.val - s.line) hpre (by omega)
                rw [hk] at this
                have hd : (c.drop (check.name_at.val - s.line)).takeWhile isTchar = [] := by
                  rw [List.drop_eq_getElem_cons (by omega)]
                  have : c[check.name_at.val - s.line] = bColon := by
                    rw [List.getElem?_eq_getElem (by omega)] at hcy; simpa using hcy
                  rw [this]
                  simp [Http1Spec.Ref.colon_not_tchar]
                rw [hd] at this; simpa using this
              refine ⟨h5, by omega, by omega, by rw [hkeq]; exact hcy⟩
          rw [hsel]
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Std.uncurry_apply_pair]
          have hcW' : ((sb bytes).take (s.line + c.length)).drop s.line = c := by
            rw [hcseg _ _ le_rfl (by omega) le_rfl]
            simp
          by_cases hnmt : nm = true
          · -- the name and its colon were read before
            obtain ⟨h1, h2, h3, h4⟩ := hnm hnmt
            rw [ite_t hnmt]
            refine ⟨_, _, rfl, ?_, fun _ => ⟨⟨by simp only; omega, fun i hi _ => ?_,
              Or.inl (by simp only [hts]; omega), fun _ => ?_⟩,
              by simp only; exact hrc⟩⟩
            · have hk0 : 0 < k := by
                have := hts; omega
              rw [ite_t h3, h4]; simp [hk0, hnmt]
            · have := (linesOk_iff false ls).mp hyes i hi; simpa using this
            · simp only
              refine ⟨by omega, by omega, ?_, fun _ => ⟨h1, by omega, ?_⟩⟩
              · rw [hcseg _ _ le_rfl (by omega) (by omega)]; simpa using htch
              · rw [h2]; have := hcW k h3; rw [this]; exact h4
          · have hnmf : nm = false := by simpa using hnmt
            rw [ite_f hnmt]
            -- the rest of the name
            have hae : a.val ≤ tl.end.val := by rw [hcend]; omega
            obtain ⟨sl, hsl, hslv⟩ := Http1Bridge.part_spec bytes a tl.end
            have hslw : specBytes sl.val = c.drop (a.val - s.line) := by
              rw [hslv, Http1Bridge.Field.range_eq _ hae (by rw [hcend]; omega)]
              have := hcseg a.val tl.end.val hla hae (by rw [hcend])
              rw [hcend] at this
              rw [show c.take (s.line + c.length - s.line) = c by simp] at this
              rw [← this, hcend]
              simp [sb, Http1ChunkLine.specBytes, List.map_drop, List.map_take]
            obtain ⟨n, hn, hnv⟩ := CodecInputProofs.leading_short_spec
              fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass
              (fun b => isTchar (specByte b)) Http1ChunkLine.token_spec sl
            have hnk : a.val + n.val = s.line + k := by
              rw [hnv, Http1Bridge.Field.tchar_count, hslw]
              have := takeWhile_len_drop isTchar c (a.val - s.line) htch (by omega)
              rw [hk] at this
              omega
            have hi17 : (core.num.Usize.wrapping_add a n).val = s.line + k := by
              rw [Http1BridgeLines.wadd _ _ (by have := Http1BridgeLines.usize_le tl.end; omega),
                hnk]
            simp only [hsl, hn, bind_ok]
            have hlines : ∀ i (hi : i < ls.length), i < r.val → trailerLineOk (i ≠ 0) ls[i] = true :=
              fun i hi _ => by have := (linesOk_iff false ls).mp hyes i hi; simpa using this
            have hall_k : (((sb bytes).take (s.line + k)).drop s.line).all isTchar = true := by
              rw [hcseg _ _ le_rfl (by omega) (by omega), Nat.add_sub_cancel_left, Nat.sub_self,
                List.drop_zero, ← hk, Http1Bridge.Field.take_takeWhile]
              exact List.all_takeWhile
            have hbase : s.line + k ≤ s.pos := by omega
            have htsv : tl.start.val = s.line := hts
            by_cases hlt : k < c.length
            · have hlt' : core.num.Usize.wrapping_add a n < tl.end := by
                rw [UScalar.lt_equiv, hi17, hcend]; omega
              rw [ite_t hlt']
              obtain ⟨y, hy⟩ : ∃ y, c[k]? = some y := ⟨c[k], List.getElem?_eq_getElem hlt⟩
              have hWy : (sb bytes)[s.line + k]? = some y := by rw [hcW k hlt, hy]
              have hat1 : (Http1Bridge.at16 bytes.val (core.num.Usize.wrapping_add a n).val).val =
                  y.toNat := by
                rw [← octet_at, hi17, octet_some _ _ _ hWy]
              by_cases hcol : y = bColon ∧ 0 < k
              · obtain ⟨hy1, hk1⟩ := hcol
                have hnb : ¬ ((Http1Bridge.at16 bytes.val (core.num.Usize.wrapping_add a n).val !=
                    UScalar.cast UScalarTy.U16 58#u8) || (core.num.Usize.wrapping_add a n =
                      tl.start)) = true := by
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
                    Decidable.not_not]
                  refine ⟨by rw [u16_eq_iff, hat1, cast16_lit, hy1]; rfl, ?_⟩
                  rw [UScalar.eq_equiv, hi17, htsv]; omega
                rw [ite_f hnb]
                refine ⟨_, _, rfl, ?_, fun _ => ⟨⟨by simp only; omega, hlines,
                  Or.inl (by simp only [hts]; omega), fun _ => ?_⟩,
                  by simp only; exact hrc⟩⟩
                · rw [ite_t hlt, hy, hy1]; simp [hk1]
                · simp only [hi17]
                  refine ⟨by omega, hbase, hall_k, fun _ => ⟨by omega, by omega, ?_⟩⟩
                  rw [hWy, hy1]
              · have hb1 : ((Http1Bridge.at16 bytes.val (core.num.Usize.wrapping_add a n).val !=
                    UScalar.cast UScalarTy.U16 58#u8) || (core.num.Usize.wrapping_add a n =
                      tl.start)) = true := by
                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
                  by_cases hy1 : y = bColon
                  · right
                    rw [UScalar.eq_equiv, hi17, htsv]
                    have : ¬ 0 < k := fun h => hcol ⟨hy1, h⟩
                    omega
                  · left
                    rw [u16_eq_iff, hat1, cast16_lit]
                    intro h
                    apply hy1
                    apply UInt8.toNat_inj.mp
                    simpa [bColon] using h
                rw [ite_t hb1]
                refine ⟨_, _, rfl, ?_, fun h => by cases h⟩
                rw [ite_t hlt, hy]
                by_cases hy1 : y = bColon
                · have : ¬ 0 < k := fun h => hcol ⟨hy1, h⟩
                  simp [this]
                · simp [hy1]
            · have hkc' : k = c.length := by omega
              have hnlt : ¬ core.num.Usize.wrapping_add a n < tl.end := by
                rw [UScalar.lt_equiv, hi17, hcend]; omega
              rw [ite_f hnlt]
              refine ⟨_, _, rfl, ?_, fun _ => ⟨⟨by simp only; omega, hlines,
                Or.inl (by simp only [hts]; omega), fun _ => ?_⟩,
                by simp only; exact hrc⟩⟩
              · rw [ite_f hlt, hnmf, hpend]
                by_cases hp : s.phase = .cr <;> simp [hp]
              · simp only [hi17]
                refine ⟨by omega, hbase, hall_k, fun h => ?_⟩
                rw [hnmf] at h; cases h

end Http1TrailerScanner
