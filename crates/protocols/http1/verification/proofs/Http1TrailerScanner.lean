import Http1TrailerScanner.Lines

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1ChunkLine (specByte specBytes)

namespace Http1TrailerScanner

set_option autoImplicit false

variable {server : Bool} {mt ml : Nat}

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
  refine ⟨by simp [Http1DecoderBody.trailer_check_NEW_eq], fun i _ h => by
    simp [Http1DecoderBody.trailer_check_NEW_eq] at h,
    Or.inr (by simp [Http1DecoderBody.trailer_check_NEW_eq]),
    fun h => ?_⟩
  simp [Http1DecoderBody.trailer_check_NEW_eq] at h
  omega

theorem trailer_flaw_eq (check : http1.decoder.TrailerCheck) (scanner : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (bytes : Slice U8) :
    http1.decoder.trailer_flaw check scanner rows bytes = (do
      let (i, i1, i2, b, i3, i4, p, b1, b2, i5, i6, b3, i7, b4, i8, i9, i10, i11, r, i12, flaw) ←
        http1.decoder.trailer_flaw_loop check scanner rows bytes false
      if flaw then ok (true, { rows := i, line := i1, name_at := i2, named := b })
      else
        let tail ←
          http1.lines.Scanner.tail
            { «at» := i3, line := i4, phase := p, dirty := b1, bare := b2, first_cr := i5,
              empties := i6, started := b3, «section» := i7, proper := b4, words_at := i8,
              spaces := i9, first_sp := i10, second_sp := i11, start := r, count := i12 }
        if tail.flawed then ok (true, { rows := i, line := i1, name_at := i2, named := b })
        else if tail.end = tail.start then
          ok (false, { rows := i, line := i1, name_at := i2, named := b })
        else
          let first ← http1.class.at bytes tail.start
          let i13 ← lift (UScalar.cast .U16 32#u8)
          let i14 ← lift (UScalar.cast .U16 9#u8)
          if (first = i13) || (first = i14) then
            ok (i12 = 0#usize, { rows := i, line := i1, name_at := i2, named := b })
          else
            let (i15, i16, b5) ←
              if i1 != tail.start then ok (tail.start, tail.start, false) else ok (i1, i2, b)
            if b5 then
              ok (tail.pending && (¬ b5), { rows := i, line := i15, name_at := i16, named := b5 })
            else
              let s ← http1.class.part bytes i16 tail.end
              let «name» ←
                fictionet_codec.ascii.leading_short
                  fictionet_codec.ascii.Token.Insts.Fictionet_codecAsciiClass s
              let i17 ← lift (core.num.Usize.wrapping_add i16 «name»)
              if i17 < tail.end then
                let i18 ← http1.class.at bytes i17
                let i19 ← lift (UScalar.cast .U16 58#u8)
                if (i18 != i19) || (i17 = tail.start) then
                  ok (true, { rows := i, line := i15, name_at := i17, named := b5 })
                else
                  ok (tail.pending && (¬ true), { rows := i, line := i15, name_at := i17, named := true })
              else
                ok (tail.pending && (¬ b5), { rows := i, line := i15, name_at := i17, named := b5 })) := rfl

def rowVerdict (ls : List Bytes) (i : Nat) : Bool :=
  if h : i < ls.length then trailerLineOk (i ≠ 0) ls[i] else true

theorem trailer_rows {L : Usize} (st : http1.lines.Scanner)
    (rows : Std.Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (bytes : Slice U8) (h32 : s.pos < 4294967296)
    (hpos : s.pos ≤ bytes.val.length) (ls : List Bytes) (t : Bytes)
    (hsplit : split ((sb bytes).take s.pos) = some (ls, t))
    (hls : LsOk (trLB server mt ml) ls s) :
    st.count.val = ls.length ∧ ∀ i : Usize, i.val < st.count.val →
      http1.decoder.trailer_line_ok bytes (Array.to_slice rows) i = ok (rowVerdict ls i.val) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcnt, -⟩ := id hrel
  have hrows := hls.2.2.2.2.2
  have hsp := split_shape _ _ _ hsplit
  have hlenq : ((sb bytes).take s.pos).length = s.pos := by rw [List.length_take, sb_length]; omega
  have hcntls : st.count.val = ls.length := by
    rw [hcnt, hrows, tr_placed, List.length_map, Http1Rfc.Lines.fieldsFrom_length]; simp
  refine ⟨hcntls, ?_⟩
  intro i hi
  rw [hcntls] at hi
  obtain ⟨row, hr, h1, h2, h3, h4, h5⟩ :=
    row_line st rows s hrel bytes h32 ls t hsp.1 hpos hls.2.2.2.2.2 i.val hi
  have hle := (Http1Rfc.Lines.line_at ls t i.val hi).1
  rw [← hsp.1, hlenq] at hle
  rw [trailer_line_ok_spec bytes _ i row hr (by omega) (by omega) (by rw [h3]; exact h4)
    (by rw [h3]; exact h5), h3]
  simp [rowVerdict, hi]

/-- `trailer_flaw`: whether the octets read so far rule out every trailer
section (the reference's `trailerLinesOk` and `trailerTailOk` of the
unfinished line), or the unfinished line holds a bare CR. When they do not,
every row is checked and the check is kept for the next octets. -/
theorem trailer_flaw_spec {L : Usize} (check : http1.decoder.TrailerCheck)
    (st : http1.lines.Scanner) (rows : Std.Array http1.lines.Row L) (s : MS)
    (hrel : Rel st rows s) (bytes : Slice U8) (h32 : s.pos < 4294967296)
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
  have hsp := split_shape _ _ _ hsplit
  have hlenq : ((sb bytes).take s.pos).length = s.pos := by rw [List.length_take, sb_length]; omega
  obtain ⟨hcntls, hlineok⟩ := trailer_rows st rows s hrel bytes h32 hpos ls t hsplit hls
  obtain ⟨r, f, hloop, hr1, hr2, hf, hfr⟩ :=
    flaw_loop st (Array.to_slice rows) bytes (rowVerdict ls) hlineok _ check le_rfl
      (by rw [hcntls]; exact hck.1)
  have hlinesOk : f = false ↔ trailerLinesOk false ls = true := by
    rw [hf, linesOk_iff]
    constructor
    · intro h i hi
      by_cases hc : i < check.rows.val
      · simpa using hck.2.1 i hi hc
      · have := h i (by omega) (by rw [hcntls]; exact hi)
        simpa [rowVerdict, hi] using this
    · intro h i _ hi
      rw [hcntls] at hi
      simpa [rowVerdict, hi] using h i hi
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
