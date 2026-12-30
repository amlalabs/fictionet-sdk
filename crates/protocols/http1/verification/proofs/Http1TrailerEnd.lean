import Http1TrailerScanner
import Http1RfcFieldFold
import Http1DecoderChunks

/-! # The end of a trailer section: its fields

When the lines scanner finds the empty line that ends a trailer section
(`Found::End`) and the trailer check finds no flaw, `Decoder::trailers`
(`decoder.rs`) reads the section's fields: a server with `field_section`
over the rows as they are; a client, when a line starts with whitespace
(`folded`), first copies the section into its buffer if it is not there yet
and replaces each obs-fold (`unfold`). This file proves that those steps read
the reference's trailer fields (`trailerRun`: `parseFieldsStrict` for a
server, which rejects an obs-fold, `hasFoldB`; `parseFieldsFold` for a
client). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts
open Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)

namespace Http1TrailerEnd

set_option autoImplicit false

/-- The rows `rows`, over the octets `bytes`, hold the fields `tr`: row `k`
names field `k` and holds its value. -/
def RowsRead (bytes : Slice U8) (rows : List http1.lines.Row) (tr : List Field) : Prop :=
  ∀ k (hk : k < tr.length), ∃ row, rows[k]? = some row ∧
    (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
      (bytes.val.take row.name_end.val).drop row.start.val else []).map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].name ∧
    (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
      (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].value

theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := by
  cases p; rfl

/-! ## The section's octets -/

/-- The section's octets: its lines, each with its CRLF, then the empty line's
CRLF. -/
theorem lines_take {s : Bytes} {ls : List Bytes} (h : split s = some (ls ++ [[]], [])) :
    s = joinLines ls ++ CRLF := by
  rw [(split_shape _ _ _ h).1, HeadFacts.joinLines_append]
  simp [joinLines, CRLF]

/-- A CR closes line `j`, and its LF comes before the end. -/
theorem line_cr (ls : List Bytes) (X : Bytes) (j : Nat) (hj : j < ls.length) :
    (joinLines ls ++ X)[off ls j + ls[j].length]? = some bCR ∧
      off ls j + ls[j].length + 2 ≤ (joinLines ls ++ X).length := by
  have hsplit : ls = ls.take j ++ ls[j] :: ls.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j ls]
    rw [List.drop_eq_getElem_cons hj]
  have hjoin : joinLines ls ++ X =
      joinLines (ls.take j) ++ (ls[j] ++ (bCR :: bLF :: (joinLines (ls.drop (j + 1)) ++ X))) := by
    conv => lhs; rw [hsplit]
    rw [HeadFacts.joinLines_append, HeadFacts.joinLines_cons]
    simp
  have ho : off ls j = (joinLines (ls.take j)).length := Http1Rfc.Lines.off_eq_join ls j
  rw [hjoin, ho]
  constructor
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp)]
    simp
  · simp
    omega

theorem specByte_13 {x : U8} (h : specByte x = bCR) : x = 13#u8 :=
  Http1ChunkLine.specByte_inj (by rw [h]; rfl)

/-- Row `k` of the scanner's table, over octets `sec` whose first `L` are the
section's: where line `k` is, the CR after it, its octets and its flags. -/
theorem row_at {sec : Slice U8} {L : Nat} {ls : List Bytes}
    (htake : (sb sec).take L = joinLines ls ++ CRLF) (hL : L ≤ sec.val.length)
    (hsmall : L < 4294967296) {rows : List http1.lines.Row}
    (hrows : ∀ i (h : i < ls.length), ∃ row, rows[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i]))
    (k : Nat) (hk : k < ls.length) :
    ∃ row, rows[k]? = some row ∧ row.start.val = off ls k ∧
      row.end.val = off ls k + ls[k].length ∧ row.end.val + 2 ≤ L ∧
      sec.val[row.end.val]? = some 13#u8 ∧
      Http1Bridge.Field.seg sec.val row.start.val row.end.val = ls[k] ∧
      row.clean = ls[k].all Http1Bridge.fieldByte ∧ row.bare_cr = ls[k].contains bCR ∧
      row.next.val = 0 := by
  obtain ⟨row, hr, h1, h2, h3, h4, -, -, -, h8, -⟩ := hrows k hk
  have hlenL : (joinLines ls ++ CRLF).length = L := by
    rw [← htake, List.length_take, Http1Bridge.Field.sb_length]
    omega
  obtain ⟨hcr, hle⟩ := line_cr ls CRLF k hk
  obtain ⟨-, hseg, -⟩ := Http1Rfc.Lines.line_at ls CRLF k hk
  have hlo : off ls k < 4294967296 := by omega
  have hhi : off ls k + ls[k].length < 4294967296 := by omega
  have hs : row.start.val = off ls k := by rw [h1]; simp [rowM, Nat.mod_eq_of_lt hlo]
  have he : row.end.val = off ls k + ls[k].length := by
    rw [h2]; simp [rowM, Nat.mod_eq_of_lt hhi]
  refine ⟨row, hr, hs, he, by omega, ?_, ?_, by rw [h3]; rfl, by rw [h4]; rfl, h8⟩
  · have hget : (sb sec)[row.end.val]? = some bCR := by
      rw [← hcr, ← htake, he, List.getElem?_take_of_lt (by omega)]
    simp only [sb, specBytes, List.getElem?_map] at hget
    cases hx : sec.val[row.end.val]? with
    | none => rw [hx] at hget; cases hget
    | some x =>
      rw [hx] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      rw [specByte_13 hget]
  · rw [Http1TrailerScanner.seg_take sec L _ _ (by omega) (by omega) hL, htake, hs, he,
      show off ls k + ls[k].length - off ls k = ls[k].length by omega]
    exact hseg

/-! ## Reading rows with `field_section` -/

/-- A recipient that refuses obs-fold, a bare CR, a line that starts with
whitespace right after the start-line, NUL and other control characters. -/
def ch0 : Choices :=
  { lfAlone := false, bareCR := .reject, emptyLinesBeforeRequest := 0,
    emptyLinesBeforeResponse := 0, lenientStartLine := false, wsAfterStartLine := .reject,
    obsFold := .reject, nul := .reject, otherCtl := .reject, bothClTe := .reject,
    repeatedCl := .reject, invalidTeUntilClose := false, honorKeepAlive := false,
    maxContent := 0 }

theorem ch0_strict : StrictLines ch0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isCont_lineShape (c b : Bool) (L : Bytes) :
    Http1Bridge.Head.isCont (Http1Bridge.Field.lineShape c b L) = startsWs L := by
  unfold Http1Bridge.Field.lineShape
  cases startsWs L
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · split <;> (try split) <;> rfl
  · rfl

theorem range_any_eq (n : Nat) (p : Nat → Bool) (q : Bytes → Bool) (fls : List Bytes)
    (hn : fls.length = n) (h : ∀ k (hk : k < fls.length), p k = q fls[k]) :
    (List.range n).any p = fls.any q := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hp⟩
    rw [List.mem_range] at hk
    exact ⟨fls[k]'(by omega), List.getElem_mem _, by rw [← h k (by omega)]; exact hp⟩
  · rintro ⟨l, hl, hq⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact ⟨k, List.mem_range.mpr (by omega), by rw [h k hk]; exact hq⟩

theorem parseFieldsStrict_length : ∀ (fls : List Bytes) (tr : List Field),
    parseFieldsStrict fls = some tr → tr.length = fls.length
  | [], tr, h => by
    simp only [parseFieldsStrict, Option.some.injEq] at h
    subst h
    rfl
  | l :: ls, tr, h => by
    simp only [parseFieldsStrict] at h
    split at h
    · cases h
    · cases hp : parseFieldsStrict ls with
      | none => rw [hp] at h; cases h
      | some t =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp [parseFieldsStrict_length ls t hp]

/-- `head::field_section` over rows that hold the lines `fls` of `sec`: a line
that starts with whitespace is a continuation, and when the lines are a section
with no obs-fold the rows it leaves read its fields. -/
theorem section_read (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (fls : List Bytes) (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧
      fls[k]? = some (Http1Bridge.Field.seg sec.val row.start.val row.end.val) ∧
      row.clean = (Http1Bridge.Field.seg sec.val row.start.val row.end.val).all valueOctet) :
    ∃ out rows', http1.head.field_section sec rows count = ok (out, rows') ∧
      rows'.val.length = rows.val.length ∧
      out.continuation = fls.any startsWs ∧
      ∀ tr, parseFieldsStrict fls = some tr → RowsRead sec rows'.val tr := by
  have hex : ∀ k, ∃ p : http1.field.Shape × http1.lines.Row, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok p := by
    intro k
    by_cases hk : k < count.val
    · obtain ⟨row, hr, h1, h2, -, -⟩ := hrows k hk
      obtain ⟨row', hfl, -⟩ := Http1Bridge.Field.field_line_spec sec row h1 h2
      exact ⟨_, fun _ => by rw [hr, Option.getD_some]; exact hfl⟩
    · exact ⟨(.Bad, http1.lines.Row.EMPTY), fun h => absurd h hk⟩
  choose p hp using hex
  have hfl : ∀ k, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok ((p k).1, (p k).2) :=
    fun k hk => hp k hk
  -- the shape and row `field_line` gives for line `k`
  have hshape : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      http1.field.field_line sec row = ok (p k) := by
    intro k hk
    obtain ⟨row, hr, -⟩ := hrows k hk
    refine ⟨row, hr, ?_⟩
    have h := hp k hk
    rwa [hr, Option.getD_some] at h
  obtain ⟨out, rows', hsec, hsi, hra⟩ := Http1Bridge.Head.field_section_spec sec rows count
    (fun k => (p k).1) (fun k => (p k).2) hlen hsmall hfl
  refine ⟨out, rows', hsec, hra.length, ?_, ?_⟩
  · rw [hsi.continuation]
    apply range_any_eq _ _ _ _ hn
    intro k hk
    obtain ⟨row, hr, h1, h2, hl, -⟩ := hrows k (by omega)
    obtain ⟨row0, hr0, he⟩ := hshape k (by omega)
    rw [hr] at hr0
    cases hr0
    obtain ⟨row', hfl', -⟩ := Http1Bridge.Field.field_line_spec sec row h1 h2
    have hpk : p k = (Http1Bridge.Field.lineShape row.clean row.bare_cr
        (Http1Bridge.Field.seg sec.val row.start.val row.end.val), row') := by
      have := he.symm.trans hfl'
      simpa using this
    show Http1Bridge.Head.isCont (p k).1 = _
    rw [hpk, isCont_lineShape]
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hl
    rw [hl]
  · intro tr htr k hk
    rw [Http1Rfc.parseFieldsStrict_eq, parseFieldLines_iff] at htr
    obtain ⟨l, hl, hpl⟩ := Http1Rfc.each2_getElem htr k tr[k] (List.getElem?_eq_getElem hk)
    have hkc : k < count.val := by
      have := (List.getElem?_eq_some_iff.mp hl).1
      omega
    obtain ⟨row, hr, h1, h2, hfk, hc⟩ := hrows k hkc
    rw [hfk, Option.some.injEq] at hl
    subst hl
    rw [Http1Rfc.seg_map sec.val h1 h2] at hc hpl
    obtain ⟨sh, row', hfl', -, hpos⟩ := Http1Rfc.field_line_recv sec row ch0 rfl rfl h1 h2 hc
    obtain ⟨e1, -, e2, e3, e4, e5, e6, e7⟩ :=
      hpos tr[k] ((parseFieldLine_iff ch0 rfl rfl _ _).mpr hpl)
    obtain ⟨row0, hr0, he⟩ := hshape k hkc
    rw [hr] at hr0
    cases hr0
    have hpk : p k = (sh, row') := by
      have := he.symm.trans hfl'
      simpa using this
    obtain ⟨row2, hr2, hreq, -⟩ := hra.read k hkc
    have hreq' : row2 = { row' with next := row2.next } := by
      rw [hreq]
      simp only [hpk]
    have q1 : row2.start = row'.start := by rw [hreq']
    have q2 : row2.name_end = row'.name_end := by rw [hreq']
    have q3 : row2.value_start = row'.value_start := by rw [hreq']
    have q4 : row2.value_end = row'.value_end := by rw [hreq']
    refine ⟨row2, hr2, ?_, ?_⟩
    · rw [q1, q2, e1, Http1ChunkLine.if_t ⟨e2, by omega⟩, e6]
    · rw [q3, q4, Http1ChunkLine.if_t ⟨e4, by omega⟩, e7]

/-! ## `folded` -/

/-- `decoder::folded`'s loop from line `i`: when it finds no line from `i` on
whose first octet is SP or HTAB, and none was found before, it says so. -/
theorem folded_loop_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize) :
    ∀ (n : Nat) (found : Bool) (i : Usize), count.val - i.val = n →
      ∃ b, http1.decoder.folded_loop bytes rows count found i = ok b ∧
        (b = false → found = false ∧ ∀ k, i.val ≤ k → k < count.val →
          Http1Bridge.atVal bytes.val (rows.val[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 32 ∧
          Http1Bridge.atVal bytes.val (rows.val[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 9) := by
  intro n
  induction n with
  | zero =>
    intro found i hn
    rw [Http1DecoderBody.folded_loop_eq]
    have hc : ¬ (i < count) := by
      intro h
      have : i.val < count.val := h
      omega
    simp only [hc, ↓reduceIte]
    exact ⟨found, rfl, fun h => ⟨h, fun k hk hk' => by omega⟩⟩
  | succ n ih =>
    intro found i hn
    have hi : i.val < count.val := by omega
    have hc : i < count := hi
    have hmax : count.val ≤ Usize.max := by scalar_tac
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Http1Bridge.wadd_val _ _ (by simp; omega)
    rw [Http1DecoderBody.folded_loop_eq]
    simp only [hc, ↓reduceIte, Http1Bridge.Head.row_eq, lift, bind_ok]
    obtain ⟨first, hf, hfv⟩ := Http1Bridge.at_spec bytes
      (UScalar.cast .Usize (rows.val[i.val]?.getD http1.lines.Row.EMPTY).start)
    rw [hf, bind_ok]
    obtain ⟨b, hb, hbf⟩ := ih ((found || decide (first = UScalar.cast .U16 32#u8)) ||
      decide (first = UScalar.cast .U16 9#u8)) (core.num.Usize.wrapping_add i 1#usize)
      (by rw [hi1]; omega)
    refine ⟨b, hb, fun h0 => ?_⟩
    obtain ⟨hf0, hrest⟩ := hbf h0
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf0
    obtain ⟨⟨hfound, h32⟩, h9⟩ := hf0
    rw [Http1Bridge.Field.cast_usize_u32] at hfv
    refine ⟨hfound, fun k hk hk' => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with hk | hk
    · subst hk
      rw [← hfv]
      constructor
      · intro h
        exact h32 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · intro h
        exact h9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    · exact hrest k (by rw [hi1]; omega) hk'

theorem folded_spec (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize) :
    ∃ b, http1.decoder.folded bytes rows count = ok b ∧
      (b = false → ∀ k, 1 ≤ k → k < count.val →
          Http1Bridge.atVal bytes.val (rows.val[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 32 ∧
          Http1Bridge.atVal bytes.val (rows.val[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 9) := by
  obtain ⟨b, hb, h⟩ := folded_loop_spec bytes rows count _ false 1#usize rfl
  exact ⟨b, hb, fun h0 => fun k hk => (h h0).2 k (by simpa using hk)⟩

/-! ## The lines, in the reference's terms -/

theorem hasFoldGo_true : ∀ ls : List Bytes, hasFoldGo true ls = ls.any startsWs
  | [] => rfl
  | l :: ls => by
    cases hl : startsWs l
    · simp [hasFoldGo, hl, hasFoldGo_true ls]
    · simp [hasFoldGo, hl]

/-- The first line of a section that passes the trailer check is a field
line: it does not start with whitespace. -/
theorem first_not_ws {ls : List Bytes} (hok : trailerLinesOk false ls = true) :
    ∀ l rest, ls = l :: rest → startsWs l = false := by
  intro l rest h
  subst h
  cases hw : startsWs l
  · rfl
  · simp [trailerLinesOk, trailerLineOk, hw] at hok

/-- With no CR and a first line that does not start with whitespace, the lines
hold an obs-fold exactly when some line starts with whitespace. -/
theorem hasFoldB_eq {ls : List Bytes} (hok : trailerLinesOk false ls = true) :
    hasFoldB ls = ls.any startsWs := by
  have hcr : (ls.all fun l => !l.contains bCR) = true := by
    rw [List.all_eq_true]
    intro l hl
    have := (linesOk_clean ls false hok l hl).1
    simpa using this
  unfold hasFoldB
  rw [hcr, Bool.true_and]
  cases ls with
  | nil => rfl
  | cons l rest =>
    have h0 := first_not_ws hok l rest rfl
    simp [hasFoldGo, h0, hasFoldGo_true]

/-- Lines that pass the trailer check, none starting with whitespace: the
section reads the same with obs-fold refused or replaced. -/
theorem plain_fields {ls : List Bytes} (hok : trailerLinesOk false ls = true)
    (hws : ls.any startsWs = false) :
    ∃ tr, parseFieldsStrict ls = some tr ∧ parseFieldsFold ls = some tr := by
  have hs := parseFieldsFold_isSome ls
  rw [hok] at hs
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨tr, ?_, htr⟩
  have hplain : ∀ l ∈ ls, startsWs l = false := by
    intro l hl
    cases h : startsWs l
    · rfl
    · have : ls.any startsWs = true := List.any_eq_true.mpr ⟨l, hl, h⟩
      rw [hws] at this
      cases this
  have := (Http1Rfc.Fold.strict_unfold_iff ls tr).mpr htr
  rwa [unfoldLines_plain ls hplain] at this

/-- Lines that pass the trailer check: with each obs-fold replaced by one SP
they are a section with no obs-fold, whose fields are those of
`parseFieldsFold`. -/
theorem fold_fields {ls : List Bytes} (hok : trailerLinesOk false ls = true) :
    ∃ tr, parseFieldsFold ls = some tr ∧ parseFieldsStrict (unfoldLines ls) = some tr ∧
      (unfoldLines ls).any startsWs = false := by
  have hs := parseFieldsFold_isSome ls
  rw [hok] at hs
  obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp hs
  have hst := (Http1Rfc.Fold.strict_unfold_iff ls tr).mpr htr
  refine ⟨tr, htr, hst, ?_⟩
  have hall := ((parseFieldsStrict_lines _ tr).mp hst).1
  cases h : (unfoldLines ls).any startsWs
  · rfl
  · obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp h
    rw [(hall l hl).2] at hw
    cases hw

theorem isWsp_of_val (x : U8) (h1 : x.val ≠ 32) (h2 : x.val ≠ 9) :
    isWsp (specByte x) = false := by
  have key : ∀ n : Fin 256, n.val ≠ 32 → n.val ≠ 9 → isWsp (UInt8.ofNat n.val) = false := by
    decide +kernel
  exact key ⟨x.val, by scalar_tac⟩ h1 h2

theorem startsWs_seg (l : List U8) {s e : Nat} (hse : s < e) (he : e ≤ l.length) :
    startsWs (Http1Bridge.Field.seg l s e) = isWsp (specByte (l[s]'(by omega))) := by
  rw [Http1Bridge.Field.seg_eq l hse.le he, specBytes, ← List.map_drop,
    List.drop_eq_getElem_cons (by simp; omega)]
  simp [startsWs, List.getElem_take]

theorem length_le_join : ∀ ls : List Bytes, ls.length ≤ (joinLines ls).length
  | [] => by simp
  | l :: ls => by
    rw [HeadFacts.joinLines_cons]
    have := length_le_join ls
    simp
    omega

/-- When `folded` finds no line after the first whose first octet is SP or
HTAB, no line of a section that passes the trailer check starts with
whitespace. -/
theorem no_ws_of_folded {bytes : Slice U8} {L : Nat} {ls : List Bytes}
    (htake : (sb bytes).take L = joinLines ls ++ CRLF) (hL : L ≤ bytes.val.length)
    (hsmall : L < 4294967296) {rows : List http1.lines.Row}
    (hrows : ∀ i (h : i < ls.length), ∃ row, rows[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i]))
    (hne : ∀ l ∈ ls, l ≠ []) (hok : trailerLinesOk false ls = true)
    (hf : ∀ k, 1 ≤ k → k < ls.length →
      Http1Bridge.atVal bytes.val (rows[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 32 ∧
      Http1Bridge.atVal bytes.val (rows[k]?.getD http1.lines.Row.EMPTY).start.val ≠ 9) :
    ls.any startsWs = false := by
  cases h : ls.any startsWs
  · rfl
  · obtain ⟨l, hl, hw⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      obtain ⟨l0, rest, hls⟩ : ∃ l0 rest, ls = l0 :: rest := by
        cases ls with
        | nil => simp at hk
        | cons l0 rest => exact ⟨l0, rest, rfl⟩
      have := first_not_ws hok l0 rest hls
      subst hls
      simp only [List.getElem_cons_zero] at hw
      rw [this] at hw
      cases hw
    · obtain ⟨row, hr, hs, he, hle, -, hseg, -⟩ := row_at htake hL hsmall hrows k hk
      have hpos' : 0 < ls[k].length := List.length_pos_iff.mpr (hne _ hl)
      have hb := hf k hpos hk
      rw [hr, Option.getD_some, Http1Bridge.atVal_lt _ _ (by omega)] at hb
      have hst := startsWs_seg bytes.val (s := row.start.val) (e := row.end.val) (by omega)
        (by omega)
      rw [hseg, isWsp_of_val _ hb.1 hb.2] at hst
      rw [hst] at hw
      cases hw

/-! ## The two ways the branch reads the rows -/

theorem count_small {ls : List Bytes} {L : Nat} (hlen : (joinLines ls ++ CRLF).length = L) :
    ls.length ≤ L := by
  have := length_le_join ls
  rw [List.length_append] at hlen
  omega

theorem rows_le {LINES : Usize} {rows : Std.Array http1.lines.Row LINES} {ls : List Bytes}
    (hrows : ∀ i (h : i < ls.length), ∃ row, rows.val[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i])) : ls.length ≤ LINES.val := by
  rcases Nat.eq_zero_or_pos ls.length with h0 | hpos
  · omega
  · obtain ⟨row, hr, -⟩ := hrows (ls.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp hr).1
    have hl := rows.property
    omega

/-- Over the octets `bytes` that start with the section, `field_section` on
the scanner's rows: a line that starts with whitespace is a continuation, and
with none the rows it leaves read the section's fields. -/
theorem plain_read {HEAD LINES : Usize} (d2 : Decoder HEAD LINES) (bytes : Slice U8)
    (length : Usize) (ls : List Bytes) (hlen : length.val ≤ bytes.val.length)
    (hsmall : length.val < 4294967296)
    (htake : (sb bytes).take length.val = joinLines ls ++ CRLF)
    (hcount : d2.scanner.count.val = ls.length)
    (hrows : ∀ i (h : i < ls.length), ∃ row, d2.rows.val[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i])) :
    ∃ out rows', http1.head.field_section bytes (Array.to_slice d2.rows) d2.scanner.count =
        ok (out, rows') ∧ rows'.val.length = LINES.val ∧
      out.continuation = ls.any startsWs ∧
      ∀ tr, parseFieldsStrict ls = some tr → RowsRead bytes rows'.val tr := by
  have hlenL : (joinLines ls ++ CRLF).length = length.val := by
    rw [← htake, List.length_take, Http1Bridge.Field.sb_length]
    omega
  have hn := count_small hlenL
  have hLn := rows_le hrows
  obtain ⟨out, rows', hsec, hl', hc, hr⟩ := section_read bytes (Array.to_slice d2.rows)
    d2.scanner.count ls (by simp; omega) (by omega) hcount.symm (by
      intro k hk
      obtain ⟨row, hr, hs, he, hle, -, hseg, hcl, -⟩ := row_at htake hlen hsmall hrows k (by omega)
      refine ⟨row, by simpa using hr, by omega, by omega, ?_, ?_⟩
      · rw [hseg, List.getElem?_eq_getElem (by omega)]
      · rw [hseg]
        exact hcl)
  refine ⟨out, rows', hsec, by rw [hl']; simp, hc, hr⟩

theorem seg_prefix (l : List U8) {L s e : Nat} (hse : s ≤ e) (heL : e ≤ L) (hL : L ≤ l.length) :
    Http1Bridge.Field.seg (l.take L) s e = Http1Bridge.Field.seg l s e := by
  rw [Http1Bridge.Field.seg_eq _ hse (by simp; omega), Http1Bridge.Field.seg_eq _ hse (by omega),
    List.take_take, Nat.min_eq_left heL]

theorem take_sb (l : List U8) (L : Nat) : (specBytes l).take L = specBytes (l.take L) := by
  simp [specBytes, List.map_take]

/-- A client's section with an obs-fold, in its buffer `B` (whose first
`length` octets are the section's): `unfold` over the whole buffer, then
`field_section` over the section's octets, read the fields of
`parseFieldsFold`, with no line left that starts with whitespace. -/
theorem fold_read {HEAD LINES : Usize} (d2 : Decoder HEAD LINES) (B : Std.Array U8 HEAD)
    (bytes : Slice U8) (length : Usize) (ls : List Bytes)
    (hB : B.val.take length.val = bytes.val.take length.val)
    (hlen : length.val ≤ bytes.val.length) (hH : length.val ≤ HEAD.val)
    (hsmall : length.val < 4294967296)
    (htake : (sb bytes).take length.val = joinLines ls ++ CRLF)
    (hok : trailerLinesOk false ls = true)
    (hcount : d2.scanner.count.val = ls.length)
    (hrows : ∀ i (h : i < ls.length), ∃ row, d2.rows.val[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i])) :
    ∃ kept bytes' rows', http1.head.unfold (Array.to_slice B) (Array.to_slice d2.rows)
        d2.scanner.count = ok (kept, bytes', rows') ∧
      ∃ sec, http1.class.part (Array.to_slice (Array.from_slice B bytes')) 0#usize length =
          ok sec ∧
        ∃ out rows'', http1.head.field_section sec
            (Array.to_slice (Array.from_slice d2.rows rows')) kept = ok (out, rows'') ∧
          rows''.val.length = LINES.val ∧ out.continuation = false ∧
          ∃ tr, parseFieldsFold ls = some tr ∧ kept.val = tr.length ∧ RowsRead sec rows''.val tr := by
  have hlenL : (joinLines ls ++ CRLF).length = length.val := by
    rw [← htake, List.length_take, Http1Bridge.Field.sb_length]
    omega
  have hn := count_small hlenL
  have hLn := rows_le hrows
  have hBl : B.val.length = HEAD.val := B.property
  have htakeB : (sb (Array.to_slice B)).take length.val = joinLines ls ++ CRLF := by
    rw [← htake]
    have e : (Array.to_slice B).val = B.val := by simp [Array.to_slice]
    simp only [Http1Bridge.sb, e]
    rw [take_sb, take_sb, hB]
  have hBL : length.val ≤ (Array.to_slice B).val.length := by simp; omega
  have hL : Http1Bridge.Unfold.Lines (Array.to_slice B).val (Array.to_slice d2.rows).val
      d2.scanner.count.val ls := by
    refine ⟨by simp; omega, hcount.symm, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨row, hr, hs, he, hle, h13, hseg, hcl, -, hnext⟩ :=
        row_at htakeB hBL hsmall hrows k (by omega)
      refine ⟨row, by simpa using hr, by omega, by simp; omega, h13, hnext, ?_, ?_⟩
      · rw [hseg, List.getElem?_eq_getElem (by omega)]
      · rw [hseg]
        exact hcl
    · intro k hk
      obtain ⟨row, hr, hs, he, -⟩ := row_at htakeB hBL hsmall hrows k (by omega)
      obtain ⟨row', hr', hs', -⟩ := row_at htakeB hBL hsmall hrows (k + 1) (by omega)
      obtain ⟨-, -, hoff⟩ := Http1Rfc.Lines.line_at ls CRLF k (by omega)
      exact ⟨row, row', by simpa using hr, by simpa using hr', by omega⟩
    · intro k hk r atRow
      obtain ⟨row, hr, _, _, room, _⟩ := row_at htakeB hBL hsmall hrows k (by omega)
      have eq : r = row := Option.some.inj (atRow.symm.trans (by simpa using hr))
      exact eq.symm ▸ room.trans (Http1BridgeLines.usize_le length)
  obtain ⟨kept, bytes', rows', hres, hbl, hkept, hdone, htop, -, hrl⟩ :=
    Http1Bridge.Unfold.unfold_spec _ _ _ ls hL
  have hbl' : bytes'.val.length = HEAD.val := by rw [hbl]; simp [hBl]
  have hrl' : rows'.val.length = LINES.val := by rw [hrl]; simp
  have hfB : (Array.from_slice B bytes').val = bytes'.val :=
    Array.from_slice_val B bytes' (by rw [hbl'])
  have hfR : (Array.from_slice d2.rows rows').val = rows'.val :=
    Array.from_slice_val d2.rows rows' (by rw [hrl'])
  obtain ⟨sec, hsec, hsv⟩ := Http1Bridge.part_spec (Array.to_slice (Array.from_slice B bytes'))
    0#usize length
  have hsv' : sec.val = bytes'.val.take length.val := by
    rw [hsv]
    simp only [Http1Bridge.range, Array.to_slice, hfB]
    rw [Http1ChunkLine.if_t ⟨by simp, by simp; omega⟩]
    simp
  obtain ⟨tr, hfold, hst, hws⟩ := fold_fields hok
  have hkl : kept.val ≤ ls.length := by
    rw [hkept]
    exact Http1Rfc.Fold.unfoldLines_length ls
  obtain ⟨out, rows'', hfs, hl'', hcont, hread⟩ := section_read sec
    (Array.to_slice (Array.from_slice d2.rows rows')) kept (unfoldLines ls)
    (by simp [hfR]; omega) (by omega) hkept.symm (by
      intro k hk
      obtain ⟨r, hr, h1, h2, -, hline, hclean⟩ := hdone k hk
      obtain ⟨r', hr', hle⟩ := htop k hk
      rw [hr] at hr'
      cases hr'
      obtain ⟨ri', hri', -, he', hle', -⟩ := row_at htakeB hBL hsmall hrows (ls.length - 1)
        (by omega)
      have hri2 : (Array.to_slice d2.rows).val[d2.scanner.count.val - 1]? = some ri' := by
        rw [hcount]
        simpa using hri'
      unfold Http1Bridge.Unfold.lastEnd at hle
      rw [hri2, Option.getD_some] at hle
      have hend : r.end.val ≤ length.val := by omega
      refine ⟨r, by simpa [hfR] using hr, h1, by rw [hsv']; simp; omega, ?_, ?_⟩
      · rw [hsv', seg_prefix _ h1 hend (by omega)]
        exact hline
      · rw [hsv', seg_prefix _ h1 hend (by omega)]
        exact hclean)
  refine ⟨kept, bytes', rows', hres, sec, hsec, out, rows'', hfs, by rw [hl'']; simp [hfR, hrl'],
    by rw [hcont, hws], tr, hfold, ?_, hread tr hst⟩
  rw [hkept, parseFieldsStrict_length _ tr hst]

/-- The `Found::End` branch of `Decoder::trailers`, after the trailer check,
on the decoder `d2` the scan left: the section's `length` octets, cut into the
lines `ls` and the empty line, start the octets `bytes` the decoder holds
(its buffer, or the segment's rest `rest` where it is); the scanner's rows
hold the lines; the lines pass the trailer check (`trailerLinesOk`). Then the
branch reads the section's fields: an obs-fold is a server's `continuation`
(RFC 9112 5.2, `hasFoldB`), and otherwise the rows it leaves, over the octets
the decoder then holds, are the reference's trailer fields. -/
theorem end_branch {HEAD LINES : Usize} (d2 : Decoder HEAD LINES) (rest bytes : Slice U8)
    (length : Usize) (ls : List Bytes)
    (hbytes : (if d2.buffered then
        (do let s ← lift (Array.to_slice d2.buffer); http1.class.part s 0#usize d2.filled)
      else ok rest) = ok bytes)
    (hfill : d2.buffered = true → d2.filled = length)
    (hlen : length.val ≤ bytes.val.length) (hH : length.val ≤ HEAD.val)
    (hsmall : length.val < 4294967296)
    (hsplit : split ((sb bytes).take length.val) = some (ls ++ [[]], []))
    (hne : ∀ l ∈ ls, l ≠ []) (hok : trailerLinesOk false ls = true)
    (hcount : d2.scanner.count.val = ls.length)
    (hrows : ∀ i (h : i < ls.length), ∃ row, d2.rows.val[i]? = some row ∧
      RowIs row (rowM (off ls i) ls[i])) :
    ∃ (b4 : Bool) (i2 : Usize) (a : Std.Array http1.lines.Row LINES) (a1 : Std.Array U8 HEAD)
      (count : Usize) (a2 : Std.Array http1.lines.Row LINES) (sect : http1.head.Section),
      (if d2.server
        then
          ok (d2.buffered, d2.filled, d2.rows, d2.buffer,
            d2.scanner.count)
        else
          do
          let rest1 ←
            if d2.buffered
            then
              do
              let s ← lift (Array.to_slice d2.buffer)
              http1.class.part s 0#usize d2.filled
            else ok rest
          let s ← lift (Array.to_slice d2.rows)
          let b5 ← http1.decoder.folded rest1 s d2.scanner.count
          if b5
          then
            let (b6, i3, a2) ←
              if d2.buffered
              then ok (d2.buffered, d2.filled, d2.buffer)
              else
                do
                let (s1, to_slice_mut_back) ←
                  lift (Array.to_slice_mut d2.buffer)
                let s2 ← http1.class.part rest 0#usize length
                let s3 ← http1.class.keep s1 0#usize s2
                let a3 := to_slice_mut_back s3
                ok (true, length, a3)
            let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
            let (s2, to_slice_mut_back1) ←
              lift (Array.to_slice_mut d2.rows)
            let (count1, s3, s4) ←
              http1.head.unfold s1 s2 d2.scanner.count
            let a3 := to_slice_mut_back1 s4
            let a4 := to_slice_mut_back s3
            ok (b6, i3, a3, a4, count1)
          else
            ok (d2.buffered, d2.filled, d2.rows, d2.buffer,
              d2.scanner.count)) = ok (b4, i2, a, a1, count) ∧
      (if b4
        then
          do
          let s ← lift (Array.to_slice a1)
          let s1 ← http1.class.part s 0#usize i2
          let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
          let (section1, s3) ← http1.head.field_section s1 s2 count
          let a3 := to_slice_mut_back s3
          ok (a3, section1)
        else
          do
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
          let (section1, s1) ← http1.head.field_section rest s count
          let a3 := to_slice_mut_back s1
          ok (a3, section1)) = ok (a2, sect) ∧
      (b4 = false → d2.buffered = false) ∧
      sect.continuation = (d2.server && hasFoldB ls) ∧
      (sect.continuation = false → ∃ tr,
        (if d2.server then parseFieldsStrict ls else parseFieldsFold ls) = some tr ∧
        count.val = tr.length ∧
        ∃ bytes' : Slice U8, (if b4 then
            (do let s ← lift (Array.to_slice a1); http1.class.part s 0#usize i2)
          else ok rest) = ok bytes' ∧
          RowsRead bytes' a2.val tr) := by
  have htake := lines_take hsplit
  have hb_buf : d2.buffered = true →
      http1.class.part (Array.to_slice d2.buffer) 0#usize d2.filled = ok bytes := by
    intro h
    rw [Http1ChunkLine.if_t h] at hbytes
    simpa [lift] using hbytes
  have hb_rest : d2.buffered = false → rest = bytes := by
    intro h
    rw [Http1ChunkLine.if_f (by rw [h]; simp)] at hbytes
    simpa using hbytes
  obtain ⟨out, rows', hfs, hl', hcont, hread⟩ :=
    plain_read d2 bytes length ls hlen hsmall htake hcount hrows
  have hfR : (Array.from_slice d2.rows rows').val = rows'.val :=
    Array.from_slice_val _ _ (by rw [hl'])
  -- `field_section` over the octets as they are
  have hplain : (if d2.buffered
        then
          do
          let s ← lift (Array.to_slice d2.buffer)
          let s1 ← http1.class.part s 0#usize d2.filled
          let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut d2.rows)
          let (section1, s3) ← http1.head.field_section s1 s2 d2.scanner.count
          let a3 := to_slice_mut_back s3
          ok (a3, section1)
        else
          do
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut d2.rows)
          let (section1, s1) ← http1.head.field_section rest s d2.scanner.count
          let a3 := to_slice_mut_back s1
          ok (a3, section1)) = ok (Array.from_slice d2.rows rows', out) := by
    cases hbuf : d2.buffered
    · rw [Http1ChunkLine.if_f (by simp), hb_rest hbuf]
      simp only [lift, Array.to_slice_mut, bind_ok, uncurry_eq, hfs]
    · rw [Http1ChunkLine.if_t rfl]
      simp only [lift, Array.to_slice_mut, bind_ok, hb_buf hbuf, uncurry_eq, hfs]
  cases hsv : d2.server
  · -- a client: `folded`, then `unfold` when a line starts with whitespace
    have hcl : ¬ (false = true) := Bool.false_ne_true
    obtain ⟨b5, hb5, hb5f⟩ := folded_spec bytes (Array.to_slice d2.rows) d2.scanner.count
    cases b5 with
    | false =>
      have hnows : ls.any startsWs = false := by
        apply no_ws_of_folded htake hlen hsmall hrows hne hok
        intro k hk1 hk
        have := hb5f rfl k hk1 (by omega)
        simpa using this
      refine ⟨d2.buffered, d2.filled, d2.rows, d2.buffer, d2.scanner.count,
        Array.from_slice d2.rows rows', out, ?_, hplain, fun h => h, ?_, ?_⟩
      · rw [Http1ChunkLine.if_f hcl, hbytes, bind_ok]
        simp only [lift, bind_ok, hb5, Bool.false_eq_true, ↓reduceIte]
      · rw [hcont, hnows]
        rfl
      · intro _
        obtain ⟨tr, htr, hfold⟩ := plain_fields hok hnows
        refine ⟨tr, by rw [Http1ChunkLine.if_f hcl]; exact hfold, ?_, bytes, hbytes, ?_⟩
        · rw [hcount, parseFieldsStrict_length ls tr htr]
        · rw [hfR]
          exact hread tr htr
    | true =>
      cases hbuf : d2.buffered with
      | true =>
        have hfl := hfill hbuf
        have hbv : bytes.val = d2.buffer.val.take length.val := by
          obtain ⟨o, ho, hov⟩ := Http1Bridge.part_spec (Array.to_slice d2.buffer) 0#usize d2.filled
          rw [hb_buf hbuf, ok.injEq] at ho
          have hl : d2.buffer.val.length = HEAD.val := d2.buffer.property
          have e : (Array.to_slice d2.buffer).val = d2.buffer.val := by simp [Array.to_slice]
          rw [ho, hov, hfl, e]
          unfold Http1Bridge.range
          rw [Http1ChunkLine.if_t ⟨by simp, by omega⟩]
          simp
        have hB : d2.buffer.val.take length.val = bytes.val.take length.val := by
          rw [hbv, List.take_take, Nat.min_self]
        obtain ⟨kept, bytes', rows2, hres, sec, hsec, out2, rows'', hfs2, hl2, hc2, tr, hfold, hk,
          hread2⟩ := fold_read d2 d2.buffer bytes length ls hB hlen hH hsmall htake hok hcount
            hrows
        have hfR2 : (Array.from_slice (Array.from_slice d2.rows rows2) rows'').val = rows''.val :=
          Array.from_slice_val _ _ (by rw [hl2])
        refine ⟨true, d2.filled, Array.from_slice d2.rows rows2, Array.from_slice d2.buffer bytes',
          kept, Array.from_slice (Array.from_slice d2.rows rows2) rows'', out2, ?_, ?_,
          fun h => h, ?_, ?_⟩
        · rw [Http1ChunkLine.if_f hcl, Http1ChunkLine.if_t rfl]
          simp only [lift, bind_ok, hb_buf hbuf, hb5, ↓reduceIte, Array.to_slice_mut, uncurry_eq,
            hres]
        · rw [Http1ChunkLine.if_t rfl]
          simp only [lift, bind_ok, hfl, hsec, Array.to_slice_mut, uncurry_eq, hfs2]
        · simp [hc2]
        · intro _
          refine ⟨tr, by rw [Http1ChunkLine.if_f hcl]; exact hfold, hk, sec, ?_, ?_⟩
          · rw [Http1ChunkLine.if_t rfl]
            simp only [lift, bind_ok, hfl, hsec]
          · rw [hfR2]
            exact hread2
      | false =>
        have hr := hb_rest hbuf
        have hl : d2.buffer.val.length = HEAD.val := d2.buffer.property
        obtain ⟨P, hP, hPv⟩ := Http1Bridge.part_spec bytes 0#usize length
        obtain ⟨K, hK, hKv⟩ := Http1Bridge.keep_spec (Array.to_slice d2.buffer) 0#usize P
        have hPv' : P.val = bytes.val.take length.val := by
          rw [hPv]
          simp only [Http1Bridge.range]
          rw [Http1ChunkLine.if_t ⟨by simp, hlen⟩]
          simp
        have hKv' : K.val = P.val ++ d2.buffer.val.drop length.val := by
          have e : (Array.to_slice d2.buffer).val = d2.buffer.val := by simp [Array.to_slice]
          rw [hKv, e]
          have hPl : P.val.length = length.val := by rw [hPv']; simp; omega
          unfold Http1Bridge.overwrite
          rw [Http1ChunkLine.if_t (by simp only [hPl, hl]; simp; omega)]
          simp [hPl]
        have hKl : K.val.length = HEAD.val := by
          rw [hKv', List.length_append, hPv']
          simp
          omega
        have hBv : (Array.from_slice d2.buffer K).val = K.val :=
          Array.from_slice_val _ _ (by rw [hKl])
        have hB : (Array.from_slice d2.buffer K).val.take length.val =
            bytes.val.take length.val := by
          rw [hBv, hKv', hPv', List.take_append_of_le_length (by simp; omega)]
          simp
        obtain ⟨kept, bytes', rows2, hres, sec, hsec, out2, rows'', hfs2, hl2, hc2, tr, hfold, hk,
          hread2⟩ := fold_read d2 (Array.from_slice d2.buffer K) bytes length ls hB hlen hH
            hsmall htake hok hcount hrows
        have hfR2 : (Array.from_slice (Array.from_slice d2.rows rows2) rows'').val = rows''.val :=
          Array.from_slice_val _ _ (by rw [hl2])
        refine ⟨true, length, Array.from_slice d2.rows rows2,
          Array.from_slice (Array.from_slice d2.buffer K) bytes', kept,
          Array.from_slice (Array.from_slice d2.rows rows2) rows'', out2, ?_, ?_,
          fun _ => rfl, ?_, ?_⟩
        · rw [Http1ChunkLine.if_f hcl, Http1ChunkLine.if_f hcl, hr]
          simp only [lift, bind_ok, hb5, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut,
            uncurry_eq, hP, hK, hres]
        · rw [Http1ChunkLine.if_t rfl]
          simp only [lift, bind_ok, hsec, Array.to_slice_mut, uncurry_eq, hfs2]
        · simp [hc2]
        · intro _
          refine ⟨tr, by rw [Http1ChunkLine.if_f hcl]; exact hfold, hk, sec, ?_, ?_⟩
          · rw [Http1ChunkLine.if_t rfl]
            simp only [lift, bind_ok, hsec]
          · rw [hfR2]
            exact hread2
  · refine ⟨d2.buffered, d2.filled, d2.rows, d2.buffer, d2.scanner.count,
      Array.from_slice d2.rows rows', out, ?_, hplain, fun h => h, ?_, ?_⟩
    · rw [Http1ChunkLine.if_t rfl]
    · rw [hcont, hasFoldB_eq hok]
      rfl
    · intro hc
      rw [hcont] at hc
      obtain ⟨tr, htr, -⟩ := plain_fields hok hc
      refine ⟨tr, by rw [Http1ChunkLine.if_t rfl]; exact htr, ?_, bytes, hbytes, ?_⟩
      · rw [hcount, parseFieldsStrict_length ls tr htr]
      · rw [hfR]
        exact hread tr htr

#print axioms end_branch

end Http1TrailerEnd
