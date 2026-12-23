module

public import JsonProofs.Lemmas.CanonicalNumberGrammar
public import JsonProofs.Lemmas.IndexedMeaning
public import JsonProofs.Lemmas.StringChunkReadiness
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.CanonicalNumberReadiness
import all JsonProofs.Lemmas.NumberReadiness

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem skip_canonical_nonspace (input : Slice U8) (position : Usize)
    (nonspace : ¬ WhitespaceAt input position.val) :
    parse.skip input position .Canonical = ok (.Ok position) := by
  obtain ⟨outcome, skipped, evidence⟩ := ok_value (skip_spec input position .Canonical)
  cases outcome with
  | Err _ => exact (nonspace evidence.2.2).elim
  | Ok ending => exact evidence.canonical_eq rfl ▸ skipped

private theorem skip_canonical_eof (input : Slice U8) :
    parse.skip input (Slice.len input) .Canonical = ok (.Ok (Slice.len input)) := by
  apply skip_canonical_nonspace
  rintro ⟨byte, found, _⟩
  have beyond : input.val.length ≤ (Slice.len input).val := by simp
  rw [List.getElem?_eq_none beyond] at found
  contradiction

private theorem skip_canonical_at_token {input : Slice U8} {byte : U8}
    (first : input.val[0]? = some byte) (nonspace : jsonWhitespace byte = false) :
    parse.skip input 0#usize .Canonical = ok (.Ok 0#usize) := by
  apply skip_canonical_nonspace
  rintro ⟨read, found, whitespace⟩
  have same := Option.some.inj (first.symm.trans found)
  rw [← same, nonspace] at whitespace
  contradiction

private theorem canonical_number_head (input : Slice U8) (lexeme : List Char)
    (wire : input.val = charOctets lexeme) (read : canonicalNumber lexeme = some value) :
    ∃ byte, input.val[0]? = some byte ∧ (byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57) := by
  by_cases zero : lexeme = ['0']
  · rw [wire, zero]
    exact ⟨48#u8, rfl, .inr (by decide)⟩
  · obtain ⟨src⟩ := canonical_nonzero_source read zero
    rw [wire, src.shape]
    cases src.negative
    · exact ⟨Runtime.octet src.first.toNat, rfl, .inr (decimal_octet_bounds ⟨src.first_lo, src.first_hi⟩)⟩
    · exact ⟨45#u8, rfl, .inl rfl⟩

private theorem numeric_byte_nonspace (byte : U8) (numeric : byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57) :
    jsonWhitespace byte = false := by
  rcases numeric with rfl | bounded
  · decide
  · unfold jsonWhitespace
    split
    all_goals first | rfl | exact False.elim ((by decide : ¬ _) bounded)

private theorem byteValueKind_numeric {byte : U8}
    (numeric : byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57) :
    byteValueKind byte = some .Number := by
  rcases numeric with rfl | bounds
  · rfl
  · unfold byteValueKind
    split
    all_goals first
      | exact False.elim ((by decide : ¬ _) bounds)
      | simp [UScalar.le_equiv, bounds.1, bounds.2]

private theorem parse_canonical_number_node {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {number : lex.Number} {byte : U8}
    (first : input.val[start.val]? = some byte)
    (numeric : byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57)
    (scanned : lex.scan_number input start = ok (.Ok number)) (spelling : number.spelling = .Canonical) :
    parse.value input start depth limits .Canonical = ok (.Ok
      {Node.EMPTY with kind := .Number, span := Span.mk start number.end}) := by
  obtain ⟨actual, led, eq⟩ := ok_value (parser_byte_spec input start)
  have same : actual = byte := by simpa [first] using eq
  rw [same] at led
  have token : parse.value_end input start .Number depth limits .Canonical = ok (.Ok number.end) :=
    (value_end_number_ok_iff ..).mpr ⟨number, scanned, rfl, fun _ => spelling⟩
  exact value_eq_of_parts_ok (value_parts_of_end_ok led (byteValueKind_numeric numeric) token)

private theorem significant_digits_unique
    (left : SignificandDigits source point last cursor digits)
    (right : SignificandDigits source point last cursor other) : digits = other := by
  induction left generalizing other with
  | exhausted past =>
    cases right with
    | exhausted _ => rfl
    | digit inside _ _ _ _ => omega
  | digit inside located read advance tail ih =>
    cases right with
    | exhausted past => omega
    | digit _ otherLocated otherRead otherAdvance otherTail =>
      have sameSlot := located.trans otherLocated.symm
      have sameDigit := Option.some.inj (read.symm.trans (sameSlot ▸ otherRead))
      have sameNext := UScalar.eq_of_val_eq (advance.trans ((congrArg (· + 1) sameSlot).trans otherAdvance.symm))
      rw [sameDigit, ih (sameNext.symm ▸ otherTail)]

/-- A canonical number occupying the full input decodes to a single scalar
row with the exact decimal from the independent grammar. -/
theorem decode_canonical_number_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (wire : input.val = charOctets lexeme) (read : canonicalNumber lexeme = some value) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize (.number value) := by
  obtain ⟨byte, first, numeric⟩ := canonical_number_head input lexeme wire read
  have checked := scan_canonical_number_ready input 0#usize lexeme [] read
    (by simpa using wire) (by simp) (by simp) (by simp) (by simp)
  cases scanned : lex.scan_number input 0#usize with
  | div => simp [scanned] at checked
  | vis _ _ => simp [scanned] at checked
  | ret result =>
    rw [scanned, WP.spec_ok] at checked
    obtain ⟨number, found, cr⟩ := checked
    subst result
    let node : Node := {Node.EMPTY with kind := .Number, span := Span.mk 0#usize number.end}
    have parsed : parse.value input 0#usize 0#usize limits .Canonical = ok (.Ok node) :=
      parse_canonical_number_node first numeric scanned cr.canonical
    have position : node.span.end = Slice.len input := by
      apply UScalar.eq_of_val_eq
      simp [node, cr.end_eq, wire, charOctets]
    have interpreted := scan_general_number_span scanned
    have exactValue := cr.meaning
    have meaning : ScalarMeaning input node (.number value) := by
      refine .number rfl ?_
      change generalNumber (numberSpanChars input 0 number.end.val) = some value
      cases magnitude : number.magnitude <;> rw [magnitude] at interpreted exactValue
      · rwa [exactValue]
      · obtain ⟨digits, run, read⟩ := interpreted
        obtain ⟨other, otherRun, same⟩ := exactValue
        rw [significant_digits_unique run otherRun] at read
        exact same.symm ▸ read
    obtain ⟨document, hdec, hlen, hval⟩ := decode_scalar_root inputRoom nodeRoom
      (skip_canonical_at_token first (numeric_byte_nonspace byte numeric))
      parsed (position.symm ▸ skip_canonical_eof input) meaning
    exact ⟨document, (decode_canonical_eq_decode_with capacity input limits).trans hdec, hlen, hval⟩

/-- A canonical quoted string occupying the full input decodes to a single
scalar row with the characters from the independent string reader. -/
theorem decode_canonical_string_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (read : readStringBody true fuel source = some (chars, []))
    (valid : ∀ c ∈ chars, Rfc.InteroperableScalar c)
    (wire : input.val.map (fun byte => UInt8.ofNat byte.val) = ('"' :: source).flatMap String.utf8EncodeChar)
    (room : stringBytes chars ≤ limits.string_bytes_max.val) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode_canonical capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize (.string chars) := by
  obtain ⟨ending, first, sr⟩ :=
    parse_string_ready (input := input) (start := 0#usize) (limits := limits) (extra := [])
      read valid (by simpa using wire) room
  obtain ⟨body⟩ := (parse_canonical_string_iff ..).mp sr.parsed
  have opening := body.opening
  have quote : input.val[0]? = some 34#u8 := by
    by_cases inside : (0#usize).val < input.length
    · rw [lexerByteInBounds input 0#usize inside] at opening
      have found := core.result.Result.Ok.inj (ok_injective opening)
      change input.val[(0#usize).val]? = _
      rw [List.getElem?_eq_getElem inside, found]
    · rw [lexerByteOutOfBounds input 0#usize (Nat.le_of_not_gt inside)] at opening
      cases ok_injective opening
  obtain ⟨byte, led, found⟩ := ok_value (parser_byte_spec input 0#usize)
  have actual : byte = 34#u8 := by simpa [quote] using found
  rw [actual] at led
  let node : Node := {Node.EMPTY with kind := .String, span := Span.mk 0#usize ending}
  have value : parse.value input 0#usize 0#usize limits .Canonical = ok (.Ok node) := by
    have valEnd : parse.value_end input 0#usize .String 0#usize limits .Canonical = ok (.Ok ending) := by
      rw [value_end_string_eq]; exact sr.parsed
    exact value_eq_of_parts_ok (value_parts_of_end_ok led rfl valEnd)
  have position : node.span.end = Slice.len input := by
    apply UScalar.eq_of_val_eq
    have size := congrArg List.length sr.remaining
    simp only [List.length_map, List.length_drop, List.flatMap_nil, List.map_nil, List.nil_append,
      List.length_nil] at size
    have within := (string_progress sr.parsed).2.1
    change ending.val ≤ input.val.length at within
    change ending.val = input.val.length
    omega
  obtain ⟨document, hdec, hlen, hval⟩ := decode_scalar_root inputRoom nodeRoom
    (skip_canonical_at_token quote (by decide))
    value (position.symm ▸ skip_canonical_eof input) (.string rfl sr.advance sr.names)
  exact ⟨document, (decode_canonical_eq_decode_with capacity input limits).trans hdec, hlen, hval⟩

end JsonProtoSpec.Runtime
