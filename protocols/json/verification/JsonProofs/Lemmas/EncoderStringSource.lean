module

public import JsonProofs.Lemmas.EncoderScalar
public import JsonProofs.Lemmas.ScannedNames
public import JsonProofs.Lemmas.StringUtf8Source

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- A run of raw source octets, before the closing quote, can be prepended
to a string emission. Every octet in the run is copied unchanged. -/
theorem StringEmissionBody.prepend_raw {input : Slice U8} {escaping : U32 → List U8}
    {endQuote start next : Usize} {payload bytes : List U8}
    (afterRun : next.val = start.val + bytes.length) (inside : next.val ≤ endQuote.val)
    (raw : ∀ i (inBytes : i < bytes.length),
      input.val[start.val + i]? = some bytes[i] ∧ bytes[i] ≠ 92#u8)
    (rest : StringEmissionBody input escaping endQuote next payload) :
    StringEmissionBody input escaping endQuote start (bytes ++ payload) := by
  induction bytes generalizing start with
  | nil =>
    have same : next = start := UScalar.eq_of_val_eq (by simpa using afterRun)
    simpa [same] using rest
  | cons byte bytes ih =>
    simp only [List.length_cons] at afterRun
    have ⟨read, plain⟩ := raw 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at read plain
    have ⟨readable, atStart⟩ := List.getElem?_eq_some_iff.mp read
    obtain ⟨loaded, readOctet, equal⟩ := ok_value (Slice.index_usize_spec input start readable)
    have same : loaded = byte := equal.trans atStart
    rw [same] at readOctet
    have maximum : next.val ≤ Usize.max := by scalar_tac
    obtain ⟨advanced, advance, advancedVal⟩ := ok_value
      (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    change advanced.val = start.val + 1 at advancedVal
    refine .raw (by omega) readOctet plain advance (ih (start := advanced) (by omega) ?_)
    intro i inBytes
    have located : advanced.val + i = start.val + (i + 1) := by omega
    rw [located]
    exact raw (i + 1) (by simp; omega)

/-- Local agreement of a raw scanner step with the canonical UTF-8 bytes
of its scalar. The byte indices also record the exact wire advancement. -/
def RawScalarEmission (input : Slice U8) : Prop :=
  ∀ (start next : Usize) (scalar : U32) (spelling : Spelling) (lead : U8),
    lex.scalar_at input start = ok (.Ok (next, scalar, spelling)) →
    lex.byte input start = ok (.Ok lead) → lead ≠ 92#u8 →
    let bytes := escapedBytes scalar.val
    next.val = start.val + bytes.length ∧
      ∀ i (inside : i < bytes.length), input.val[start.val + i]? = some bytes[i] ∧ bytes[i] ≠ 92#u8

theorem raw_scalar_emission (input : Slice U8) : RawScalarEmission input := by
  intro start next scalar spelling lead successful read notEscape
  have raw := scalar_at_raw_source successful read notEscape
  obtain ⟨rest, wire⟩ := raw.wire
  simp only [escapedBytes_of_literal _ raw.lower raw.not_quote raw.not_slash]
  refine ⟨raw.advance, ?_⟩
  intro i inside
  have found := congrArg (fun bytes : List U8 => bytes[i]?) wire
  simp only [List.getElem?_drop, List.getElem?_append_left inside, List.getElem?_eq_getElem inside] at found
  exact ⟨found, raw.no_escape _ (List.getElem_mem inside)⟩

private theorem lexer_output_byte {input : Slice U8} {position : Usize} {byte : U8}
    (read : lex.byte input position = ok (.Ok byte)) :
    position.val < input.length ∧ Slice.index_usize input position = ok byte := by
  have inside : position.val < input.length := by
    by_contra! outside
    have refused := lexerByteOutOfBounds input position outside
    cases Result.ok_injective (read.symm.trans refused)
  obtain ⟨found, computed, value⟩ := ok_value (Slice.index_usize_spec input position inside)
  have byteEq := core.result.Result.Ok.inj
    (Result.ok_injective (read.symm.trans (lexerByteInBounds input position inside)))
  exact ⟨inside, (value.trans byteEq.symm) ▸ computed⟩

/-- A complete scanned body yields the encoder's traversal over the spelling
of its decoded scalars. -/
theorem string_body_emission {input : Slice U8} {start ending : Usize}
    {scalars : List U32} {bytes : Nat} {spelling : Spelling}
    (body : StringBody input start ending scalars bytes spelling) :
    ∃ endQuote, ending - 1#usize = ok endQuote ∧ start.val ≤ endQuote.val ∧
      StringEmissionBody input (fun scalar => escapedBytes scalar.val) endQuote start
        (scalars.flatMap (fun scalar => escapedBytes scalar.val) ++ [34#u8]) := by
  induction body with
  | @close position ending quote advance =>
    have ⟨readable, _⟩ := lexer_output_byte quote
    have maximum : input.length ≤ Usize.max := input.length_ineq
    obtain ⟨next, computed, nextVal⟩ := ok_value
      (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
    have same := Result.ok_injective (advance.symm.trans computed)
    subst next
    obtain ⟨endQuote, subtracted, subVal⟩ := ok_value
      (Usize.sub_spec (x := ending) (y := 1#usize) (by scalar_tac))
    have eq : endQuote = position := UScalar.eq_of_val_eq (by scalar_tac)
    subst endQuote
    exact ⟨position, subtracted, Nat.le_refl _, .endQuote⟩
  | @scalar position lead next scalar scalarSpelling width ending scalars bytes spellingTail
      head unquoted read measured tail ih =>
    obtain ⟨endQuote, subtracted, tailWithin, rest⟩ := ih
    have checked := scalar_at_progress input position
    rw [read, WP.spec_ok] at checked
    obtain ⟨checked⟩ := checked
    have positive := checked.width_pos
    have consumed := checked.consumed
    have before : position.val < endQuote.val := by omega
    refine ⟨endQuote, subtracted, Nat.le_of_lt before, ?_⟩
    simp only [List.flatMap_cons, List.append_assoc]
    by_cases escaped : lead = 92#u8
    · subst lead
      have decoded := decode_scalar_of_scalar_at read
      exact .escaped before (lexer_output_byte head).2 decoded rest
    · have ⟨advanced, sourceBytes⟩ := raw_scalar_emission input _ _ _ _ _ read head escaped
      exact StringEmissionBody.prepend_raw advanced tailWithin sourceBytes rest

/-- The scanned scalar sequence fixes the canonical quoted payload. -/
theorem emit_scanned_string {input : Slice U8} {span : Span} {start : Usize}
    {scalars : List U32} {bytes : Nat} {spelling : Spelling}
    (opening : span.start + 1#usize = ok start)
    (body : StringBody input start span.end scalars bytes spelling) :
    Emits (encode.string input span)
      (34#u8 :: scalars.flatMap (fun scalar => escapedBytes scalar.val) ++ [34#u8]) := by
  obtain ⟨_, ending, _, derived⟩ := string_body_emission body
  exact canonical_string_emission input span opening ending derived

structure ScannedStringEmission (input : Slice U8) (span : Span) (start : Usize)
    (chars : List Char) (payload : List U8) : Prop where
  decoded : NameScalars input start chars
  emits : Emits (encode.string input span) payload
  rendered : payload.map (fun byte => UInt8.ofNat byte.val) =
    (renderString chars).flatMap String.utf8EncodeChar

/-- The translated output agrees with independent string rendering for the
same sequence of decoded Unicode scalars. -/
theorem emit_scanned_string_render {input : Slice U8} {span : Span} {start : Usize}
    {scalars : List U32} {bytes : Nat} {spelling : Spelling}
    (opening : span.start + 1#usize = ok start)
    (body : StringBody input start span.end scalars bytes spelling) :
    ∃ chars payload, ScannedStringEmission input span start chars payload := by
  obtain ⟨chars, decoded, equal, _⟩ := body.name_scalars
  have octets := congrArg (List.flatMap escapedBytes) equal
  simp only [List.flatMap_map] at octets
  exact ⟨chars, _, {
    decoded := decoded
    emits := emit_scanned_string opening body
    rendered := by rw [← octets]; exact escapedBytes_agrees chars
  }⟩

end JsonProtoSpec.Runtime
