module

public import JsonProofs.Lemmas.StringAscii
import all JsonProofs.Lemmas.StringAscii
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The profile's two-character escapes. The solidus escape is alternate
spelling. The other escapes follow the independent lexer's table. -/
def ShortEscapeMeaning (wire scalar : Char) (spelling : Spelling) : Prop :=
  (spelling = .Canonical ∧ shortEscape wire = some scalar) ∨
    (spelling = .Alternate ∧ wire = '/' ∧ scalar = '/')

theorem ShortEscapeMeaning.not_unicode (meaning : ShortEscapeMeaning wire scalar spelling) :
    wire ≠ 'u' := by
  intro same
  subst wire
  rcases meaning with ⟨_, never⟩ | ⟨_, never, _⟩ <;> contradiction

theorem ShortEscapeMeaning.scalar_ascii (meaning : ShortEscapeMeaning wire scalar spelling) :
    scalar.toNat ≤ 127 := by
  rcases meaning with ⟨_, decoded⟩ | ⟨_, _, rfl⟩
  · unfold shortEscape at decoded
    split at decoded <;> first
      | contradiction
      | simp only [Option.some.injEq] at decoded
        subst scalar
        decide
  · decide

private theorem short_escape_at
    (meaning : ShortEscapeMeaning wire scalar spelling)
    (read : lex.byte input start = ok (.Ok byte))
    (same : byte.val = wire.toNat) (advance : start + 1#usize = ok ending) :
    ∃ code, lex.escape_at input start = ok (.Ok (ending, code, spelling)) ∧
      code.val = scalar.toNat := by
  rcases meaning with ⟨rfl, decoded⟩ | ⟨rfl, rfl, rfl⟩
  · unfold shortEscape at decoded
    split at decoded
    all_goals first
      | contradiction
      | simp only [Option.some.injEq] at decoded
        subst scalar
        first
        | replace same : byte = 34#u8 := UScalar.eq_of_val_eq same
          let code := 34#u32
        | replace same : byte = 92#u8 := UScalar.eq_of_val_eq same
          let code := 92#u32
        | replace same : byte = 98#u8 := UScalar.eq_of_val_eq same
          let code := 8#u32
        | replace same : byte = 116#u8 := UScalar.eq_of_val_eq same
          let code := 9#u32
        | replace same : byte = 110#u8 := UScalar.eq_of_val_eq same
          let code := 10#u32
        | replace same : byte = 102#u8 := UScalar.eq_of_val_eq same
          let code := 12#u32
        | replace same : byte = 114#u8 := UScalar.eq_of_val_eq same
          let code := 13#u32
        subst byte
        refine ⟨code, ?_, rfl⟩
        · simp only [lex.escape_at, read, advance, bind_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          split <;> first | contradiction | rfl
  · have byteIs : byte = 47#u8 := UScalar.eq_of_val_eq same
    subst byte
    refine ⟨47#u32, ?_, rfl⟩
    simp only [lex.escape_at, read, advance, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    split <;> first | contradiction | rfl

/-- Both source characters are read at consecutive positions. The scanner
returns the independent scalar and spelling for any short escape. -/
theorem scalar_at_short_escape
    (meaning : ShortEscapeMeaning wire scalar spelling)
    (slash : lex.byte input start = ok (.Ok 92#u8))
    (advance : start + 1#usize = ok second)
    (read : lex.byte input second = ok (.Ok byte))
    (same : byte.val = wire.toNat)
    (finish : second + 1#usize = ok ending) :
    ∃ code, lex.scalar_at input start = ok (.Ok (ending, code, spelling)) ∧
      code.val = scalar.toNat := by
  obtain ⟨code, evaluated, agrees⟩ := short_escape_at meaning read same finish
  refine ⟨code, ?_, agrees⟩
  simp only [lex.scalar_at, slash, advance, evaluated, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  split <;> first | contradiction | rfl

private theorem quoted_short_escape
    (meaning : ShortEscapeMeaning wire scalar spelling)
    (allowed : canonical = true → spelling = .Canonical)
    (suffix : quoted canonical fuel text = some (chars, rest)) :
    quoted canonical (fuel + 1) ('\\' :: wire :: text) = some (scalar :: chars, rest) := by
  have notUnicode := meaning.not_unicode
  have decoded : (if !canonical && wire = '/' then some '/' else shortEscape wire) =
      some scalar := by
    rcases meaning with ⟨rfl, result⟩ | ⟨rfl, rfl, rfl⟩
    · have notSlash : wire ≠ '/' := by
        intro same
        subst wire
        contradiction
      simp [notSlash, result]
    · cases canonical
      · rfl
      · cases allowed rfl
  rw [quoted]
  all_goals first
    | exact notUnicode
    | by_cases solidus : (!canonical && decide (wire = '/')) = true
      · have same : '/' = scalar := Option.some.inj (by simpa only [solidus, ↓reduceIte] using decoded)
        subst scalar
        simp [solidus, suffix]
      · have result : shortEscape wire = some scalar := by
          exact (ite_eq_right solidus).symm.trans decoded
        simp [solidus, result, suffix]

/-- The independent tokenizer decodes the same short escape in either mode
that allows its spelling. -/
theorem short_escape_tokens (canonical : Bool)
    (meaning : ShortEscapeMeaning wire scalar spelling)
    (allowed : canonical = true → spelling = .Canonical) :
    (if canonical then canonicalTokens else generalTokens) ['"', '\\', wire, '"'] =
      some [.string [scalar]] := by
  have tokenized : quoted canonical 3 ['\\', wire, '"'] = some ([scalar], []) :=
    quoted_short_escape meaning allowed (suffix := by simp [quoted])
  cases canonical
  · change lexWithFuel (·.dropWhile whitespace)
      (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
    simp [lexWithFuel, whitespace, readToken, tokenized]
  · change lexWithFuel id
      (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
    simp [lexWithFuel, readToken, tokenized]

/-- The source and decoded character sequences for an arbitrary combination
of literal ASCII and short escapes. -/
inductive AsciiStringBody : List Char → List Char → Spelling → Prop where
  | empty : AsciiStringBody [] [] .Canonical
  | literal (plain : LiteralAscii c) (tail : AsciiStringBody wire chars spelling) :
      AsciiStringBody (c :: wire) (c :: chars) spelling
  | escape (meaning : ShortEscapeMeaning raw scalar current)
      (tail : AsciiStringBody wire chars spelling) :
      AsciiStringBody ('\\' :: raw :: wire) (scalar :: chars) (combineSpelling current spelling)

private theorem ascii_next {c : Char}
    (wire : (input.val.drop start.val).map (·.val) = c.toNat :: tail) :
    ∃ byte next, lex.byte input start = ok (.Ok byte) ∧ byte.val = c.toNat ∧
      start + 1#usize = ok next ∧ next.val = start.val + 1 ∧
      (input.val.drop next.val).map (·.val) = tail := by
  obtain ⟨byte, read, value⟩ := ascii_byte wire
  obtain ⟨next, advance, position⟩ := ascii_one read
  refine ⟨byte, next, read, value, advance, position, ?_⟩
  have remainder := congrArg List.tail wire
  simpa only [← List.map_tail, List.tail_drop, List.tail_cons, position] using remainder

private theorem width_one (code : U32) (ascii : code.val ≤ 127) :
    lex.utf8_width code = ok 1#usize := by
  simp [lex.utf8_width, UScalar.le_equiv, ascii]

private theorem AsciiStringBody.translated
    (body : AsciiStringBody wire chars spelling)
    (matchesWire : (input.val.drop start.val).map (·.val) =
      (wire ++ ['"']).map Char.toNat ++ rest) :
    ∃ ending codes, StringBody input start ending codes chars.length spelling ∧
      codes.map (·.val) = chars.map Char.toNat ∧ ending.val = start.val + wire.length + 1 := by
  induction body generalizing start with
  | empty =>
    obtain ⟨byte, ending, read, value, advance, endVal, _⟩ := ascii_next (c := '"') matchesWire
    have quote : byte = 34#u8 := UScalar.eq_of_val_eq value
    exact ⟨ending, [], .close (quote ▸ read) advance, rfl, by simpa using endVal⟩
  | @literal c wire chars spelling plain _ ih =>
    obtain ⟨byte, next, read, same, advance, nextVal, remainder⟩ :=
      ascii_next (c := c) matchesWire
    obtain ⟨ending, codes, body, agrees, endVal⟩ := ih remainder
    let code := core.convert.num.FromU32U8.from byte
    have codeVal : code.val = c.toNat := (core.convert.num.FromU32U8.from_val_eq byte).trans same
    have unquoted : byte ≠ 34#u8 := by
      intro h
      apply plain.2.2.1
      apply Char.toNat_inj.mp
      rw [← same, h]
      rfl
    have piece := StringBody.scalar read unquoted (ascii_scalar plain same read advance)
      (width_one code (codeVal.symm ▸ plain.2.1)) body
    have combined : combineSpelling .Canonical spelling = spelling := by cases spelling <;> rfl
    rw [combined] at piece
    have size : (1#usize).val + chars.length = (c :: chars).length := by simp; omega
    rw [size] at piece
    exact ⟨ending, code :: codes, piece, by simp [codeVal, agrees], by simp; omega⟩
  | @escape raw scalar current wire chars spelling meaning _ ih =>
    obtain ⟨slash, second, readSlash, slashValue, advance, secondVal, afterSlash⟩ :=
      ascii_next (c := '\\') matchesWire
    have slashEq : slash = 92#u8 := UScalar.eq_of_val_eq slashValue
    subst slash
    obtain ⟨byte, next, read, same, finish, nextVal, remainder⟩ := ascii_next (c := raw) afterSlash
    obtain ⟨ending, codes, body, agrees, endVal⟩ := ih remainder
    obtain ⟨code, eval, codeVal⟩ := scalar_at_short_escape meaning readSlash advance read same finish
    have piece := StringBody.scalar readSlash (by decide) eval
      (width_one code (codeVal.symm ▸ meaning.scalar_ascii)) body
    have size : (1#usize).val + chars.length = (scalar :: chars).length := by simp; omega
    rw [size] at piece
    exact ⟨ending, code :: codes, piece, by simp [codeVal, agrees], by simp; omega⟩

private theorem AsciiStringBody.tokenized
    (body : AsciiStringBody wire chars spelling)
    (allowed : canonical = true → spelling = .Canonical) (fuel : wire.length < n) :
    quoted canonical n (wire ++ '"' :: rest) = some (chars, rest) := by
  induction body generalizing n with
  | empty => cases n <;> simp_all [quoted]
  | @literal c wire chars spelling plain _ ih =>
    obtain ⟨control, _, quote, slash⟩ := plain
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have suffix := ih allowed (n := n) (by simp at fuel; omega)
    rw [List.cons_append, quoted]
    split
    all_goals first
      | exact quote
      | exact fun _ same _ => slash same
      | exact fun _ _ same _ => slash same
      | omega
      | simp [suffix]
  | @escape raw scalar current wire chars spelling meaning _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have allowedBoth (isCanonical : canonical = true) :
        current = .Canonical ∧ spelling = .Canonical := by
      have combined := allowed isCanonical
      cases current <;> cases spelling <;> simp_all [combineSpelling]
    exact quoted_short_escape meaning (fun h => (allowedBoth h).1)
      (ih (fun h => (allowedBoth h).2) (by simp at fuel; omega))

/-- The translated parser and independent lexer agree for arbitrary
mixtures of ASCII literals and short escapes, including the closing offset,
the decoded characters and the decoded-byte limit. -/
theorem parse_ascii_string_with_escapes (canonical : Bool)
    (body : AsciiStringBody wire chars spelling)
    (allowed : canonical = true → spelling = .Canonical)
    (matchesWire : (input.val.drop start.val).map (·.val) = ('"' :: wire ++ ['"']).map Char.toNat ++ rest)
    (room : chars.length ≤ limits.string_bytes_max.val) :
    ∃ ending, parse.string input start limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok ending) ∧ ending.val = start.val + wire.length + 2 ∧
      (∃ first, start + 1#usize = ok first ∧ NameScalars input first chars) ∧
      (if canonical then canonicalTokens else generalTokens) ('"' :: wire ++ ['"']) =
        some [.string chars] := by
  obtain ⟨byte, first, read, value, advance, firstVal, bodyWire⟩ := ascii_next (c := '"') matchesWire
  have quote : byte = 34#u8 := UScalar.eq_of_val_eq value
  obtain ⟨ending, codes, translated, codeAgreement, endVal⟩ := body.translated bodyWire
  have fits : QuotedBody input start ending limits.string_bytes_max spelling :=
    ⟨first, codes, chars.length, quote ▸ read, advance, translated, room⟩
  have tokenized : quoted canonical (wire.length + 1) (wire ++ ['"']) =
      some (chars, []) := body.tokenized allowed (by omega)
  refine ⟨ending, ?_, by omega, ?_, ?_⟩
  · cases canonical
    · exact (parse_general_string_iff ..).mpr ⟨spelling, fits⟩
    · exact (parse_canonical_string_iff ..).mpr (allowed rfl ▸ fits)
  · obtain ⟨decoded, names, agreement, _⟩ := translated.name_scalars
    have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
      (agreement.trans codeAgreement)
    exact ⟨first, advance, same ▸ names⟩
  · cases canonical
    · change lexWithFuel (·.dropWhile whitespace)
        (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
      simp [lexWithFuel, whitespace, readToken, tokenized]
    · change lexWithFuel id
        (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
      simp [lexWithFuel, readToken, tokenized]

/-- Within the ASCII and short-escape grammar, mode and decoded byte budget
exactly characterize translated parser success. -/
theorem parse_ascii_string_with_escapes_iff (canonical : Bool)
    (body : AsciiStringBody wire chars spelling)
    (matchesWire : (input.val.drop start.val).map (·.val) = ('"' :: wire ++ ['"']).map Char.toNat ++ rest) :
    (∃ ending, parse.string input start limits (if canonical then .Canonical else .Alternate) =
        ok (.Ok ending)) ↔
      (canonical = true → spelling = .Canonical) ∧ chars.length ≤ limits.string_bytes_max.val := by
  constructor
  · rintro ⟨ending, parsed⟩
    have quoted : ∃ (actual : Spelling), (canonical = true → actual = .Canonical) ∧
        QuotedBody input start ending limits.string_bytes_max actual := by
      cases canonical
      · obtain ⟨actual, quoted⟩ := (parse_general_string_iff ..).mp parsed
        exact ⟨actual, by simp, quoted⟩
      · exact ⟨.Canonical, fun _ => rfl, (parse_canonical_string_iff ..).mp parsed⟩
    obtain ⟨actual, allowed, found, _, bytes, _, advanced, scanned, budget⟩ := quoted
    obtain ⟨_, first, _, _, advance, _, bodyWire⟩ := ascii_next (c := '"') matchesWire
    have sameStart := ok_injective (advance.symm.trans advanced)
    subst found
    obtain ⟨_, _, translated, _, _⟩ := body.translated bodyWire
    obtain ⟨_, _, sameBytes, sameSpelling⟩ := translated.unique scanned
    exact ⟨fun h => sameSpelling.trans (allowed h), sameBytes.symm ▸ budget⟩
  · rintro ⟨allowed, budget⟩
    obtain ⟨ending, parsed, _, _, _⟩ :=
      parse_ascii_string_with_escapes canonical body allowed matchesWire budget
    exact ⟨ending, parsed⟩

end JsonProtoSpec
