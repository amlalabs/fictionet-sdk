module

public import JsonProofs.Lemmas.StringRefinement
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical
import all JsonProofs.Lemmas.Interface

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A printable ASCII scalar that appears literally in a string body. -/
def LiteralAscii (c : Char) : Prop :=
  32 ≤ c.toNat ∧ c.toNat ≤ 127 ∧ c ≠ '"' ∧ c ≠ '\\'

theorem ascii_byte {c : Char}
    (wire : (input.val.drop pos.val).map (·.val) = c.toNat :: tail) :
    ∃ byte, lex.byte input pos = ok (.Ok byte) ∧ byte.val = c.toNat := by
  have head := congrArg List.head? wire
  simp only [List.head?_map, List.head?_drop, List.head?_cons] at head
  cases read : input.val[pos.val]? with
  | none => simp [read] at head
  | some byte =>
    have inside : pos.val < input.length := by
      by_contra! outside
      rw [List.getElem?_eq_none outside] at read
      contradiction
    have sameByte : input.val[pos.val] = byte := by simpa [List.getElem?_eq_getElem inside] using read
    exact ⟨byte, sameByte ▸ lexerByteInBounds input pos inside, by simpa [read] using head⟩

theorem ascii_one (read : lex.byte input pos = ok (.Ok byte)) :
    ∃ next, pos + 1#usize = ok next ∧ next.val = pos.val + 1 := by
  have inside : pos.val < input.length := by
    by_contra! outside
    rw [lexerByteOutOfBounds input pos outside] at read
    cases ok_injective read
  exact next_position_of_lt input pos inside

theorem ascii_scalar (literal : LiteralAscii c) (same : byte.val = c.toNat)
    (read : lex.byte input pos = ok (.Ok byte)) (advance : pos + 1#usize = ok next) :
    lex.scalar_at input pos =
      ok (.Ok (next, core.convert.num.FromU32U8.from byte, .Canonical)) := by
  obtain ⟨lower, upper, quote, slash⟩ := literal
  have differentQuote : byte ≠ 34#u8 := by
    intro equality
    apply quote
    apply Char.toNat_inj.mp
    rw [← same, equality]
    rfl
  have differentSlash : byte ≠ 92#u8 := by
    intro equality
    apply slash
    apply Char.toNat_inj.mp
    rw [← same, equality]
    rfl
  exact scalar_at_plain_ascii input pos next byte read ⟨same ▸ lower, same ▸ upper, differentQuote, differentSlash⟩ advance

private structure AsciiBodyTranslated (input : Slice U8) (pos : Usize) (chars : List Char) where
  ending : Usize
  codes : List U32
  body : StringBody input pos ending codes chars.length .Canonical
  codes_eq : codes.map (·.val) = chars.map Char.toNat
  end_val : ending.val = pos.val + chars.length + 1

private theorem ascii_body (plain : ∀ c ∈ chars, LiteralAscii c)
    (wire : (input.val.drop pos.val).map (·.val) = (chars ++ ['"']).map Char.toNat ++ rest) :
    Nonempty (AsciiBodyTranslated input pos chars) := by
  induction chars generalizing pos with
  | nil =>
    obtain ⟨byte, read, value⟩ := ascii_byte (c := '"') wire
    have quote : byte = 34#u8 := UScalar.eq_of_val_eq value
    obtain ⟨ending, next, endVal⟩ := ascii_one read
    exact
      ⟨{ ending := ending
         codes := []
         body := .close (quote ▸ read) next
         codes_eq := rfl
         end_val := by simpa using endVal }⟩
  | cons c chars ih =>
    obtain ⟨byte, read, same⟩ := ascii_byte (c := c) wire
    obtain ⟨next, advance, nextVal⟩ := ascii_one read
    have restWire : (input.val.drop next.val).map (·.val) = (chars ++ ['"']).map Char.toNat ++ rest := by
      have tail := congrArg List.tail wire
      simpa only [← List.map_tail, List.tail_drop, List.cons_append, List.map_cons,
        List.tail_cons, nextVal] using tail
    have literal := plain c (by simp)
    obtain ⟨tail⟩ := ih (fun ch member => plain ch (List.mem_cons_of_mem _ member)) restWire
    let code := core.convert.num.FromU32U8.from byte
    have codeVal : code.val = c.toNat := (core.convert.num.FromU32U8.from_val_eq byte).trans same
    have width : lex.utf8_width code = ok 1#usize :=
      lexer_utf8_width_ascii code (codeVal.symm ▸ literal.2.1)
    have unquoted : byte ≠ 34#u8 := by
      intro h
      apply literal.2.2.1
      apply Char.toNat_inj.mp
      rw [← same, h]
      rfl
    have sized : (1#usize).val + chars.length = (c :: chars).length := by
      simp
      omega
    have piece := StringBody.scalar read unquoted (ascii_scalar literal same read advance)
      width tail.body
    rw [sized] at piece
    exact
      ⟨{ ending := tail.ending
         codes := code :: tail.codes
         body := piece
         codes_eq := by simp [codeVal, tail.codes_eq]
         end_val := by have := tail.end_val; simp at *; omega }⟩

private theorem ascii_quoted (plain : ∀ c ∈ chars, LiteralAscii c)
    (fuel : chars.length < n) :
    quoted canonical n (chars ++ '"' :: rest) = some (chars, rest) := by
  induction chars generalizing n with
  | nil => cases n <;> simp_all [quoted]
  | cons c chars ih =>
    obtain ⟨control, _, quote, slash⟩ := plain c (by simp)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have suffix := ih (fun ch member => plain ch (List.mem_cons_of_mem _ member))
      (n := n) (by simp at fuel; omega)
    rw [List.cons_append, quoted]
    split
    all_goals first
      | exact quote
      | exact fun _ same _ => slash same
      | exact fun _ _ same _ => slash same
      | omega
      | simp [suffix]

structure LiteralAsciiStringOk (canonical : Bool) (input : Slice U8) (start : Usize)
    (limits : fictionet_proto_json.Limits) (chars : List Char) where
  ending : Usize
  parsed : parse.string input start limits (if canonical then .Canonical else .Alternate) =
    ok (.Ok ending)
  endVal : ending.val = start.val + chars.length + 2
  first : Usize
  advance : start + 1#usize = ok first
  names : NameScalars input first chars
  tokenized : (if canonical then canonicalTokens else generalTokens) ('"' :: chars ++ ['"']) =
    some [.string chars]

/-- Both translated parser modes consume the literal ASCII prefix whose
independent tokenization is the same string. -/
theorem parse_literal_ascii_string (canonical : Bool)
    (plain : ∀ c ∈ chars, LiteralAscii c)
    (wire : (input.val.drop start.val).map (·.val) = ('"' :: chars ++ ['"']).map Char.toNat ++ rest)
    (room : chars.length ≤ limits.string_bytes_max.val) :
    Nonempty (LiteralAsciiStringOk canonical input start limits chars) := by
  obtain ⟨byte, read, value⟩ := ascii_byte (c := '"') wire
  have quote : byte = 34#u8 := UScalar.eq_of_val_eq value
  obtain ⟨first, advance, firstVal⟩ := ascii_one read
  have bodyWire : (input.val.drop first.val).map (·.val) = (chars ++ ['"']).map Char.toNat ++ rest := by
    have tail := congrArg List.tail wire
    simpa only [← List.map_tail, List.tail_drop, List.map_cons, List.cons_append,
      List.tail_cons, firstVal] using tail
  obtain ⟨translated⟩ := ascii_body plain bodyWire
  have fits : QuotedBody input start translated.ending limits.string_bytes_max .Canonical :=
    { first := first
      scalars := translated.codes
      size := chars.length
      opening := quote ▸ read
      advance := advance
      body := translated.body
      fits := room }
  have tokenized : quoted canonical (chars ++ ['"']).length (chars ++ ['"']) =
      some (chars, []) := ascii_quoted (rest := []) plain (by simp)
  simp only [List.length_append, List.length_singleton] at tokenized
  have endVal := translated.end_val
  obtain ⟨decoded, names, agreement, _⟩ := translated.body.name_scalars
  have same : decoded = chars := (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
    (agreement.trans translated.codes_eq)
  exact ⟨{
    ending := translated.ending
    parsed := by
      cases canonical
      · exact (parse_general_string_iff ..).mpr ⟨.Canonical, ⟨fits⟩⟩
      · exact (parse_canonical_string_iff ..).mpr ⟨fits⟩
    endVal := by omega
    first := first
    advance := advance
    names := same ▸ names
    tokenized := by
      cases canonical
      · change lexWithFuel (·.dropWhile whitespace)
          (readToken (fun suffix => quoted false suffix.length suffix) generalNumber) _ _ = _
        simp [lexWithFuel, whitespace, readToken, tokenized]
      · change lexWithFuel id
          (readToken (fun suffix => quoted true suffix.length suffix) canonicalNumber) _ _ = _
        simp [lexWithFuel, readToken, tokenized]
  }⟩

end JsonProtoSpec
