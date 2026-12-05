module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.CanonicalNumberRender
public import JsonProofs.Lemmas.CanonicalScalarRoot
import all JsonProofs.Lemmas.CanonicalNumberRender
import all JsonProofs.Lemmas.CanonicalNumberSpan
import all JsonProofs.Lemmas.CanonicalScalarRoot
import all JsonProofs.Lemmas.EncoderUtf8
import all JsonProofs.Lemmas.StringChunks
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.InterfaceLexical
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem canonical_number_value_scan {input : Slice U8} {start depth ending : Usize}
    {limits : fictionet_proto_json.Limits}
    (read : parse.value_end input start .Number depth limits .Canonical = ok (.Ok ending)) :
    ∃ number, lex.scan_number input start = ok (.Ok number) ∧
      number.end = ending ∧ number.spelling = .Canonical := by
  obtain ⟨number, scanned, ends⟩ := number_value_scan read
  refine ⟨number, scanned, ends, ?_⟩
  have checked := read
  cases actual : number.spelling <;>
    simp [parse.value_end, scanned, lex.number_spelling, actual, parse.check_spelling,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at checked ⊢

theorem number_source_octets {input : Slice U8} {start ending : Nat}
    (ascii : ∀ c ∈ numberSpanChars input start ending, c.toNat < 128) :
    numberSpanOctets input start ending = stringSourceOctets (numberSpanChars input start ending) := by
  have chars : ∀ byte ∈ numberSpanOctets input start ending, byte.val ≤ 127 := by
    intro byte member
    have bounded := ascii _ (List.mem_map.mpr ⟨byte, member, rfl⟩)
    rw [byte_char_value] at bounded
    omega
  unfold numberSpanChars stringSourceOctets
  generalize numberSpanOctets input start ending = bytes at chars ⊢
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    have bounded := chars byte (by simp)
    have octetEq : octet byte.val = byte := by
      apply UScalar.eq_of_val_eq
      exact octet_value (by omega)
    have headBytes : utf8Bytes (Char.ofNat byte.val).toNat = [byte] := by
      simp [byte_char_value, utf8Bytes, bounded, octetEq]
    simp only [List.map_cons, List.flatMap_cons, headBytes, List.singleton_append]
    exact congrArg (byte :: ·) (ih (fun item member => chars item (by simp [member])))

/-- The exact source octets of a successfully parsed canonical number
form an independent canonical number lexeme with the same decimal. -/
theorem canonical_number_value_wire {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {node : Node} {decimal : Decimal}
    (parsed : parse.value input start depth limits .Canonical = ok (.Ok node))
    (kind : node.kind = .Number)
    (meaning : generalNumber (numberSpanChars input node.span.start.val node.span.end.val) = some decimal) :
    ∃ lexeme, canonicalNumber lexeme = some decimal ∧
      numberSpanOctets input node.span.start.val node.span.end.val = stringSourceOctets lexeme := by
  have sourceStart := congrArg (fun row : Node => row.span.start) (value_progress parsed).1
  have ending := value_end_read parsed
  rw [kind] at ending
  obtain ⟨number, scanned, exactEnd, spelling⟩ := canonical_number_value_scan ending
  let lexeme := numberSpanChars input node.span.start.val node.span.end.val
  have canonical : canonicalNumber lexeme = some decimal := by
    unfold lexeme
    rw [sourceStart, ← exactEnd] at meaning ⊢
    have general := scan_general_number_span scanned
    have valid := scan_canonical_number_span scanned spelling
    cases magnitude : number.magnitude <;> rw [magnitude] at general valid
    · have same := Option.some.inj (general.symm.trans meaning)
      exact same ▸ valid
    · obtain ⟨digits, run, actual⟩ := general
      obtain ⟨other, otherRun, valid⟩ := valid
      rw [significant_digits_unique run otherRun] at actual
      have same := Option.some.inj (actual.symm.trans meaning)
      exact same ▸ valid
  exact ⟨lexeme, canonical, number_source_octets (fun c member =>
    (canonical_number_char_properties canonical c member).1)⟩

end JsonProtoSpec.Runtime

namespace JsonProtoSpec

/-- Read the first token using the independent canonical interface lexer. -/
def readCanonicalToken (source : List Char) : Option (Token × List Char) :=
  canonicalToken source

/-- A canonical number lexeme ends before a comma or closing delimiter, or
at the end of the source. The next token's text is left intact. -/
theorem canonical_number_token_prefix {lexeme rest : List Char}
    (read : canonicalNumber lexeme = some decimal)
    (boundary : rest = [] ∨ rest.head? = some ',' ∨ rest.head? = some ']' ∨ rest.head? = some '}') :
    readCanonicalToken (lexeme ++ rest) = some (.number decimal, rest) := by
  have numberChars : ∀ c ∈ lexeme, numberChar c = true :=
    fun c member => (Runtime.canonical_number_char_properties read c member).2
  have stopped : rest.takeWhile numberChar = [] := by
    rcases boundary with rfl | comma | arrayEnd | objectEnd
    · rfl
    all_goals
      cases rest <;> simp_all
      subst_vars
      rfl
  have take : (lexeme ++ rest).takeWhile numberChar = lexeme := by
    rw [List.takeWhile_append_of_pos numberChars, stopped, List.append_nil]
  cases lexeme with
  | nil => simp [canonicalNumber, sign] at read
  | cons c tail =>
    have head := numberChars c (by simp)
    change canonicalToken (c :: (tail ++ rest)) = _
    rw [canonicalToken, readToken]
    · have taken : (c :: (tail ++ rest)).takeWhile numberChar = c :: tail := take
      simp [taken, read]
    case x_1 =>
      intro empty
      cases empty
    all_goals
      intro _ same
      rw [(List.cons.inj same).1] at head
      change false = true at head
      cases head

end JsonProtoSpec
