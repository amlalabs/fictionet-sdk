module

public import JsonProofs.Lemmas.GeneralNumberReadiness
public import JsonProofs.Lemmas.IndexedMeaning
import all JsonProofs.Lemmas.GeneralNumberReadiness
import all JsonProofs.Lemmas.CanonicalNumberGrammar
import all JsonProofs.Lemmas.NumberReadiness

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem skip_general_nonspace (input : Slice U8) (position : Usize)
    (nonspace : ¬ WhitespaceAt input position.val) :
    parse.skip input position .Alternate = ok (.Ok position) := by
  obtain ⟨outcome, skipped, evidence⟩ := ok_value (skip_spec input position .Alternate)
  cases outcome with
  | Err _ => cases evidence.2.1
  | Ok ending =>
    have same : ending = position := by
      apply UScalar.eq_of_val_eq
      have atStart := evidence.2.2.1 position.val (Nat.le_refl _)
      have startsBefore := evidence.1
      by_contra different
      exact nonspace (atStart (by omega))
    exact same ▸ skipped

private theorem general_number_head (input : Slice U8) (position : Usize) (lexeme : List Char)
    (tail : List U8) (wire : input.val.drop position.val = charOctets lexeme ++ tail)
    (read : generalNumber lexeme = some value) :
    ∃ byte, input.val[position.val]? = some byte ∧ (byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57) := by
  obtain ⟨negative, whole, fraction, expText, _, shape, live, decimal, _⟩ := general_number_syntax read
  cases whole with
  | nil => contradiction
  | cons first rest =>
    rw [shape] at wire
    cases negative
    · exact ⟨Runtime.octet first.toNat, source_drop_head wire, .inr (decimal_octet_bounds (decimal first (by simp)))⟩
    · exact ⟨45#u8, source_drop_head wire, .inl rfl⟩

private theorem parse_general_number_node {input : Slice U8} {start depth : Usize}
    {limits : fictionet_proto_json.Limits} {number : lex.Number} {byte : U8}
    (first : input.val[start.val]? = some byte)
    (numeric : byte = 45#u8 ∨ 48 ≤ byte.val ∧ byte.val ≤ 57)
    (scanned : lex.scan_number input start = ok (.Ok number)) :
    parse.value input start depth limits .Alternate = ok (.Ok
      {Node.EMPTY with kind := .Number, span := ⟨start, number.end⟩}) := by
  obtain ⟨actual, led, eq⟩ := ok_value (parser_byte_spec input start)
  have same : actual = byte := by simpa [first] using eq
  rw [same] at led
  have token : parse.value_end input start .Number depth limits .Alternate = ok (.Ok number.end) := by
    simp [parse.value_end, scanned, lex.number_spelling, parse.check_spelling,
      core.result.Result.Insts.CoreOpsTry.branch]
  rw [parse.value, parse.value_parts, led, bind_ok]
  rcases numeric with rfl | bounds
  · split
    all_goals first | contradiction | simp [token, core.result.Result.Insts.CoreOpsTry.branch]
  · split
    all_goals first
      | exact False.elim ((by decide : ¬ _) bounds)
      | simp [UScalar.le_equiv, bounds.1, bounds.2, token, core.result.Result.Insts.CoreOpsTry.branch]

/-- A general JSON number occupying the full input, including alternate
spellings, reaches the public decoder with the exact decimal and one index row. -/
theorem decode_general_number_root {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits}
    (inputRoom : input.length ≤ limits.input_bytes_max.val) (nodeRoom : 0 < capacity.val)
    (wire : input.val = charOctets lexeme) (read : generalNumber lexeme = some value) :
    ∃ document : fictionet_proto_json.Document capacity,
      decode capacity input limits = ok (.Ok document) ∧
      document.index.len.val = 1 ∧ IndexedValue input document.index 0#usize (.number value) := by
  have source : input.val.drop (0#usize).val = charOctets lexeme ++ [] := by simpa using wire
  obtain ⟨byte, first, numeric⟩ := general_number_head input 0#usize lexeme [] source read
  have checked := scan_general_number_ready input 0#usize lexeme [] read source (by simp) (by simp) (by simp) (by simp)
  obtain ⟨result, scanned, number, rfl, ending, _⟩ := ok_value checked
  let node : Node := {Node.EMPTY with kind := .Number, span := ⟨0#usize, number.end⟩}
  have parsed : parse.value input 0#usize 0#usize limits .Alternate = ok (.Ok node) :=
    parse_general_number_node first numeric scanned
  have position : node.span.end = Slice.len input := by
    apply UScalar.eq_of_val_eq
    simp [node, ending, wire, charOctets]
  have leading : parse.skip input 0#usize .Alternate = ok (.Ok 0#usize) := by
    apply skip_general_nonspace
    rintro ⟨actual, found, space⟩
    have same := Option.some.inj (first.symm.trans found)
    subst actual
    rcases numeric with rfl | bounds
    · contradiction
    · unfold jsonWhitespace at space
      split at space
      all_goals contradiction
  have trailing : parse.skip input (Slice.len input) .Alternate = ok (.Ok (Slice.len input)) := by
    apply skip_general_nonspace
    rintro ⟨byte, found, _⟩
    have beyond : input.val.length ≤ (Slice.len input).val := by simp
    rw [List.getElem?_eq_none beyond] at found
    contradiction
  have meaning : ScalarMeaning input node (.number value) := by
    refine .number rfl ?_
    change generalNumber (numberSpanChars input (0#usize).val number.end.val) = some value
    rw [number_span_read read source ending]
    exact read
  exact decode_scalar_root inputRoom nodeRoom leading parsed (position.symm ▸ trailing) meaning

end JsonProtoSpec.Runtime
