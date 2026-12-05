module

public import JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.NumberReadiness

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The complete canonical zero lexeme is accepted as zero. The remaining
source may be empty or start with a JSON delimiter or whitespace. -/
theorem scan_canonical_zero_ready (source : Slice U8) (start : Usize) (tail : List U8)
    (suffix : source.val.drop start.val = 48#u8 :: tail)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_number source start) (fun result =>
      ∃ number, result = .Ok number ∧ number.end.val = start.val + 1 ∧
        number.magnitude = .Zero ∧ number.exponent.val = 0 ∧ number.spelling = .Canonical) := by
  have startRead := source_drop_head suffix
  obtain ⟨inside, byteValue⟩ := List.getElem?_eq_some_iff.mp startRead
  have afterStart : source.val.drop (start.val + 1) = tail := by
    simpa only [List.drop_drop, List.drop_one, List.tail_cons] using congrArg (List.drop 1) suffix
  have nextRead : source.val[start.val + 1]? = tail.head? := by
    rw [← List.head?_drop, afterStart]
  have integer : integerDigits source start.val = [48#u8] := by
    simp only [integerDigits, startRead, ↓reduceIte]
  have fraction : fractionDigits source (start.val + 1) = some [] := by
    simp only [fractionDigits, nextRead, noPoint, ↓reduceIte]
  have mantissaSpec : WP.spec (lex.scan_mantissa source start) (fun result =>
      ∃ mantissa, result = .Ok mantissa ∧ mantissa.first = core.num.Usize.MAX ∧
        mantissa.end.val = start.val + 1 ∧ mantissa.end.val ≤ source.length) := by
    apply WP.spec_mono (scan_mantissa_spec source start)
    intro result checked
    cases result with
    | Err error =>
      have bad := checked.2
      rw [integer, show [48#u8].length = 1 from rfl, fraction] at bad
      simp at bad
    | Ok mantissa =>
      obtain ⟨digits, _, read, _, ending, bounded, offsets⟩ := checked
      rw [integer, show [48#u8].length = 1 from rfl, fraction] at read
      cases Option.some.inj read
      rw [integer] at ending offsets
      have first : mantissa.first = core.num.Usize.MAX := by
        apply UScalar.eq_of_val_eq
        simpa [nonzeroPositions, core.num.Usize.MAX] using offsets.1
      exact ⟨mantissa, rfl, first, by simpa using ending, bounded⟩
  unfold lex.scan_number
  rw [lexerByteInBounds source start inside, byteValue]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
  apply WP.spec_bind (Pₘ := fun sign => sign = lex.Sign.Positive)
  · change WP.spec (ok lex.Sign.Positive) _
    simp only [WP.spec_ok]
  intro sign state
  subst sign
  simp only [bind_ok]
  have noOffset : start + 0#usize = ok start := by
    have spec := Usize.add_spec (x := start) (y := 0#usize) (by scalar_tac)
    obtain ⟨next, read, value⟩ := Runtime.ok_value spec
    have eq : next = start := UScalar.eq_of_val_eq (by simpa using value)
    exact eq ▸ read
  rw [show core.convert.num.FromUsizeBool.from false = 0#usize from rfl, noOffset]
  simp only [bind_ok]
  apply WP.spec_bind mantissaSpec
  rintro result ⟨mantissa, resultEq, sentinel, ending, bounded⟩
  rw [resultEq]
  simp only [bind_ok]
  have exponent := scan_omitted_exponent_ready source mantissa.end bounded
    (by simpa only [ending, nextRead] using noLower) (by simpa only [ending, nextRead] using noUpper)
  rw [exponent]
  simp only [bind_ok, sentinel, ↓reduceIte]
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro next advance
  have equal : mantissa.end = next := UScalar.eq_of_val_eq (ending.trans advance.symm)
  rw [ite_eq_left equal, WP.spec_ok]
  exact ⟨_, rfl, ending, rfl, rfl, rfl⟩

end JsonProtoSpec
