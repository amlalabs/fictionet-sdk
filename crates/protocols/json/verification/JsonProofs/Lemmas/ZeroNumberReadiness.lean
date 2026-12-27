module

public import JsonProofs.Lemmas.NumberReadiness
import all JsonProofs.Lemmas.NumberReadiness

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

structure CanonicalZeroReady (start : Usize) (number : lex.Number) : Prop where
  end_eq : number.end.val = start.val + 1
  magnitude : number.magnitude = .Zero
  exponent : number.exponent.val = 0
  canonical : number.spelling = .Canonical

private structure ZeroMantissaReady (source : Slice U8) (start : Usize) (mantissa : lex.Mantissa) : Prop where
  first_eq : mantissa.first = core.num.Usize.MAX
  end_eq : mantissa.end.val = start.val + 1
  within : mantissa.end.val ≤ source.length

/-- The complete canonical zero lexeme is accepted as zero. The remaining
source may be empty or start with a JSON delimiter or whitespace. -/
theorem scan_canonical_zero_ready (source : Slice U8) (start : Usize) (tail : List U8)
    (suffix : source.val.drop start.val = 48#u8 :: tail)
    (noPoint : tail.head? ≠ some 46#u8) (noLower : tail.head? ≠ some 101#u8)
    (noUpper : tail.head? ≠ some 69#u8) :
    WP.spec (lex.scan_number source start) (fun result =>
      ∃ number, result = .Ok number ∧ CanonicalZeroReady start number) := by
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
      ∃ mantissa, result = .Ok mantissa ∧ ZeroMantissaReady source start mantissa) := by
    apply WP.spec_mono (scan_mantissa_spec source start)
    intro result checked
    cases result with
    | Err error =>
      have bad := checked.2
      rw [integer, show [48#u8].length = 1 from rfl, fraction] at bad
      simp at bad
    | Ok mantissa =>
      have read := checked.fractionRead
      have ending := checked.endEq
      have bounded := checked.within
      have offsets := checked.offsets
      rw [integer, show [48#u8].length = 1 from rfl, fraction] at read
      have emptyFrac : scannedFraction source start = [] := (Option.some.inj read).symm
      rw [integer, emptyFrac] at ending offsets
      have first : mantissa.first = core.num.Usize.MAX := by
        apply UScalar.eq_of_val_eq
        simpa [nonzeroPositions, core.num.Usize.MAX] using offsets.1
      exact ⟨mantissa, rfl, { first_eq := first, end_eq := by simpa using ending, within := bounded }⟩
  have noOffset : start + core.convert.num.FromUsizeBool.from false = ok start := by
    have spec := Usize.add_spec (x := start) (y := 0#usize) (by scalar_tac)
    obtain ⟨next, read, value⟩ := Runtime.ok_value spec
    have eq : next = start := UScalar.eq_of_val_eq (by simpa using value)
    exact eq ▸ read
  have firstRead : lex.byte source start = ok (.Ok 48#u8) := by
    rw [lexerByteInBounds source start inside, byteValue]
  rw [scan_number_at_byte source start start 48#u8 false firstRead (by decide) noOffset]
  apply WP.spec_bind mantissaSpec
  rintro result ⟨mantissa, resultEq, zm⟩
  rw [resultEq]
  dsimp only
  have exponent := scan_omitted_exponent_ready source mantissa.end zm.within
    (by simpa only [zm.end_eq, nextRead] using noLower) (by simpa only [zm.end_eq, nextRead] using noUpper)
  rw [exponent]
  simp only [bind_ok, zm.first_eq, ↓reduceIte]
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro next advance
  have equal : mantissa.end = next := UScalar.eq_of_val_eq (zm.end_eq.trans advance.symm)
  rw [ite_eq_left equal, WP.spec_ok]
  exact ⟨_, rfl, { end_eq := zm.end_eq, magnitude := rfl, exponent := rfl, canonical := rfl }⟩

end JsonProtoSpec
