module

public import JoseDecodedIndex
public import JsonProtoSpec.NumberProgress

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json fictionet_proto_jose
open JsonProtoSpec JsonProtoSpec.Runtime

namespace JoseCodec

def negativeAt (source : Slice U8) (start : Nat) : Bool :=
  source.val[start]? == some 45#u8

def integerStart (source : Slice U8) (start : Nat) : Nat :=
  if negativeAt source start then start + 1 else start

def wireExponent (source : Slice U8) (start : Nat) : Option (Nat × Int) :=
  if source.val[start]? = some 101#u8 ∨ source.val[start]? = some 69#u8 then
    let sign := start + 1
    let digitsStart := exponentDigitStart source sign
    let digits := exponentDigits source digitsStart
    if digits.isEmpty then none else
      let magnitude := digits.foldl exactExponent 0
      some (digitsStart + digits.length, if negativeAt source sign then -magnitude else magnitude)
  else some (start, 0)

def scaledDecimal (coefficient scale : Int) : Rat :=
  if scale < 0 then (coefficient : Rat) / (10 : Rat) ^ (-scale).toNat
  else (coefficient : Rat) * (10 : Rat) ^ scale.toNat

/-- Interpret a NumericDate directly from the decimal spelling in the
source, yielding its exclusive end and its exact rational value. The
coefficient combines the integer and fractional digits. Its scale is the
exponent minus the fractional width, per RFC 8259 §6 and RFC 7519 §2. -/
def dateAt (source : Slice U8) (start : Nat) : Option (Nat × Rat) := do
  let integerOffset := integerStart source start
  let integer := integerDigits source integerOffset
  if integer.isEmpty then none else do
    let point := integerOffset + integer.length
    let fraction ← fractionDigits source point
    let mantissaEnd := point + (if fraction.isEmpty then 0 else fraction.length + 1)
    let (ending, exponent) ← wireExponent source mantissaEnd
    let magnitude := (integer ++ fraction).foldl exactExponent 0
    let coefficient := if negativeAt source start then -magnitude else magnitude
    some (ending, scaledDecimal coefficient (exponent - fraction.length))

private theorem exponent_ends {source : Slice U8} {start : Usize} {exponent : lex.Exp}
    (result : ExponentResult source start (.Ok exponent)) :
    ∃ value, wireExponent source start.val = some (exponent.end.val, value) := by
  unfold ExponentResult at result
  cases found : source.val[start.val]? with
  | none =>
    simp only [found] at result
    cases result
    exact ⟨0, by simp [wireExponent, found]⟩
  | some marker =>
    simp only [found] at result
    by_cases marked : marker = 101#u8 ∨ marker = 69#u8
    · rw [ite_eq_left marked] at result
      have wireMark : source.val[start.val]? = some 101#u8 ∨ source.val[start.val]? = some 69#u8 := by
        simpa [found] using marked
      obtain ⟨nonempty, ending, _, _, _⟩ := result
      simp only [wireExponent, ite_eq_left wireMark]
      simp only [List.isEmpty_eq_false_iff.mpr nonempty, Bool.false_eq_true, ↓reduceIte, ← ending]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right marked] at result
      cases result
      exact ⟨0, by simp [wireExponent, found, marked]⟩

private theorem finish_number_end {source : Slice U8} {integer : Usize} {mantissa : lex.Mantissa}
    {exponent : lex.Exp} {sign : lex.Sign} {number : lex.Number}
    (accepted : lex.finish_nonzero source integer mantissa exponent sign = ok (.Ok number)) :
    number.end = exponent.end := by
  unfold lex.finish_nonzero at accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨range, _, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases range with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
    split at accepted <;>
      exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm

private theorem scan_number_parts {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    ∃ integer mantissa exponent,
      integer.val = integerStart source start.val ∧
      lex.scan_mantissa source integer = ok (.Ok mantissa) ∧
      lex.scan_exponent source mantissa.end = ok (.Ok exponent) ∧
      number.end = exponent.end := by
  have inside : start.val < source.length := by
    obtain ⟨moves, within⟩ := scan_number_progress accepted
    omega
  unfold lex.scan_number at accepted
  rw [lexerByteInBounds source start inside] at accepted
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
  obtain ⟨sign, readSign, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨negative, detectNegative, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨offset, readOffset, accepted⟩ := (bind_returns _ _ _).mp accepted
  obtain ⟨integer, increment, accepted⟩ := (bind_returns _ _ _).mp accepted
  have signed : negative = negativeAt source start.val := by
    unfold negativeAt
    rw [List.getElem?_eq_getElem inside]
    split at readSign
    · rename_i dash
      have dashByte : source.val[start.val] = 45#u8 := dash
      have signEq : lex.Sign.Negative = sign := ok_injective readSign
      subst sign
      simpa [dashByte] using (ok_injective detectNegative).symm
    · rename_i _ notDash
      have other : source.val[start.val] ≠ 45#u8 := notDash
      have signEq : lex.Sign.Positive = sign := ok_injective readSign
      subst sign
      have unequal : (some source.val[start.val] : Option U8) ≠ some 45#u8 :=
        fun same => other (Option.some.inj same)
      have compared := beq_eq_false_iff_ne.mpr unequal
      rw [compared, ← ok_injective detectNegative]
  have integerAt : integer.val = integerStart source start.val := by
    have eq := UScalar.add_equiv start offset
    rw [increment] at eq
    rw [eq.2.1, ← (ok_injective readOffset), integerStart, ← signed]
    cases negative <;> rfl
  obtain ⟨whole, readMantissa, accepted⟩ := (bind_returns _ _ _).mp accepted
  cases whole with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok mantissa =>
    simp only [bind_ok] at accepted
    obtain ⟨tail, readExponent, accepted⟩ := (bind_returns _ _ _).mp accepted
    cases tail with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok exponent =>
      simp only [bind_ok] at accepted
      refine ⟨integer, mantissa, exponent, integerAt, readMantissa, readExponent, ?_⟩
      split at accepted
      · obtain ⟨_, _, accepted⟩ := (bind_returns _ _ _).mp accepted
        split at accepted <;>
          exact (congrArg lex.Number.end (core.result.Result.Ok.inj (ok_injective accepted))).symm
      · exact finish_number_end accepted

/-- Each number accepted by the translated lexer has the exact wire
NumericDate interpretation and consumes the same digit span. -/
theorem translated_numeric_date_source {source : Slice U8} {start : Usize} {number : lex.Number}
    (accepted : lex.scan_number source start = ok (.Ok number)) :
    ∃ value, dateAt source start.val = some (number.end.val, value) := by
  obtain ⟨integer, mantissa, exponent, integerAt, readMantissa, readExponent, ending⟩ := scan_number_parts accepted
  have checked := scan_mantissa_spec source integer
  rw [readMantissa, WP.spec_ok] at checked
  obtain ⟨digits, nonempty, fraction, _, mantissaEnd, within, _⟩ := checked
  have checkedExp := scan_exponent_spec source mantissa.end within
  rw [readExponent, WP.spec_ok] at checkedExp
  obtain ⟨value, exponentEnds⟩ := exponent_ends checkedExp
  simp only [dateAt, ← integerAt, List.isEmpty_eq_false_iff.mpr nonempty,
    Bool.false_eq_true, ↓reduceIte, fraction, Option.bind_eq_bind, Option.bind_some]
  rw [← mantissaEnd, exponentEnds, ending]
  exact ⟨_, rfl⟩

/-- The claim projection can read a NumericDate from the precise original
span that the translated object reader assigned to the number. -/
theorem snapshot_numeric_date {capacity : Usize} {source : Slice U8} {limits : fictionet_proto_json.Limits}
    {doc : indexed.IndexedObject capacity} {i : Usize} {node : Node}
    (parsed : indexed.object capacity source limits = ok (.Ok doc))
    (found : JoseIndexedAgreement.nodeAt doc i = some node) (kind : node.kind = .Number) :
    (node.span.start.val < node.span.end.val ∧ node.span.end.val ≤ source.val.length) ∧
      ∃ value, dateAt source node.span.start.val = some (node.span.end.val, value) := by
  obtain ⟨number, read, ending⟩ := ((snapshot_lexemes parsed).2.1 i node found).2 kind
  exact ⟨by simpa [ending] using scan_number_progress read,
    by simpa [ending] using translated_numeric_date_source read⟩

end JoseCodec
