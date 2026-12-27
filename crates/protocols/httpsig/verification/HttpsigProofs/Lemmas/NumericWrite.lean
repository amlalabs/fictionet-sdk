module

public import HttpsigProofs.Lemmas.NumericDigits
public import HttpsigProofs.Lemmas.Bare
public import StructuredFields.Bare
import all FictionetProtoHttpsig.Groups.sf_serialize_MAX_INTEGER
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_decimal
import all FictionetProtoHttpsig.Groups.sf_serialize_emit_integer
import all FictionetProtoHttpsig.Groups.sf_serialize_magnitude

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem sign_negative (n : Int) (negative : n < 0) : StructuredFields.sign n = ['-'] := by
  cases n with
  | ofNat k => exact (not_lt_of_ge (Int.natCast_nonneg k) negative).elim
  | negSucc => rfl

private theorem sign_nonnegative (n : Int) (nonnegative : 0 ≤ n) : StructuredFields.sign n = [] := by
  cases n <;> simp_all [StructuredFields.sign]

theorem max_integer_val : sf.serialize.MAX_INTEGER.val = 999999999999999 := by
  simp [sf.serialize.MAX_INTEGER]

private theorem magnitude_refines (writer : sf.payload.Writer) (out : Slice U8) (n : I64)
    (allowed : n.val.natAbs ≤ StructuredFields.maxInteger)
    (room : writer.at.val + (StructuredFields.sign n.val).length ≤ out.val.length) :
    ∃ value next encoded bytes, sf.serialize.magnitude writer out n = .ok (.Ok value, next, encoded) ∧
      value.val = n.val.natAbs ∧ next.at.val = writer.at.val + bytes.length ∧
      bytes.map charOf = StructuredFields.sign n.val ∧ OutputAt out encoded writer.at.val bytes := by
  have maxValue : sf.serialize.MAX_INTEGER.val = 999999999999999 := max_integer_val
  have minimum : IScalar.min .I64 = -9223372036854775808 := by
    rw [IScalar.min]
    decide +kernel
  have maxNeg : sf.serialize.MAX_INTEGER.val ≠ IScalar.min .I64 := by
    rw [maxValue, minimum]
    decide
  obtain ⟨lower, negated, lowerVal⟩ := returns (HNeg.hNeg.step sf.serialize.MAX_INTEGER maxNeg)
  have minValue : lower.val = -999999999999999 := by simpa only [maxValue] using lowerVal
  have bound : n.val.natAbs ≤ 999999999999999 := allowed
  have inRange : ¬ (n.val < lower.val ∨ sf.serialize.MAX_INTEGER.val < n.val) := by omega
  by_cases negative : n.val < 0
  · have opens := sign_negative n.val negative
    rw [opens] at room
    have avail : writer.at.val < out.val.length := by simp only [List.length_singleton] at room; omega
    obtain ⟨next, encoded, sign, nextAt, layout⟩ := push_output writer out 45#u8 avail
    have noMin : n.val ≠ IScalar.min .I64 := by
      intro eq
      rw [minimum] at eq
      omega
    obtain ⟨positive, neg, posVal⟩ := returns (HNeg.hNeg.step n noMin)
    have positiveVal : positive.val = -n.val := posVal
    obtain ⟨value, cast, unsigned⟩ := returns (IScalar.hcast_inBounds_spec .U64 positive (by scalar_tac))
    have magnitude : value.val = n.val.natAbs := by
      have asAbs := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)
      have v : (value.val : Int) = -n.val := by simpa only [positiveVal] using unsigned
      omega
    refine ⟨value, next, encoded, [45#u8], ?_, magnitude, nextAt, ?_, layout⟩
    · simp [sf.serialize.magnitude, negated, inRange, negative, sign, branch_ok, neg, cast]
    · rw [opens]
      rfl
  · have opens := sign_nonnegative n.val (by omega)
    obtain ⟨value, cast, unsigned⟩ := returns (IScalar.hcast_inBounds_spec .U64 n (by scalar_tac))
    have magnitude : value.val = n.val.natAbs := by
      have asAbs := Int.ofNat_natAbs_of_nonneg (show 0 ≤ n.val by omega)
      have v : (value.val : Int) = n.val := unsigned
      omega
    refine ⟨value, writer, out, [], ?_, magnitude, by simp, ?_, outputAt_empty _ _⟩
    · simp [sf.serialize.magnitude, negated, inRange, negative, cast]
    · simp [opens]

/-- The translated Integer serializer emits its RFC sign and digits within
    the reserved output range. -/
theorem emit_integer_refines (writer : sf.payload.Writer) (out : Slice U8) (n : I64)
    (wire : List Char) (serializable : StructuredFields.serializeInteger n.val = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    ∃ stop encoded bytes, sf.serialize.emit_integer writer out n = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + bytes.length ∧ bytes.map charOf = wire ∧
      OutputAt out encoded writer.at.val bytes := by
  have range : n.val.natAbs ≤ StructuredFields.maxInteger := by
    unfold StructuredFields.serializeInteger at serializable
    split at serializable <;> simp_all
  have wireEq := Option.some.inj
    (show some (StructuredFields.sign n.val ++ StructuredFields.natDigits n.val.natAbs) = some wire by
      simpa only [StructuredFields.serializeInteger, ite_eq_left range] using serializable)
  rw [← wireEq, List.length_append] at room
  obtain ⟨value, start, signedOut, signBytes, signRun, unsigned, startAt, signChars, writtenSign⟩ :=
    magnitude_refines writer out n range (by omega)
  have signedSize := congrArg List.length signChars
  simp only [List.length_map] at signedSize
  have allowed : value.val < 10 ^ 15 := by
    change n.val.natAbs ≤ 999999999999999 at range
    omega
  obtain ⟨stop, encoded, encodedDigits, digits, stopAt, _, digitChars, writtenDigits⟩ :=
    emit_digits_refines start signedOut value allowed (by
      rw [unsigned, startAt, writtenSign.1, signedSize]
      omega)
  refine ⟨stop, encoded, signBytes ++ encodedDigits, ?_, by simp; omega, ?_, ?_⟩
  · simp [sf.serialize.emit_integer, signRun, branch_ok, digits]
  · rw [List.map_append, signChars, digitChars, unsigned, wireEq]
  · exact outputAt_append writtenSign (startAt ▸ writtenDigits)

/-- The Date writer emits the Date marker followed by the RFC Integer
    representation of its epoch seconds. -/
theorem emit_date_refines (input : Slice U8) (writer : sf.payload.Writer) (out : Slice U8) (n : I64)
    (wire : List Char) (serializable : StructuredFields.serializeBare (.date n.val) = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    ∃ stop encoded bytes, sf.serialize.emit_bare input writer out (.Date n) = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + bytes.length ∧ bytes.map charOf = wire ∧
      OutputAt out encoded writer.at.val bytes := by
  have value := Option.map_eq_some_iff.mp serializable
  obtain ⟨digits, serialized, rfl⟩ := value
  have markerRoom : writer.at.val < out.val.length := by simp only [List.length_cons] at room; omega
  obtain ⟨next, marked, marker, nextAt, layout⟩ := push_output writer out 64#u8 markerRoom
  obtain ⟨stop, encoded, bytes, made, stopAt, chars, wrote⟩ :=
    emit_integer_refines next marked n digits serialized (by rw [nextAt, layout.1]; simp at room; omega)
  refine ⟨stop, encoded, 64#u8 :: bytes, ?_, by simp; omega, ?_, ?_⟩
  · rw [emit_bare_date_ok input writer next out marked n marker]
    exact made
  · simp only [List.map_cons, chars]
    rfl
  · exact outputAt_prepend _ _ _ _ _ _ layout (nextAt ▸ wrote)

/-- The Decimal writer emits the RFC sign, whole digits, and one to three
    fractional digits. The proof includes a negative value with a zero
    whole part and all three trailing-zero cases. -/
theorem emit_decimal_refines (writer : sf.payload.Writer) (out : Slice U8) (n : I64)
    (wire : List Char) (serializable : StructuredFields.serializeDecimal n.val = some wire)
    (room : writer.at.val + wire.length ≤ out.val.length) :
    ∃ stop encoded bytes, sf.serialize.emit_decimal writer out n = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + bytes.length ∧ bytes.map charOf = wire ∧
      OutputAt out encoded writer.at.val bytes := by
  have range : n.val.natAbs ≤ StructuredFields.maxDecimal := by
    unfold StructuredFields.serializeDecimal at serializable
    split at serializable <;> simp_all
  have wireEq := Option.some.inj
    (show some (StructuredFields.sign n.val ++ StructuredFields.natDigits (n.val.natAbs / 1000) ++
      ['.'] ++ StructuredFields.decimalFraction n.val.natAbs) = some wire by
        simpa only [StructuredFields.serializeDecimal, ite_eq_left range] using serializable)
  rw [← wireEq] at room
  simp only [List.length_append, List.length_singleton] at room
  obtain ⟨value, start, signedOut, signBytes, signRun, unsigned, startAt, signChars, wroteSign⟩ :=
    magnitude_refines writer out n range (by omega)
  have signSize := congrArg List.length signChars
  simp only [List.length_map] at signSize
  obtain ⟨whole, divided, wholeVal⟩ := returns (U64.div_spec value (y := 1000#u64) (by decide))
  have wholeEq : whole.val = n.val.natAbs / 1000 := by
    change whole.val = value.val / 1000 at wholeVal
    omega
  have small : whole.val < 10 ^ 15 := by
    change n.val.natAbs ≤ 999999999999999 at range
    omega
  obtain ⟨point, digitsOut, digitBytes, digitRun, pointAt, _, digitChars, wroteDigits⟩ :=
    emit_digits_refines start signedOut whole small (by
      rw [startAt, wroteSign.1, signSize, wholeEq]
      omega)
  have digitsSize := congrArg List.length digitChars
  simp only [List.length_map] at digitsSize
  rw [wholeEq] at digitsSize
  obtain ⟨fractionStart, pointOut, pointRun, fractionStartAt, wrotePoint⟩ :=
    push_output point digitsOut 46#u8 (by rw [wroteDigits.1, wroteSign.1, pointAt, startAt, signSize, digitsSize]; omega)
  let head := signBytes ++ digitBytes ++ [46#u8]
  have headLen : fractionStart.at.val = writer.at.val + head.length := by
    simp only [head, List.length_append, List.length_singleton]
    omega
  have headChars : head.map charOf = StructuredFields.sign n.val ++
      StructuredFields.natDigits (n.val.natAbs / 1000) ++ ['.'] := by
    simp only [head, List.map_append, signChars, digitChars, wholeEq, List.map_cons, List.map_nil]
    rfl
  have headLayout : OutputAt out pointOut writer.at.val head := by
    have body := outputAt_append wroteSign (startAt ▸ wroteDigits)
    apply outputAt_append body
    have pointPosition : point.at.val = writer.at.val + (signBytes ++ digitBytes).length := by simp; omega
    exact pointPosition ▸ wrotePoint
  have enough : fractionStart.at.val + (StructuredFields.decimalFraction n.val.natAbs).length ≤
      pointOut.val.length := by
    rw [headLen, headLayout.1]
    simp only [head, List.length_append, List.length_singleton, signSize, digitsSize]
    omega
  obtain ⟨fraction, modFraction, fractionVal⟩ :=
    returns (U64.rem_spec value (y := 1000#u64) (by decide))
  have fractionEq : fraction.val = n.val.natAbs % 1000 := by
    change fraction.val = value.val % 1000 at fractionVal
    omega
  obtain ⟨hundred, toHundred, hundredVal⟩ := returns (U64.div_spec fraction (y := 100#u64) (by decide))
  change hundred.val = fraction.val / 100 at hundredVal
  obtain ⟨hundredSmall, hundredByte, castHundred, addHundred, hundredChar⟩ :=
    decimal_octet hundred (by omega)
  obtain ⟨rest, hundredMod, restVal⟩ := returns (U64.rem_spec fraction (y := 100#u64) (by decide))
  change rest.val = fraction.val % 100 at restVal
  obtain ⟨units, unitMod, unitVal⟩ := returns (U64.rem_spec fraction (y := 10#u64) (by decide))
  change units.val = fraction.val % 10 at unitVal
  have grammar : StructuredFields.decimalFraction n.val.natAbs =
      if rest.val = 0 then [charOf hundredByte]
      else if units.val = 0 then [charOf hundredByte, Char.ofNat (48 + (fraction.val / 10 % 10))]
      else [charOf hundredByte, Char.ofNat (48 + (fraction.val / 10 % 10)), Char.ofNat (48 + units.val)] := by
    simp only [StructuredFields.decimalFraction, ← fractionEq, ← restVal, ← unitVal, hundredChar, hundredVal]
  have nonempty : 1 ≤ (StructuredFields.decimalFraction n.val.natAbs).length := by
    rw [grammar]
    split
    · simp
    · split <;> simp
  obtain ⟨tensStart, hundredsOut, wroteHundred, tensStartAt, hundredLayout⟩ :=
    push_output fractionStart pointOut hundredByte (by omega)
  have finish (stop : sf.payload.Writer) (encoded : Slice U8) (suffix : List U8)
      (run : sf.serialize.emit_decimal writer out n = .ok (.Ok (), stop, encoded))
      (cursor : stop.at.val = fractionStart.at.val + suffix.length)
      (chars : suffix.map charOf = StructuredFields.decimalFraction n.val.natAbs)
      (layout : OutputAt pointOut encoded fractionStart.at.val suffix) :
      ∃ stop encoded bytes, sf.serialize.emit_decimal writer out n = .ok (.Ok (), stop, encoded) ∧
        stop.at.val = writer.at.val + bytes.length ∧ bytes.map charOf = wire ∧
        OutputAt out encoded writer.at.val bytes := by
    refine ⟨stop, encoded, head ++ suffix, run, ?_, ?_, outputAt_append headLayout (headLen ▸ layout)⟩
    · simp only [List.length_append]
      omega
    · rw [List.map_append, headChars, chars, wireEq]
  by_cases noTens : rest.val = 0
  · have noUnits : units.val = 0 := by omega
    apply finish tensStart hundredsOut [hundredByte] _ tensStartAt _ hundredLayout
    · simp [sf.serialize.emit_decimal, signRun, branch_ok, divided, digitRun, pointRun, modFraction,
        toHundred, castHundred, addHundred, wroteHundred, hundredMod, noTens, unitMod, noUnits]
    · simp [grammar, noTens]
  · obtain ⟨divTen, toTens, divTenVal⟩ := returns (U64.div_spec fraction (y := 10#u64) (by decide))
    obtain ⟨tens, toTensDigit, tensVal⟩ := returns (U64.rem_spec divTen (y := 10#u64) (by decide))
    have tensEq : tens.val = fraction.val / 10 % 10 := by
      change divTen.val = fraction.val / 10 at divTenVal
      change tens.val = divTen.val % 10 at tensVal
      rw [tensVal, divTenVal]
    obtain ⟨tensSmall, tensByte, castTens, addTens, tensChar⟩ := decimal_octet tens (by omega)
    have two : 2 ≤ (StructuredFields.decimalFraction n.val.natAbs).length := by
      rw [grammar, ite_eq_right noTens]
      split <;> simp
    obtain ⟨unitStart, tensOut, wroteTens, unitStartAt, tensLayout⟩ :=
      push_output tensStart hundredsOut tensByte (by rw [tensStartAt, hundredLayout.1]; omega)
    by_cases noUnits : units.val = 0
    · refine finish unitStart tensOut [hundredByte, tensByte] ?_ ?_ ?_ ?_
      · simp [sf.serialize.emit_decimal, signRun, branch_ok, divided, digitRun, pointRun, modFraction,
          toHundred, castHundred, addHundred, wroteHundred, hundredMod, noTens, toTens, toTensDigit,
          castTens, addTens, wroteTens, unitMod, noUnits]
      · simp
        omega
      · simp [grammar, noTens, noUnits, tensChar, tensEq]
      · exact outputAt_prepend _ _ _ _ _ _ hundredLayout (tensStartAt ▸ tensLayout)
    · have three : (StructuredFields.decimalFraction n.val.natAbs).length = 3 := by
        simp [grammar, noTens, noUnits]
      obtain ⟨unitsSmall, unitsByte, castUnits, addUnits, unitsChar⟩ := decimal_octet units (by omega)
      obtain ⟨stop, encoded, wroteUnits, stopAt, unitsLayout⟩ :=
        push_output unitStart tensOut unitsByte (by rw [unitStartAt, tensStartAt, tensLayout.1, hundredLayout.1]; omega)
      refine finish stop encoded [hundredByte, tensByte, unitsByte] ?_ ?_ ?_ ?_
      · simp [sf.serialize.emit_decimal, signRun, branch_ok, divided, digitRun, pointRun, modFraction,
          toHundred, castHundred, addHundred, wroteHundred, hundredMod, noTens, toTens, toTensDigit,
          castTens, addTens, wroteTens, unitMod, noUnits, castUnits, addUnits, wroteUnits]
      · simp
        omega
      · simp [grammar, noTens, noUnits, tensChar, tensEq, unitsChar]
      · exact outputAt_prepend _ _ _ _ _ _ hundredLayout
          (tensStartAt ▸ outputAt_prepend _ _ _ _ _ _ tensLayout (unitStartAt ▸ unitsLayout))

/-- The public writer emits canonical octets, and the translated reader on
    that written prefix consumes all of it and recovers the RFC value. -/
def BareWriterRoundTrip (input out : Slice U8) (bare : sf.Bare)
    (value : StructuredFields.Bare) (wire : List Char) : Prop :=
  ∃ (written : Usize) (encoded body : Slice U8) (parsed : sf.Bare) (next : sf.Reader),
    sf.serialize.write_bare input bare out = .ok (.Ok written, encoded) ∧
    written.val = wire.length ∧ encoded.val.length = out.val.length ∧
    body.val = encoded.val.take written.val ∧ body.val.map charOf = wire ∧
    sf.Reader.bare ⟨0#usize, 0#usize⟩ body = .ok (.Ok parsed, next) ∧
    next.at.val = written.val ∧ next.used = 0#usize ∧ BareRepresents body parsed value

private theorem bare_write_read (input out : Slice U8) (bare : sf.Bare)
    (value : StructuredFields.Bare) (wire : List Char)
    (serialized : StructuredFields.serializeBare value = some wire)
    (stop : sf.payload.Writer) (encoded : Slice U8) (octets : List U8)
    (write : sf.serialize.emit_bare input ⟨0#usize⟩ out bare = .ok (.Ok (), stop, encoded))
    (cursor : stop.at.val = octets.length) (chars : octets.map charOf = wire)
    (layout : OutputAt out encoded 0 octets) : BareWriterRoundTrip input out bare value wire := by
  have writerRun : sf.serialize.write_bare input bare out = .ok (.Ok stop.at, encoded) :=
    write_bare_ok input bare out encoded stop write
  have bounded : octets.length ≤ Usize.max := by scalar_tac
  let body := Slice.from octets bounded
  have visible : body.val.map charOf = wire := by simpa [body] using chars
  have prefixWritten : body.val = encoded.val.take stop.at.val := by
    rw [cursor, outputAt_zero _ _ _ layout, List.take_left]
    simp [body]
  have grammar : StructuredFields.bare (body.val.map charOf) = some (value, []) := by
    rw [visible]
    simpa only [List.append_nil] using StructuredFields.bare_prefix_roundTrip value wire [] serialized trivial
  obtain ⟨result, next, read, _, endBound, used, agrees⟩ :=
    bare_refines body ⟨0#usize, 0#usize⟩ (by simp)
  have head : ((body.val.drop (0#usize).val).map charOf) = body.val.map charOf := by simp
  rw [head, grammar] at agrees
  obtain ⟨parsed, rfl, meaning, tail⟩ := agrees
  have length := congrArg List.length tail
  simp only [List.length_map, List.length_drop, List.length_nil] at length
  have bodyLen : body.val.length = octets.length := by simp [body]
  have finished : next.at.val = stop.at.val := by omega
  refine ⟨stop.at, encoded, body, parsed, next, writerRun, ?_, layout.1, prefixWritten, visible, read,
    finished, used, meaning⟩
  have sizes := congrArg List.length chars
  simpa only [List.length_map, ← cursor] using sizes

theorem integer_roundTrip (input out : Slice U8) (n : I64) (wire : List Char)
    (serialized : StructuredFields.serializeBare (.integer n.val) = some wire)
    (room : wire.length ≤ out.val.length) :
    BareWriterRoundTrip input out (.Integer n) (.integer n.val) wire := by
  obtain ⟨stop, encoded, octets, write, cursor, chars, layout⟩ :=
    emit_integer_refines ⟨0#usize⟩ out n wire serialized (by simpa using room)
  exact bare_write_read input out _ _ wire serialized stop encoded octets
    (by rw [emit_bare_integer]; exact write) (by simpa using cursor) chars layout

theorem date_roundTrip (input out : Slice U8) (n : I64) (wire : List Char)
    (serialized : StructuredFields.serializeBare (.date n.val) = some wire)
    (room : wire.length ≤ out.val.length) :
    BareWriterRoundTrip input out (.Date n) (.date n.val) wire := by
  obtain ⟨stop, encoded, octets, write, cursor, chars, layout⟩ :=
    emit_date_refines input ⟨0#usize⟩ out n wire serialized (by simpa using room)
  exact bare_write_read input out _ _ wire serialized stop encoded octets write
    (by simpa using cursor) chars layout

theorem decimal_roundTrip (input out : Slice U8) (n : I64) (wire : List Char)
    (serialized : StructuredFields.serializeBare (.decimal n.val) = some wire)
    (room : wire.length ≤ out.val.length) :
    BareWriterRoundTrip input out (.Decimal n) (.decimal n.val) wire := by
  obtain ⟨stop, encoded, octets, write, cursor, chars, layout⟩ :=
    emit_decimal_refines ⟨0#usize⟩ out n wire serialized (by simpa using room)
  exact bare_write_read input out _ _ wire serialized stop encoded octets
    (by rw [emit_bare_decimal]; exact write) (by simpa using cursor) chars layout

end HttpsigInterface
