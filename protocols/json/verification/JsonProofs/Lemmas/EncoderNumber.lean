module

public import FictionetProtoJson.Groups.lex_emit_fraction_loop
public import JsonProofs.Lemmas.EncoderExponent
public import JsonProofs.Lemmas.NumberSignificand

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

/-- All zero spellings, including negative zero, emit the single digit zero. -/
theorem emit_zero (number : lex.Number) (source : Slice U8)
    (zero : number.magnitude = .Zero) : Emits (lex.emit_number number source) [48#u8] := by
  intro writer limit room
  obtain ⟨next, wrote, bytes⟩ := put_emission writer 48#u8 (by simpa using limit) (by simpa using room)
  refine ⟨next, ?_, bytes⟩
  simp [lex.emit_number, zero, wrote, writerRestore]
  rfl

theorem emit_zero_exponent : Emits (lex.emit_exponent 0#i16) [] := by
  intro writer _ _
  exact ⟨writer, by simp [lex.emit_exponent]; rfl, WriterEmission.empty writer⟩

private theorem next_digit_position {position following : Usize}
    (advanced : following.val = position.val + 1) : position + 1#usize = ok following := by
  have bound : following.val ≤ Usize.max := by scalar_tac
  obtain ⟨actual, computed, value⟩ := ok_value
    (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
  have same : actual = following := UScalar.eq_of_val_eq (value.trans advanced.symm)
  exact same ▸ computed

private theorem digit_at {source : Slice U8} {slot : Usize} {octet : U8}
    (read : source.val[slot.val]? = some octet) : Slice.index_usize source slot = ok octet := by
  have ⟨inside, atSlot⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨found, computed, equals⟩ := ok_value (Slice.index_usize_spec source slot inside)
  have same : found = octet := equals.trans atSlot
  exact same ▸ computed

/-- The translated fraction loop emits the remaining significant digits in
order and leaves out the original decimal point. -/
theorem emit_fraction_loop_digits {source : Slice U8} {point last cursor : Usize}
    {digits : List U8} (run : SignificandDigits source point last cursor digits)
    (pointNotLast : point ≠ last)
    (original writer : encode.Writer) (back : encode.Writer → Slice U8)
    (limit : writer.position.val + digits.length ≤ writer.bytes_max.val)
    (room : writer.position.val + digits.length ≤ writer.output.length) :
    ∃ next, lex.emit_fraction_loop original back last point source writer cursor =
      ok (.Ok (), next, fun replacement => { original with output := back (writerRestore writer replacement) }) ∧
      WriterEmission writer next digits := by
  induction run generalizing writer back with
  | @exhausted cursor past =>
    refine ⟨writer, ?_, WriterEmission.empty writer⟩
    rw [lex.emit_fraction_loop, ite_eq_left (show last < cursor from past)]
    rfl
  | @digit cursor slot following octet digits inside located read advance tail ih =>
    simp only [List.length_cons] at limit room
    have hasDigit : ¬ last < cursor := fun past => (Nat.not_lt_of_ge inside) past
    have computed := digit_at read
    have afterDigit := next_digit_position advance
    obtain ⟨written, wrote, emitted⟩ := put_emission writer octet (by omega) (by omega)
    have ⟨position, length, maximum, _⟩ := emitted
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
    obtain ⟨next, finished, suffix⟩ := ih written (fun w => back (writerRestore writer w))
      (by rw [maximum]; omega) (by omega)
    refine ⟨next, ?_, emitted.append suffix⟩
    rw [lex.emit_fraction_loop, ite_eq_right hasDigit]
    by_cases atPoint : cursor = point
    · subst cursor
      have step : slot.val = point.val + 1 := by simpa using located
      have distinct : point.val ≠ last.val := fun eq => pointNotLast (UScalar.eq_of_val_eq eq)
      have slotInside : ¬ last < slot := fun past => by
        change last.val < slot.val at past
        omega
      have afterPoint : slot ≠ point := fun eq => by
        have same := congrArg UScalar.val eq
        omega
      have skip := next_digit_position step
      simp [skip]
      change lex.emit_fraction_loop original (fun w => back (writerRestore writer w))
        last point source writer slot = _
      rw [lex.emit_fraction_loop, ite_eq_right slotInside]
      simpa [afterPoint, computed, wrote, afterDigit, core.result.Result.Insts.CoreOpsTry.branch,
        writerRestore] using finished
    · have same : slot = cursor := UScalar.eq_of_val_eq (by simpa [atPoint] using located)
      subst slot
      simpa [atPoint, computed, wrote, afterDigit, core.result.Result.Insts.CoreOpsTry.branch,
        writerRestore] using finished

theorem emit_fraction_digits (number : lex.Number) (source : Slice U8)
    {start : Usize} {digits : List U8} (position : start.val = number.first.val + 1)
    (run : SignificandDigits source number.point number.last start digits)
    (pointNotLast : number.point ≠ number.last) :
    Emits (lex.emit_fraction number source) digits := by
  intro writer limit room
  have advanced := next_digit_position position
  let back := fun (w : encode.Writer) => let ⟨output, _, _⟩ := w; output
  obtain ⟨next, finished, emitted⟩ := emit_fraction_loop_digits run pointNotLast writer writer
    back limit room
  refine ⟨next, ?_, emitted⟩
  have entered : lex.emit_fraction number source writer =
      lex.emit_fraction_loop writer back number.last number.point source writer start := by
    simp [lex.emit_fraction, advanced, back]
  rw [entered, finished]
  rfl

/-- Nonzero number spelling from its significant decimal source bytes and
adjusted exponent. -/
def nonzeroNumberBytes (sign : lex.Sign) (first : U8) (remaining : List U8)
    (exponent : Int) : List U8 :=
  (match sign with | .Positive => [] | .Negative => [45#u8]) ++ [first] ++
    (if remaining.isEmpty then [] else 46#u8 :: remaining) ++ exponentBytes exponent

/-- The complete translated nonzero emitter copies the significant digits,
with a leading minus when needed and a point only when fractional digits
remain, then emits the adjusted decimal exponent. -/
theorem emit_nonzero_number (number : lex.Number) (source : Slice U8)
    {first : U8} {remaining : List U8}
    (nonzero : number.magnitude = .Nonzero) (firstNotPoint : number.first ≠ number.point)
    (pointNotLast : number.point ≠ number.last)
    (run : SignificandDigits source number.point number.last number.first (first :: remaining))
    (lower : -1000 < number.exponent.val) (upper : number.exponent.val < 1000) :
    Emits (lex.emit_number number source)
      (nonzeroNumberBytes number.sign first remaining number.exponent.val) := by
  cases run with
  | @digit _ slot following _ _ firstLeLast located read advance rest =>
    have same : slot = number.first := UScalar.eq_of_val_eq (by simpa [firstNotPoint] using located)
    subst slot
    have readFirst := digit_at read
    have exponent := emit_exponent_emission number.exponent lower upper
    have fraction := emit_fraction_digits number source advance rest pointNotLast
    have tailEmpty : remaining = [] ↔ ¬ number.first < number.last := by
      change remaining = [] ↔ ¬ number.first.val < number.last.val
      cases rest with
      | exhausted past => simp; omega
      | digit inside _ _ _ _ => simp; omega
    intro writer limit room
    unfold nonzeroNumberBytes at limit room ⊢
    let signs := match number.sign with | .Positive => [] | .Negative => [45#u8]
    change writer.position.val + (signs ++ [first] ++ _ ++ _).length ≤ _ at limit
    change writer.position.val + (signs ++ [first] ++ _ ++ _).length ≤ _ at room
    simp only [List.length_append, List.length_cons, List.length_nil] at limit room
    have signLimit : writer.position.val + signs.length ≤ writer.bytes_max.val := by omega
    have signRoom : writer.position.val + signs.length ≤ writer.output.length := by omega
    have signWrite : ∃ next, WriterEmission writer next signs ∧
        (number.sign = .Positive → next = writer) ∧
        (number.sign = .Negative → encode.Writer.put writer 45#u8 =
          ok (.Ok (), next, writerRestore writer)) := by
      cases sign : number.sign
      · exact ⟨writer, by simpa [signs, sign] using WriterEmission.empty writer, fun _ => rfl,
          by simp⟩
      · have ⟨next, put, emitted⟩ := put_emission writer 45#u8
          (by simpa [signs, sign] using signLimit) (by simpa [signs, sign] using signRoom)
        exact ⟨next, by simpa [signs, sign] using emitted, by simp, fun _ => put⟩
    obtain ⟨signed, signBytes, positive, negative⟩ := signWrite
    have ⟨posSign, lenSign, maxSign, _⟩ := signBytes
    obtain ⟨headed, putFirst, firstBytes⟩ := put_emission signed first
      (by rw [maxSign]; omega) (by omega)
    have ⟨posFirst, lenFirst, maxFirst, _⟩ := firstBytes
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posFirst
    by_cases more : number.first < number.last
    · have notEmpty : remaining ≠ [] := fun h => tailEmpty.mp h more
      simp only [List.isEmpty_eq_false_iff.mpr notEmpty, Bool.false_eq_true, ite_false,
        List.length_cons] at limit room ⊢
      obtain ⟨point, wrotePoint, pointBytes⟩ := put_emission headed 46#u8
        (by rw [maxFirst, maxSign]; omega) (by omega)
      have ⟨posPoint, lenPoint, maxPoint, _⟩ := pointBytes
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at posPoint
      obtain ⟨fractional, wroteFraction, fractionBytes⟩ := fraction point
        (by rw [maxPoint, maxFirst, maxSign]; omega) (by omega)
      have ⟨posFraction, lenFraction, maxFraction, _⟩ := fractionBytes
      obtain ⟨next, wroteExponent, exponentPayload⟩ := exponent fractional
        (by rw [maxFraction, maxPoint, maxFirst, maxSign]; omega) (by omega)
      refine ⟨next, ?_, ((signBytes.append firstBytes).append (pointBytes.append fractionBytes)).append exponentPayload⟩
      cases sign : number.sign
      · have unsigned := positive sign
        subst signed
        simp [lex.emit_number, nonzero, sign, readFirst, putFirst, more, wrotePoint, wroteFraction,
          wroteExponent, core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
        rfl
      · have wroteSign := negative sign
        simp [lex.emit_number, nonzero, sign, wroteSign, readFirst, putFirst, more, wrotePoint,
          wroteFraction, wroteExponent, core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
        rfl
    · have empty := tailEmpty.mpr more
      subst remaining
      simp only [List.isEmpty_nil, ite_true, List.length_nil, Nat.add_zero, List.append_nil] at limit room ⊢
      obtain ⟨next, wroteExponent, exponentPayload⟩ := exponent headed
        (by rw [maxFirst, maxSign]; omega) (by omega)
      refine ⟨next, ?_, (signBytes.append firstBytes).append exponentPayload⟩
      cases sign : number.sign
      · have unsigned := positive sign
        subst signed
        simp [lex.emit_number, nonzero, sign, readFirst, putFirst, more, wroteExponent,
          core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
        rfl
      · have wroteSign := negative sign
        simp [lex.emit_number, nonzero, sign, wroteSign, readFirst, putFirst, more, wroteExponent,
          core.result.Result.Insts.CoreOpsTry.branch, writerRestore]
        rfl

end JsonProtoSpec.Runtime
