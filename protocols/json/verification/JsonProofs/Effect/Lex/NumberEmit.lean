module

public import JsonProofs.Record.Lex.Number
public import JsonProofs.Effect.Encode.Writer
public import JsonProofs.Effect.Lex.Byte
public import JsonProofs.Effect.Lex.Number
public import FictionetProtoJson.Groups.lex_emit_exponent_loop0
public import FictionetProtoJson.Groups.lex_emit_fraction_loop
public import FictionetProtoJson.Groups.lex_write_digits_loop
public import FictionetProtoJson.Groups.lex_significant_end_loop
public import FictionetProtoJson.Groups.Order
public import FictionetProtoJson.Groups.compare_number
public import FictionetProtoJson.Groups.lex_emit_number
import all FictionetProtoJson.Groups.Order
import all FictionetProtoJson.Groups.compare_number
import all FictionetProtoJson.Groups.lex_emit_exponent_loop0
import all FictionetProtoJson.Groups.lex_emit_fraction_loop
import all FictionetProtoJson.Groups.lex_emit_number
import all FictionetProtoJson.Groups.lex_significant_end_loop
import all FictionetProtoJson.Groups.lex_write_digits_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

def decimalByte (digit : Int) : U8 :=
  U8.ofNatCore ((48 + digit.toNat) % 256) (by change _ < 256; omega)

theorem decimalByte_value (digit : Int) (bounded : digit < 10) :
    (decimalByte digit).val = 48 + digit.toNat := by
  simp only [decimalByte, U8.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  omega

/-- The fixed-width decimal digit sequence, with the most significant digit
first. A caller chooses the initial width from the exponent's magnitude. -/
def exponentDigits (magnitude : Int) : Nat → List U8
  | 0 => []
  | count + 1 =>
    decimalByte (magnitude / 10 ^ count) :: exponentDigits (magnitude % 10 ^ count) count

private def exponentDivisor : Nat → Int
  | 0 => 0
  | count + 1 => 10 ^ count

private theorem exponentDigits_length (magnitude : Int) (count : Nat) :
    (exponentDigits magnitude count).length = count := by
  induction count generalizing magnitude with
  | zero => rfl
  | succ count ih => simp [exponentDigits, ih]

private theorem digit_computation (magnitude divisor : I16) (nonnegative : 0 ≤ magnitude.val)
    (positive : 0 < divisor.val) (fits : magnitude.val / divisor.val < 10) :
    (do
      let quotient ← magnitude / divisor
      let byte ← lift (IScalar.hcast .U8 quotient)
      48#u8 + byte) = ok (decimalByte (magnitude.val / divisor.val)) := by
  obtain ⟨quotient, divided, value⟩ := ok_value
    (I16.div_spec (x := magnitude) (y := divisor) (by omega) (by omega))
  rw [Int.tdiv_eq_ediv_of_nonneg nonnegative] at value
  have quotNonnegative : 0 ≤ quotient.val := by rw [value]; exact Int.ediv_nonneg nonnegative (by omega)
  have quotBounds : 0 ≤ quotient.val ∧ quotient.val ≤ UScalar.max .U8 := by
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  let byte := IScalar.hcast .U8 quotient
  have byteVal : (byte.val : Int) = quotient.val :=
    (WP.spec_ok byte).mp (IScalar.hcast_inBounds_spec .U8 quotient quotBounds)
  obtain ⟨digit, added, digitVal⟩ := ok_value
    (U8.add_spec (x := 48#u8) (y := byte) (by scalar_tac))
  have digitEq : digit = decimalByte (magnitude.val / divisor.val) := by
    apply UScalar.eq_of_val_eq
    rw [decimalByte_value _ fits]
    scalar_tac
  subst digit
  simp only [divided, bind_ok, lift]
  exact added

private theorem exponent_remainder (magnitude divisor : I16)
    (nonnegative : 0 ≤ magnitude.val) (positive : 0 < divisor.val) :
    ∃ rest, magnitude % divisor = ok rest ∧ rest.val = magnitude.val % divisor.val := by
  obtain ⟨rest, computed, value⟩ := ok_value (I16.rem_spec magnitude (y := divisor) (by omega))
  exact ⟨rest, computed, value.trans (Int.tmod_eq_emod_of_nonneg nonnegative)⟩

private theorem exponent_next_divisor (divisor : I16) (count : Nat)
    (value : divisor.val = exponentDivisor (count + 1)) :
    ∃ next, divisor / 10#i16 = ok next ∧ next.val = exponentDivisor count := by
  have power : (0 : Int) < 10 ^ count := Int.pow_pos (by decide)
  have positive : 0 < divisor.val := value ▸ power
  obtain ⟨next, computed, quotient⟩ := ok_value
    (I16.div_spec (x := divisor) (y := 10#i16) (by decide) (by simp))
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), value] at quotient
  change next.val = (10 : Int) ^ count / 10 at quotient
  refine ⟨next, computed, ?_⟩
  cases count with
  | zero => simpa [exponentDivisor] using quotient
  | succ count => simpa [exponentDivisor, Int.pow_succ] using quotient

private def withOutput (writer : encode.Writer) (output : Slice U8) : encode.Writer :=
  { writer with output }

/-- Both translated exponent branches use the same decimal division loop.
The difference is the mutable-borrow continuation for the minus sign. -/
private theorem exponent_loops (count : Nat) (magnitude divisor : I16)
    (divisorVal : divisor.val = exponentDivisor count)
    (nonnegative : 0 ≤ magnitude.val) (fits : magnitude.val < 10 ^ count) :
    (∀ (original afterE beforeDigits writer : encode.Writer)
      (restoreE : encode.Writer → encode.Writer) (restoreSign back : encode.Writer → Slice U8),
      writer.position.val + count ≤ writer.bytes_max.val →
      writer.position.val + count ≤ writer.output.length →
      ∃ next, lex.emit_exponent_loop0 original afterE restoreE beforeDigits restoreSign back
        writer magnitude divisor = ok (.Ok (), next, fun replacement =>
          withOutput original (restoreE (withOutput afterE
            (restoreSign (withOutput beforeDigits (back (writerRestore writer replacement)))))).output) ∧
        WriterEmission writer next (exponentDigits magnitude.val count)) ∧
    (∀ (original beforeDigits writer : encode.Writer) (restoreE back : encode.Writer → Slice U8),
      writer.position.val + count ≤ writer.bytes_max.val →
      writer.position.val + count ≤ writer.output.length →
      ∃ next, lex.emit_exponent_loop1 original beforeDigits restoreE back writer magnitude divisor =
        ok (.Ok (), next, fun replacement =>
          withOutput original (restoreE (withOutput beforeDigits (back (writerRestore writer replacement))))) ∧
        WriterEmission writer next (exponentDigits magnitude.val count)) := by
  induction count generalizing magnitude divisor with
  | zero =>
    have zero : divisor = 0#i16 := IScalar.eq_of_val_eq divisorVal
    constructor
    · intro original afterE beforeDigits writer restoreE restoreSign back _ _
      exact ⟨writer, by rw [lex.emit_exponent_loop0]; simp [zero, writerRestore, withOutput], WriterEmission.empty writer⟩
    · intro original beforeDigits writer restoreE back _ _
      exact ⟨writer, by rw [lex.emit_exponent_loop1]; simp [zero, writerRestore, withOutput], WriterEmission.empty writer⟩
  | succ count ih =>
    have power : (0 : Int) < 10 ^ count := Int.pow_pos (by decide)
    have positive : 0 < divisor.val := divisorVal ▸ power
    have nonzero : divisor ≠ 0#i16 := by intro zero; subst divisor; scalar_tac
    have firstFits : magnitude.val / divisor.val < 10 := by
      apply (Int.ediv_lt_iff_lt_mul positive).2
      simpa only [divisorVal, exponentDivisor, Int.pow_succ, Int.mul_comm] using fits
    have first := digit_computation magnitude divisor nonnegative positive firstFits
    simp only [← Aeneas.Std.bind_assoc] at first
    obtain ⟨rest, rem, restVal⟩ := exponent_remainder magnitude divisor nonnegative positive
    obtain ⟨leading, div, leadingVal⟩ := exponent_next_divisor divisor count divisorVal
    have restNonnegative : 0 ≤ rest.val := by rw [restVal]; exact Int.emod_nonneg _ (by omega)
    have restFits : rest.val < 10 ^ count := by
      rw [restVal, ← show divisor.val = (10 : Int) ^ count from divisorVal]
      exact Int.emod_lt_of_pos _ positive
    have tail := ih rest leading leadingVal restNonnegative restFits
    constructor
    · intro original afterE beforeDigits writer restoreE restoreSign back limit room
      obtain ⟨written, put, bytes⟩ := put_emission writer
        (decimalByte (magnitude.val / divisor.val)) (by omega) (by omega)
      have position := bytes.position
      have length := bytes.length
      have maximum := bytes.maximum
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
      obtain ⟨next, finished, suffix⟩ := tail.1 original afterE beforeDigits written restoreE restoreSign
        (fun replacement => back (writerRestore writer replacement)) (by rw [maximum]; omega) (by omega)
      refine ⟨next, ?_, ?_⟩
      · rw [lex.emit_exponent_loop0, ite_eq_right nonzero]
        rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, first]
        simpa [put, core.result.Result.Insts.CoreOpsTry.branch, rem, div, writerRestore, withOutput] using finished
      · rw [divisorVal] at bytes restVal
        exact bytes.append (restVal ▸ suffix)
    · intro original beforeDigits writer restoreE back limit room
      obtain ⟨written, put, bytes⟩ := put_emission writer
        (decimalByte (magnitude.val / divisor.val)) (by omega) (by omega)
      have position := bytes.position
      have length := bytes.length
      have maximum := bytes.maximum
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
      obtain ⟨next, finished, suffix⟩ := tail.2 original beforeDigits written restoreE
        (fun replacement => back (writerRestore writer replacement)) (by rw [maximum]; omega) (by omega)
      refine ⟨next, ?_, ?_⟩
      · rw [lex.emit_exponent_loop1, ite_eq_right nonzero]
        rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, first]
        simpa [put, core.result.Result.Insts.CoreOpsTry.branch, rem, div, writerRestore, withOutput] using finished
      · rw [divisorVal] at bytes restVal
        exact bytes.append (restVal ▸ suffix)

def exponentWidth (magnitude : Int) : Nat :=
  if 100 ≤ magnitude then 3 else if 10 ≤ magnitude then 2 else 1

private def initialDivisor (magnitude : I16) : I16 :=
  if 100#i16 ≤ magnitude then 100#i16 else if 10#i16 ≤ magnitude then 10#i16 else 1#i16

private theorem divisor_width (magnitude : I16) :
    (initialDivisor magnitude).val = exponentDivisor (exponentWidth magnitude.val) := by
  simp only [initialDivisor, exponentWidth, IScalar.le_equiv]
  by_cases hundreds : 100 ≤ magnitude.val
  · simp only [show (100#i16).val = 100 from rfl, hundreds, ite_true]
    rfl
  · simp only [show (100#i16).val = 100 from rfl, hundreds, ite_false]
    by_cases tens : 10 ≤ magnitude.val
    · simp only [show (10#i16).val = 10 from rfl, tens, ite_true]
      rfl
    · simp only [show (10#i16).val = 10 from rfl, tens, ite_false]
      rfl

private theorem exponent_fits (magnitude : Int) (within : magnitude < 1000) :
    magnitude < 10 ^ exponentWidth magnitude := by
  unfold exponentWidth
  split
  · exact within
  · split <;> omega

/-- Canonical exponent spelling. Zero omits the exponent, positive values
omit the sign, and nonzero magnitudes use the shortest decimal digit sequence. -/
def exponentBytes (exponent : Int) : List U8 :=
  if exponent = 0 then []
  else if exponent < 0 then
    101#u8 :: 45#u8 :: exponentDigits (-exponent) (exponentWidth (-exponent))
  else 101#u8 :: exponentDigits exponent (exponentWidth exponent)

/-- The translated exponent emitter writes exactly the canonical exponent
within the bounded JSON profile's three-digit magnitude range. -/
theorem emit_exponent_emission (exponent : I16)
    (lower : -1000 < exponent.val) (upper : exponent.val < 1000) :
    Emits (lex.emit_exponent exponent) (exponentBytes exponent.val) := by
  intro writer limit room
  by_cases zero : exponent = 0#i16
  · subst exponent
    exact ⟨writer, by simp [lex.emit_exponent]; rfl, WriterEmission.empty writer⟩
  have nonzero : exponent.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq h)
  unfold exponentBytes at limit room ⊢
  simp only [nonzero, ite_false] at limit room ⊢
  by_cases negative : exponent.val < 0
  · simp only [negative, ite_true, List.length_cons, exponentDigits_length] at limit room ⊢
    obtain ⟨e, wroteE, bytesE⟩ := put_emission writer 101#u8 (by omega) (by omega)
    have posE := bytesE.position
    have lenE := bytesE.length
    have maxE := bytesE.maximum
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posE
    obtain ⟨minus, wroteSign, bytesSign⟩ := put_emission e 45#u8 (by rw [maxE]; omega) (by omega)
    have posSign := bytesSign.position
    have lenSign := bytesSign.length
    have maxSign := bytesSign.maximum
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posSign
    obtain ⟨magnitude, negated, magnitudeVal⟩ := ok_value
      (HNeg.hNeg.step exponent (by scalar_tac))
    let width := exponentWidth magnitude.val
    have widthEq : width = exponentWidth (-exponent.val) := by simp [width, magnitudeVal]
    let divisor := initialDivisor magnitude
    have loops := (exponent_loops width magnitude divisor (divisor_width magnitude)
      (by omega) (exponent_fits _ (by omega))).1
    let output : encode.Writer → Slice U8 := encode.Writer.output
    obtain ⟨next, finished, digits⟩ := loops writer e minus minus (writerRestore writer)
      (fun w => (writerRestore e w).output) output
      (by rw [widthEq, maxSign, maxE]; omega) (by rw [widthEq]; omega)
    have entered : lex.emit_exponent exponent writer =
        lex.emit_exponent_loop0 writer e (writerRestore writer) minus
          (fun w => (writerRestore e w).output) output minus magnitude divisor := by
      have sign : exponent < 0#i16 := (IScalar.lt_equiv _ _).2 negative
      simp [lex.emit_exponent, zero, wroteE, wroteSign, core.result.Result.Insts.CoreOpsTry.branch,
        sign, negated, divisor, initialDivisor, output]
      split
      · simp
      · split <;> simp
    rw [magnitudeVal, widthEq] at digits
    refine ⟨next, ?_, (bytesE.append bytesSign).append digits⟩
    rw [entered, finished]
    rfl
  · simp only [negative, ite_false, List.length_cons, exponentDigits_length] at limit room ⊢
    obtain ⟨e, wroteE, bytesE⟩ := put_emission writer 101#u8 (by omega) (by omega)
    have posE := bytesE.position
    have lenE := bytesE.length
    have maxE := bytesE.maximum
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posE
    let width := exponentWidth exponent.val
    let divisor := initialDivisor exponent
    have loops := (exponent_loops width exponent divisor (divisor_width exponent)
      (by omega) (exponent_fits _ upper)).2
    let output : encode.Writer → Slice U8 := encode.Writer.output
    obtain ⟨next, finished, digits⟩ := loops writer e e (fun w => (writerRestore writer w).output)
      output (by dsimp [width]; rw [maxE]; omega)
      (by change e.position.val + exponentWidth exponent.val ≤ e.output.length; omega)
    have entered : lex.emit_exponent exponent writer =
        lex.emit_exponent_loop1 writer e (fun w => (writerRestore writer w).output) output e exponent divisor := by
      have sign : ¬ exponent < 0#i16 := fun h => negative ((IScalar.lt_equiv _ _).1 h)
      simp [lex.emit_exponent, zero, wroteE, core.result.Result.Insts.CoreOpsTry.branch,
        sign, divisor, initialDivisor, output]
      split
      · simp
      · split <;> simp
    refine ⟨next, ?_, bytesE.append digits⟩
    rw [entered, finished]
    rfl

theorem emit_zero_exponent : Emits (lex.emit_exponent 0#i16) [] := by
  simpa [exponentBytes] using emit_exponent_emission 0#i16 (by decide) (by decide)

/-- All zero spellings, including negative zero, emit the single digit zero. -/
theorem emit_zero (number : lex.Number) (source : Slice U8)
    (zero : number.magnitude = .Zero) : Emits (lex.emit_number number source) [48#u8] := by
  intro writer limit room
  obtain ⟨next, wrote, bytes⟩ := put_emission writer 48#u8 (by simpa using limit) (by simpa using room)
  refine ⟨next, ?_, bytes⟩
  simp [lex.emit_number, zero, wrote, writerRestore]
  rfl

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
    have position := emitted.position
    have length := emitted.length
    have maximum := emitted.maximum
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
  let back : encode.Writer → Slice U8 := encode.Writer.output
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
    have posSign := signBytes.position
    have lenSign := signBytes.length
    have maxSign := signBytes.maximum
    obtain ⟨headed, putFirst, firstBytes⟩ := put_emission signed first
      (by rw [maxSign]; omega) (by omega)
    have posFirst := firstBytes.position
    have lenFirst := firstBytes.length
    have maxFirst := firstBytes.maximum
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posFirst
    by_cases more : number.first < number.last
    · have notEmpty : remaining ≠ [] := fun h => tailEmpty.mp h more
      simp only [List.isEmpty_eq_false_iff.mpr notEmpty, Bool.false_eq_true, ite_false,
        List.length_cons] at limit room ⊢
      obtain ⟨point, wrotePoint, pointBytes⟩ := put_emission headed 46#u8
        (by rw [maxFirst, maxSign]; omega) (by omega)
      have posPoint := pointBytes.position
      have lenPoint := pointBytes.length
      have maxPoint := pointBytes.maximum
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at posPoint
      obtain ⟨fractional, wroteFraction, fractionBytes⟩ := fraction point
        (by rw [maxPoint, maxFirst, maxSign]; omega) (by omega)
      have posFraction := fractionBytes.position
      have lenFraction := fractionBytes.length
      have maxFraction := fractionBytes.maximum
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

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem decimalDigits_append_digit (digits : List U8) (digit : U8) :
    decimalDigits (digits ++ [digit]) = 10 * decimalDigits digits + (digit.val - 48) := by
  simp [decimalDigits, List.foldl_append]

/-- Outcome of `lex.write_digits_loop` writing the decimal digits of `rest` before `cursor`. -/
structure WriteDigitsOk (rest : U64) (digits : Array U8 20#usize) (cursor : Usize)
    (result : Usize × Array U8 20#usize) where
  written : List U8
  lengthEq : result.1.val + written.length = cursor.val
  shape : result.2.val = digits.val.take result.1.val ++ written ++ digits.val.drop cursor.val
  decimal : ∀ digit ∈ written, 48 ≤ digit.val ∧ digit.val ≤ 57
  valueEq : decimalDigits written = rest.val
  leading : 0 < rest.val → ∃ digit, written.head? = some digit ∧ 48 < digit.val
  finished : rest.val = 0 → written = []

/-- The translated digit writer stores the decimal digits of its argument
before the cursor, most significant first, and leaves the rest of the
array as it was. A positive argument has a nonzero leading digit. -/
theorem write_digits_loop_spec (rest : U64) (digits : Array U8 20#usize) (cursor : Usize)
    (room : rest.val < 10 ^ cursor.val) (bound : cursor.val ≤ 20) :
    WP.spec (lex.write_digits_loop rest digits cursor) (fun r => Nonempty (WriteDigitsOk rest digits cursor r)) := by
  induction rank : rest.val using Nat.strong_induction_on generalizing rest digits cursor with
  | h remaining ih =>
    rw [lex.write_digits_loop]
    by_cases positive : rest > 0#u64
    · rw [ite_eq_left positive]
      have restPositive : 0 < rest.val := by scalar_tac
      have cursorPositive : 0 < cursor.val := by
        rcases Nat.eq_zero_or_pos cursor.val with zero | pos
        · rw [zero] at room
          omega
        · exact pos
      apply WP.spec_bind (UScalar.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      intro slot slotSpec
      have slotVal : slot.val + 1 = cursor.val := by
        have := slotSpec.1
        scalar_tac
      apply WP.spec_bind (UScalar.rem_spec rest (y := 10#u64) (by decide))
      intro low lowSpec
      have lowVal : low.val = rest.val % 10 := lowSpec
      have lowSmall : rest.val % 10 < 10 := Nat.mod_lt _ (by decide)
      have narrow : (UScalar.cast .U8 low).val = rest.val % 10 := by
        rw [UScalar.cast_val_eq, lowVal]
        have width : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        exact Nat.mod_eq_of_lt (by omega)
      simp only [lift, bind_ok]
      apply WP.spec_bind (UScalar.add_spec (x := 48#u8) (y := UScalar.cast .U8 low) (by
        rw [narrow]
        scalar_tac))
      intro digit digitSpec
      have digitVal : digit.val = 48 + rest.val % 10 := by
        rw [digitSpec, narrow]
        rfl
      apply WP.spec_bind (Array.update_spec digits slot digit (by scalar_tac))
      intro updated updatedSpec
      obtain ⟨quotient, quotientRun, quotientVal⟩ := UScalar.div_spec rest (y := 10#u64) (by decide)
      have quotientNat : quotient.val = rest.val / 10 := quotientVal
      rw [quotientRun, bind_ok]
      have smaller : quotient.val < remaining := by omega
      have quotientRoom : quotient.val < 10 ^ slot.val := by
        rw [← slotVal, pow_succ] at room
        rw [quotientNat]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact room)
      apply WP.spec_mono (ih _ smaller quotient updated slot quotientRoom (by omega) rfl)
      rintro ⟨first, out⟩ ⟨inner⟩
      let written := inner.written
      have length := inner.lengthEq
      have shape := inner.shape
      have decimal := inner.decimal
      have value := inner.valueEq
      have leading := inner.leading
      have finished := inner.finished
      have firstLe : first.val ≤ slot.val := by
        change first.val + written.length = slot.val at length
        omega
      have slotInside : slot.val < digits.val.length := by
        have := digits.property
        scalar_tac
      have updatedVal : updated.val = digits.val.take slot.val ++ digit :: digits.val.drop cursor.val := by
        rw [updatedSpec, Array.set_val_eq]
        rw [List.set_eq_take_append_cons_drop, ite_eq_left slotInside, slotVal]
      have keptPrefix : updated.val.take first.val = digits.val.take first.val := by
        rw [updatedVal, List.take_append_of_le_length (by simp; omega), List.take_take,
          Nat.min_eq_left firstLe]
      have keptSuffix : updated.val.drop slot.val = digit :: digits.val.drop cursor.val := by
        rw [updatedVal, List.drop_append_of_le_length (by simp; omega)]
        have exact : (digits.val.take slot.val).drop slot.val = [] := by
          apply List.drop_eq_nil_of_le
          simp
        rw [exact, List.nil_append]
      refine ⟨{
        written := written ++ [digit]
        lengthEq := ?_
        shape := ?_
        decimal := ?_
        valueEq := ?_
        leading := ?_
        finished := fun none => absurd none (by omega)
      }⟩
      · change first.val + (written ++ [digit]).length = cursor.val
        change first.val + written.length = slot.val at length
        simp
        omega
      · change out.val = digits.val.take first.val ++ (written ++ [digit]) ++ digits.val.drop cursor.val
        change out.val = updated.val.take first.val ++ written ++ updated.val.drop slot.val at shape
        rw [shape, keptPrefix, keptSuffix]
        simp
      · intro octet member
        rcases List.mem_append.mp member with earlier | last
        · exact decimal octet earlier
        · have same : octet = digit := by simpa using last
          rw [same, digitVal]
          omega
      · rw [decimalDigits_append_digit, value, quotientNat, digitVal]
        omega
      · intro _
        by_cases more : 0 < quotient.val
        · obtain ⟨head, isHead, nonzero⟩ := leading more
          refine ⟨head, ?_, nonzero⟩
          cases hw : inner.written with
          | nil => simp [hw] at isHead
          | cons first rest => simpa [written, hw] using isHead
        · have none : quotient.val = 0 := by omega
          have empty : written = [] := finished none
          rw [empty]
          refine ⟨digit, by simp, ?_⟩
          rw [digitVal]
          have small : rest.val < 10 := by omega
          have : rest.val % 10 = rest.val := Nat.mod_eq_of_lt small
          omega
    · rw [ite_eq_right positive]
      have zero : rest.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨{
        written := []
        lengthEq := by simp
        shape := by simp
        decimal := by simp
        valueEq := by simp [decimalDigits, zero]
        leading := by omega
        finished := fun _ => rfl
      }⟩

structure SignificantEndSpec (digits : Array U8 20#usize) (cursor stop : Usize) : Prop where
  stopLe : stop.val ≤ cursor.val
  zeros : ∀ index, stop.val ≤ index → index < cursor.val → digits.val[index]? = some 48#u8
  last : 0 < stop.val → ∃ digit, digits.val[stop.val - 1]? = some digit ∧ digit ≠ 48#u8

/-- The translated backward scan stops just after the last digit before
the cursor that is not `0`. -/
theorem significant_end_loop_spec (digits : Array U8 20#usize) (cursor : Usize)
    (bound : cursor.val ≤ 20) :
    WP.spec (lex.significant_end_loop digits cursor) (SignificantEndSpec digits cursor) := by
  induction rank : cursor.val using Nat.strong_induction_on generalizing cursor with
  | h remaining ih =>
    rw [lex.significant_end_loop]
    by_cases positive : cursor > 0#usize
    · rw [ite_eq_left positive]
      have cursorPositive : 0 < cursor.val := by scalar_tac
      apply WP.spec_bind (UScalar.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      intro slot slotSpec
      have slotVal : slot.val + 1 = cursor.val := by
        have := slotSpec.1
        scalar_tac
      have inside : slot.val < digits.val.length := by
        have := digits.property
        scalar_tac
      apply WP.spec_bind (Array.index_usize_spec digits slot (by scalar_tac))
      intro digit read
      have located : digits.val[slot.val]? = some digit := by
        rw [List.getElem?_eq_getElem inside, read]
      by_cases nonzero : digit = 48#u8
      · have same : (digit != 48#u8) = false := by simp [nonzero]
        simp only [same, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_mono (ih _ (by omega) slot (by omega) rfl)
        intro stop tail
        refine
          { stopLe := by have := tail.stopLe; omega
            zeros := ?_
            last := tail.last }
        intro index low high
        by_cases here : index = slot.val
        · rw [here, located, nonzero]
        · exact tail.zeros index low (by omega)
      · have differs : (digit != 48#u8) = true := by simp [nonzero]
        simp only [differs, ↓reduceIte, WP.spec_ok]
        refine
          { stopLe := by omega
            zeros := fun index low high => absurd high (by omega)
            last := fun _ => ⟨digit, ?_, nonzero⟩ }
        rw [← slotVal, Nat.add_sub_cancel]
        exact located
    · rw [ite_eq_right positive]
      have zero : cursor.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact
        { stopLe := by omega
          zeros := fun _ low high => absurd high (by omega)
          last := fun pos => absurd pos (by omega) }

/-- `lex.compare_integer` on a zero-magnitude number. -/
theorem compare_integer_zero_eq {number : lex.Number} (source : Slice U8) (integer : U64)
    (zero : number.magnitude = .Zero) :
    lex.compare_integer number source integer = ok (if integer = 0#u64 then .Equal else .Less) := by
  by_cases none : integer = 0#u64
  · simp [lex.compare_integer, zero, none]
  · simp [lex.compare_integer, zero, none]

/-- `lex.compare_integer` on a negative nonzero number. -/
theorem compare_integer_neg_eq {number : lex.Number} (source : Slice U8) (integer : U64)
    (nonzero : number.magnitude = .Nonzero) (sign : number.sign = .Negative) :
    lex.compare_integer number source integer = ok .Less := by
  simp [lex.compare_integer, nonzero, sign]

/-- `lex.compare_integer` on a positive nonzero number against zero. -/
theorem compare_integer_pos_zero_eq {number : lex.Number} (source : Slice U8) (integer : U64)
    (nonzero : number.magnitude = .Nonzero) (sign : number.sign = .Positive)
    (zero : integer = 0#u64) :
    lex.compare_integer number source integer = ok .Greater := by
  simp [lex.compare_integer, nonzero, sign, zero]

/-- Effect summary of `lex.compare_integer` on a positive nonzero number against
a positive integer, keeping all internal digit-writing and trimming loops inside `Effect`. -/
structure CompareIntegerPos (number : lex.Number) (source : Slice U8) (integer : U64)
    (digits : List U8) where
  first : Usize
  stop : Usize
  scale : Usize
  written : List U8
  out : Array U8 20#usize
  total : first.val + written.length = 20
  outVal : out.val = List.replicate first.val 48#u8 ++ written
  decimal : ∀ digit ∈ written, 48 ≤ digit.val ∧ digit.val ≤ 57
  value : decimalDigits written = integer.val
  leading : ∃ digit, written.head? = some digit ∧ 48 < digit.val
  stopLe : stop.val ≤ 20
  zeros : ∀ index, stop.val ≤ index → index < 20 → out.val[index]? = some 48#u8
  last : 0 < stop.val → ∃ digit, out.val[stop.val - 1]? = some digit ∧ digit ≠ 48#u8
  scaleVal : scale.val = 19 - first.val
  resultEq : lex.compare_integer number source integer = ok (
    if number.exponent.val < (scale.val : Int) then .Less
    else if (scale.val : Int) < number.exponent.val then .Greater
    else if (compareSignificantOctets digits (written.take (stop.val - first.val))).val < 0 then .Less
    else if 0 < (compareSignificantOctets digits (written.take (stop.val - first.val))).val then .Greater
    else .Equal)

/-- `lex.compare_integer` on a positive nonzero number against a positive integer. -/
theorem compare_integer_pos_spec {number : lex.Number} {source : Slice U8} {integer : U64}
    {digits : List U8}
    (nonzero : number.magnitude = .Nonzero) (sign : number.sign = .Positive)
    (pos : integer ≠ 0#u64)
    (run : SignificandDigits source number.point number.last number.first digits) :
    Nonempty (CompareIntegerPos number source integer digits) := by
  have positive : 0 < integer.val := by
    have nonzeroValue : integer.val ≠ 0 := fun equal => pos (UScalar.eq_of_val_eq equal)
    omega
  have twenty : (20#usize : Usize).val = 20 := by scalar_tac
  have fits : integer.val < 10 ^ (20#usize : Usize).val := by
    have top : integer.val ≤ U64.max := by scalar_tac
    rw [twenty]
    scalar_tac
  obtain ⟨⟨first, out⟩, writeRun, ⟨writtenSpec⟩⟩ :=
    Runtime.ok_value (write_digits_loop_spec integer (Array.repeat 20#usize 48#u8) 20#usize fits
      (by scalar_tac))
  obtain ⟨stop, endRun, endSpec⟩ :=
    Runtime.ok_value (significant_end_loop_spec out 20#usize (by scalar_tac))
  have stopLe := endSpec.stopLe
  have zeros := endSpec.zeros
  have last := endSpec.last
  let written := writtenSpec.written
  have total : first.val + written.length = 20 := by simpa [twenty] using writtenSpec.lengthEq
  have outVal : out.val = List.replicate first.val 48#u8 ++ written := by
    have shape' : out.val = (Array.repeat 20#usize 48#u8).val.take first.val ++ written ++
        (Array.repeat 20#usize 48#u8).val.drop (20#usize : Usize).val := writtenSpec.shape
    rw [shape', Array.repeat_val, twenty, List.take_replicate, List.drop_replicate,
      Nat.min_eq_left (by omega)]
    simp
  have leading := writtenSpec.leading positive
  have firstLt20 : first.val < 20 := by
    obtain ⟨d, hd, _⟩ := leading
    cases hw : writtenSpec.written with
    | nil => simp [hw] at hd
    | cons _ _ =>
      have lenPos : 0 < written.length := by simp [written, hw]
      omega
  have firstLtStop : first.val < stop.val := by
    by_contra notLt
    have geStop : stop.val ≤ first.val := Nat.le_of_not_gt notLt
    have atFirst := zeros first.val geStop (by rw [twenty]; exact firstLt20)
    obtain ⟨d, hd, dGt⟩ := leading
    cases hw : writtenSpec.written with
    | nil => simp [hw] at hd
    | cons head rest =>
      rw [hw, List.head?_cons] at hd
      have headEq : head = d := Option.some.inj hd
      rw [outVal] at atFirst
      have hw' : written = head :: rest := hw
      rw [hw'] at atFirst
      have readFirst : (List.replicate first.val 48#u8 ++ head :: rest)[first.val]? = some head := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [readFirst] at atFirst
      have eq48 : head = 48#u8 := Option.some.inj atFirst
      rw [headEq] at eq48
      rw [eq48] at dGt
      exact absurd dGt (by decide)
  obtain ⟨scale, scaleRun, scaleSpec⟩ :=
    Runtime.ok_value (UScalar.sub_spec (x := 19#usize) (y := first) (by scalar_tac))
  have scaleVal : scale.val = 19 - first.val := by
    have := scaleSpec.1
    scalar_tac
  have exponentVal : (UScalar.hcast .I16 scale).val = (scale.val : Int) := by
    have spec := UScalar.hcast_inBounds_spec .I16 scale (by scalar_tac)
    simpa [lift] using spec
  have outLength : out.val.length = 20 := by
    have := out.property
    scalar_tac
  obtain ⟨limit, limitRun, limitSpec⟩ := Runtime.ok_value
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨first, stop⟩ out.to_slice
      (by scalar_tac) (by scalar_tac))
  have limitVal := limitSpec.1
  have limitDigits : limit.val = written.take (stop.val - first.val) := by
    rw [limitVal, Array.val_to_slice, outVal]
    simp [List.slice]
  have compared := compare_significands_refines (source := source) (limit := limit)
    (mantissa := lex.Mantissa.mk number.first number.last number.point number.«end») run
  have resultEq : lex.compare_integer number source integer = ok (
      if number.exponent.val < (scale.val : Int) then .Less
      else if (scale.val : Int) < number.exponent.val then .Greater
      else if (compareSignificantOctets digits (written.take (stop.val - first.val))).val < 0 then .Less
      else if 0 < (compareSignificantOctets digits (written.take (stop.val - first.val))).val then .Greater
      else .Equal) := by
    rw [limitDigits] at compared
    simp only [lex.compare_integer, nonzero, sign, pos, bind_ok, ↓reduceIte, Bool.false_eq_true,
      lex.write_digits, writeRun]
    simp only [uncurry_apply_pair]
    simp only [lex.significant_end, endRun, scaleRun, bind_ok, lift, IScalar.lt_equiv, exponentVal,
      core.array.Array.index, core.ops.index.IndexSlice,
      Slice.index_SliceIndexRangeUsizeSliceInst, limitRun, compared]
    have zeroVal : (0#i8 : I8).val = 0 := rfl
    rw [zeroVal]
    by_cases h1 : number.exponent.val < (scale.val : Int)
    · simp [h1]
    · by_cases h2 : (scale.val : Int) < number.exponent.val
      · simp [h1, h2]
      · by_cases h3 : (compareSignificantOctets digits (written.take (stop.val - first.val))).val < 0
        · simp [h1, h2, h3]
        · by_cases h4 : 0 < (compareSignificantOctets digits (written.take (stop.val - first.val))).val
          · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]
  exact ⟨{
    first := first
    stop := stop
    scale := scale
    written := written
    out := out
    total := total
    outVal := outVal
    decimal := writtenSpec.decimal
    value := writtenSpec.valueEq
    leading := leading
    stopLe := by simpa [twenty] using stopLe
    zeros := fun index low high => zeros index low (by rw [twenty]; exact high)
    last := last
    scaleVal := scaleVal
    resultEq := resultEq
  }⟩

/-- `compare_number` reduces to `lex.compare_integer` once `lex.scan_number` succeeds. -/
theorem compare_number_ok {source : Slice U8} {start : Usize} {number : lex.Number}
    (scanned : lex.scan_number source start = ok (.Ok number)) (integer : U64)
    {ord : Order} (compared : lex.compare_integer number source integer = ok ord) :
    compare_number source start integer = ok (.Ok ord) := by
  simp only [compare_number, scanned, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, compared]

end JsonProtoSpec
