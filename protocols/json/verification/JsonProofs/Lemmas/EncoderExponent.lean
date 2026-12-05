module

public import FictionetProtoJson.Groups.lex_emit_exponent_loop0
public import JsonProofs.Lemmas.EncoderWriter
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.Render
import all Init.Data.Repr

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

private def decimalByte (digit : Int) : U8 :=
  U8.ofNatCore ((48 + digit.toNat) % 256) (by change _ < 256; omega)

private theorem decimalByte_value (digit : Int) (bounded : digit < 10) :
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
      have ⟨position, length, maximum, _⟩ := bytes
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
      have ⟨position, length, maximum, _⟩ := bytes
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at position
      obtain ⟨next, finished, suffix⟩ := tail.2 original beforeDigits written restoreE
        (fun replacement => back (writerRestore writer replacement)) (by rw [maximum]; omega) (by omega)
      refine ⟨next, ?_, ?_⟩
      · rw [lex.emit_exponent_loop1, ite_eq_right nonzero]
        rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc, first]
        simpa [put, core.result.Result.Insts.CoreOpsTry.branch, rem, div, writerRestore, withOutput] using finished
      · rw [divisorVal] at bytes restVal
        exact bytes.append (restVal ▸ suffix)

private def exponentWidth (magnitude : Int) : Nat :=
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
    have ⟨posE, lenE, maxE, _⟩ := bytesE
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posE
    obtain ⟨minus, wroteSign, bytesSign⟩ := put_emission e 45#u8 (by rw [maxE]; omega) (by omega)
    have ⟨posSign, lenSign, maxSign, _⟩ := bytesSign
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posSign
    obtain ⟨magnitude, negated, magnitudeVal⟩ := ok_value
      (HNeg.hNeg.step exponent (by scalar_tac))
    let width := exponentWidth magnitude.val
    have widthEq : width = exponentWidth (-exponent.val) := by simp [width, magnitudeVal]
    let divisor := initialDivisor magnitude
    have loops := (exponent_loops width magnitude divisor (divisor_width magnitude)
      (by omega) (exponent_fits _ (by omega))).1
    let output := fun (w : encode.Writer) => let ⟨bytes, _, _⟩ := w; bytes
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
    have ⟨posE, lenE, maxE, _⟩ := bytesE
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at posE
    let width := exponentWidth exponent.val
    let divisor := initialDivisor exponent
    have loops := (exponent_loops width exponent divisor (divisor_width exponent)
      (by omega) (exponent_fits _ upper)).2
    let output := fun (w : encode.Writer) => let ⟨bytes, _, _⟩ := w; bytes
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

private theorem ascii_digit (digit : Nat) (fits : digit < 10) :
    String.utf8EncodeChar digit.digitChar = [UInt8.ofNat (48 + digit)] := by
  have values : digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨
      digit = 5 ∨ digit = 6 ∨ digit = 7 ∨ digit = 8 ∨ digit = 9 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem exponentDigits_agree (magnitude : Nat) (fits : magnitude < 1000) :
    (exponentDigits magnitude (exponentWidth magnitude)).map (fun byte => UInt8.ofNat byte.val) =
      (Nat.toDigits 10 magnitude).flatMap String.utf8EncodeChar := by
  have byte (digit : Nat) (valid : digit < 10) :
      UInt8.ofNat (decimalByte digit).val = UInt8.ofNat (48 + digit) := by
    rw [decimalByte_value _ (by omega)]
    rfl
  by_cases hundreds : 100 ≤ magnitude
  · have width : exponentWidth magnitude = 3 := by simp [exponentWidth, hundreds]
    rw [width, Nat.toDigits_of_base_le (by decide) (by omega),
      Nat.toDigits_of_base_le (by decide) (by omega), Nat.toDigits_of_lt_base (by omega)]
    have i100 : (10 : Int) ^ 2 = 100 := by decide
    have i10 : (10 : Int) ^ 1 = 10 := by decide
    have div100 : (magnitude : Int) / 100 = ((magnitude / 100 : Nat) : Int) := rfl
    have rem100 : (magnitude : Int) % 100 = ((magnitude % 100 : Nat) : Int) := rfl
    have div10 (n : Nat) : (n : Int) / 10 = ((n / 10 : Nat) : Int) := rfl
    have rem10 (n : Nat) : (n : Int) % 10 = ((n % 10 : Nat) : Int) := rfl
    simp only [exponentDigits, i100, i10, pow_zero, Int.ediv_one, List.map_cons,
      List.map_nil, div100, rem100, div10, rem10]
    have head : magnitude / 10 / 10 = magnitude / 100 := by omega
    have middle : magnitude / 10 % 10 = magnitude % 100 / 10 := by omega
    have tail : magnitude % 100 % 10 = magnitude % 10 := by omega
    simp only [head, middle, tail, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ascii_digit _ (by omega : magnitude / 100 < 10),
      ascii_digit _ (by omega : magnitude % 100 / 10 < 10), ascii_digit _ (by omega : magnitude % 10 < 10),
      byte _ (by omega : magnitude / 100 < 10), byte _ (by omega : magnitude % 100 / 10 < 10),
      byte _ (by omega : magnitude % 10 < 10)]
    rfl
  · by_cases tens : 10 ≤ magnitude
    · have width : exponentWidth magnitude = 2 := by simp [exponentWidth, hundreds, tens]
      rw [width, Nat.toDigits_of_base_le (by decide) tens, Nat.toDigits_of_lt_base (by omega)]
      have i10 : (10 : Int) ^ 1 = 10 := by decide
      have div10 : (magnitude : Int) / 10 = ((magnitude / 10 : Nat) : Int) := rfl
      have rem10 : (magnitude : Int) % 10 = ((magnitude % 10 : Nat) : Int) := rfl
      simp only [exponentDigits, i10, pow_zero, Int.ediv_one, List.map_cons,
        List.map_nil, div10, rem10, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ascii_digit _ (by omega : magnitude / 10 < 10),
        ascii_digit _ (by omega : magnitude % 10 < 10), byte _ (by omega : magnitude / 10 < 10),
        byte _ (by omega : magnitude % 10 < 10)]
      rfl
    · have width : exponentWidth magnitude = 1 := by simp [exponentWidth, hundreds, tens]
      rw [width, Nat.toDigits_of_lt_base (by omega)]
      simp (disch := omega) [exponentDigits, ascii_digit, byte]

private theorem exponentBytes_chars (exponent : Int) (lower : -1000 < exponent) (upper : exponent < 1000) :
    (exponentBytes exponent).map (fun byte => UInt8.ofNat byte.val) =
      (renderExponent exponent).flatMap String.utf8EncodeChar := by
  cases exponent with
  | ofNat magnitude =>
    cases magnitude with
    | zero => rfl
    | succ magnitude =>
      change ((magnitude + 1 : Nat) : Int) < 1000 at upper
      have fits : magnitude + 1 < 1000 := by omega
      have positive : 0 < ((magnitude + 1 : Nat) : Int) := by omega
      have nonzero : Int.ofNat (magnitude + 1) ≠ 0 := ne_of_gt positive
      have nonnegative : ¬ Int.ofNat (magnitude + 1) < 0 := not_lt_of_ge positive.le
      rw [exponentBytes, ite_eq_right nonzero, ite_eq_right nonnegative, renderExponent] <;> try omega
      have agrees := exponentDigits_agree (magnitude + 1) fits
      exact congrArg (101 :: ·) agrees
  | negSucc magnitude =>
    have fits : magnitude + 1 < 1000 := by omega
    have opposite : -Int.negSucc magnitude = (magnitude + 1 : Nat) := by omega
    rw [exponentBytes, ite_eq_right (by omega), ite_eq_left (by omega), opposite, renderExponent]
    exact congrArg (fun digits => 101 :: 45 :: digits) (exponentDigits_agree (magnitude + 1) fits)

end JsonProtoSpec.Runtime
