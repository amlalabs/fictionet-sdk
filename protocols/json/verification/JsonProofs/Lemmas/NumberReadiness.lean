module

public import JsonProofs.Lemmas.NumberNormalization

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem source_drop_head {source : Slice U8} {start : Nat} {byte : U8} {tail : List U8}
    (read : source.val.drop start = byte :: tail) : source.val[start]? = some byte := by
  simpa only [List.head?_drop, List.head?_cons] using congrArg List.head? read

private theorem take_decimal_run (digits tail : List U8)
    (decimal : ∀ byte ∈ digits, decimalOctet byte = true)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false) :
    (digits ++ tail).takeWhile decimalOctet = digits := by
  have stop : tail.takeWhile decimalOctet = [] := by
    cases tail with
    | nil => rfl
    | cons byte rest => simp only [List.takeWhile_cons, stopped byte rfl, Bool.false_eq_true, ↓reduceIte]
  rw [List.takeWhile_append_of_pos decimal, stop, List.append_nil]

/-- A canonical exponent with no marker consumes no bytes and contributes
zero. The source may end immediately after the mantissa. -/
theorem scan_omitted_exponent_ready (source : Slice U8) (start : Usize)
    (within : start.val ≤ source.length) (noLower : source.val[start.val]? ≠ some 101#u8)
    (noUpper : source.val[start.val]? ≠ some 69#u8) :
    lex.scan_exponent source start = ok (.Ok (lex.Exp.mk start 0#i128 .Canonical)) := by
  obtain ⟨result, returned, checked⟩ := Runtime.ok_value (scan_exponent_spec source start within)
  rw [returned]
  unfold ExponentResult at checked
  cases head : source.val[start.val]? with
  | none =>
    simp only [head] at checked
    rw [checked]
  | some byte =>
    have notMarker : ¬ (byte = 101#u8 ∨ byte = 69#u8) := by
      rintro (rfl | rfl) <;> contradiction
    simp only [head, notMarker, ↓reduceIte] at checked
    rw [checked]

structure WrittenExponentReady (start : Usize) (len : Nat) (value : Int) (exponent : lex.Exp) : Prop where
  end_eq : exponent.end.val = start.val + len
  value_eq : exponent.value.val = value
  canonical : exponent.spelling = .Canonical

/-- A lowercase exponent marker, optional minus, and a nonempty normalized
digit run followed by a nondigit produce the exact exponent and canonical
spelling. The accepted binary64 envelope is sufficient to rule out clipping. -/
theorem scan_written_exponent_ready (source : Slice U8) (start : Usize)
    (negative : Bool) (digits tail : List U8)
    (within : start.val ≤ source.length)
    (suffix : source.val.drop start.val = 101#u8 :: ((if negative then [45#u8] else []) ++ digits ++ tail))
    (nonempty : digits ≠ []) (nonzero : digits.head? ≠ some 48#u8)
    (decimal : ∀ byte ∈ digits, decimalOctet byte = true)
    (stopped : ∀ byte, tail.head? = some byte → decimalOctet byte = false)
    (value : Int) (exact : value = if negative then -(digits.foldl exactExponent 0) else digits.foldl exactExponent 0)
    (lower : -324 ≤ value) (upper : value ≤ 308) :
    WP.spec (lex.scan_exponent source start) (fun result =>
      ∃ exponent, result = .Ok exponent ∧
        WrittenExponentReady start (1 + (if negative then 1 else 0) + digits.length) value exponent) := by
  have marker := source_drop_head suffix
  have afterMarker : source.val.drop (start.val + 1) = (if negative then [45#u8] else []) ++ digits ++ tail := by
    simpa only [List.drop_drop, List.drop_one, List.tail_cons] using congrArg (List.drop 1) suffix
  have afterSign : source.val.drop (start.val + 1 + if negative then 1 else 0) = digits ++ tail := by
    cases negative
    · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.nil_append] using afterMarker
    · simpa only [↓reduceIte, List.singleton_append, List.cons_append, List.drop_drop, List.drop_succ_cons,
        List.drop_zero, List.nil_append] using
        congrArg (List.drop 1) afterMarker
  have signTests : (source.val[start.val + 1]? = some 45#u8 ↔ negative = true) ∧
      source.val[start.val + 1]? ≠ some 43#u8 := by
    cases negative with
    | true =>
      have minus : source.val[start.val + 1]? = some 45#u8 := source_drop_head afterMarker
      simp only [minus, ne_eq, Option.some.injEq]
      decide
    | false =>
      cases digits with
      | nil => contradiction
      | cons digit rest =>
        have read : source.val[start.val + 1]? = some digit := source_drop_head afterMarker
        have digitBounds : 48 ≤ digit.val ∧ digit.val ≤ 57 := by
          simpa only [decimalOctet, decide_eq_true_eq] using decimal digit (List.mem_cons_self ..)
        have notMinus : digit ≠ 45#u8 := by
          intro same
          rw [same] at digitBounds
          exact (by decide : ¬ (48 ≤ (45#u8).val)) digitBounds.1
        have notPlus : digit ≠ 43#u8 := by
          intro same
          rw [same] at digitBounds
          exact (by decide : ¬ (48 ≤ (43#u8).val)) digitBounds.1
        simp [read, notMinus, notPlus]
  have startDigits : exponentDigitStart source (start.val + 1) = start.val + 1 + if negative then 1 else 0 := by
    unfold exponentDigitStart
    simp only [signTests.2, signTests.1, false_or]
    cases negative <;> rfl
  have run : exponentDigits source (exponentDigitStart source (start.val + 1)) = digits := by
    rw [exponentDigits, startDigits, afterSign]
    exact take_decimal_run digits tail decimal stopped
  have lowerDigits : ∀ byte ∈ digits, 48 ≤ byte.val := by
    intro byte member
    have both : 48 ≤ byte.val ∧ byte.val ≤ 57 := by
      simpa only [decimalOctet, decide_eq_true_eq] using decimal byte member
    exact both.1
  have cutoff := exponent_cutoff_agrees digits source.length 0 lowerDigits (by omega) (by omega)
  simp only [add_zero] at cutoff
  apply WP.spec_mono (scan_exponent_spec source start within)
  intro result checked
  simp only [ExponentResult, marker, true_or, ↓reduceIte] at checked
  cases result with
  | Err error => exact (nonempty (by simpa only [run] using checked.2)).elim
  | Ok exponent =>
    have ending := checked.endEq
    have signed := checked.valueEq
    have spelling := checked.spellingEq
    rw [run] at ending signed spelling
    rw [startDigits] at ending
    change exponent.value.val = _ at signed
    simp only [signTests.1] at signed
    have arithmetic : exponent.value.val = value := by
      rcases cutoff with same | outside
      · cases negative <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
      · have hPos := outside.posOriginal
        have hNeg := outside.negOriginal
        cases negative <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have canonical : exponent.spelling = .Canonical := by
      have tests : source.val[start.val + 1]? ≠ some 43#u8 ∧ digits.head? ≠ some 48#u8 :=
        ⟨signTests.2, nonzero⟩
      simpa only [true_and, ite_eq_left tests] using spelling
    exact ⟨exponent, rfl, {
      end_eq := by omega
      value_eq := arithmetic
      canonical := canonical
    }⟩

end JsonProtoSpec
