module

public import FictionetProtoJose.Groups.indexed_ascii_eq_loop
public import WirePrelude
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_jose

namespace JoseAsciiAgreement

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem advance (input : Slice U8) (cursor offset : Usize)
    (fits : cursor.val + offset.val ≤ input.val.length) :
    ∃ next : Usize, cursor + offset = ok next ∧ next.val = cursor.val + offset.val :=
  ok_of_spec (Usize.add_spec (by have := Slice.length_ineq input; scalar_tac))

theorem translated_ascii_literal (input : Slice U8) (cursor : Usize) (octet : U8)
    (read : input.val[cursor.val]? = some octet) (ascii : octet ≤ 127#u8)
    (ordinary : octet ≠ 92#u8) :
    ∃ next : Usize, next.val = cursor.val + 1 ∧
      indexed.ascii_byte input cursor = ok (.Ok (next, octet)) := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨next, run, nextVal⟩ := advance input cursor 1#usize (by simp; omega)
  have load : input.index_usize cursor = ok octet := by simp [Slice.index_usize, read]
  have asciiVal : ¬ 127 < octet.val := by scalar_tac
  have notSlash : octet.val ≠ 92 := by scalar_tac
  exact ⟨next, nextVal, by simp [indexed.ascii_byte, load, asciiVal, notSlash, run]⟩

theorem translated_non_ascii_literal (input : Slice U8) (cursor : Usize) (octet : U8)
    (read : input.val[cursor.val]? = some octet) (nonAscii : 127#u8 < octet) :
    indexed.ascii_byte input cursor = ok (.Err Error.Json) := by
  have load : input.index_usize cursor = ok octet := by simp [Slice.index_usize, read]
  have nonAsciiVal : 127 < octet.val := by scalar_tac
  simp [indexed.ascii_byte, load, nonAsciiVal]

/-- JSON's two-byte string escapes, including escaped slash in general mode. -/
inductive ShortEscape : U8 → U8 → Prop where
  | quote : ShortEscape 34#u8 34#u8
  | backslash : ShortEscape 92#u8 92#u8
  | slash : ShortEscape 47#u8 47#u8
  | backspace : ShortEscape 98#u8 8#u8
  | tab : ShortEscape 116#u8 9#u8
  | newline : ShortEscape 110#u8 10#u8
  | formfeed : ShortEscape 102#u8 12#u8
  | carriageReturn : ShortEscape 114#u8 13#u8

theorem translated_short_escape (input : Slice U8) (cursor : Usize) {code octet : U8}
    (escape : ShortEscape code octet)
    (slash : input.val[cursor.val]? = some 92#u8)
    (letter : input.val[cursor.val + 1]? = some code) :
    ∃ next : Usize, next.val = cursor.val + 2 ∧
      indexed.ascii_byte input cursor = ok (.Ok (next, octet)) := by
  have ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp letter
  obtain ⟨second, secondStep, secondVal⟩ := advance input cursor 1#usize (by simp; omega)
  obtain ⟨next, nextStep, nextVal⟩ := advance input cursor 2#usize (by simp; omega)
  obtain ⟨remaining, remainingRun, remainingVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := input.len) (y := cursor) (by scalar_tac))
  have room : ¬ remaining.val ≤ 1 := by scalar_tac
  have readSlash : input.index_usize cursor = ok 92#u8 := by simp [Slice.index_usize, slash]
  have readCode : input.index_usize second = ok code := by
    simp [Slice.index_usize, Slice.getElem?_Usize_eq, secondVal, letter]
  refine ⟨next, nextVal, ?_⟩
  cases escape <;>
    simp [indexed.ascii_byte, readSlash, remainingRun, room, secondStep, readCode, nextStep] <;> rfl

private theorem load_advance (input : Slice U8) (cursor offset : Usize) (byte : U8)
    (read : input.val[cursor.val + offset.val]? = some byte) :
    ∃ next : Usize, cursor + offset = ok next ∧ input.index_usize next = ok byte := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨next, run, nextVal⟩ := advance input cursor offset (by omega)
  exact ⟨next, run, by simp [Slice.index_usize, Slice.getElem?_Usize_eq, nextVal, read]⟩

/-- Refine the six-byte spelling of an ASCII Unicode escape, given its
decoded hexadecimal digits. -/
private theorem unicode_escape_of_hex (input : Slice U8) (cursor : Usize)
    (highCode lowCode high low : U8)
    (slash : input.val[cursor.val]? = some 92#u8)
    (letter : input.val[cursor.val + 1]? = some 117#u8)
    (firstZero : input.val[cursor.val + 2]? = some 48#u8)
    (secondZero : input.val[cursor.val + 3]? = some 48#u8)
    (firstDigit : input.val[cursor.val + 4]? = some highCode)
    (secondDigit : input.val[cursor.val + 5]? = some lowCode)
    (highRun : indexed.hex highCode = ok (.Ok high))
    (lowRun : indexed.hex lowCode = ok (.Ok low))
    (highFits : high ≤ 7#u8) (lowFits : low ≤ 15#u8) :
    ∃ next : Usize, ∃ octet : U8, next.val = cursor.val + 6 ∧
      octet.val = 16 * high.val + low.val ∧
      indexed.ascii_byte input cursor = ok (.Ok (next, octet)) := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp secondDigit
  obtain ⟨atLetter, letterStep, readLetter⟩ := load_advance input cursor 1#usize 117#u8 letter
  obtain ⟨atFirstZero, firstZeroStep, readFirstZero⟩ :=
    load_advance input cursor 2#usize 48#u8 firstZero
  obtain ⟨atSecondZero, secondZeroStep, readSecondZero⟩ :=
    load_advance input cursor 3#usize 48#u8 secondZero
  obtain ⟨atHigh, highStep, readHigh⟩ := load_advance input cursor 4#usize highCode firstDigit
  obtain ⟨atLow, lowStep, readLow⟩ := load_advance input cursor 5#usize lowCode secondDigit
  obtain ⟨next, nextStep, nextVal⟩ := advance input cursor 6#usize (by simp; omega)
  obtain ⟨remaining, remainingRun, remainingVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := input.len) (y := cursor) (by scalar_tac))
  obtain ⟨shifted, mul, shiftedVal⟩ :=
    ok_of_spec (U8.mul_spec (x := high) (y := 16#u8) (by scalar_tac))
  obtain ⟨octet, add, octetVal⟩ :=
    ok_of_spec (U8.add_spec (x := shifted) (y := low) (by scalar_tac))
  have roomTwo : ¬ remaining.val ≤ 1 := by scalar_tac
  have roomSix : ¬ remaining.val < 6 := by scalar_tac
  have readSlash : input.index_usize cursor = ok 92#u8 := by simp [Slice.index_usize, slash]
  refine ⟨next, octet, nextVal, ?_, ?_⟩
  · simpa [shiftedVal, Nat.mul_comm] using octetVal
  · simp [indexed.ascii_byte, readSlash, remainingRun, roomTwo, letterStep, readLetter]
    change indexed.unicode_ascii input cursor = ok (.Ok (next, octet))
    have highRoom : ¬ 7 < high.val := by scalar_tac
    simp [indexed.unicode_ascii, remainingRun, roomSix, firstZeroStep, readFirstZero, secondZeroStep,
      readSecondZero, highStep, readHigh, highRun, core.result.Result.Insts.CoreOpsTry.branch,
      highRoom, lowStep, readLow, lowRun, nextStep, mul, add]

/-- The general-mode JSON lexer accepts decimal digits and either letter case. -/
inductive HexDigit : U8 → U8 → Prop where
  | decimal (n : Fin 10) : HexDigit (Wire.byte (48 + n.val)) (Wire.byte n.val)
  | capital (n : Fin 6) : HexDigit (Wire.byte (65 + n.val)) (Wire.byte (10 + n.val))
  | lowercase (n : Fin 6) : HexDigit (Wire.byte (97 + n.val)) (Wire.byte (10 + n.val))

private theorem hex_letter (code lower digit : U8)
    (notDecimal : 57 < code.val) (fold : (code ||| 32#u8) = lower)
    (lo : 97 ≤ lower.val) (hi : lower.val ≤ 102) (digitVal : digit.val = lower.val - 97 + 10) :
    indexed.hex code = ok (.Ok digit) := by
  obtain ⟨delta, sub, deltaVal, _⟩ :=
    ok_of_spec (U8.sub_spec (x := lower) (y := 97#u8) (by scalar_tac))
  obtain ⟨answer, add, answerVal⟩ :=
    ok_of_spec (U8.add_spec (x := delta) (y := 10#u8) (by scalar_tac))
  have eq : answer = digit := UScalar.eq_of_val_eq (by scalar_tac)
  have first : 48 ≤ code.val := by omega
  have second : ¬ code.val ≤ 57 := by omega
  simp [indexed.hex, first, second, fold, lift, lo, hi, sub, add, eq]

theorem translated_hex {code nibble : U8} (digit : HexDigit code nibble) :
    indexed.hex code = ok (.Ok nibble) := by
  cases digit with
  | decimal n =>
    have codeVal : (Wire.byte (48 + n.val)).val = 48 + n.val := by
      simp [Wire.byte_val, Nat.mod_eq_of_lt (by omega : 48 + n.val < 256)]
    have nibbleVal : (Wire.byte n.val).val = n.val := by
      simp [Wire.byte_val, Nat.mod_eq_of_lt (by omega : n.val < 256)]
    obtain ⟨answer, sub, rawVal, _⟩ :=
      ok_of_spec (U8.sub_spec (x := Wire.byte (48 + n.val)) (y := 48#u8) (by scalar_tac))
    have eq : answer = Wire.byte n.val := UScalar.eq_of_val_eq (by scalar_tac)
    have lo : 48 ≤ (Wire.byte (48 + n.val)).val := by omega
    have hi : (Wire.byte (48 + n.val)).val ≤ 57 := by omega
    simp [indexed.hex, lo, hi, sub, eq]
  | capital n =>
    have fold : (Wire.byte (65 + n.val) ||| 32#u8) = Wire.byte (97 + n.val) := by
      fin_cases n <;> decide +kernel
    apply hex_letter _ _ _ _ fold
    all_goals fin_cases n <;> decide +kernel
  | lowercase n =>
    have fold : (Wire.byte (97 + n.val) ||| 32#u8) = Wire.byte (97 + n.val) := by
      fin_cases n <;> decide +kernel
    apply hex_letter _ _ _ _ fold
    all_goals fin_cases n <;> decide +kernel

theorem translated_unicode_escape (input : Slice U8) (cursor : Usize)
    (highCode lowCode high low : U8)
    (slash : input.val[cursor.val]? = some 92#u8)
    (letter : input.val[cursor.val + 1]? = some 117#u8)
    (firstZero : input.val[cursor.val + 2]? = some 48#u8)
    (secondZero : input.val[cursor.val + 3]? = some 48#u8)
    (firstDigit : input.val[cursor.val + 4]? = some highCode)
    (secondDigit : input.val[cursor.val + 5]? = some lowCode)
    (highDigit : HexDigit highCode high) (lowDigit : HexDigit lowCode low)
    (highFits : high ≤ 7#u8) :
    ∃ next : Usize, ∃ octet : U8, next.val = cursor.val + 6 ∧
      octet.val = 16 * high.val + low.val ∧
      indexed.ascii_byte input cursor = ok (.Ok (next, octet)) := by
  have lowFits : low ≤ 15#u8 := by
    cases lowDigit with
    | decimal n => fin_cases n <;> decide +kernel
    | capital n => fin_cases n <;> decide +kernel
    | lowercase n => fin_cases n <;> decide +kernel
  exact unicode_escape_of_hex input cursor highCode lowCode high low slash letter firstZero
    secondZero firstDigit secondDigit (translated_hex highDigit) (translated_hex lowDigit)
    highFits lowFits

/-- A complete sequence of translated byte decoder steps, or the successful
prefix up to the first rejected byte. The decoded list is absent on rejection. -/
inductive Spelling (input : Slice U8) : Usize → Option (List U8) → Nat → Prop where
  | endOfInput {cursor} (endPos : cursor.val = input.val.length) : Spelling input cursor (some []) 1
  | rejected {cursor} (room : cursor.val < input.val.length)
      (run : indexed.ascii_byte input cursor = ok (.Err Error.Json)) :
      Spelling input cursor none 1
  | byte {cursor next octet tail checks}
      (forward : cursor.val < next.val)
      (fits : next.val ≤ input.val.length)
      (run : indexed.ascii_byte input cursor = ok (.Ok (next, octet)))
      (rest : Spelling input next tail checks) :
      Spelling input cursor (tail.map (octet :: ·)) (checks + 1)

theorem Spelling.checks_bound {input : Slice U8} {cursor decoded checks}
    (spelling : Spelling input cursor decoded checks) :
    checks ≤ input.val.length - cursor.val + 1 := by
  induction spelling <;> omega

theorem Spelling.realizes {input expected : Slice U8} {cursor decoded checks}
    (spelling : Spelling input cursor decoded checks) (pos : Usize)
    (posFits : pos.val ≤ expected.val.length) :
    indexed.ascii_eq_loop input expected cursor pos = ok (decide (decoded = some
      (expected.val.drop pos.val))) := by
  induction spelling generalizing pos with
  | @endOfInput cursor endPos =>
    have atEnd : ¬ cursor < input.len := by scalar_tac
    have endIff : expected.val.drop pos.val = [] ↔ pos = expected.len := by
      rw [List.drop_eq_nil_iff]
      constructor
      · intro h
        apply UScalar.eq_of_val_eq
        change pos.val = expected.val.length
        omega
      · intro h
        simp [h]
    rw [indexed.ascii_eq_loop]
    simp [atEnd, eq_comm (a := []), endIff]
  | @rejected cursor room run =>
    have beforeEnd : cursor < input.len := by scalar_tac
    rw [indexed.ascii_eq_loop]
    by_cases full : pos = expected.len <;> simp [beforeEnd, full, run]
  | @byte cursor next octet tail checks forward fits run rest ih =>
    have beforeEnd : cursor < input.len := by scalar_tac
    rw [indexed.ascii_eq_loop]
    by_cases full : pos = expected.len
    · cases tail <;> simp [beforeEnd, full]
    · have remaining : pos.val < expected.val.length := by
        have unequal : pos.val ≠ expected.val.length := by
          intro equal
          exact full (UScalar.eq_of_val_eq equal)
        omega
      obtain ⟨posNext, posStep, posVal⟩ := advance expected pos 1#usize (by simp; omega)
      have load : expected.index_usize pos = ok expected.val[pos.val] := by
        rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem remaining]
      have split : expected.val.drop pos.val =
          expected.val[pos.val] :: expected.val.drop posNext.val := by
        rw [List.drop_eq_getElem_cons remaining]
        simp [posVal]
      have posNextFits : posNext.val ≤ expected.val.length := by scalar_tac
      have equalIff : octet.val = expected.val[pos.val].val ↔ octet = expected.val[pos.val] :=
        ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      cases tail <;>
        simp [beforeEnd, full, run, load, equalIff, posStep, ih posNext posNextFits, split]
      split <;> simp_all

theorem translated_ascii_eq {input expected : Slice U8} {decoded checks}
    (spelling : Spelling input 0#usize decoded checks) :
    indexed.ascii_eq input expected = ok (decide (decoded = some expected.val)) ∧
      checks ≤ input.val.length + 1 := by
  exact ⟨by simpa [indexed.ascii_eq] using spelling.realizes (expected := expected) 0#usize (by simp),
    by simpa using spelling.checks_bound⟩

/-- An ASCII scalar in the raw interior of a general-mode JSON string. -/
inductive AsciiScalar (bytes : List U8) : Nat → Nat → U8 → Prop where
  | literal {offset octet}
      (read : bytes[offset]? = some octet)
      (valid : 32#u8 ≤ octet) (ascii : octet ≤ 127#u8)
      (notQuote : octet ≠ 34#u8) (notSlash : octet ≠ 92#u8) :
      AsciiScalar bytes offset (offset + 1) octet
  | short {offset code octet}
      (escape : ShortEscape code octet)
      (slash : bytes[offset]? = some 92#u8)
      (letter : bytes[offset + 1]? = some code) :
      AsciiScalar bytes offset (offset + 2) octet
  | unicode {offset highCode lowCode high low octet}
      (slash : bytes[offset]? = some 92#u8)
      (letter : bytes[offset + 1]? = some 117#u8)
      (firstZero : bytes[offset + 2]? = some 48#u8)
      (secondZero : bytes[offset + 3]? = some 48#u8)
      (firstDigit : bytes[offset + 4]? = some highCode)
      (secondDigit : bytes[offset + 5]? = some lowCode)
      (highDigit : HexDigit highCode high) (lowDigit : HexDigit lowCode low)
      (highFits : high ≤ 7#u8) (decoded : octet.val = 16 * high.val + low.val) :
      AsciiScalar bytes offset (offset + 6) octet

theorem AsciiScalar.realizes {input : Slice U8} {cursor : Usize} {stop octet}
    (scalar : AsciiScalar input.val cursor.val stop octet) :
    ∃ next : Usize, next.val = stop ∧ cursor.val < next.val ∧ next.val ≤ input.val.length ∧
      indexed.ascii_byte input cursor = ok (.Ok (next, octet)) := by
  cases scalar with
  | literal read _ ascii _ notSlash =>
    obtain ⟨next, nextVal, run⟩ := translated_ascii_literal input cursor octet read ascii notSlash
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨next, nextVal, by omega, by omega, run⟩
  | short escape slash letter =>
    obtain ⟨next, nextVal, run⟩ := translated_short_escape input cursor escape slash letter
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp letter
    exact ⟨next, nextVal, by omega, by omega, run⟩
  | unicode slash letter firstZero secondZero firstDigit secondDigit highDigit lowDigit
      highFits decoded =>
    obtain ⟨next, actual, nextVal, actualVal, run⟩ :=
      translated_unicode_escape input cursor _ _ _ _ slash letter firstZero secondZero firstDigit
        secondDigit highDigit lowDigit highFits
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp secondDigit
    have equal : actual = octet := UScalar.eq_of_val_eq (actualVal.trans decoded.symm)
    exact ⟨next, nextVal, by omega, by omega, by simpa [equal] using run⟩

/-- Byte spellings of complete strings consisting entirely of ASCII scalars. -/
inductive AsciiSpelling (bytes : List U8) : Nat → List U8 → Prop where
  | endOfInput : AsciiSpelling bytes bytes.length []
  | scalar {start stop octet tail} (head : AsciiScalar bytes start stop octet)
      (rest : AsciiSpelling bytes stop tail) : AsciiSpelling bytes start (octet :: tail)

theorem AsciiSpelling.realizes {input : Slice U8} {cursor : Usize} {decoded}
    (spelling : AsciiSpelling input.val cursor.val decoded) :
    Spelling input cursor (some decoded) (decoded.length + 1) := by
  generalize cursorVal : cursor.val = start at spelling
  induction spelling generalizing cursor with
  | endOfInput => exact .endOfInput cursorVal
  | @scalar start stop octet tail head rest ih =>
    rw [← cursorVal] at head
    obtain ⟨next, nextVal, forward, fits, run⟩ := head.realizes
    exact .byte forward fits run (ih nextVal)

theorem translated_ascii_spelling {input expected : Slice U8} {decoded : List U8}
    (spelling : AsciiSpelling input.val 0 decoded) :
    indexed.ascii_eq input expected = ok (decide (decoded = expected.val)) ∧
      decoded.length + 1 ≤ input.val.length + 1 := by
  simpa using translated_ascii_eq (expected := expected)
    (spelling.realizes (cursor := 0#usize))

end JoseAsciiAgreement
