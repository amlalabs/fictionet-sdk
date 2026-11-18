module

public import FictionetProtoJose.Groups.indexed_ascii_eq_loop
public import FictionetProtoJose.Groups.indexed_copy_ascii_loop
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

private theorem translated_non_ascii_escape (input : Slice U8) (cursor : Usize)
    {first second third final nibble : U8}
    (slash : input.val[cursor.val]? = some 92#u8)
    (letter : input.val[cursor.val + 1]? = some 117#u8)
    (firstDigit : input.val[cursor.val + 2]? = some first)
    (secondDigit : input.val[cursor.val + 3]? = some second)
    (thirdDigit : input.val[cursor.val + 4]? = some third)
    (fourthDigit : input.val[cursor.val + 5]? = some final)
    (nonAscii : first ≠ 48#u8 ∨ second ≠ 48#u8 ∨ (HexDigit third nibble ∧ 7#u8 < nibble)) :
    indexed.ascii_byte input cursor = ok (.Err Error.Json) := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp fourthDigit
  obtain ⟨atLetter, letterStep, readLetter⟩ := load_advance input cursor 1#usize 117#u8 letter
  obtain ⟨atFirst, firstStep, readFirst⟩ := load_advance input cursor 2#usize first firstDigit
  obtain ⟨atSecond, secondStep, readSecond⟩ := load_advance input cursor 3#usize second secondDigit
  obtain ⟨atThird, thirdStep, readThird⟩ := load_advance input cursor 4#usize third thirdDigit
  obtain ⟨remaining, remainingRun, remainingVal, _⟩ := ok_of_spec
    (Usize.sub_spec (x := input.len) (y := cursor) (by scalar_tac))
  have roomTwo : ¬ remaining.val ≤ 1 := by scalar_tac
  have roomSix : ¬ remaining.val < 6 := by scalar_tac
  have readSlash : input.index_usize cursor = ok 92#u8 := by simp [Slice.index_usize, slash]
  simp [indexed.ascii_byte, readSlash, remainingRun, roomTwo, letterStep, readLetter]
  change indexed.unicode_ascii input cursor = ok (.Err Error.Json)
  by_cases firstZero : first = 48#u8
  · by_cases secondZero : second = 48#u8
    · obtain ⟨hex, high⟩ := nonAscii.resolve_left (not_not_intro firstZero)
        |>.resolve_left (not_not_intro secondZero)
      have highVal : 7 < nibble.val := by scalar_tac
      simp [indexed.unicode_ascii, remainingRun, firstStep, readFirst, firstZero,
        secondStep, readSecond, secondZero, thirdStep, readThird, translated_hex hex,
        core.result.Result.Insts.CoreOpsTry.branch, highVal]
    · have different : second.val ≠ 48 := by scalar_tac
      simp [indexed.unicode_ascii, remainingRun, firstStep, readFirst, firstZero,
        secondStep, readSecond, different]
  · have different : first.val ≠ 48 := by scalar_tac
    simp [indexed.unicode_ascii, remainingRun, firstStep, readFirst, different]

/-- A raw string prefix whose next character cannot be represented as ASCII.
For a surrogate pair, the first escape already suffices for refusal. -/
inductive NonAsciiHead (bytes : List U8) (start : Nat) : Prop where
  | literal {octet} (read : bytes[start]? = some octet) (high : 127#u8 < octet)
  | unicode {first second third final nibble}
      (slash : bytes[start]? = some 92#u8) (letter : bytes[start + 1]? = some 117#u8)
      (firstDigit : bytes[start + 2]? = some first) (secondDigit : bytes[start + 3]? = some second)
      (thirdDigit : bytes[start + 4]? = some third) (fourthDigit : bytes[start + 5]? = some final)
      (high : first ≠ 48#u8 ∨ second ≠ 48#u8 ∨ (HexDigit third nibble ∧ 7#u8 < nibble))

theorem NonAsciiHead.realizes {input : Slice U8} {cursor : Usize}
    (head : NonAsciiHead input.val cursor.val) :
    cursor.val < input.val.length ∧ indexed.ascii_byte input cursor = ok (.Err Error.Json) := by
  cases head with
  | literal read high =>
    exact ⟨(List.getElem?_eq_some_iff.mp read).1, translated_non_ascii_literal input cursor _ read high⟩
  | unicode slash letter firstDigit secondDigit thirdDigit fourthDigit high =>
    exact ⟨(List.getElem?_eq_some_iff.mp slash).1,
      translated_non_ascii_escape input cursor slash letter firstDigit secondDigit thirdDigit
        fourthDigit high⟩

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

private theorem copy_ascii_loop {input : Slice U8} {cursor : Usize} {decoded : List U8} {checks}
    (spelling : Spelling input cursor (some decoded) checks) (output : Slice U8) (pos : Usize)
    (room : pos.val + decoded.length ≤ output.val.length) :
    ∃ ending result, indexed.copy_ascii_loop input output cursor pos = ok (.Ok ending, result) ∧
      ending.val = pos.val + decoded.length ∧
      result.val = output.val.take pos.val ++ decoded ++ output.val.drop ending.val := by
  generalize decodedEq : (some decoded : Option (List U8)) = text at spelling
  induction spelling generalizing decoded output pos with
  | @endOfInput cursor atEnd =>
    have done : ¬ cursor < input.len := by scalar_tac
    simp only [Option.some.injEq] at decodedEq
    subst decoded
    exact ⟨pos, output, by simp [indexed.copy_ascii_loop, done], by simp, by simp⟩
  | rejected => contradiction
  | @byte cursor next octet tail checks forward fits run rest ih =>
    cases tail with
    | none => contradiction
    | some tail =>
      simp only [Option.map_some, Option.some.injEq] at decodedEq
      subst decoded
      have beforeEnd : cursor < input.len := by scalar_tac
      have slot : pos.val < output.val.length := by simp at room; omega
      have notFull : pos ≠ output.len := by scalar_tac
      obtain ⟨updated, write, rfl⟩ := ok_of_spec (Slice.update_spec output pos octet slot)
      obtain ⟨posNext, step, posVal⟩ := advance output pos 1#usize (by simp; omega)
      change posNext.val = pos.val + 1 at posVal
      have nextRoom : posNext.val + tail.length ≤ (output.set pos octet).val.length := by
        rw [Slice.set_val_eq, List.length_set]
        simp only [List.length_cons] at room
        omega
      obtain ⟨ending, result, runs, endVal, resultVal⟩ := ih (output.set pos octet) posNext nextRoom rfl
      refine ⟨ending, result, ?_, ?_, ?_⟩
      · rw [indexed.copy_ascii_loop]
        simp [beforeEnd, notFull, run, core.result.Result.Insts.CoreOpsTry.branch, write, step, runs]
      · simp only [List.length_cons]
        omega
      · let written := output.val.take pos.val ++ [octet]
        have setShape : (output.set pos octet).val = written ++ output.val.drop posNext.val := by
          rw [Slice.set_val_eq, List.set_eq_take_append_cons_drop]
          simp [written, posVal, List.append_assoc, Nat.not_le_of_lt slot]
        have prefixLength : written.length = posNext.val := by
          simp [written, posVal, Nat.min_eq_left (Nat.le_of_lt slot)]
        have takeUpdated : (output.set pos octet).val.take posNext.val = written := by
          rw [setShape, ← prefixLength]
          exact List.take_left
        have dropUpdated : (output.set pos octet).val.drop ending.val = output.val.drop ending.val := by
          rw [setShape, List.drop_append, List.drop_of_length_le (by omega : written.length ≤ ending.val),
            List.nil_append, List.drop_drop, prefixLength,
            show posNext.val + (ending.val - posNext.val) = ending.val by omega]
        rw [resultVal, takeUpdated, dropUpdated]
        simp [written, List.append_assoc]

/-- The translated ASCII copier initializes precisely the unescaped string
prefix and leaves the caller's remaining output buffer intact. -/
theorem translated_copy_ascii {input : Slice U8} {decoded : List U8}
    (spelling : AsciiSpelling input.val 0 decoded) (output : Slice U8)
    (room : decoded.length ≤ output.val.length) :
    ∃ ending result, indexed.copy_ascii input output = ok (.Ok ending, result) ∧
      ending.val = decoded.length ∧ result.val = decoded ++ output.val.drop ending.val := by
  simpa [indexed.copy_ascii] using copy_ascii_loop
    (spelling.realizes (cursor := 0#usize)) output 0#usize (by simpa)

/-- An ASCII prefix followed by a raw non-ASCII character. The remaining
characters are irrelevant to an ASCII-only comparison or copy. -/
inductive NonAsciiSpelling (bytes : List U8) : Nat → Nat → Prop where
  | nonAscii {start} (head : NonAsciiHead bytes start) : NonAsciiSpelling bytes start 1
  | scalar {start stop octet checks} (head : AsciiScalar bytes start stop octet)
      (rest : NonAsciiSpelling bytes stop checks) : NonAsciiSpelling bytes start (checks + 1)

theorem NonAsciiSpelling.realizes {input : Slice U8} {cursor : Usize} {checks}
    (spelling : NonAsciiSpelling input.val cursor.val checks) :
    Spelling input cursor none checks := by
  generalize cursorVal : cursor.val = start at spelling
  induction spelling generalizing cursor with
  | nonAscii head =>
    rw [← cursorVal] at head
    obtain ⟨room, run⟩ := head.realizes
    exact .rejected room run
  | scalar head _ ih =>
    rw [← cursorVal] at head
    obtain ⟨next, nextVal, forward, fits, run⟩ := head.realizes
    exact .byte forward fits run (ih nextVal)

/-- Any non-ASCII character after the ASCII prefix prevents a comparison
match, including when the non-ASCII character is written as a JSON escape. -/
theorem translated_non_ascii_spelling {input expected : Slice U8} {checks}
    (spelling : NonAsciiSpelling input.val 0 checks) :
    indexed.ascii_eq input expected = ok false ∧ checks ≤ input.val.length + 1 := by
  simpa using translated_ascii_eq (expected := expected)
    (spelling.realizes (cursor := 0#usize))

def IsAscii (bytes : List U8) : Prop := ∀ octet ∈ bytes, octet ≤ 127#u8

theorem IsAscii.of_all {bytes : List U8}
    (all : bytes.all (fun octet => decide (octet ≤ 127#u8)) = true) : IsAscii bytes := by
  intro octet member
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp all octet member

/-- What the ASCII comparator needs from a UTF-8 string decoder. A string
containing a non-ASCII scalar has a non-ASCII octet in its decoded UTF-8. -/
inductive DecodedSpelling (bytes : List U8) : List U8 → Prop where
  | ascii (spelling : AsciiSpelling bytes 0 decoded) : DecodedSpelling bytes decoded
  | nonAscii (spelling : NonAsciiSpelling bytes 0 checks) (nonAscii : ¬ IsAscii decoded) :
      DecodedSpelling bytes decoded

theorem DecodedSpelling.compares {input expected : Slice U8} {decoded : List U8}
    (spelling : DecodedSpelling input.val decoded) (query : IsAscii expected.val) :
    indexed.ascii_eq input expected = ok (decide (decoded = expected.val)) := by
  cases spelling with
  | ascii spelling => exact (translated_ascii_spelling (expected := expected) spelling).1
  | nonAscii spelling nonAscii =>
    have different : decoded ≠ expected.val := by
      intro equal
      exact nonAscii (by simpa only [equal] using query)
    simpa [different] using (translated_non_ascii_spelling (expected := expected) spelling).1

private theorem copy_room_of_success {input : Slice U8} {cursor : Usize} {text : Option (List U8)} {checks : Nat}
    (spelling : Spelling input cursor text checks) (output : Slice U8) (pos : Usize)
    (posFits : pos.val ≤ output.val.length) {ending : Usize} {final : Slice U8}
    (copied : indexed.copy_ascii_loop input output cursor pos = ok (.Ok ending, final)) :
    ∃ decoded, text = some decoded ∧ pos.val + decoded.length ≤ output.val.length := by
  induction spelling generalizing output pos with
  | endOfInput => exact ⟨[], rfl, by simpa using posFits⟩
  | @rejected atByte within read =>
    have more : atByte < input.len := by scalar_tac
    rw [indexed.copy_ascii_loop] at copied
    by_cases full : pos = output.len
    · simp [more, full] at copied
    · simp [more, full, read, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at copied
  | @byte cursor next octet tail checks forward fits read rest ih =>
    have more : cursor < input.len := by scalar_tac
    by_cases full : pos = output.len
    · simp [indexed.copy_ascii_loop, more, full] at copied
    · have slot : pos.val < output.val.length := by scalar_tac
      obtain ⟨updated, write, same⟩ := ok_of_spec (Slice.update_spec output pos octet slot)
      obtain ⟨nextPos, moved, movedVal⟩ := advance output pos 1#usize (by simp; omega)
      have size : updated.val.length = output.val.length := by rw [same, Slice.set_val_eq, List.length_set]
      have nextFits : nextPos.val ≤ updated.val.length := by scalar_tac
      rw [indexed.copy_ascii_loop] at copied
      simp [more, full, read, core.result.Result.Insts.CoreOpsTry.branch, write, moved] at copied
      obtain ⟨decoded, rfl, room⟩ := ih updated nextPos nextFits copied
      exact ⟨octet :: decoded, rfl, by simp only [List.length_cons]; scalar_tac⟩

/-- A successful copy of a decoded JSON string writes its exact ASCII
bytes through the reported count and retains the unused output suffix. -/
theorem DecodedSpelling.copy_sound {input output final : Slice U8} {decoded : List U8} {ending : Usize}
    (spelling : DecodedSpelling input.val decoded)
    (copied : indexed.copy_ascii input output = ok (.Ok ending, final)) :
    ending.val = decoded.length ∧ final.val = decoded ++ output.val.drop ending.val := by
  cases spelling with
  | ascii source =>
    obtain ⟨text, equal, room⟩ := copy_room_of_success
      (source.realizes (cursor := 0#usize)) output 0#usize (by simp) copied
    have same : decoded = text := Option.some.inj equal
    subst text
    obtain ⟨count, buffer, expected, length, bytes⟩ := translated_copy_ascii source output (by simpa using room)
    have pair := ok_injective (expected.symm.trans copied)
    have countEq : count = ending := core.result.Result.Ok.inj (congrArg Prod.fst pair)
    have bufferEq : buffer = final := congrArg Prod.snd pair
    simpa [countEq, bufferEq] using And.intro length bytes
  | nonAscii source _ =>
    obtain ⟨_, impossible, _⟩ := copy_room_of_success
      (source.realizes (cursor := 0#usize)) output 0#usize (by simp) copied
    cases impossible

/-- One entry per visited copy-loop state, including the terminal check. -/
inductive AsciiCopyChecks (input : Slice U8) : Slice U8 → Usize → Usize → Nat → Prop where
  | endOfInput {output cursor pos} (done : input.len ≤ cursor) : AsciiCopyChecks input output cursor pos 1
  | full {output cursor} (more : cursor < input.len) : AsciiCopyChecks input output cursor output.len 1
  | rejected {output cursor pos} (more : cursor < input.len) (room : pos < output.len)
      (read : indexed.ascii_byte input cursor = ok (.Err Error.Json)) : AsciiCopyChecks input output cursor pos 1
  | copied {output updated cursor pos nextCursor nextPos octet checks}
      (more : cursor < input.len) (room : pos < output.len)
      (read : indexed.ascii_byte input cursor = ok (.Ok (nextCursor, octet)))
      (write : Slice.update output pos octet = ok updated) (moved : pos + 1#usize = ok nextPos)
      (rest : AsciiCopyChecks input updated nextCursor nextPos checks) :
      AsciiCopyChecks input output cursor pos (checks + 1)

/-- Copying a complete spelling returns and performs at most one loop
check per remaining output slot and one terminal check. -/
theorem Spelling.copy_returns {input : Slice U8} {cursor : Usize} {decoded checks}
    (spelling : Spelling input cursor decoded checks) (output : Slice U8) (pos : Usize)
    (posFits : pos.val ≤ output.val.length) :
    ∃ status final, indexed.copy_ascii_loop input output cursor pos = ok (status, final) ∧
      final.val.length = output.val.length ∧ ∃ rounds,
        AsciiCopyChecks input output cursor pos rounds ∧ rounds ≤ output.val.length - pos.val + 1 := by
  induction spelling generalizing output pos with
  | @endOfInput cursor done =>
    have endReached : ¬ cursor < input.len := by scalar_tac
    exact ⟨.Ok pos, output, by rw [indexed.copy_ascii_loop]; simp [endReached], rfl,
      1, .endOfInput (by scalar_tac), by omega⟩
  | @rejected cursor more read =>
    have inside : cursor < input.len := by scalar_tac
    by_cases full : pos = output.len
    · subst pos
      exact ⟨.Err .Capacity, output, by rw [indexed.copy_ascii_loop]; simp [inside], rfl, 1, .full inside, by omega⟩
    · exact ⟨.Err .Json, output, by rw [indexed.copy_ascii_loop]; simp [inside, full, read,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], rfl,
        1, .rejected inside (by scalar_tac) read, by omega⟩
  | @byte cursor next octet tail checks forward fits read rest ih =>
    have inside : cursor < input.len := by scalar_tac
    by_cases full : pos = output.len
    · subst pos
      exact ⟨.Err .Capacity, output, by rw [indexed.copy_ascii_loop]; simp [inside], rfl, 1, .full inside, by omega⟩
    · have slot : pos.val < output.val.length := by scalar_tac
      obtain ⟨updated, write, update⟩ := ok_of_spec (Slice.update_spec output pos octet slot)
      obtain ⟨nextPos, moved, movedVal⟩ := advance output pos 1#usize (by simp; omega)
      have size : updated.val.length = output.val.length := by rw [update, Slice.set_val_eq, List.length_set]
      obtain ⟨status, final, run, same, rounds, trace, budget⟩ := ih updated nextPos (by scalar_tac)
      exact ⟨status, final, by rw [indexed.copy_ascii_loop]; simp [inside, full, read, write, moved, run,
        core.result.Result.Insts.CoreOpsTry.branch], same.trans size,
        rounds + 1, .copied inside (by scalar_tac) read write moved trace, by scalar_tac⟩

theorem DecodedSpelling.copy_returns {input : Slice U8} {decoded : List U8}
    (spelling : DecodedSpelling input.val decoded) (output : Slice U8) :
    ∃ status final, indexed.copy_ascii input output = ok (status, final) ∧
      final.val.length = output.val.length ∧ ∃ rounds,
        AsciiCopyChecks input output 0#usize 0#usize rounds ∧ rounds ≤ output.val.length + 1 := by
  cases spelling with
  | ascii source =>
    simpa using (source.realizes (cursor := 0#usize)).copy_returns output 0#usize (by simp)
  | nonAscii source _ =>
    simpa using (source.realizes (cursor := 0#usize)).copy_returns output 0#usize (by simp)

end JoseAsciiAgreement
