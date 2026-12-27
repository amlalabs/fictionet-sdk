module

public import FictionetProtoJson.Groups.lex_hex_quad_loop
public import JsonProofs.Record.Common
public import JsonProofs.Effect.Lex.Byte
public import JsonProofs.Effect.Lex.Utf8
import all FictionetProtoJson.Groups.lex_hex_quad_loop
import all FictionetProtoJson.Groups.lex_surrogate_pair
import all FictionetProtoJson.Groups.lex_unicode_escape_spelling
public import FictionetProtoJson.Groups.lex_surrogate_pair
public import FictionetProtoJson.Groups.lex_unicode_escape_spelling

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-! ### Hex quad decoding -/

private def HexResult (result : core.result.Result U32 fictionet_proto_json.Error) : Prop :=
  match result with
  | .Ok code => code.val < 65536
  | .Err _ => True

private theorem hex_quad_loop_spec (input : Slice U8) (start cursor : Usize) (scalar : U32)
    (room : start.val + 4 ≤ input.length) (afterStart : start.val ≤ cursor.val)
    (beforeEnd : cursor.val ≤ start.val + 4) (accumulated : scalar.val < 16 ^ (cursor.val - start.val)) :
    WP.spec (lex.hex_quad_loop input start scalar cursor) HexResult := by
  induction rank : start.val + 4 - cursor.val using Nat.strong_induction_on generalizing cursor scalar with
  | h remaining ih =>
    rw [lex.hex_quad_loop]
    have bound : input.length ≤ Usize.max := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endingSpec
    have endingVal : ending.val = start.val + 4 := endingSpec
    split
    · rename_i same
      have steps : cursor.val - start.val = 4 := by rw [same]; omega
      simpa [HexResult, steps] using accumulated
    · rename_i different
      have valDifferent : cursor.val ≠ ending.val := fun same => different (UScalar.eq_of_val_eq same)
      have inside : cursor.val < input.length := by omega
      have digits : cursor.val - start.val ≤ 3 := by omega
      have powerBound : 16 ^ (cursor.val - start.val) ≤ 4096 :=
        Nat.pow_le_pow_right (by decide) digits
      apply WP.spec_bind (Slice.index_usize_spec input cursor inside)
      intro byte _
      simp only [UScalar.le_equiv]
      repeat' split
      all_goals try solve | exact (WP.spec_ok _).mpr True.intro
      all_goals
        first
        | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
          intro digit digitSpec
          have digitBound : digit.val < 16 := by scalar_tac
        | first
          | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 65#u8) (by scalar_tac))
          | apply WP.spec_bind (U8.sub_spec (x := byte) (y := 97#u8) (by scalar_tac))
          intro letter letterSpec
          apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by scalar_tac))
          intro digit digitSpec
          have digitBound : digit.val < 16 := by scalar_tac
      all_goals
        apply WP.spec_bind (U32.mul_spec (x := scalar) (y := 16#u32) (by scalar_tac))
        intro shifted shiftedSpec
        simp only [lift, bind_ok]
        have converted := core.convert.num.FromU32U8.from_val_eq digit
        have shiftedVal : shifted.val = scalar.val * 16 := shiftedSpec
        apply WP.spec_bind (U32.add_spec (x := shifted) (y := core.convert.num.FromU32U8.from digit)
          (by scalar_tac))
        intro updated updatedSpec
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        intro next nextSpec
        have nextVal : next.val = cursor.val + 1 := nextSpec
        have nextDigits : next.val - start.val = cursor.val - start.val + 1 := by omega
        have updatedVal : updated.val = shifted.val + digit.val := updatedSpec.trans (by rw [converted])
        apply ih _ (by omega) next updated (by omega) (by omega) _ rfl
        rw [nextDigits, Nat.pow_succ]
        omega

theorem hex_quad_spec (input : Slice U8) (start : Usize) :
    WP.spec (lex.hex_quad input start) (fun result =>
      match result with
      | .Ok code => start.val + 4 ≤ input.length ∧ code.val < 65536
      | .Err _ => True) := by
  unfold lex.hex_quad
  dsimp only
  split
  · simp
  · rename_i inBounds
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
    intro available availableSpec
    have availableVal : available.val = input.length - start.val := availableSpec.1
    split
    · simp
    · rename_i enough
      have room : start.val + 4 ≤ input.length := by scalar_tac
      apply WP.spec_mono (hex_quad_loop_spec input start start 0#u32 room (by omega) (by omega) (by simp))
      intro result verified
      cases result with
      | Ok _ => exact ⟨room, verified⟩
      | Err _ => trivial

/-- Hexadecimal digit value for ASCII `0-9`, `A-F`, and `a-f`. -/
def hexDigitVal (char : Char) : Option Nat :=
  if 65 ≤ char.toNat ∧ char.toNat ≤ 70 then some (char.toNat - 65 + 10)
  else if 48 ≤ char.toNat ∧ char.toNat ≤ 57 then some (char.toNat - 48)
  else if 97 ≤ char.toNat ∧ char.toNat ≤ 102 then some (char.toNat - 97 + 10)
  else none

private theorem hexDigitVal_decimal {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 48 ≤ b) (hi : b ≤ 57) : hexDigitVal char = some (b - 48) := by
  rw [hexDigitVal, ← h, ite_eq_right (by omega), ite_eq_left ⟨lo, hi⟩]

private theorem hexDigitVal_lower {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 97 ≤ b) (hi : b ≤ 102) : hexDigitVal char = some (b - 97 + 10) := by
  rw [hexDigitVal, ← h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨lo, hi⟩]

private theorem hexDigitVal_upper {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 65 ≤ b) (hi : b ≤ 70) : hexDigitVal char = some (b - 65 + 10) := by
  rw [hexDigitVal, ← h, ite_eq_left ⟨lo, hi⟩]

private theorem hexDigitVal_other {char : Char} {b : Nat} (h : b = char.toNat)
    (decimal : ¬ (48 ≤ b ∧ b ≤ 57)) (lower : ¬ (97 ≤ b ∧ b ≤ 102)) (upper : ¬ (65 ≤ b ∧ b ≤ 70)) :
    hexDigitVal char = none := by
  rw [hexDigitVal, ← h, ite_eq_right upper, ite_eq_right decimal, ite_eq_right lower]

def hexFold (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | head :: tail => do
      let digit ← hexDigitVal head
      hexFold (16 * acc + digit) tail

/-- The translated result contains the mathematical code unit or a syntax refusal. -/
def HexOutcome : Option Nat → core.result.Result U32 fictionet_proto_json.Error → Prop
  | some expected, .Ok actual => actual.val = expected
  | none, .Err .Syntax => True
  | _, _ => False

private def HexRest (input : Slice U8) (start : Usize) (chars : List Char) : Prop :=
  ∀ (cursor : Usize) (acc : U32) (rest : List Nat),
    (input.val.drop cursor.val).map (·.val) = chars.map Char.toNat ++ rest →
    start.val + 4 ≤ input.length → cursor.val + chars.length = start.val + 4 →
    chars.length ≤ 4 → acc.val < 16 ^ (4 - chars.length) →
    WP.spec (lex.hex_quad_loop input start acc cursor) (HexOutcome (hexFold acc.val chars))

private theorem hex_digit_step (input : Slice U8) (start cursor : Usize) (acc : U32)
    (char : Char) (chars : List Char) (rest : List Nat) (digit : U8)
    (ih : HexRest input start chars)
    (sourceTail : (input.val.drop (cursor.val + 1)).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + (chars.length + 1) = start.val + 4)
    (digitsLeft : chars.length + 1 ≤ 4)
    (accBound : acc.val < 16 ^ (4 - (chars.length + 1)))
    (exactDigit : hexDigitVal char = some digit.val) (digitSmall : digit.val < 16) :
    WP.spec (do
      let i2 ← acc * 16#u32
      let i3 ← lift (core.convert.num.FromU32U8.from digit)
      let scalar1 ← i2 + i3
      let cursor1 ← cursor + 1#usize
      lex.hex_quad_loop input start scalar1 cursor1)
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  have inputBound := input.length_ineq
  have accSmall : acc.val < 4096 := by
    have power := Nat.pow_le_pow_right (by decide : 0 < (16 : Nat))
      (show 4 - (chars.length + 1) ≤ 3 by omega)
    exact Nat.lt_of_lt_of_le accBound power
  apply WP.spec_bind (U32.mul_spec (x := acc) (y := 16#u32) (by scalar_tac))
  intro shifted mul
  simp only [lift, bind_ok]
  have converted := core.convert.num.FromU32U8.from_val_eq digit
  apply WP.spec_bind (U32.add_spec (x := shifted) (y := core.convert.num.FromU32U8.from digit)
    (by scalar_tac))
  intro updated add
  apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
  intro next advance
  have nextVal : next.val = cursor.val + 1 := advance
  have accVal : updated.val = 16 * acc.val + digit.val := by scalar_tac
  have updatedBound : updated.val < 16 ^ (4 - chars.length) := by
    rw [show 4 - chars.length = (4 - (chars.length + 1)) + 1 by omega, Nat.pow_succ]
    omega
  simp only [hexFold, exactDigit]
  change WP.spec (lex.hex_quad_loop input start updated next)
    (HexOutcome (hexFold (16 * acc.val + digit.val) chars))
  rw [← accVal]
  exact ih next updated rest (nextVal.symm ▸ sourceTail) room (by omega) (by omega) updatedBound

private theorem hex_branch_other (acc : U32) (char : Char) (chars : List Char) (byte : U8)
    (same : byte.val = char.toNat)
    (decimal : ¬(48 ≤ byte.val ∧ byte.val ≤ 57)) (lower : ¬(97 ≤ byte.val ∧ byte.val ≤ 102))
    (upper : ¬(65 ≤ byte.val ∧ byte.val ≤ 70)) :
    WP.spec (ok (core.result.Result.Err fictionet_proto_json.Error.Syntax) :
        Result (core.result.Result U32 fictionet_proto_json.Error))
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  rw [WP.spec_ok]
  simp [hexFold, hexDigitVal_other same decimal lower upper, HexOutcome]

private theorem hex_branch_decimal (input : Slice U8) (start cursor : Usize) (acc : U32)
    (char : Char) (chars : List Char) (rest : List Nat) (byte : U8)
    (ih : HexRest input start chars) (same : byte.val = char.toNat)
    (sourceTail : (input.val.drop (cursor.val + 1)).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + (chars.length + 1) = start.val + 4)
    (digitsLeft : chars.length + 1 ≤ 4)
    (accBound : acc.val < 16 ^ (4 - (chars.length + 1)))
    (lo : 48 ≤ byte.val) (hi : byte.val ≤ 57) :
    WP.spec (do
      let value ← byte - 48#u8
      let i2 ← acc * 16#u32
      let i3 ← lift (core.convert.num.FromU32U8.from value)
      let scalar1 ← i2 + i3
      let cursor1 ← cursor + 1#usize
      lex.hex_quad_loop input start scalar1 cursor1)
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  apply WP.spec_bind (U8.sub_spec (x := byte) (y := 48#u8) (by scalar_tac))
  intro digit sub
  have exactDigit : hexDigitVal char = some digit.val := by
    rw [sub.1]
    exact hexDigitVal_decimal same lo hi
  exact hex_digit_step input start cursor acc char chars rest digit ih sourceTail room position
    digitsLeft accBound exactDigit (by scalar_tac)

private theorem hex_branch_lower (input : Slice U8) (start cursor : Usize) (acc : U32)
    (char : Char) (chars : List Char) (rest : List Nat) (byte : U8)
    (ih : HexRest input start chars) (same : byte.val = char.toNat)
    (sourceTail : (input.val.drop (cursor.val + 1)).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + (chars.length + 1) = start.val + 4)
    (digitsLeft : chars.length + 1 ≤ 4)
    (accBound : acc.val < 16 ^ (4 - (chars.length + 1)))
    (lo : 97 ≤ byte.val) (hi : byte.val ≤ 102) :
    WP.spec (do
      let i2 ← byte - 97#u8
      let value ← i2 + 10#u8
      let i3 ← acc * 16#u32
      let i4 ← lift (core.convert.num.FromU32U8.from value)
      let scalar1 ← i3 + i4
      let cursor1 ← cursor + 1#usize
      lex.hex_quad_loop input start scalar1 cursor1)
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  apply WP.spec_bind (U8.sub_spec (x := byte) (y := 97#u8) (by scalar_tac))
  intro letter sub
  apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by scalar_tac))
  intro digit add
  have exactDigit : hexDigitVal char = some digit.val := by
    rw [add, sub.1]
    exact hexDigitVal_lower same lo hi
  exact hex_digit_step input start cursor acc char chars rest digit ih sourceTail room position
    digitsLeft accBound exactDigit (by scalar_tac)

private theorem hex_branch_upper (input : Slice U8) (start cursor : Usize) (acc : U32)
    (char : Char) (chars : List Char) (rest : List Nat) (byte : U8)
    (ih : HexRest input start chars) (same : byte.val = char.toNat)
    (sourceTail : (input.val.drop (cursor.val + 1)).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + (chars.length + 1) = start.val + 4)
    (digitsLeft : chars.length + 1 ≤ 4)
    (accBound : acc.val < 16 ^ (4 - (chars.length + 1)))
    (lo : 65 ≤ byte.val) (hi : byte.val ≤ 70) :
    WP.spec (do
      let i2 ← byte - 65#u8
      let value ← i2 + 10#u8
      let i3 ← acc * 16#u32
      let i4 ← lift (core.convert.num.FromU32U8.from value)
      let scalar1 ← i3 + i4
      let cursor1 ← cursor + 1#usize
      lex.hex_quad_loop input start scalar1 cursor1)
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  apply WP.spec_bind (U8.sub_spec (x := byte) (y := 65#u8) (by scalar_tac))
  intro letter sub
  apply WP.spec_bind (U8.add_spec (x := letter) (y := 10#u8) (by scalar_tac))
  intro digit add
  have exactDigit : hexDigitVal char = some digit.val := by
    rw [add, sub.1]
    exact hexDigitVal_upper same lo hi
  exact hex_digit_step input start cursor acc char chars rest digit ih sourceTail room position
    digitsLeft accBound exactDigit (by scalar_tac)

private theorem hex_quad_loop_refines (input : Slice U8) (start cursor : Usize) (acc : U32)
    (chars : List Char) (rest : List Nat)
    (wire : (input.val.drop cursor.val).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + chars.length = start.val + 4)
    (digitsLeft : chars.length ≤ 4)
    (accBound : acc.val < 16 ^ (4 - chars.length)) :
    WP.spec (lex.hex_quad_loop input start acc cursor) (HexOutcome (hexFold acc.val chars)) := by
  induction chars generalizing cursor acc rest with
  | nil =>
    rw [lex.hex_quad_loop]
    have inputBound := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endVal
    have atEnd : cursor = ending := UScalar.eq_of_val_eq (by
      simp at position
      scalar_tac)
    simp [atEnd, hexFold, HexOutcome]
  | cons char chars ih =>
    have rest' : HexRest input start chars := fun c a r w _ p d b => ih c a r w p d b
    rw [lex.hex_quad_loop]
    have inputBound := input.length_ineq
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
    intro ending endVal
    have endingVal : ending.val = start.val + 4 := endVal
    simp only [List.length_cons] at position digitsLeft accBound
    have notEnd : cursor ≠ ending := by
      intro same
      rw [same] at position
      omega
    simp only [notEnd, ↓reduceIte]
    have inside : cursor.val < input.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec input cursor inside)
    intro byte read
    have byteAndTail : (input.val.drop cursor.val).map (·.val) =
        byte.val :: ((input.val.drop (cursor.val + 1)).map (·.val)) := by
      rw [List.drop_eq_getElem_cons inside, ← read]
      rfl
    obtain ⟨same, sourceTail⟩ := List.cons.inj (byteAndTail.symm.trans wire)
    simp only [UScalar.le_equiv]
    repeat' split
    all_goals first
      | exact hex_branch_decimal input start cursor acc char chars rest byte rest' same
          sourceTail room position digitsLeft accBound (by scalar_tac) (by scalar_tac)
      | exact hex_branch_lower input start cursor acc char chars rest byte rest' same
          sourceTail room position digitsLeft accBound (by scalar_tac) (by scalar_tac)
      | exact hex_branch_upper input start cursor acc char chars rest byte rest' same
          sourceTail room position digitsLeft accBound (by scalar_tac) (by scalar_tac)
      | exact hex_branch_other acc char chars byte same (by scalar_tac) (by scalar_tac)
          (by scalar_tac)

/-- Four source characters decode to their base-16 accumulator value, or a
lexical refusal when any character is not hexadecimal. -/
theorem hex_quad_refines_fold (input : Slice U8) (start : Usize) (chars : List Char) (rest : List Nat)
    (wire : (input.val.drop start.val).map (·.val) = chars.map Char.toNat ++ rest)
    (length : chars.length = 4) :
    WP.spec (lex.hex_quad input start) (HexOutcome (hexFold 0 chars)) := by
  have size := congrArg List.length wire
  simp only [List.length_map, List.length_drop, List.length_append, length] at size
  change input.length - start.val = 4 + rest.length at size
  have room : start.val + 4 ≤ input.length := by omega
  unfold lex.hex_quad
  simp only [Slice.len_val, UScalar.lt_equiv, not_lt_of_ge (show start.val ≤ input.length by omega),
    ↓reduceIte]
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  intro remaining sub
  have enough : (4#usize).val ≤ remaining.val := by scalar_tac
  simp only [not_lt_of_ge enough, ↓reduceIte]
  exact hex_quad_loop_refines input start start 0#u32 chars rest wire room
    (by omega) (by omega) (by simp [length])

/-! ### Unicode escape spelling and surrogate pairs -/

/-- The Unicode spelling is minimal only for controls that have no short
escape and whose last hexadecimal digit is lowercase or decimal. -/
def unicodeEscapeSpelling (scalar : Nat) (last : Char) : Spelling :=
  if scalar < 32 ∧ scalar ∉ [8, 9, 10, 12, 13] ∧ ¬ (65 ≤ last.toNat ∧ last.toNat ≤ 70)
  then .Canonical else .Alternate

theorem unicode_escape_spelling_refines (code : U32) (byte : U8) (last : Char)
    (same : byte.val = last.toNat) :
    lex.unicode_escape_spelling code byte = ok (unicodeEscapeSpelling code.val last) := by
  simp only [lex.unicode_escape_spelling, unicodeEscapeSpelling, UScalar.le_equiv,
    UScalar.lt_equiv, same, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.mem_nil_iff, or_false]
  repeat' split
  all_goals try simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
  all_goals scalar_tac

theorem unicode_spelling_returns (scalar : U32) (last : U8) :
    WP.spec (lex.unicode_escape_spelling scalar last) (fun _ => True) := by
  unfold lex.unicode_escape_spelling
  repeat' split
  all_goals simp

/-- The scalar obtained by joining the payloads of a UTF-16 surrogate pair. -/
def surrogateScalar (high low : Nat) : Nat :=
  65536 + (high - 55296) * 1024 + (low - 56320)

theorem scalar_step_shift {input : Slice U8} {start later : Usize}
    (ordered : start.val ≤ later.val) {result} (progress : ScalarStepWithin input later result) :
    ScalarStepWithin input start result := by
  cases result with
  | Err _ => trivial
  | Ok pair =>
    obtain ⟨next, scalar, spelling⟩ := pair
    obtain ⟨progress⟩ := progress
    exact
      ⟨{ within := progress.within
         interoperable := progress.interoperable
         width := progress.width
         width_eq := progress.width_eq
         width_pos := progress.width_pos
         consumed := by have := progress.consumed; omega }⟩

theorem scalar_step_room (input : Slice U8) (start ending : Usize) (scalar : U32)
    (spelling : Spelling) (valid : InteroperableCode scalar)
    (within : ending.val ≤ input.length) (room : start.val + 4 ≤ ending.val) :
    ScalarStepWithin input start (.Ok (ending, scalar, spelling)) := by
  have measured := lexer_width_positive scalar
  cases eval : lex.utf8_width scalar with
  | ret width =>
    rw [eval, WP.spec_ok] at measured
    exact
      ⟨{ within := within
         interoperable := valid
         width := width
         width_eq := eval
         width_pos := measured.1
         consumed := by omega }⟩
  | vis _ _ => simp [eval] at measured
  | div => simp [eval] at measured

theorem scalar_refused (input : Slice U8) (start : Usize) (error : fictionet_proto_json.Error) :
    WP.spec (ok (.Err error)) (ScalarStepWithin input start) := (WP.spec_ok _).mpr True.intro

theorem surrogate_pair_progress (input : Slice U8) (start : Usize) (high : U32)
    (highLower : 55296 ≤ high.val) :
    WP.spec (lex.surrogate_pair input start high) (ScalarStepWithin input start) := by
  unfold lex.surrogate_pair
  split
  · apply scalar_refused
  · rename_i highUpper
    dsimp only
    split
    · apply scalar_refused
    · rename_i inBounds
      have inside : start.val < input.length := by scalar_tac
      have bound : input.length ≤ Usize.max := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input start inside)
      intro first _
      split
      · apply scalar_refused
      · apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro second secondSpec
        have secondVal : second.val = start.val + 1 := secondSpec
        by_cases secondInside : second.val < input.length
        · rw [lexerByteInBounds input second secondInside]
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          split
          · apply scalar_refused
          · apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
            intro quad quadSpec
            have quadVal : quad.val = start.val + 2 := quadSpec
            apply WP.spec_bind (hex_quad_spec input quad)
            intro lowResult checked
            cases lowResult with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
            | Ok low =>
              have room : quad.val + 4 ≤ input.length := checked.1
              simp only [bind_ok, Bool.or_eq_true,
                decide_eq_true_eq, UScalar.lt_equiv]
              split
              · apply scalar_refused
              · rename_i lowRange
                apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
                intro highOffset highSpec
                apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
                intro shifted shiftedSpec
                apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
                intro plane planeSpec
                apply WP.spec_bind (U32.sub_spec (x := low) (y := 56320#u32) (by scalar_tac))
                intro lowOffset lowSpec
                apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
                intro scalar _
                apply WP.spec_bind (lexer_validate_scalar_spec scalar)
                intro valid code
                cases valid with
                | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]
                | Ok _ =>
                  simp only [bind_ok]
                  apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
                  intro ending endingSpec
                  have endVal : ending.val = start.val + 6 := endingSpec
                  rw [WP.spec_ok]
                  exact scalar_step_room input start ending scalar .Alternate code (by omega) (by omega)
        · have outside : input.val.length ≤ second.val := Nat.le_of_not_gt secondInside
          rw [lexerByteOutOfBounds input second outside]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ScalarStepWithin]

/-- Witness extracted from a successful `lex.surrogate_pair` decode. -/
structure SurrogatePairOk (input : Slice U8) (start : Usize) (high : U32)
    (ending : Usize) (scalar : U32) (spelling : Spelling) where
  high_lt : high.val < 56320
  inside : start.val < input.length
  slash : lex.byte input start = ok (.Ok 92#u8)
  second : Usize
  second_val : second.val = start.val + 1
  second_u : lex.byte input second = ok (.Ok 117#u8)
  low_start : Usize
  low_start_val : low_start.val = start.val + 2
  low : U32
  low_quad : lex.hex_quad input low_start = ok (.Ok low)
  low_range : 56320 ≤ low.val ∧ low.val ≤ 57343
  scalar_val : scalar.val = surrogateScalar high.val low.val
  valid : InteroperableCode scalar
  ending_val : ending.val = start.val + 6
  spelling_eq : spelling = .Alternate

/-- Any successful `lex.surrogate_pair` decode satisfies `SurrogatePairOk`. -/
theorem surrogate_pair_of_ok (input : Slice U8) (start : Usize) (high : U32)
    (highLower : 55296 ≤ high.val) :
    WP.spec (lex.surrogate_pair input start high) (fun result =>
      match result with
      | .Err _ => True
      | .Ok (ending, scalar, spelling) => Nonempty (SurrogatePairOk input start high ending scalar spelling)) := by
  unfold lex.surrogate_pair
  split
  · simp
  · rename_i highUpper
    dsimp only
    split
    · simp
    · rename_i inBounds
      have inside : start.val < input.length := by scalar_tac
      have bound := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input start inside)
      intro slash indexedSlash
      split
      · simp
      · rename_i isSlash
        have slashEq : slash = 92#u8 := UScalar.eq_of_val_eq (by simpa using isSlash)
        have slashByte : lex.byte input start = ok (.Ok 92#u8) := by
          rw [← slashEq, indexedSlash]
          exact lexerByteInBounds input start inside
        apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
        intro second advanced
        have secondVal : second.val = start.val + 1 := advanced
        by_cases secondInside : second.val < input.length
        · rw [lexerByteInBounds input second secondInside]
          simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
          split
          · simp
          · rename_i marked
            have markerEq : input.val[second.val] = 117#u8 :=
              UScalar.eq_of_val_eq (by simpa using marked)
            have secondByte : lex.byte input second = ok (.Ok 117#u8) :=
              markerEq ▸ lexerByteInBounds input second secondInside
            apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
            intro lowStart next
            have lowVal : lowStart.val = start.val + 2 := next
            have quadCheck := hex_quad_spec input lowStart
            cases quadEval : lex.hex_quad input lowStart with
            | div => simp [quadEval] at quadCheck
            | vis _ _ => simp [quadEval] at quadCheck
            | ret lowResult =>
              rw [quadEval, WP.spec_ok] at quadCheck
              simp only [bind_ok]
              cases lowResult with
              | Err _ =>
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              | Ok low =>
                have room : lowStart.val + 4 ≤ input.length := quadCheck.1
                simp only [bind_ok, Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv]
                split
                · simp
                · rename_i lowRange
                  apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
                  intro highOffset highSpec
                  apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
                  intro shifted shiftedSpec
                  apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
                  intro plane planeSpec
                  apply WP.spec_bind (U32.sub_spec (x := low) (y := 56320#u32) (by scalar_tac))
                  intro lowOffset lowSpec
                  apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
                  intro scalar codeSpec
                  apply WP.spec_bind (lexer_validate_scalar_spec scalar)
                  intro validated valid
                  cases validated with
                  | Err _ =>
                    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                  | Ok _ =>
                    simp only [bind_ok]
                    apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
                    intro ending endingSpec
                    rw [WP.spec_ok]
                    exact
                      ⟨{ high_lt := by scalar_tac
                         inside := inside
                         slash := slashByte
                         second := second
                         second_val := secondVal
                         second_u := secondByte
                         low_start := lowStart
                         low_start_val := lowVal
                         low := low
                         low_quad := quadEval
                         low_range := ⟨by scalar_tac, by scalar_tac⟩
                         scalar_val := by unfold surrogateScalar; scalar_tac
                         valid := valid
                         ending_val := endingSpec
                         spelling_eq := rfl }⟩
        · rw [lexerByteOutOfBounds input second (Nat.le_of_not_gt secondInside)]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Witness for a forward scalar evaluation that consumes `advance` bytes
and produces `scalar` with `spelling`. -/
structure ScalarEvalOk (start : Usize) (advance : Nat) (scalar : Char) (spelling : Spelling)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) where
  ending : Usize
  code : U32
  result_eq : result = .Ok (ending, code, spelling)
  end_val : ending.val = start.val + advance
  code_val : code.val = scalar.toNat

/-- Postcondition for a forward scalar evaluation. -/
abbrev ScalarEvalSpec (start : Usize) (advance : Nat) (scalar : Char) (spelling : Spelling)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  Nonempty (ScalarEvalOk start advance scalar spelling result)

/-- Forward evaluation of `lex.surrogate_pair` on a valid trailing `\uXXXX` escape. -/
theorem surrogate_pair_eval_fold (input : Slice U8) (start second quad : Usize) (high : U32)
    (a b c d : Char) (rest : List Nat) (low : Nat) (scalar : Char)
    (room : start.val + 6 ≤ input.length)
    (slashRead : lex.byte input start = ok (.Ok 92#u8))
    (afterSlash : start + 1#usize = ok second)
    (uRead : lex.byte input second = ok (.Ok 117#u8))
    (quadVal : quad.val = start.val + 2)
    (digits : (input.val.drop quad.val).map (·.val) = [a, b, c, d].map Char.toNat ++ rest)
    (highRange : 55296 ≤ high.val ∧ high.val < 56320)
    (lowRead : hexFold 0 [a, b, c, d] = some low)
    (lowRange : 56320 ≤ low ∧ low ≤ 57343)
    (scalarValue : scalar.toNat = surrogateScalar high.val low)
    (interoperable : NoncharacterFree scalar) :
    WP.spec (lex.surrogate_pair input start high) (ScalarEvalSpec start 6 scalar .Alternate) := by
  have inside : start.val < input.length := by omega
  have bound : input.length ≤ Usize.max := input.length_ineq
  have highTest : ¬ 56320#u32 ≤ high := by scalar_tac
  have inputTest : ¬ Slice.len input ≤ start := by scalar_tac
  simp only [lex.surrogate_pair, highTest, inputTest, ↓reduceIte]
  apply WP.spec_bind (Slice.index_usize_spec input start inside)
  intro first firstVal
  have firstEq : first = 92#u8 := firstVal.trans
    (core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input start inside).symm.trans slashRead)))
  simp only [firstEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, afterSlash, bind_ok, uRead,
    core.result.Result.Insts.CoreOpsTry.branch]
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
  intro hex hexVal
  have sameHex : hex = quad := UScalar.eq_of_val_eq (by scalar_tac)
  subst hex
  apply WP.spec_bind (hex_quad_refines_fold input quad [a, b, c, d] rest digits rfl)
  intro result checked
  rw [lowRead] at checked
  cases result with
  | Err _ => exact False.elim checked
  | Ok value =>
    have lowVal : value.val = low := checked
    have lowTest : ¬ (value < 56320#u32 ∨ 57343#u32 < value) := by scalar_tac
    simp only [bind_ok, Bool.or_eq_true, decide_eq_true_eq, lowTest, ↓reduceIte]
    apply WP.spec_bind (U32.sub_spec (x := high) (y := 55296#u32) (by scalar_tac))
    intro highOffset highVal
    apply WP.spec_bind (U32.mul_spec (x := highOffset) (y := 1024#u32) (by scalar_tac))
    intro shifted shiftVal
    apply WP.spec_bind (U32.add_spec (x := 65536#u32) (y := shifted) (by scalar_tac))
    intro plane planeVal
    apply WP.spec_bind (U32.sub_spec (x := value) (y := 56320#u32) (by scalar_tac))
    intro lowOffset offsetVal
    apply WP.spec_bind (U32.add_spec (x := plane) (y := lowOffset) (by scalar_tac))
    intro code codeVal
    have exactScalar : code.val = scalar.toNat := by
      have offsetHigh : highOffset.val = high.val - 55296 := highVal.1
      have shift : shifted.val = highOffset.val * 1024 := shiftVal
      have base : plane.val = 65536 + shifted.val := planeVal
      have offsetLow : lowOffset.val = value.val - 56320 := offsetVal.1
      have span := shift.trans (congrArg (· * 1024) offsetHigh)
      have adjustedHigh := base.trans (congrArg (65536 + ·) span)
      have adjustedLow := offsetLow.trans (congrArg (· - 56320) lowVal)
      have combined : code.val = surrogateScalar high.val low :=
        codeVal.trans (congrArg₂ Nat.add adjustedHigh adjustedLow)
      exact combined.trans scalarValue.symm
    have valid : lex.validate_scalar code = ok (.Ok ()) := by
      have charValid := scalar.valid
      rw [lexerScalarAccepted, exactScalar]
      have range : scalar.toNat ≤ 0x10ffff := by
        change scalar.val.toNat ≤ 0x10ffff
        rcases charValid with hsmall | ⟨_, hlarge⟩ <;> omega
      have noSurrogate : ¬ (0xd800 ≤ scalar.toNat ∧ scalar.toNat ≤ 0xdfff) := by
        change ¬ (0xd800 ≤ scalar.val.toNat ∧ scalar.val.toNat ≤ 0xdfff)
        rcases charValid with hsmall | ⟨hlarge, _⟩ <;> omega
      exact ⟨range, noSurrogate, interoperable.1, interoperable.2⟩
    simp only [valid, bind_ok]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
    intro ending endingVal
    rw [WP.spec_ok]
    exact ⟨{ ending := ending, code := code, result_eq := rfl, end_val := endingVal, code_val := exactScalar }⟩


end JsonProtoSpec
