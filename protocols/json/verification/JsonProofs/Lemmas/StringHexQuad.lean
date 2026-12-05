module

public import JsonProofs.Lemmas.StringScan
import all JsonProtoSpec.Lexical

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem generalHex_value (char : Char) :
    generalHex char =
      if 65 ≤ char.toNat ∧ char.toNat ≤ 70 then some (char.toNat - 65 + 10)
      else if 48 ≤ char.toNat ∧ char.toNat ≤ 57 then some (char.toNat - 48)
      else if 97 ≤ char.toNat ∧ char.toNat ≤ 102 then some (char.toNat - 97 + 10)
      else none := by
  simp only [generalHex, lowerHex, decimalDigit, digitValue, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem generalHex_decimal {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 48 ≤ b) (hi : b ≤ 57) : generalHex char = some (b - 48) := by
  rw [generalHex_value, ← h, ite_eq_right (by omega), ite_eq_left ⟨lo, hi⟩]

private theorem generalHex_lower {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 97 ≤ b) (hi : b ≤ 102) : generalHex char = some (b - 97 + 10) := by
  rw [generalHex_value, ← h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨lo, hi⟩]

private theorem generalHex_upper {char : Char} {b : Nat} (h : b = char.toNat)
    (lo : 65 ≤ b) (hi : b ≤ 70) : generalHex char = some (b - 65 + 10) := by
  rw [generalHex_value, ← h, ite_eq_left ⟨lo, hi⟩]

private theorem generalHex_other {char : Char} {b : Nat} (h : b = char.toNat)
    (decimal : ¬(48 ≤ b ∧ b ≤ 57)) (lower : ¬(97 ≤ b ∧ b ≤ 102)) (upper : ¬(65 ≤ b ∧ b ≤ 70)) :
    generalHex char = none := by
  rw [generalHex_value, ← h, ite_eq_right upper, ite_eq_right decimal, ite_eq_right lower]

private def hexFold (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | head :: tail => do
      let digit ← generalHex head
      hexFold (16 * acc + digit) tail

/-- The translated result contains the mathematical code unit or a syntax refusal. -/
def HexOutcome : Option Nat → core.result.Result U32 fictionet_proto_json.Error → Prop
  | some expected, .Ok actual => actual.val = expected
  | none, .Err .Syntax => True
  | _, _ => False

/-- What the loop's induction gives for the rest of the digits. -/
private def HexRest (input : Slice U8) (start : Usize) (chars : List Char) : Prop :=
  ∀ (cursor : Usize) (acc : U32) (rest : List Nat),
    (input.val.drop cursor.val).map (·.val) = chars.map Char.toNat ++ rest →
    start.val + 4 ≤ input.length → cursor.val + chars.length = start.val + 4 →
    chars.length ≤ 4 → acc.val < 16 ^ (4 - chars.length) →
    WP.spec (lex.hex_quad_loop input start acc cursor) (HexOutcome (hexFold acc.val chars))

/-- One accepted hex digit: the accumulator update and the recursive call. -/
private theorem hex_digit_step (input : Slice U8) (start cursor : Usize) (acc : U32)
    (char : Char) (chars : List Char) (rest : List Nat) (digit : U8)
    (ih : HexRest input start chars)
    (sourceTail : (input.val.drop (cursor.val + 1)).map (·.val) = chars.map Char.toNat ++ rest)
    (room : start.val + 4 ≤ input.length)
    (position : cursor.val + (chars.length + 1) = start.val + 4)
    (digitsLeft : chars.length + 1 ≤ 4)
    (accBound : acc.val < 16 ^ (4 - (chars.length + 1)))
    (exactDigit : generalHex char = some digit.val) (digitSmall : digit.val < 16) :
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

/-- A byte outside the hex digits ends the loop with a syntax refusal. -/
private theorem hex_branch_other (acc : U32) (char : Char) (chars : List Char) (byte : U8)
    (same : byte.val = char.toNat)
    (decimal : ¬(48 ≤ byte.val ∧ byte.val ≤ 57)) (lower : ¬(97 ≤ byte.val ∧ byte.val ≤ 102))
    (upper : ¬(65 ≤ byte.val ∧ byte.val ≤ 70)) :
    WP.spec (ok (core.result.Result.Err fictionet_proto_json.Error.Syntax) :
        Result (core.result.Result U32 fictionet_proto_json.Error))
      (HexOutcome (hexFold acc.val (char :: chars))) := by
  rw [WP.spec_ok]
  simp [hexFold, generalHex_other same decimal lower upper, HexOutcome]

/-- A decimal digit. -/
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
  have exactDigit : generalHex char = some digit.val := by
    rw [sub.1]
    exact generalHex_decimal same lo hi
  exact hex_digit_step input start cursor acc char chars rest digit ih sourceTail room position
    digitsLeft accBound exactDigit (by scalar_tac)

/-- A lowercase hex letter. -/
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
  have exactDigit : generalHex char = some digit.val := by
    rw [add, sub.1]
    exact generalHex_lower same lo hi
  exact hex_digit_step input start cursor acc char chars rest digit ih sourceTail room position
    digitsLeft accBound exactDigit (by scalar_tac)

/-- An uppercase hex letter. -/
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
  have exactDigit : generalHex char = some digit.val := by
    rw [add, sub.1]
    exact generalHex_upper same lo hi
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

private theorem hexFold_codeUnit (length : chars.length = 4) :
    hexFold 0 chars = (codeUnit chars).map Prod.fst := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Char, chars = [a, b, c, d] := by
    cases chars with
    | nil => cases length
    | cons a chars =>
      cases chars with
      | nil => cases length
      | cons b chars =>
        cases chars with
        | nil => cases length
        | cons c chars =>
          cases chars with
          | nil => cases length
          | cons d chars =>
            have empty : chars = [] := List.length_eq_zero_iff.mp (by
              simp only [List.length_cons] at length
              omega)
            exact ⟨a, b, c, d, by rw [empty]⟩
  cases ha : generalHex a <;> cases hb : generalHex b <;>
    cases hc : generalHex c <;> cases hd : generalHex d <;>
      simp [hexFold, codeUnit, ha, hb, hc, hd]
  omega

/-- The code-unit value from the independent string lexer. -/
def interfaceCodeUnit (chars : List Char) : Option Nat :=
  (codeUnit chars).map Prod.fst

/-- Four source characters produce exactly the UTF-16 code unit decoded by
the independent hexadecimal reader. A non-hexadecimal character gives the
same lexical refusal. -/
theorem hex_quad_refines (input : Slice U8) (start : Usize) (chars : List Char) (rest : List Nat)
    (wire : (input.val.drop start.val).map (·.val) = chars.map Char.toNat ++ rest)
    (length : chars.length = 4) :
    WP.spec (lex.hex_quad input start) (HexOutcome (interfaceCodeUnit chars)) := by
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
  rw [interfaceCodeUnit, ← hexFold_codeUnit length]
  exact hex_quad_loop_refines input start start 0#u32 chars rest wire room
    (by omega) (by omega) (by simp [length])

end JsonProtoSpec
