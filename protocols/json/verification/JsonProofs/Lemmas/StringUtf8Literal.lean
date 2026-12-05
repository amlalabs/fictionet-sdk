module

public import JsonProofs.Lemmas.EncoderUtf8
public import JsonProofs.Lemmas.StringRefinement
import all JsonProofs.Lemmas.EncoderUtf8

public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem canonical_continuation_mask {byte : U8}
    (range : 128 ≤ byte.val ∧ byte.val < 192) :
    byte &&& 192#u8 = 128#u8 := by
  apply UScalar.eq_of_val_eq
  rw [Runtime.and_value]
  change byte.val &&& 192 = 128
  have high : (byte.val &&& 192) / 64 = 2 := by
    change (byte.val &&& 192) / 2 ^ 6 = 2
    rw [Nat.and_div_two_pow]
    rw [show byte.val / 2 ^ 6 = 2 by change byte.val / 64 = 2; omega]
    rfl
  have low : (byte.val &&& 192) % 64 = 0 := by
    change (byte.val &&& 192) % 2 ^ 6 = 0
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    change byte.val &&& 0 = 0
    simp
  omega

private theorem continuation_quotient (code count : Nat) :
    code / 2 ^ (6 * (count + 1)) = code / 2 ^ (6 * count) / 64 := by
  rw [Nat.div_div_eq_div_mul, show 6 * (count + 1) = 6 * count + 6 by omega, Nat.pow_add]

private theorem utf8_continuations_encoded (input : Slice U8) (cursor ending width : Usize)
    (partialCode : U32) (count : Nat) (scalar : Char) (rest : List U8)
    (wire : input.val.drop cursor.val = Runtime.continuations scalar.toNat count ++ rest)
    (cursorPosition : cursor.val + count = ending.val) (within : ending.val ≤ input.length)
    (accumulated : partialCode.val = scalar.toNat / 2 ^ (6 * count))
    (widthValue : width.val = scalar.utf8Size) (interoperable : Rfc.InteroperableScalar scalar) :
    ∃ code, lex.utf8_continuations input cursor ending partialCode width =
        ok (.Ok (ending, code, .Canonical)) ∧ code.val = scalar.toNat := by
  induction count generalizing cursor partialCode with
  | zero =>
    have atEnd : cursor = ending := UScalar.eq_of_val_eq (by omega)
    have codeVal : partialCode.val = scalar.toNat := by simpa using accumulated
    obtain ⟨size, measured, sizeVal⟩ := lexerUtf8Width partialCode scalar codeVal
    have sameWidth : size = width := UScalar.eq_of_val_eq (sizeVal.trans widthValue.symm)
    have valid := (lexerScalarInteroperable partialCode scalar codeVal).mpr interoperable
    refine ⟨partialCode, ?_, codeVal⟩
    change lex.utf8_continuations_loop input cursor ending partialCode width = _
    rw [lex.utf8_continuations_loop]
    simp [atEnd, lex.finish_utf8, measured, sameWidth, valid, core.result.Result.Insts.CoreOpsTry.branch]
  | succ count ih =>
    have inside : cursor.val < input.length := by omega
    have beforeEnd : cursor ≠ ending := by intro same; rw [same] at cursorPosition; omega
    obtain ⟨byte, read, readByte⟩ := Runtime.ok_value (Slice.index_usize_spec input cursor inside)
    have actual : input.val.drop cursor.val = byte :: input.val.drop (cursor.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, ← readByte]
    obtain ⟨byteEq, tailEq⟩ := List.cons.inj (actual.symm.trans wire)
    let digit := (scalar.toNat / 2 ^ (6 * count)) % 64
    have digitBound : digit < 64 := Nat.mod_lt _ (by decide)
    have byteVal : byte.val = 128 + digit := by
      rw [byteEq, Runtime.continuation, Runtime.octet_value (by change 128 + digit < 256; omega)]
    have continuation := canonical_continuation_mask (byte := byte) (by omega)
    have masked : (byte &&& 63#u8).val = digit := by
      rw [Runtime.and_value, byteVal]
      change (128 + digit) &&& (2 ^ 6 - 1) = digit
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    have scalarValid := scalar.valid
    change Char.isValidCharNat scalar.toNat at scalarValid
    have maximum : scalar.toNat < 0x110000 := by
      rcases scalarValid with small | ⟨_, large⟩ <;> omega
    have accBound : partialCode.val < 0x110000 := by
      rw [accumulated]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) maximum
    obtain ⟨shifted, shift, shiftVal, _⟩ :=
      Runtime.ok_value (U32.ShiftLeft_IScalar_spec partialCode 6#i32 (by decide) (by decide))
    have shiftedValue : shifted.val = 64 * partialCode.val := by
      have six : (6#i32).toNat = 6 := by decide
      rw [six, U32.size, U32.numBits, UScalarTy.U32_numBits_eq] at shiftVal
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at shiftVal
      omega
    let updated := shifted ||| core.convert.num.FromU32U8.from (byte &&& 63#u8)
    have updateVal : updated.val = scalar.toNat / 2 ^ (6 * count) := by
      rw [Runtime.or_value, shiftedValue, core.convert.num.FromU32U8.from_val_eq, masked]
      change (2 ^ 6 * partialCode.val ||| digit) = _
      rw [← Nat.two_pow_add_eq_or_of_lt digitBound, accumulated, continuation_quotient]
      have decomposed := Nat.mod_add_div (scalar.toNat / 2 ^ (6 * count)) 64
      change digit + 64 * (scalar.toNat / 2 ^ (6 * count) / 64) = _ at decomposed
      omega
    have bound := input.length_ineq
    obtain ⟨next, advance, nextVal⟩ :=
      Runtime.ok_value (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    change next.val = cursor.val + 1 at nextVal
    have tail : input.val.drop next.val = Runtime.continuations scalar.toNat count ++ rest := by
      rw [nextVal]
      exact tailEq
    obtain ⟨code, evaluated, codeVal⟩ := ih next updated tail (by omega) updateVal
    refine ⟨code, ?_, codeVal⟩
    change lex.utf8_continuations_loop input cursor ending partialCode width = _
    rw [lex.utf8_continuations_loop]
    simpa only [beforeEnd, ↓reduceIte, read, bind_ok, lift, continuation, bne_self_eq_false,
      Bool.false_eq_true, shift, advance, updated] using evaluated

private theorem utf8_encoded_branch (input : Slice U8) (start width : Usize)
    (head : U8) (scalar : Char) (count bits marker : Nat) (rest : List U8)
    (wire : input.val.drop start.val = head :: Runtime.continuations scalar.toNat count ++ rest)
    (widthValue : width.val = scalar.utf8Size) (countValue : width.val = count + 1)
    (maskValue : (127#u8).val >>> width.val = 2 ^ bits - 1) (shiftBound : width.val < 8)
    (headValue : head.val = 2 ^ bits * marker + scalar.toNat / 2 ^ (6 * count))
    (headFits : scalar.toNat / 2 ^ (6 * count) < 2 ^ bits)
    (interoperable : Rfc.InteroperableScalar scalar) :
    ∃ ending code, (do
      let remaining ← Slice.len input - start
      if remaining < width then ok (.Err Error.InvalidUnicode) else
        let mask ← 127#u8 >>> width
        let payload ← lift (head &&& mask)
        let initial ← lift (core.convert.num.FromU32U8.from payload)
        let cursor ← start + 1#usize
        let ending ← start + width
        lex.utf8_continuations input cursor ending initial width) =
        ok (.Ok (ending, code, .Canonical)) ∧ ending.val = start.val + scalar.utf8Size ∧
        code.val = scalar.toNat := by
  have length := congrArg List.length wire
  simp only [List.length_drop, List.length_cons, List.length_append, Runtime.continuations_length]
    at length
  change input.length - start.val = _ at length
  have inside : start.val < input.length := by omega
  have bound : input.length ≤ Usize.max := input.length_ineq
  obtain ⟨remaining, available, remainingVal, _⟩ :=
    Runtime.ok_value (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  rw [Slice.len_val] at remainingVal
  have enough : width.val ≤ remaining.val := by omega
  obtain ⟨mask, foundMask, computedMask, _⟩ :=
    Runtime.ok_value (U8.ShiftRight_spec 127#u8 width shiftBound)
  have maskVal : mask.val = 2 ^ bits - 1 := computedMask.trans maskValue
  obtain ⟨cursor, first, firstVal⟩ :=
    Runtime.ok_value (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  change cursor.val = start.val + 1 at firstVal
  obtain ⟨ending, finish, endVal⟩ :=
    Runtime.ok_value (Usize.add_spec (x := start) (y := width) (by omega))
  have payload : (core.convert.num.FromU32U8.from (head &&& mask)).val =
      scalar.toNat / 2 ^ (6 * count) := by
    rw [core.convert.num.FromU32U8.from_val_eq, Runtime.and_value, maskVal,
      Nat.and_two_pow_sub_one_eq_mod, headValue, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt headFits]
  have actual : input.val.drop start.val =
      input.val[start.val] :: input.val.drop (start.val + 1) :=
    List.drop_eq_getElem_cons inside
  have tail : input.val.drop cursor.val = Runtime.continuations scalar.toNat count ++ rest := by
    rw [firstVal]
    exact (List.cons.inj (actual.symm.trans wire)).2
  obtain ⟨code, evaluated, exactCode⟩ := utf8_continuations_encoded input cursor ending width _
    count scalar rest tail (by omega) (by omega) payload widthValue interoperable
  exact ⟨ending, code, by simp [available, enough, foundMask, lift, first, finish, evaluated],
    endVal.trans (congrArg (start.val + ·) widthValue), exactCode⟩

private theorem scalar_at_leading (input : Slice U8) (start : Usize) (byte : U8)
    (tail : List U8) (source : input.val.drop start.val = byte :: tail)
    (nonAscii : 127 < byte.val) :
    lex.scalar_at input start = lex.utf8_at input start byte := by
  have inside : start.val < input.length := by
    by_contra! outside
    rw [List.drop_eq_nil_of_le outside] at source
    contradiction
  have same : input.val[start.val] = byte := List.cons.inj
    ((List.drop_eq_getElem_cons inside).symm.trans source) |>.1
  rw [lex.scalar_at, lexerByteInBounds input start inside, same]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  split
  · exact False.elim ((by decide : ¬ 127 < (92#u8).val) nonAscii)
  · exact False.elim ((by decide : ¬ 127 < (34#u8).val) nonAscii)
  · have notControl : ¬ byte.val ≤ 31 := by omega
    have asciiLower : 32 ≤ byte.val := by omega
    have notAscii : ¬ byte.val ≤ 127 := by omega
    simp [UScalar.le_equiv, notControl, asciiLower, notAscii]

private theorem scalar_at_utf8_bytes (input : Slice U8) (start : Usize) (scalar : Char)
    (rest : List U8) (wire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ rest)
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    ∃ ending code, lex.scalar_at input start = ok (.Ok (ending, code, .Canonical)) ∧
      ending.val = start.val + scalar.utf8Size ∧ code.val = scalar.toNat := by
  have valid := scalar.valid
  change Char.isValidCharNat scalar.toNat at valid
  have upper : scalar.toNat < 0x110000 := by
    rcases valid with small | ⟨_, large⟩ <;> omega
  have notAscii : ¬ scalar.toNat ≤ 127 := by omega
  by_cases two : scalar.toNat ≤ 2047
  · let head := Runtime.octet (192 + scalar.toNat / 64)
    have headVal : head.val = 192 + scalar.toNat / 64 := Runtime.octet_value (by omega)
    have source : input.val.drop start.val = head :: Runtime.continuations scalar.toNat 1 ++ rest := by
      simpa [Runtime.utf8Bytes, notAscii, two, head] using wire
    have width : (2#usize).val = scalar.utf8Size := by
      exact (Char.utf8Size_eq_two_iff.mpr ⟨multibyte, two⟩).symm
    obtain ⟨ending, code, evaluated, endVal, codeVal⟩ :=
      utf8_encoded_branch input start 2#usize head scalar 1 5 6 rest source width rfl
        (by decide) (by decide) headVal (by change scalar.toNat / 64 < 32; omega) interoperable
    have low : 194 ≤ head.val := by omega
    have high : head.val ≤ 223 := by omega
    rw [scalar_at_leading input start head _ source (by omega)]
    refine ⟨ending, code, ?_, endVal, codeVal⟩
    simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
      show (223#u8).val = 223 from rfl, low, high, ↓reduceIte] using evaluated
  · by_cases three : scalar.toNat ≤ 65535
    · let head := Runtime.octet (224 + scalar.toNat / 4096)
      have headVal : head.val = 224 + scalar.toNat / 4096 := Runtime.octet_value (by omega)
      have source : input.val.drop start.val = head :: Runtime.continuations scalar.toNat 2 ++ rest := by
        simpa [Runtime.utf8Bytes, notAscii, two, three, head] using wire
      have width : (3#usize).val = scalar.utf8Size := by
        exact (Char.utf8Size_eq_three_iff.mpr ⟨Nat.lt_of_not_ge two, three⟩).symm
      obtain ⟨ending, code, evaluated, endVal, codeVal⟩ :=
        utf8_encoded_branch input start 3#usize head scalar 2 4 14 rest source width rfl
          (by decide) (by decide) headVal (by change scalar.toNat / 4096 < 16; omega) interoperable
      have geTwo : 194 ≤ head.val := by omega
      have notTwo : ¬ head.val ≤ 223 := by omega
      have low : 224 ≤ head.val := by omega
      have high : head.val ≤ 239 := by omega
      rw [scalar_at_leading input start head _ source (by omega)]
      refine ⟨ending, code, ?_, endVal, codeVal⟩
      simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
        show (223#u8).val = 223 from rfl, show (224#u8).val = 224 from rfl,
        show (239#u8).val = 239 from rfl, geTwo, notTwo, low, high, ↓reduceIte] using evaluated
    · let head := Runtime.octet (240 + scalar.toNat / 262144)
      have headVal : head.val = 240 + scalar.toNat / 262144 := Runtime.octet_value (by omega)
      have source : input.val.drop start.val = head :: Runtime.continuations scalar.toNat 3 ++ rest := by
        simpa [Runtime.utf8Bytes, notAscii, two, three, head] using wire
      have width : (4#usize).val = scalar.utf8Size := by
        exact (Char.utf8Size_eq_four_iff.mpr (Nat.lt_of_not_ge three)).symm
      obtain ⟨ending, code, evaluated, endVal, codeVal⟩ :=
        utf8_encoded_branch input start 4#usize head scalar 3 3 30 rest source width rfl
          (by decide) (by decide) headVal (by change scalar.toNat / 262144 < 8; omega) interoperable
      have geTwo : 194 ≤ head.val := by omega
      have notTwo : ¬ head.val ≤ 223 := by omega
      have geThree : 224 ≤ head.val := by omega
      have notThree : ¬ head.val ≤ 239 := by omega
      have low : 240 ≤ head.val := by omega
      have high : head.val ≤ 244 := by omega
      rw [scalar_at_leading input start head _ source (by omega)]
      refine ⟨ending, code, ?_, endVal, codeVal⟩
      simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
        show (223#u8).val = 223 from rfl, show (224#u8).val = 224 from rfl,
        show (239#u8).val = 239 from rfl, show (240#u8).val = 240 from rfl,
        show (244#u8).val = 244 from rfl, geTwo, notTwo, geThree, notThree, low, high,
        ↓reduceIte] using evaluated

private theorem toLeanOctet_injective :
    ∀ a b : U8, UInt8.ofNat a.val = UInt8.ofNat b.val → a = b := by
  intro a b same
  apply UScalar.eq_of_val_eq
  have values := congrArg UInt8.toNat same
  have aBound : a.val < 256 := by scalar_tac
  have bBound : b.val < 256 := by scalar_tac
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] using values

/-- On the independent UTF-8 encoding of any interoperable multibyte
character, the translated scalar reader returns that character, consumes its
exact UTF-8 byte count, and classifies the literal as canonical. -/
theorem scalar_at_utf8_literal (input : Slice U8) (start : Usize) (scalar : Char) (rest : List U8)
    (wire : (input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar ++ rest.map (fun byte => UInt8.ofNat byte.val))
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    ∃ ending code, lex.scalar_at input start = ok (.Ok (ending, code, .Canonical)) ∧
      ending.val = start.val + scalar.utf8Size ∧ code.val = scalar.toNat := by
  rw [← Runtime.utf8Bytes_agrees, ← List.map_append] at wire
  exact scalar_at_utf8_bytes input start scalar rest
    ((List.map_inj_right toLeanOctet_injective).mp wire) multibyte interoperable

/-- A successful independent UTF-8 decode of the source suffix determines
the translated literal read, including the decoder's byte advance. -/
theorem scalar_at_utf8_decoded (input : Slice U8) (start : Usize) (scalar : Char)
    (read : ((input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val)).toByteArray.utf8DecodeChar? 0 =
      some scalar)
    (multibyte : 127 < scalar.toNat) (interoperable : Rfc.InteroperableScalar scalar) :
    ∃ ending code, lex.scalar_at input start = ok (.Ok (ending, code, .Canonical)) ∧
      ending.val = start.val + scalar.utf8Size ∧ code.val = scalar.toNat := by
  obtain ⟨suffix, split⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some read
  have wire := congrArg (fun bytes : ByteArray => bytes.data.toList) split
  simp only [List.data_toByteArray, ByteArray.toList_data_append, List.toList_toArray] at wire
  have matchingSuffix := congrArg (List.drop (String.utf8EncodeChar scalar).length) wire
  rw [List.drop_left, ← List.map_drop] at matchingSuffix
  rw [← matchingSuffix] at wire
  exact scalar_at_utf8_literal input start scalar _ wire multibyte interoperable

end JsonProtoSpec
