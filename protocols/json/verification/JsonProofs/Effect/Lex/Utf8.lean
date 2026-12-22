module

public import FictionetProtoJson.Groups.lex_utf8_width
public import JsonProofs.Record.Common
public import JsonProofs.Record.Encode.Utf8Bytes
public import JsonProofs.Effect.Lex.Byte
public import FictionetProtoJson.Groups.lex_finish_utf8
public import FictionetProtoJson.Groups.lex_utf8_at
public import FictionetProtoJson.Groups.lex_utf8_continuations_loop
import all FictionetProtoJson.Groups.lex_finish_utf8
import all FictionetProtoJson.Groups.lex_utf8_at
import all FictionetProtoJson.Groups.lex_utf8_continuations_loop

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- Postcondition for a successful UTF-8 continuation loop. -/
structure Utf8Ok (ending width next : Usize) (scalar : U32) (spelling : Spelling) : Prop where
  at_end : next = ending
  width_eq : lex.utf8_width scalar = ok width
  width_pos : 0 < width.val
  canonical : spelling = .Canonical
  interoperable : InteroperableCode scalar

private def Utf8Result (ending width : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, scalar, spelling) => Utf8Ok ending width next scalar spelling

private theorem finish_utf8_spec (ending width : Usize) (scalar : U32) :
    WP.spec (lex.finish_utf8 ending scalar width) (Utf8Result ending width) := by
  unfold lex.finish_utf8
  have measured := lexer_width_positive scalar
  cases eval : lex.utf8_width scalar with
  | ret size =>
    rw [bind_ok]
    split
    · simp [Utf8Result]
    · rename_i equal
      have sizeEqual : size = width := UScalar.eq_of_val_eq (by simpa using equal)
      subst size
      rw [eval, WP.spec_ok] at measured
      apply WP.spec_bind (lexer_validate_scalar_spec scalar)
      intro result checked
      cases result with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, Utf8Result]
        exact
          { at_end := rfl
            width_eq := eval
            width_pos := measured.1
            canonical := rfl
            interoperable := checked }
      | Err _ =>
        simp [Utf8Result, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | vis _ _ => simp [eval] at measured
  | div => simp [eval] at measured

private theorem utf8_continuations_spec (input : Slice U8) (cursor ending width : Usize)
    (scalar : U32) (inBounds : ending.val ≤ input.length) (ordered : cursor.val ≤ ending.val) :
    WP.spec (lex.utf8_continuations_loop input cursor ending scalar width) (Utf8Result ending width) := by
  induction rank : ending.val - cursor.val using Nat.strong_induction_on generalizing cursor scalar with
  | h remaining ih =>
    rw [lex.utf8_continuations_loop]
    split
    · rename_i equal
      rw [equal]
      exact finish_utf8_spec ending width scalar
    · rename_i unequal
      have different : cursor.val ≠ ending.val := fun h => unequal (UScalar.eq_of_val_eq h)
      have cursorInside : cursor.val < input.length := by omega
      have bound := input.length_ineq
      apply WP.spec_bind (Slice.index_usize_spec input cursor cursorInside)
      intro next _
      simp only [lift, bind_ok]
      split
      · simp [Utf8Result]
      · apply WP.spec_bind (U32.ShiftLeft_IScalar_spec scalar 6#i32 (by decide) (by decide))
        intro shifted _
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        intro advanced hAdvanced
        have advancedVal : advanced.val = cursor.val + 1 := hAdvanced
        exact ih _ (by omega) advanced _ (by omega) rfl

/-- Each decoded scalar fits the remaining source, and contributes no more
UTF-8 bytes than its source spelling occupied. -/
structure ScalarStepOk (input : Slice U8) (start next : Usize) (scalar : U32) where
  within : next.val ≤ input.length
  interoperable : InteroperableCode scalar
  width : Usize
  width_eq : lex.utf8_width scalar = ok width
  width_pos : 0 < width.val
  consumed : start.val + width.val ≤ next.val

/-- Postcondition for a scalar step that either fails or advances within the input. -/
def ScalarStepWithin (input : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, scalar, _) => Nonempty (ScalarStepOk input start next scalar)

private theorem utf8_width_branch_spec (input : Slice U8) (start width : Usize) (head : U8)
    (enough : start.val + width.val ≤ input.length) (lower : 1 ≤ width.val) (upper : width.val ≤ 4) :
    WP.spec (do
      let mask ← 127#u8 >>> width
      let cursor ← start + 1#usize
      let ending ← start + width
      lex.utf8_continuations input cursor ending (core.convert.num.FromU32U8.from (head &&& mask)) width)
      (ScalarStepWithin input start) := by
  apply WP.spec_bind (U8.ShiftRight_spec 127#u8 width (by scalar_tac))
  intro mask _
  have bound : input.length ≤ Usize.max := input.length_ineq
  apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  intro cursor cursorVal
  apply WP.spec_bind (Usize.add_spec (x := start) (y := width) (by omega))
  intro ending endingVal
  have cursorIndex : cursor.val = start.val + 1 := cursorVal
  apply WP.spec_mono (utf8_continuations_spec input cursor ending width _ (by omega) (by omega))
  intro result fits
  cases result with
  | Err _ => trivial
  | Ok value =>
    obtain ⟨next, scalar, spelling⟩ := value
    have rflEnd : next = ending := fits.at_end
    subst next
    exact
      ⟨{ within := by omega
         interoperable := fits.interoperable
         width := width
         width_eq := fits.width_eq
         width_pos := fits.width_pos
         consumed := by omega }⟩

/-- The translated UTF-8 path is total at an in-bounds start. If a scalar
is accepted, its decoded byte width equals the source width checked by Rust. -/
theorem utf8_at_progress (input : Slice U8) (start : Usize) (head : U8)
    (inBounds : start.val ≤ input.length) :
    WP.spec (lex.utf8_at input start head) (ScalarStepWithin input start) := by
  unfold lex.utf8_at
  repeat' split
  all_goals try solve | exact (WP.spec_ok _).mpr True.intro
  all_goals
    apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
    intro available sub
    have availableVal : available.val = input.length - start.val := sub.1
    split
    · simp [ScalarStepWithin]
    · rename_i enough
      simp only [lift, bind_ok]
      apply utf8_width_branch_spec input start _ head
      · scalar_tac
      · decide
      · decide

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

private theorem validate_of_interoperable (scalar : U32) (value : Char)
    (h : scalar.val = value.toNat) (interoperable : NoncharacterFree value) :
    lex.validate_scalar scalar = .ok (.Ok ()) := by
  have valid : value.toNat.isValidChar := value.valid
  rw [lexerScalarAccepted, h]
  have range : value.toNat ≤ 0x10ffff := by rcases valid with hsmall | ⟨_, hlarge⟩ <;> omega
  have noSurrogate : ¬ (0xd800 ≤ value.toNat ∧ value.toNat ≤ 0xdfff) := by
    rcases valid with hsmall | ⟨hlarge, _⟩ <;> omega
  exact ⟨range, noSurrogate, interoperable.1, interoperable.2⟩

private theorem utf8_continuations_encoded (input : Slice U8) (cursor ending width : Usize)
    (partialCode : U32) (count : Nat) (scalar : Char) (rest : List U8)
    (wire : input.val.drop cursor.val = Runtime.continuations scalar.toNat count ++ rest)
    (cursorPosition : cursor.val + count = ending.val) (within : ending.val ≤ input.length)
    (accumulated : partialCode.val = scalar.toNat / 2 ^ (6 * count))
    (widthValue : width.val = scalar.utf8Size) (interoperable : NoncharacterFree scalar) :
    ∃ code, lex.utf8_continuations input cursor ending partialCode width =
        ok (.Ok (ending, code, .Canonical)) ∧ code.val = scalar.toNat := by
  induction count generalizing cursor partialCode with
  | zero =>
    have atEnd : cursor = ending := UScalar.eq_of_val_eq (by omega)
    have codeVal : partialCode.val = scalar.toNat := by simpa using accumulated
    obtain ⟨size, measured, sizeVal⟩ := lexerUtf8Width partialCode scalar codeVal
    have sameWidth : size = width := UScalar.eq_of_val_eq (sizeVal.trans widthValue.symm)
    have valid := validate_of_interoperable partialCode scalar codeVal interoperable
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

private structure Utf8BranchOk (input : Slice U8) (start width : Usize)
    (head : U8) (scalar : Char) where
  ending : Usize
  code : U32
  eval : (do
    let remaining ← Slice.len input - start
    if remaining < width then ok (.Err Error.InvalidUnicode) else
      let mask ← 127#u8 >>> width
      let payload ← lift (head &&& mask)
      let initial ← lift (core.convert.num.FromU32U8.from payload)
      let cursor ← start + 1#usize
      let ending ← start + width
      lex.utf8_continuations input cursor ending initial width) =
      ok (.Ok (ending, code, .Canonical))
  end_val : ending.val = start.val + scalar.utf8Size
  code_val : code.val = scalar.toNat

private theorem utf8_encoded_branch (input : Slice U8) (start width : Usize)
    (head : U8) (scalar : Char) (count bits marker : Nat) (rest : List U8)
    (wire : input.val.drop start.val = head :: Runtime.continuations scalar.toNat count ++ rest)
    (widthValue : width.val = scalar.utf8Size) (countValue : width.val = count + 1)
    (maskValue : (127#u8).val >>> width.val = 2 ^ bits - 1) (shiftBound : width.val < 8)
    (headValue : head.val = 2 ^ bits * marker + scalar.toNat / 2 ^ (6 * count))
    (headFits : scalar.toNat / 2 ^ (6 * count) < 2 ^ bits)
    (interoperable : NoncharacterFree scalar) :
    Nonempty (Utf8BranchOk input start width head scalar) := by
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
  exact
    ⟨{ ending := ending
       code := code
       eval := by simp [available, enough, foundMask, lift, first, finish, evaluated]
       end_val := endVal.trans (congrArg (start.val + ·) widthValue)
       code_val := exactCode }⟩

/-- Witness for a multibyte UTF-8 scalar accepted by `lex.utf8_at`. -/
structure Utf8EncodedOk (input : Slice U8) (start : Usize) (scalar : Char) where
  head : U8
  tail : List U8
  ending : Usize
  code : U32
  wire : input.val.drop start.val = head :: tail
  non_ascii : 127 < head.val
  eval : lex.utf8_at input start head = ok (.Ok (ending, code, .Canonical))
  end_val : ending.val = start.val + scalar.utf8Size
  code_val : code.val = scalar.toNat

/-- On the UTF-8 encoding of any interoperable multibyte scalar, `lex.utf8_at`
returns that scalar with its exact byte advance and canonical spelling. -/
theorem utf8_at_encoded_bytes (input : Slice U8) (start : Usize) (scalar : Char)
    (rest : List U8) (wire : input.val.drop start.val = Runtime.utf8Bytes scalar.toNat ++ rest)
    (multibyte : 127 < scalar.toNat) (interoperable : NoncharacterFree scalar) :
    Nonempty (Utf8EncodedOk input start scalar) := by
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
    have width : (2#usize).val = scalar.utf8Size :=
      (Char.utf8Size_eq_two_iff.mpr ⟨multibyte, two⟩).symm
    obtain ⟨branch⟩ :=
      utf8_encoded_branch input start 2#usize head scalar 1 5 6 rest source width rfl
        (by decide) (by decide) headVal (by change scalar.toNat / 64 < 32; omega) interoperable
    have low : 194 ≤ head.val := by omega
    have high : head.val ≤ 223 := by omega
    exact
      ⟨{ head := head
         tail := Runtime.continuations scalar.toNat 1 ++ rest
         ending := branch.ending
         code := branch.code
         wire := source
         non_ascii := by omega
         eval := by
           simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
             show (223#u8).val = 223 from rfl, low, high, ↓reduceIte] using branch.eval
         end_val := branch.end_val
         code_val := branch.code_val }⟩
  · by_cases three : scalar.toNat ≤ 65535
    · let head := Runtime.octet (224 + scalar.toNat / 4096)
      have headVal : head.val = 224 + scalar.toNat / 4096 := Runtime.octet_value (by omega)
      have source : input.val.drop start.val = head :: Runtime.continuations scalar.toNat 2 ++ rest := by
        simpa [Runtime.utf8Bytes, notAscii, two, three, head] using wire
      have width : (3#usize).val = scalar.utf8Size :=
        (Char.utf8Size_eq_three_iff.mpr ⟨Nat.lt_of_not_ge two, three⟩).symm
      obtain ⟨branch⟩ :=
        utf8_encoded_branch input start 3#usize head scalar 2 4 14 rest source width rfl
          (by decide) (by decide) headVal (by change scalar.toNat / 4096 < 16; omega) interoperable
      have geTwo : 194 ≤ head.val := by omega
      have notTwo : ¬ head.val ≤ 223 := by omega
      have low : 224 ≤ head.val := by omega
      have high : head.val ≤ 239 := by omega
      exact
        ⟨{ head := head
           tail := Runtime.continuations scalar.toNat 2 ++ rest
           ending := branch.ending
           code := branch.code
           wire := source
           non_ascii := by omega
           eval := by
             simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
               show (223#u8).val = 223 from rfl, show (224#u8).val = 224 from rfl,
               show (239#u8).val = 239 from rfl, geTwo, notTwo, low, high, ↓reduceIte] using branch.eval
           end_val := branch.end_val
           code_val := branch.code_val }⟩
    · let head := Runtime.octet (240 + scalar.toNat / 262144)
      have headVal : head.val = 240 + scalar.toNat / 262144 := Runtime.octet_value (by omega)
      have source : input.val.drop start.val = head :: Runtime.continuations scalar.toNat 3 ++ rest := by
        simpa [Runtime.utf8Bytes, notAscii, two, three, head] using wire
      have width : (4#usize).val = scalar.utf8Size :=
        (Char.utf8Size_eq_four_iff.mpr (Nat.lt_of_not_ge three)).symm
      obtain ⟨branch⟩ :=
        utf8_encoded_branch input start 4#usize head scalar 3 3 30 rest source width rfl
          (by decide) (by decide) headVal (by change scalar.toNat / 262144 < 8; omega) interoperable
      have geTwo : 194 ≤ head.val := by omega
      have notTwo : ¬ head.val ≤ 223 := by omega
      have geThree : 224 ≤ head.val := by omega
      have notThree : ¬ head.val ≤ 239 := by omega
      have low : 240 ≤ head.val := by omega
      have high : head.val ≤ 244 := by omega
      exact
        ⟨{ head := head
           tail := Runtime.continuations scalar.toNat 3 ++ rest
           ending := branch.ending
           code := branch.code
           wire := source
           non_ascii := by omega
           eval := by
             simpa only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
               show (223#u8).val = 223 from rfl, show (224#u8).val = 224 from rfl,
               show (239#u8).val = 239 from rfl, show (240#u8).val = 240 from rfl,
               show (244#u8).val = 244 from rfl, geTwo, notTwo, geThree, notThree, low, high,
               ↓reduceIte] using branch.eval
           end_val := branch.end_val
           code_val := branch.code_val }⟩

private theorem continuation_range {byte : U8} (masked : byte.val &&& 192 = 128) :
    128 ≤ byte.val ∧ byte.val < 192 := by
  have high := congrArg (· / (2 ^ 6 : Nat)) masked
  have byteRange : byte.val < 256 := by scalar_tac
  rw [Nat.and_div_two_pow] at high
  change (byte.val / 64) &&& (2 ^ 2 - 1) = 2 at high
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at high
  omega

private structure ContinuationSourceOk (input : Slice U8) (cursor ending width : Usize)
    (accumulated : U32) (count : Nat) (reported : Usize) (code : U32) (spelling : Spelling) : Prop where
  at_end : reported = ending
  canonical : spelling = .Canonical
  valid : InteroperableCode code
  width_eq : lex.utf8_width code = ok width
  prefix_val : accumulated.val = code.val / 2 ^ (6 * count)
  wire : ∃ rest, input.val.drop cursor.val = Runtime.continuations code.val count ++ rest

private def ContinuationSource (input : Slice U8) (cursor ending width : Usize)
    (accumulated : U32) (count : Nat)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (reported, code, spelling) =>
    ContinuationSourceOk input cursor ending width accumulated count reported code spelling

private theorem utf8_continuations_source (input : Slice U8) (cursor ending width : Usize)
    (accumulated : U32) (count : Nat)
    (position : cursor.val + count = ending.val) (within : ending.val ≤ input.length)
    (bounded : count ≤ 3) (accBound : accumulated.val < 2 ^ (32 - 6 * count)) :
    WP.spec (lex.utf8_continuations input cursor ending accumulated width)
      (ContinuationSource input cursor ending width accumulated count) := by
  induction count generalizing cursor accumulated with
  | zero =>
    have atEnd : cursor = ending := UScalar.eq_of_val_eq (by omega)
    change WP.spec (lex.utf8_continuations_loop input cursor ending accumulated width) _
    obtain ⟨measured, widthEvaluated, _⟩ := Runtime.ok_value (lexer_width_positive accumulated)
    rw [lex.utf8_continuations_loop, ite_eq_left atEnd, lex.finish_utf8, widthEvaluated, bind_ok]
    split
    · simp [ContinuationSource]
    · rename_i equal
      have same : measured = width := UScalar.eq_of_val_eq (by simpa using equal)
      subst measured
      apply WP.spec_bind (lexer_validate_scalar_spec accumulated)
      intro result valid
      cases result with
      | Err _ =>
        simp [ContinuationSource, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, ContinuationSource]
        exact
          { at_end := atEnd
            canonical := rfl
            valid := valid
            width_eq := widthEvaluated
            prefix_val := by simp
            wire := ⟨input.val.drop cursor.val, rfl⟩ }
  | succ count ih =>
    have notEnd : cursor ≠ ending := by intro same; rw [same] at position; omega
    have inside : cursor.val < input.length := by omega
    have inputBound : input.length ≤ Usize.max := input.length_ineq
    change WP.spec (lex.utf8_continuations_loop input cursor ending accumulated width) _
    rw [lex.utf8_continuations_loop, ite_eq_right notEnd]
    apply WP.spec_bind (Slice.index_usize_spec input cursor inside)
    intro byte seen
    simp only [lift, bind_ok]
    split
    · simp [ContinuationSource]
    · rename_i marker
      have range := continuation_range (byte := byte) (by simpa using marker)
      have low : (byte &&& 63#u8).val = byte.val % 64 := by
        rw [Runtime.and_value]
        exact Nat.and_two_pow_sub_one_eq_mod byte.val 6
      have lowBound : byte.val % 64 < 64 := Nat.mod_lt _ (by decide)
      have enough : accumulated.val < 2 ^ 26 := by
        apply Nat.lt_of_lt_of_le accBound
        exact Nat.pow_le_pow_right (by decide) (by omega)
      apply WP.spec_bind (U32.ShiftLeft_IScalar_spec accumulated 6#i32 (by decide) (by decide))
      intro shifted shiftSpec
      have shiftVal := shiftSpec.1
      rw [show (6#i32).toNat = 6 by decide, U32.size, U32.numBits, UScalarTy.U32_numBits_eq,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at shiftVal
      let nextCode := shifted ||| core.convert.num.FromU32U8.from (byte &&& 63#u8)
      have nextCodeVal : nextCode.val = 64 * accumulated.val + byte.val % 64 := by
        change (shifted ||| core.convert.num.FromU32U8.from (byte &&& 63#u8)).val = _
        rw [Runtime.or_value, shiftVal, core.convert.num.FromU32U8.from_val_eq, low, Nat.mul_comm]
        exact (Nat.two_pow_add_eq_or_of_lt lowBound _).symm
      have nextBound : nextCode.val < 2 ^ (32 - 6 * count) := by
        rw [show 32 - 6 * count = (32 - 6 * (count + 1)) + 6 by omega, Nat.pow_add]
        omega
      apply WP.spec_bind (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      intro next advance
      have nextPosition : next.val = cursor.val + 1 := advance
      apply WP.spec_mono (ih next nextCode (by omega) (by omega) nextBound)
      intro result post
      cases result with
      | Err _ => trivial
      | Ok triple =>
        obtain ⟨reported, code, spelling⟩ := triple
        obtain ⟨rest, tailWire⟩ := post.wire
        refine
          { at_end := post.at_end
            canonical := post.canonical
            valid := post.valid
            width_eq := post.width_eq
            prefix_val := by
              rw [continuation_quotient, ← post.prefix_val, nextCodeVal]
              omega
            wire := ⟨rest, ?_⟩ }
        have matchingByte :
            byte = Runtime.continuation code.val (6 * count) := by
          apply UScalar.eq_of_val_eq
          have digitBound := Nat.mod_lt (code.val / 2 ^ (6 * count)) (by decide : 0 < 64)
          rw [Runtime.continuation, Runtime.octet_value (Nat.add_lt_add_left digitBound 128 |>.trans
            (by decide : 128 + 64 < 256)), ← post.prefix_val, nextCodeVal]
          omega
        rw [List.drop_eq_getElem_cons inside, ← seen, matchingByte, ← nextPosition, tailWire]
        rfl

/-- Witness reconstructing the exact UTF-8 wire bytes consumed by `lex.utf8_at`. -/
structure MultibyteSourceOk (input : Slice U8) (start next : Usize) (code : U32) (spelling : Spelling) : Prop where
  lower : 128 ≤ code.val
  canonical : spelling = .Canonical
  advance : next.val = start.val + (Runtime.utf8Bytes code.val).length
  wire : ∃ rest, input.val.drop start.val = Runtime.utf8Bytes code.val ++ rest

/-- Postcondition reconstructing the exact UTF-8 wire bytes consumed by `lex.utf8_at`. -/
def MultibyteSource (input : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, code, spelling) => MultibyteSourceOk input start next code spelling

private theorem measured_character (code : U32) (width : Usize) (valid : InteroperableCode code)
    (measured : lex.utf8_width code = ok width) :
    ∃ scalar : Char, scalar.toNat = code.val ∧ scalar.utf8Size = width.val := by
  let char := codeCharacter code valid
  have charVal : char.toNat = code.val := codeCharacter_toNat code valid
  obtain ⟨size, evaluated, sizeVal⟩ := lexerUtf8Width code char charVal.symm
  have sizeEq := ok_injective (evaluated.symm.trans measured)
  exact ⟨char, charVal, (sizeEq ▸ sizeVal).symm⟩

private theorem utf8_branch_source (input : Slice U8) (start width : Usize)
    (head : U8) (count bits marker : Nat)
    (inside : start.val < input.length) (first : input.val[start.val] = head)
    (countValue : width.val = count + 1) (countBound : count ≤ 3)
    (maskValue : (127#u8).val >>> width.val = 2 ^ bits - 1) (shiftBound : width.val < 8)
    (highBits : head.val / 2 ^ bits = marker) (accBits : 2 ^ bits ≤ 2 ^ (32 - 6 * count))
    (encoding : ∀ code, InteroperableCode code → lex.utf8_width code = ok width →
      128 ≤ code.val ∧ Runtime.utf8Bytes code.val =
        Runtime.octet (2 ^ bits * marker + code.val / 2 ^ (6 * count)) ::
          Runtime.continuations code.val count) :
    WP.spec (do
      let remaining ← Slice.len input - start
      if remaining < width then ok (.Err Error.InvalidUnicode) else
        let mask ← 127#u8 >>> width
        let payload ← lift (head &&& mask)
        let initial ← lift (core.convert.num.FromU32U8.from payload)
        let cursor ← start + 1#usize
        let ending ← start + width
        lex.utf8_continuations input cursor ending initial width) (MultibyteSource input start) := by
  have bound : input.length ≤ Usize.max := input.length_ineq
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  intro remaining available
  have remainingVal : remaining.val = input.length - start.val := by simpa using available.1
  split
  · simp [MultibyteSource]
  · rename_i enough
    have room : start.val + width.val ≤ input.length := by scalar_tac
    apply WP.spec_bind (U8.ShiftRight_spec 127#u8 width shiftBound)
    intro mask maskSpec
    simp only [lift, bind_ok]
    apply WP.spec_bind (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
    intro cursor atCursor
    have cursorVal : cursor.val = start.val + 1 := atCursor
    apply WP.spec_bind (Usize.add_spec (x := start) (y := width) (by omega))
    intro ending atEnd
    let partialCode := core.convert.num.FromU32U8.from (head &&& mask)
    have partialVal : partialCode.val = head.val % 2 ^ bits := by
      change (core.convert.num.FromU32U8.from (head &&& mask)).val = _
      rw [core.convert.num.FromU32U8.from_val_eq, Runtime.and_value, maskSpec.1, maskValue,
        Nat.and_two_pow_sub_one_eq_mod]
    have partialBound : partialCode.val < 2 ^ (32 - 6 * count) := by
      rw [partialVal]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) accBits
    apply WP.spec_mono (utf8_continuations_source input cursor ending width partialCode count
      (by omega) (by omega) countBound partialBound)
    intro result checked
    cases result with
    | Err _ => trivial
    | Ok triple =>
      obtain ⟨reported, code, spelling⟩ := triple
      have rflEnd : reported = ending := checked.at_end
      subst reported
      obtain ⟨rest, tailWire⟩ := checked.wire
      obtain ⟨large, spellingBytes⟩ := encoding code checked.valid checked.width_eq
      have rawHead : head.val = 2 ^ bits * marker + code.val / 2 ^ (6 * count) := by
        have decomposed := Nat.mod_add_div head.val (2 ^ bits)
        rw [highBits, ← partialVal, checked.prefix_val, Nat.add_comm] at decomposed
        exact decomposed.symm
      have leading : Runtime.octet (2 ^ bits * marker + code.val / 2 ^ (6 * count)) = head := by
        apply UScalar.eq_of_val_eq
        have headBound := U8.lt_succ_max head
        rw [← rawHead, Runtime.octet_value headBound]
      refine
        { lower := large
          canonical := checked.canonical
          advance := by rw [spellingBytes, List.length_cons, Runtime.continuations_length, ← countValue, atEnd]
          wire := ⟨rest, ?_⟩ }
      rw [List.drop_eq_getElem_cons inside, first, ← cursorVal, tailWire, spellingBytes, leading]
      rfl

private theorem two_byte_encoding (code : U32) (valid : InteroperableCode code)
    (measured : lex.utf8_width code = ok 2#usize) :
    128 ≤ code.val ∧ Runtime.utf8Bytes code.val =
      Runtime.octet (192 + code.val / 64) :: Runtime.continuations code.val 1 := by
  obtain ⟨char, val, size⟩ := measured_character code 2#usize valid measured
  have range := Char.utf8Size_eq_two_iff.mp size
  change 127 < char.toNat ∧ char.toNat ≤ 2047 at range
  rw [val] at range
  exact ⟨by omega, by simp [Runtime.utf8Bytes, Nat.not_le_of_gt range.1, range.2]⟩

private theorem three_byte_encoding (code : U32) (valid : InteroperableCode code)
    (measured : lex.utf8_width code = ok 3#usize) :
    128 ≤ code.val ∧ Runtime.utf8Bytes code.val =
      Runtime.octet (224 + code.val / 4096) :: Runtime.continuations code.val 2 := by
  obtain ⟨char, val, size⟩ := measured_character code 3#usize valid measured
  have range := Char.utf8Size_eq_three_iff.mp size
  change 2047 < char.toNat ∧ char.toNat ≤ 65535 at range
  rw [val] at range
  exact ⟨by omega, by simp [Runtime.utf8Bytes, show ¬ code.val ≤ 127 by omega,
    Nat.not_le_of_gt range.1, range.2]⟩

private theorem four_byte_encoding (code : U32) (valid : InteroperableCode code)
    (measured : lex.utf8_width code = ok 4#usize) :
    128 ≤ code.val ∧ Runtime.utf8Bytes code.val =
      Runtime.octet (240 + code.val / 262144) :: Runtime.continuations code.val 3 := by
  obtain ⟨char, val, size⟩ := measured_character code 4#usize valid measured
  have range := Char.utf8Size_eq_four_iff.mp size
  change 65535 < char.toNat at range
  rw [val] at range
  exact ⟨by omega, by simp [Runtime.utf8Bytes, show ¬ code.val ≤ 127 by omega,
    show ¬ code.val ≤ 2047 by omega, Nat.not_le_of_gt range]⟩

/-- Any successful `lex.utf8_at` decode consumed exactly the UTF-8 encoding
of its decoded multibyte scalar. -/
theorem utf8_at_source (input : Slice U8) (start : Usize) (head : U8)
    (inside : start.val < input.length) (first : input.val[start.val] = head) :
    WP.spec (lex.utf8_at input start head) (MultibyteSource input start) := by
  simp only [lex.utf8_at, UScalar.le_equiv, show (194#u8).val = 194 from rfl,
    show (223#u8).val = 223 from rfl, show (224#u8).val = 224 from rfl,
    show (239#u8).val = 239 from rfl, show (240#u8).val = 240 from rfl,
    show (244#u8).val = 244 from rfl]
  repeat' split
  all_goals first
    | exact (WP.spec_ok _).mpr True.intro
    | exact utf8_branch_source input start 2#usize head 1 5 6 inside first
        rfl (by decide) (by decide) (by decide) (by change head.val / 32 = 6; omega)
        (by decide) two_byte_encoding
    | exact utf8_branch_source input start 3#usize head 2 4 14 inside first
        rfl (by decide) (by decide) (by decide) (by change head.val / 16 = 14; omega)
        (by decide) three_byte_encoding
    | exact utf8_branch_source input start 4#usize head 3 3 30 inside first
        rfl (by decide) (by decide) (by decide) (by change head.val / 8 = 30; omega)
        (by decide) four_byte_encoding

end JsonProtoSpec
