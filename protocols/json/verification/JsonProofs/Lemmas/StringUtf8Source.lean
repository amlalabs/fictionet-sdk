module

public import JsonProofs.Lemmas.StringUtf8Literal
import all JsonProofs.Lemmas.StringUtf8Literal
import all JsonProofs.Lemmas.EncoderUtf8
import all JsonProofs.Lemmas.ScannedNames

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem continuation_range {byte : U8} (masked : byte.val &&& 192 = 128) :
    128 ≤ byte.val ∧ byte.val < 192 := by
  have high := congrArg (· / (2 ^ 6 : Nat)) masked
  have byteRange : byte.val < 256 := by scalar_tac
  rw [Nat.and_div_two_pow] at high
  change (byte.val / 64) &&& (2 ^ 2 - 1) = 2 at high
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at high
  omega

private def ContinuationSource (input : Slice U8) (cursor ending width : Usize)
    (accumulated : U32) (count : Nat)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (reported, code, spelling) =>
    reported = ending ∧ spelling = .Canonical ∧ InteroperableCode code ∧
    lex.utf8_width code = ok width ∧ accumulated.val = code.val / 2 ^ (6 * count) ∧
    ∃ rest, input.val.drop cursor.val = Runtime.continuations code.val count ++ rest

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
        exact ⟨atEnd, by trivial, valid, widthEvaluated, by simp, input.val.drop cursor.val, rfl⟩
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
        obtain ⟨sameEnd, minimal, valid, measured, nextValue, rest, tailWire⟩ := post
        refine ⟨sameEnd, minimal, valid, measured, ?_, rest, ?_⟩
        · rw [continuation_quotient, ← nextValue, nextCodeVal]
          omega
        · have matchingByte :
              byte = Runtime.continuation code.val (6 * count) := by
            apply UScalar.eq_of_val_eq
            have digitBound := Nat.mod_lt (code.val / 2 ^ (6 * count)) (by decide : 0 < 64)
            rw [Runtime.continuation, Runtime.octet_value (Nat.add_lt_add_left digitBound 128 |>.trans
              (by decide : 128 + 64 < 256)), ← nextValue, nextCodeVal]
            omega
          rw [List.drop_eq_getElem_cons inside, ← seen, matchingByte, ← nextPosition, tailWire]
          rfl

private def MultibyteSource (input : Slice U8) (start : Usize)
    (result : core.result.Result (Usize × U32 × Spelling) fictionet_proto_json.Error) : Prop :=
  match result with
  | .Err _ => True
  | .Ok (next, code, spelling) =>
    128 ≤ code.val ∧ spelling = .Canonical ∧
      next.val = start.val + (Runtime.utf8Bytes code.val).length ∧
      ∃ rest, input.val.drop start.val = Runtime.utf8Bytes code.val ++ rest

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
      obtain ⟨rfl, minimal, valid, measured, codeVal, rest, tailWire⟩ := checked
      obtain ⟨large, spellingBytes⟩ := encoding code valid measured
      have rawHead : head.val = 2 ^ bits * marker + code.val / 2 ^ (6 * count) := by
        have decomposed := Nat.mod_add_div head.val (2 ^ bits)
        rw [highBits, ← partialVal, codeVal, Nat.add_comm] at decomposed
        exact decomposed.symm
      have leading : Runtime.octet (2 ^ bits * marker + code.val / 2 ^ (6 * count)) = head := by
        apply UScalar.eq_of_val_eq
        have headBound := U8.lt_succ_max head
        rw [← rawHead, Runtime.octet_value headBound]
      refine ⟨large, minimal, ?_, rest, ?_⟩
      · rw [spellingBytes, List.length_cons, Runtime.continuations_length, ← countValue, atEnd]
      · rw [List.drop_eq_getElem_cons inside, first, ← cursorVal, tailWire, spellingBytes, leading]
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

private theorem utf8_at_source (input : Slice U8) (start : Usize) (head : U8)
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

private theorem octet_not_escape (value : Nat) (bound : value < 256) (other : value ≠ 92) :
    Runtime.octet value ≠ 92#u8 := by
  intro same
  apply other
  have exactVal := Runtime.octet_value bound
  rw [same] at exactVal
  exact exactVal.symm

private theorem continuations_no_escape (code count : Nat) :
    ∀ byte ∈ Runtime.continuations code count, byte ≠ 92#u8 := by
  induction count with
  | zero => simp [Runtime.continuations]
  | succ count ih =>
    intro byte member
    rcases List.mem_cons.mp member with same | tail
    · rw [same, Runtime.continuation]
      have bound := Nat.mod_lt (code / 2 ^ (6 * count)) (by decide : 0 < 64)
      exact octet_not_escape _ (by omega) (by omega)
    · exact ih byte tail

private theorem utf8Bytes_no_escape (code : Nat) (upper : code < 0x110000) (other : code ≠ 92) :
    ∀ byte ∈ Runtime.utf8Bytes code, byte ≠ 92#u8 := by
  unfold Runtime.utf8Bytes
  split
  · rename_i ascii
    intro byte member
    have same : byte = Runtime.octet code := by simpa using member
    exact same.symm ▸ octet_not_escape _ (by omega) other
  · split
    · rename_i two
      intro byte member
      rcases List.mem_cons.mp member with same | tail
      · rw [same]
        exact octet_not_escape _ (by omega) (by omega)
      · exact continuations_no_escape code 1 byte tail
    · split
      · rename_i three
        intro byte member
        rcases List.mem_cons.mp member with same | tail
        · rw [same]
          exact octet_not_escape _ (by omega) (by omega)
        · exact continuations_no_escape code 2 byte tail
      · intro byte member
        rcases List.mem_cons.mp member with same | tail
        · rw [same]
          exact octet_not_escape _ (by omega) (by omega)
        · exact continuations_no_escape code 3 byte tail

private theorem literal_ascii_source
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead)) (within : start.val < input.length)
    (ascii : lead.val ≤ 127) (notEscape : lead ≠ 92#u8) :
    32 ≤ code.val ∧ code.val ≠ 34 ∧ code.val ≠ 92 ∧ spelling = .Canonical ∧
      next.val = start.val + (Runtime.utf8Bytes code.val).length ∧
      ∃ rest, input.val.drop start.val = Runtime.utf8Bytes code.val ++ rest := by
  have inputBound := input.length_ineq
  have sameHead : input.val[start.val] = lead :=
    core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input start within).symm.trans read))
  obtain ⟨afterByte, advanced, afterVal⟩ := Runtime.ok_value
    (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
  rw [lex.scalar_at, read] at successful
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at successful
  split at successful
  · exact (notEscape rfl).elim
  · cases ok_injective successful
  · have notQuote : lead ≠ 34#u8 := by
      intro same
      subst lead
      contradiction
    by_cases control : lead.val ≤ 31
    · simp [UScalar.le_equiv, control] at successful
    · have lower : 32 ≤ lead.val := by omega
      have computed : ok (core.result.Result.Ok (E := fictionet_proto_json.Error)
          (afterByte, core.convert.num.FromU32U8.from lead, Spelling.Canonical)) =
            ok (.Ok (next, code, spelling)) := by
        simpa [UScalar.le_equiv, control, lower, ascii, advanced, lift] using successful
      have decoded := core.result.Result.Ok.inj (ok_injective computed)
      have sameNext : afterByte = next := congrArg Prod.fst decoded
      have sameCode : core.convert.num.FromU32U8.from lead = code :=
        congrArg (fun x => x.2.1) decoded
      have sameSpelling : Spelling.Canonical = spelling := congrArg (fun x => x.2.2) decoded
      have codeVal : code.val = lead.val := by
        rw [← sameCode, core.convert.num.FromU32U8.from_val_eq]
      have quoteCode : code.val ≠ 34 := by
        intro equal
        apply notQuote
        exact UScalar.eq_of_val_eq (codeVal.symm.trans equal)
      have escapeCode : code.val ≠ 92 := by
        intro equal
        apply notEscape
        exact UScalar.eq_of_val_eq (codeVal.symm.trans equal)
      have raw : Runtime.utf8Bytes code.val = [lead] := by
        rw [Runtime.utf8Bytes, codeVal, ite_eq_left ascii]
        congr 1
        exact UScalar.eq_of_val_eq (Runtime.octet_value (by omega))
      refine ⟨codeVal.symm ▸ lower, quoteCode, escapeCode, sameSpelling.symm, ?_,
        input.val.drop (start.val + 1), ?_⟩
      · rw [raw, ← sameNext]
        exact afterVal
      · rw [raw, List.drop_eq_getElem_cons within, sameHead]
        rfl

/-- A successful literal scalar read consumes exactly that scalar's UTF-8
encoding. The raw byte span has neither an escape introducer nor a quote
character as its decoded scalar. -/
theorem scalar_at_raw_source
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead)) (notEscape : lead ≠ 92#u8) :
    32 ≤ code.val ∧ code.val ≠ 34 ∧ code.val ≠ 92 ∧ spelling = .Canonical ∧
      next.val = start.val + (Runtime.utf8Bytes code.val).length ∧
      (∃ rest, input.val.drop start.val = Runtime.utf8Bytes code.val ++ rest) ∧
      ∀ byte ∈ Runtime.utf8Bytes code.val, byte ≠ 92#u8 := by
  have inside : start.val < input.length := by
    by_contra! outside
    rw [lexerByteOutOfBounds input start outside] at read
    cases ok_injective read
  have asRead : input.val[start.val] = lead :=
    core.result.Result.Ok.inj (ok_injective ((lexerByteInBounds input start inside).symm.trans read))
  have upper : code.val < 0x110000 := by
    have checked := scalar_at_progress input start
    rw [successful, WP.spec_ok] at checked
    have valid : Char.isValidCharNat code.val := checked.2.1.1
    rcases valid with small | ⟨_, large⟩ <;> omega
  by_cases ascii : lead.val ≤ 127
  · obtain ⟨lower, quoteCode, escapeCode, minimal, advance, rest, wire⟩ :=
      literal_ascii_source successful read inside ascii notEscape
    exact ⟨lower, quoteCode, escapeCode, minimal, advance, ⟨rest, wire⟩,
      utf8Bytes_no_escape code.val upper escapeCode⟩
  · have source : input.val.drop start.val = lead :: input.val.drop (start.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, asRead]
    have computed := scalar_at_leading input start lead _ source (Nat.lt_of_not_ge ascii)
    have checked := utf8_at_source input start lead inside asRead
    rw [← computed, successful, WP.spec_ok] at checked
    have large : 128 ≤ code.val := checked.1
    exact ⟨by omega, by omega, by omega, checked.2.1, checked.2.2.1, checked.2.2.2,
      utf8Bytes_no_escape code.val upper (by omega)⟩

/-- The same literal span decodes to that scalar in Lean's UTF-8 decoder. -/
theorem scalar_at_raw_decodes
    (successful : lex.scalar_at input start = ok (.Ok (next, code, spelling)))
    (read : lex.byte input start = ok (.Ok lead)) (notEscape : lead ≠ 92#u8) :
    ∃ scalar : Char, scalar.toNat = code.val ∧ next.val = start.val + scalar.utf8Size ∧
      ((input.val.drop start.val).map (fun byte => UInt8.ofNat byte.val)).toByteArray.utf8DecodeChar? 0 =
        some scalar := by
  obtain ⟨_, _, _, _, advances, ⟨rest, wire⟩, _⟩ := scalar_at_raw_source successful read notEscape
  have checked := scalar_at_progress input start
  rw [successful, WP.spec_ok] at checked
  have valid : InteroperableCode code := checked.2.1
  let scalar := codeCharacter code valid
  have scalarVal : scalar.toNat = code.val := codeCharacter_toNat code valid
  have encoding : (Runtime.utf8Bytes code.val).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar := by
    rw [← scalarVal, Runtime.utf8Bytes_agrees]
  have width := congrArg List.length encoding
  simp only [List.length_map, String.length_utf8EncodeChar] at width
  refine ⟨scalar, scalarVal, by omega, ?_⟩
  rw [wire, List.map_append, encoding, List.toByteArray_append]
  exact ByteArray.utf8DecodeChar?_utf8EncodeChar_append

end JsonProtoSpec
