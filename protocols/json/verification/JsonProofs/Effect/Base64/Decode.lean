module

public import JsonProofs.Record.Base64.Bytes
public import JsonProofs.Record.Base64.SimdStore
public import JsonProofs.Effect.Base64.Alphabet
public import SimdSpec.Transfer
public import FictionetProtoJson.Groups.base64_decode_group
public import FictionetProtoJson.Groups.base64_decode_tail
public import FictionetProtoJson.Groups.base64_encode_loop
import all FictionetProtoJson.Groups.base64_decode_group
import all FictionetProtoJson.Groups.base64_decode_tail
import all FictionetProtoJson.Groups.base64_encode_loop
public import FictionetProtoJson.Groups.base64_decode_groups_loop
public import FictionetProtoJson.Groups.base64_decode
import all FictionetProtoJson.Groups.base64_decode
import all FictionetProtoJson.Groups.base64_decode_blocks_loop
import all FictionetProtoJson.Groups.base64_decode_groups_loop
import all FictionetProtoJson.Groups.base64_decode_start

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- A one-b64Symbol terminal group is rejected before touching the caller's buffer. -/
theorem decode_invalid_length (input output : Slice U8)
    (length : input.length % 4 = 1) :
    WP.spec (base64.decode input output)
      (fun outcome => outcome = (.Err .InvalidLength, output)) := by
  unfold base64.decode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 4#usize) (by decide))
  intro groups _
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 4#usize) (by decide))
  intro remainder hRemainder
  have remainderOne : remainder = 1#usize := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, length] using hRemainder
  simp [remainderOne]

/-- The translated decoder refuses an undersized buffer before writing. -/
theorem decode_output_too_small (input output : Slice U8)
    (framed : input.length % 4 ≠ 1)
    (capacity : output.length < input.length * 3 / 4) :
    WP.spec (base64.decode input output)
      (fun outcome => outcome = (.Err .OutputTooSmall, output)) := by
  unfold base64.decode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 4#usize) (by decide))
  intro groups hGroups
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 4#usize) (by decide))
  intro remainder hRemainder
  have groupsVal : groups.val = input.length / 4 := hGroups
  have remainderVal : remainder.val = input.length % 4 := hRemainder
  have remainderNotOne : remainder ≠ 1#usize := by
    intro equal
    exact framed (remainderVal.symm.trans (congrArg UScalar.val equal))
  rw [ite_eq_right remainderNotOne]
  have inputBound : input.length ≤ Usize.max := input.length_ineq
  have groupsBound : groups.val * 3 ≤ Usize.max := by omega
  apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 3#usize) groupsBound)
  intro full hFull
  have fullVal : full.val = groups.val * 3 := hFull
  apply WP.spec_bind (Pₘ := fun tail => tail.val = remainder.val - 1)
  · split
    next hz => simp [hz, WP.spec_ok]
    next hn =>
      have nonzero : remainder.val ≠ 0 := fun zero => hn (UScalar.eq_of_val_eq zero)
      have atLeastOne : (1#usize).val ≤ remainder.val := by
        change 1 ≤ remainder.val
        omega
      apply WP.spec_mono (Usize.sub_spec (x := remainder) (y := 1#usize) atLeastOne)
      intro tail valid
      exact valid.1
  · intro tail tailVal
    have length : full.val + tail.val = input.length * 3 / 4 := by omega
    have writtenBound : full.val + tail.val ≤ Usize.max := by omega
    apply WP.spec_bind (Usize.add_spec (x := full) (y := tail) writtenBound)
    intro written hWritten
    have tooSmall : Slice.len output < written := by
      simp only [UScalar.lt_equiv, Slice.len_val, hWritten, length]
      exact capacity
    simp [tooSmall, WP.spec_ok]

/-- With two valid alphabet symbols left, the decoder rejects a nonzero
low nibble in the final sextet before touching the output. -/
theorem decode_two_symbol_tail_rejects (input output : Slice U8) (read write : Usize)
    (tailLength : read.val + 2 = input.val.length) (first second : Nat)
    (firstDigit : b64Digit (input.val[read.val]'(by omega)).val = some first)
    (secondDigit : b64Digit (input.val[read.val + 1]'(by omega)).val = some second)
    (noncanonical : second % 16 ≠ 0) :
    WP.spec (base64.decode_tail input output read write)
      (fun outcome => outcome = (.Err .NonCanonicalTail, output)) := by
  unfold base64.decode_tail
  have firstBound : read.val < input.length := by
    change read.val < input.val.length
    omega
  apply WP.spec_bind (Slice.index_usize_spec input read firstBound)
  intro firstByte hFirstByte
  have firstValue : b64Digit firstByte.val = some first := hFirstByte ▸ firstDigit
  apply WP.spec_bind (sextet_refines firstByte)
  intro firstResult hFirstResult
  cases firstResult with
  | Err error => cases error <;> simp [digitOutcome, firstValue] at hFirstResult
  | Ok firstSextet =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have inputBound := input.length_ineq
    have readBound : read.val + (1#usize).val ≤ Usize.max := by
      change read.val + 1 ≤ Usize.max
      omega
    apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize) readBound)
    intro secondIndex hSecondIndex
    have secondIndexVal : secondIndex.val = read.val + 1 := hSecondIndex
    have secondBound : secondIndex.val < input.length := by
      change secondIndex.val < input.val.length
      omega
    apply WP.spec_bind (Slice.index_usize_spec input secondIndex secondBound)
    intro secondByte hSecondByte
    have secondValue : b64Digit secondByte.val = some second := by
      rw [hSecondByte]
      simpa only [secondIndexVal] using secondDigit
    apply WP.spec_bind (sextet_refines secondByte)
    intro secondResult hSecondResult
    cases secondResult with
    | Err error => cases error <;> simp [digitOutcome, secondValue] at hSecondResult
    | Ok secondSextet =>
      have secondSextetVal : secondSextet.val = second := by
        simpa [digitOutcome, secondValue] using hSecondResult
      simp only [bind_ok]
      have directlyBound : read.val ≤ (Slice.len input).val := by
        rw [Slice.len_val]
        change read.val ≤ input.val.length
        omega
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := read) directlyBound)
      intro length hLength
      have two : length = 2#usize := by
        apply UScalar.eq_of_val_eq
        have lengthVal : length.val = input.val.length - read.val := hLength.1
        change length.val = 2
        omega
      simp only [two, ↓reduceIte]
      apply WP.spec_bind (U8.rem_spec secondSextet (y := 16#u8) (by decide))
      intro unused hUnused
      have nonzero : unused ≠ 0#u8 := by
        intro zero
        apply noncanonical
        have unusedVal : unused.val = second % 16 := by
          simpa [secondSextetVal] using hUnused
        simpa [zero] using unusedVal.symm
      simp [nonzero, WP.spec_ok]

private theorem digit_ok_value {byte val : U8}
    (h : digitOutcome (.Ok val) = some (b64Digit byte.val)) :
    b64Digit byte.val = some val.val ∧ val.val < 64 := by
  have equality : b64Digit byte.val = some val.val := by simpa [digitOutcome] using h.symm
  exact ⟨equality, (b64Symbol_of_digit equality).1⟩

private theorem digit_err_value {byte : U8} {error : base64.Error}
    (h : digitOutcome (.Err error) = some (b64Digit byte.val)) :
    error = .InvalidCharacter ∧ b64Digit byte.val = none := by
  cases error <;> simp_all [digitOutcome]

private theorem lookup_digit (table : Aeneas.Std.Array U8 256#usize)
    (known : ∀ i : Nat, ∀ h : i < table.val.length,
      (table.val[i]'h).val = (b64Digit i).getD 255)
    (byte : U8) :
    WP.spec (do
      let index ← lift (UScalar.cast .Usize byte)
      Array.index_usize table index) (fun result =>
      b64Digit byte.val = if result.val < 64 then some result.val else none) := by
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize byte (by scalar_tac))
  intro index indexVal
  have bound : index.val < table.val.length := by
    rw [Array.length_eq, indexVal]
    scalar_tac
  apply WP.spec_mono (Array.index_usize_spec table index bound)
  intro value valueEq
  have entry : value.val = (b64Digit byte.val).getD 255 := by
    rw [valueEq, known, indexVal]
  cases d : b64Digit byte.val with
  | none => simp [d, entry]
  | some sextet =>
    have valid := (b64Symbol_of_digit d).1
    simp [d, entry, valid]

private theorem or_lt64 (left right : Nat) :
    left ||| right < 64 ↔ left < 64 ∧ right < 64 := by
  change left ||| right < 2 ^ 6 ↔ left < 2 ^ 6 ∧ right < 2 ^ 6
  rw [← Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 6), Nat.or_div_two_pow, Nat.or_eq_zero_iff]
  simp

/-- A full base64url group either writes the three RFC octets at the supplied
offsets or rejects an invalid character without changing the buffer. -/
private theorem decode_group_refines (input output : Slice U8) (read write : Usize)
    (inputRoom : read.val + 4 ≤ input.val.length)
    (outputRoom : write.val + 3 ≤ output.val.length) :
    WP.spec (base64.decode_group input output read write) (fun (status, result) =>
      match groupDigits input.val read.val with
      | none => status = .Err .InvalidCharacter ∧ result = output
      | some (p, q, r, s) =>
        status = .Ok () ∧ result.val.map (fun (b : U8) => b.val) =
          decodeGroupBytes (output.val.map (fun (b : U8) => b.val)) write.val p q r s) := by
  unfold base64.decode_group
  apply WP.spec_bind decode_alphabet_refines
  intro table known
  have inputBound : input.val.length ≤ Usize.max := input.length_ineq
  have outputBound : output.val.length ≤ Usize.max := output.length_ineq
  have firstBound : read.val < input.val.length := by omega
  have secondBound : read.val + 1 < input.val.length := by omega
  have thirdBound : read.val + 2 < input.val.length := by omega
  have fourthBound : read.val + 3 < input.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec input read firstBound)
  intro firstByte firstByteVal
  rw [← Aeneas.Std.bind_assoc]
  apply WP.spec_bind (lookup_digit table known firstByte)
  intro p firstDigit
  apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize)
    (by change read.val + 1 ≤ _; omega))
  intro secondIndex secondIndexVal
  change secondIndex.val = read.val + 1 at secondIndexVal
  apply WP.spec_bind (Slice.index_usize_spec input secondIndex
    (by change secondIndex.val < input.val.length; omega))
  intro secondByte secondByteVal
  rw [← Aeneas.Std.bind_assoc]
  apply WP.spec_bind (lookup_digit table known secondByte)
  intro q secondDigit
  apply WP.spec_bind (Usize.add_spec (x := read) (y := 2#usize)
    (by change read.val + 2 ≤ _; omega))
  intro thirdIndex thirdIndexVal
  change thirdIndex.val = read.val + 2 at thirdIndexVal
  apply WP.spec_bind (Slice.index_usize_spec input thirdIndex
    (by change thirdIndex.val < input.val.length; omega))
  intro thirdByte thirdByteVal
  rw [← Aeneas.Std.bind_assoc]
  apply WP.spec_bind (lookup_digit table known thirdByte)
  intro r thirdDigit
  apply WP.spec_bind (Usize.add_spec (x := read) (y := 3#usize)
    (by change read.val + 3 ≤ _; omega))
  intro fourthIndex fourthIndexVal
  change fourthIndex.val = read.val + 3 at fourthIndexVal
  apply WP.spec_bind (Slice.index_usize_spec input fourthIndex
    (by change fourthIndex.val < input.val.length; omega))
  intro fourthByte fourthByteVal
  rw [← Aeneas.Std.bind_assoc]
  apply WP.spec_bind (lookup_digit table known fourthByte)
  intro s fourthDigit
  simp only [firstByteVal] at firstDigit
  simp only [secondByteVal, secondIndexVal] at secondDigit
  simp only [thirdByteVal, thirdIndexVal] at thirdDigit
  simp only [fourthByteVal, fourthIndexVal] at fourthDigit
  have digits :
      groupDigits input.val read.val =
        if p.val < 64 ∧ q.val < 64 ∧ r.val < 64 ∧ s.val < 64 then
          some (p.val, q.val, r.val, s.val) else none := by
    simp only [groupDigits, List.getElem?_eq_getElem firstBound,
      List.getElem?_eq_getElem secondBound, List.getElem?_eq_getElem thirdBound,
      List.getElem?_eq_getElem fourthBound, Option.bind_some,
      firstDigit, secondDigit, thirdDigit, fourthDigit]
    by_cases first : p.val < 64 <;> by_cases second : q.val < 64 <;>
      by_cases third : r.val < 64 <;> by_cases fourth : s.val < 64 <;>
      simp [first, second, third, fourth]
  apply WP.spec_bind (UScalar.or_spec p q)
  intro firstTwo firstTwoVal
  apply WP.spec_bind (UScalar.or_spec firstTwo r)
  intro firstThree firstThreeVal
  apply WP.spec_bind (UScalar.or_spec firstThree s)
  intro combined combinedVal
  have valid : combined.val < 64 ↔ p.val < 64 ∧ q.val < 64 ∧ r.val < 64 ∧ s.val < 64 := by
    simp only [combinedVal.1, firstThreeVal.1, firstTwoVal.1, UScalar.val_or, or_lt64, and_assoc]
  simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq]
  by_cases good : combined.val < 64
  · have compatible := valid.mp good
    rw [ite_eq_right (Nat.not_le_of_lt good)]
    obtain ⟨hp, hq, hr, hs⟩ := compatible
    step*
    simp_all [decodeGroupBytes]
  · rw [ite_eq_left (Nat.le_of_not_lt good)]
    have incompatible : ¬ (p.val < 64 ∧ q.val < 64 ∧ r.val < 64 ∧ s.val < 64) :=
      fun allValid => good (valid.mpr allValid)
    simp [digits, incompatible]

private theorem decode_blocks_loop_refines (blockSpec : DecodeBlockBytes) (input output : Slice U8)
    (groups group : Usize) (groupsVal : groups.val = input.val.length / 4)
    (groupBound : group.val ≤ groups.val) (outputRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_blocks_loop input output groups group ⦃ (next : Usize) (result : Slice U8) =>
      DecodePrefix input output groups group next result ⦄ := by
  rw [base64.decode_blocks_loop]
  by_cases active : group.val < groups.val
  · rw [ite_eq_left (show group < groups from active)]
    have inputBound := input.length_ineq
    have outputBound := output.length_ineq
    step as ⟨read, readVal⟩
    apply WP.spec_bind (SimdSpec.load_spec 16#usize input read)
    intro loaded loadSpec
    by_cases fit : read.val + 16 ≤ input.val.length
    · have someBlock : ∃ block, loaded = some block ∧
          block.val = input.val.slice read.val (read.val + 16) :=
        by simpa [fit] using loadSpec
      obtain ⟨block, rfl, blockBytes⟩ := someBlock
      apply WP.spec_bind (blockSpec block)
      intro decoded decodedBytes
      cases decoded with
      | none => simp [decodePrefix_empty input output groups group groupBound]
      | some bytes =>
        step as ⟨write, writeVal⟩
        have fourGroups : group.val + 4 ≤ groups.val := by omega
        have writeRoom : write.val + 12 ≤ output.val.length := by omega
        apply WP.spec_bind (SimdSpec.store_spec output write bytes)
        rintro ⟨stored, current⟩ storeSpec
        obtain ⟨rfl, currentBytes⟩ : stored = some () ∧
            current.val = output.val.setSlice! write.val bytes.val := by
          simpa [writeRoom] using storeSpec
        have currentLength : current.val.length = output.val.length := by simp [currentBytes]
        have sourceBytes : block.val = (input.val.drop (group.val * 4)).take (4 * 4) := by
          simp [blockBytes, List.slice, readVal]
        have decodedModel : b64Decode (((input.val.drop (group.val * 4)).take (4 * 4)).map UScalar.val) =
            some (bytes.val.map UScalar.val) := by
          simpa [sourceBytes] using decodedBytes.symm
        have currentModel : decodeFullGroups input.val (output.val.map UScalar.val) group.val 4 =
            (true, current.val.map UScalar.val) := by
          rw [decodeFullGroups_success_b64 _ _ _ _ _ (by omega) decodedModel, currentBytes,
            List.map_setSlice!, writeVal, writeOctets_setSlice]
        step as ⟨advanced, advancedVal⟩
        have advancedGroup : advanced.val = group.val + 4 := advancedVal
        apply WP.spec_mono (decode_blocks_loop_refines blockSpec input current groups advanced
          groupsVal (by omega) (by omega))
        rintro ⟨next, result⟩ post
        exact
          { from_group := by have := post.from_group; omega
            within_groups := post.within_groups
            block_aligned := by have := post.from_group; have := post.block_aligned; omega
            length_eq := post.length_eq.trans currentLength
            groups_eq := by
              have := post.from_group
              rw [show next.val - group.val = 4 + (next.val - advanced.val) by omega,
                decodeFullGroups_append, currentModel]
              simpa [advancedGroup] using post.groups_eq }
    · have noBlock : loaded = none := by simpa [fit] using loadSpec
      simp [noBlock, decodePrefix_empty input output groups group groupBound]
  · rw [ite_eq_right (show ¬ group < groups from active)]
    simp [decodePrefix_empty input output groups group groupBound]
termination_by groups.val - group.val
decreasing_by omega

private theorem decode_start_refines (blockSpec : DecodeBlockBytes) (input output : Slice U8)
    (groups : Usize) (groupsVal : groups.val = input.val.length / 4)
    (outputRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_start input output groups ⦃ (next : Usize) (result : Slice U8) =>
      DecodePrefix input output groups 0#usize next result ⦄ := by
  rw [base64.decode_start]
  split
  · exact decode_blocks_loop_refines blockSpec input output groups 0#usize groupsVal (by simp) outputRoom
  · simp [decodePrefix_empty input output groups 0#usize (by simp)]

/-- The translated loop handles exactly the requested full groups in order.
It stops at the first invalid group and preserves all preceding writes. -/
private theorem decode_groups_loop_refines (input output : Slice U8) (groups group : Usize)
    (inputRoom : groups.val * 4 ≤ input.val.length)
    (outputRoom : groups.val * 3 ≤ output.val.length) :
    WP.spec (base64.decode_groups_loop input output groups group) (fun (status, result) =>
      let expected := decodeFullGroups input.val (output.val.map (fun (b : U8) => b.val))
        group.val (groups.val - group.val)
      status = (if expected.1 then .Ok () else .Err .InvalidCharacter) ∧
        result.val.map (fun (b : U8) => b.val) = expected.2) := by
  rw [base64.decode_groups_loop]
  by_cases more : group.val < groups.val
  · rw [ite_eq_left (show group < groups from more)]
    have inputBound : input.val.length ≤ Usize.max := input.length_ineq
    have outputBound : output.val.length ≤ Usize.max := output.length_ineq
    apply WP.spec_bind (Usize.mul_spec (x := group) (y := 4#usize) (by change group.val * 4 ≤ _; omega))
    intro read readVal
    change read.val = group.val * 4 at readVal
    apply WP.spec_bind (Usize.mul_spec (x := group) (y := 3#usize) (by change group.val * 3 ≤ _; omega))
    intro write writeVal
    change write.val = group.val * 3 at writeVal
    apply WP.spec_bind (decode_group_refines input output read write (by omega) (by omega))
    intro result spec
    obtain ⟨status, current⟩ := result
    change (match groupDigits input.val read.val with
      | none => status = .Err .InvalidCharacter ∧ current = output
      | some (p, q, r, s) =>
        status = .Ok () ∧ current.val.map (fun (b : U8) => b.val) =
          decodeGroupBytes (output.val.map (fun (b : U8) => b.val)) write.val p q r s) at spec
    have count : groups.val - group.val = (groups.val - (group.val + 1)) + 1 := by omega
    rw [readVal, writeVal] at spec
    rw [count]
    cases digits : groupDigits input.val (group.val * 4) with
    | none =>
      simp only [decodeFullGroups, digits] at spec ⊢
      obtain ⟨rfl, rfl⟩ := spec
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok]
    | some quad =>
      obtain ⟨p, q, r, s⟩ := quad
      simp only [decodeFullGroups, digits] at spec ⊢
      obtain ⟨rfl, currentVal⟩ := spec
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind (Usize.add_spec (x := group) (y := 1#usize)
        (by change group.val + 1 ≤ _; omega))
      intro next nextVal
      change next.val = group.val + 1 at nextVal
      have length : current.val.length = output.val.length := by
        have equality := congrArg List.length currentVal
        simpa [decodeGroupBytes] using equality
      have recursive := decode_groups_loop_refines input current groups next inputRoom (by omega)
      simpa only [nextVal, currentVal] using recursive
  · rw [ite_eq_right (show ¬ group < groups from more)]
    have count : groups.val - group.val = 0 := by omega
    simp [count, decodeFullGroups]
termination_by groups.val - group.val
decreasing_by omega

private structure DecodeGroupsOutcome (input output : Slice U8) (groups group : Usize)
    (status : core.result.Result Unit base64.Error) (result : Slice U8) : Prop where
  statusEq :
    let expected := decodeFullGroups input.val (output.val.map (fun (b : U8) => b.val))
      group.val (groups.val - group.val)
    status = (if expected.1 then .Ok () else .Err .InvalidCharacter)
  bytesEq :
    let expected := decodeFullGroups input.val (output.val.map (fun (b : U8) => b.val))
      group.val (groups.val - group.val)
    result.val.map (fun (b : U8) => b.val) = expected.2

/-- The translated full-group decoder starts at the supplied group and keeps
the original buffer outside the decoded groups. -/
private theorem decode_groups_refines (input output : Slice U8) (groups group : Usize)
    (inputRoom : groups.val * 4 ≤ input.val.length)
    (outputRoom : groups.val * 3 ≤ output.val.length) :
    WP.spec (base64.decode_groups input output groups group) (fun (status, result) =>
      DecodeGroupsOutcome input output groups group status result) := by
  rw [base64.decode_groups]
  apply WP.spec_mono (decode_groups_loop_refines input output groups group inputRoom outputRoom)
  rintro ⟨status, result⟩ ⟨statusEq, bytesEq⟩
  exact { statusEq := statusEq, bytesEq := bytesEq }

private theorem slice_eq_of_values {left right : Slice U8}
    (same : left.val.map UScalar.val = right.val.map UScalar.val) : left = right :=
  Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ equal => UScalar.eq_of_val_eq equal) same)

private theorem returned {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

/-- The vector start leaves the buffer the scalar loop would leave after
the same complete blocks. Resuming the scalar loop where the vector start
stopped therefore returns exactly what the scalar loop returns from the
first group, including the first refusal and the bytes written before it. -/
theorem decode_start_continues_with (blockSpec : DecodeBlockBytes)
    (input output : Slice U8) (groups : Usize)
    (groupsVal : groups.val = input.val.length / 4)
    (outputRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_start input output groups ⦃ (next : Usize) (initial : Slice U8) =>
      next.val ≤ groups.val ∧ next.val % 4 = 0 ∧
        base64.decode_groups input initial groups next =
          base64.decode_groups input output groups 0#usize ⦄ := by
  apply WP.spec_mono (decode_start_refines blockSpec input output groups groupsVal outputRoom)
  rintro ⟨next, initial⟩ initialSpec
  have zero : (0#usize : Usize).val = 0 := rfl
  have nextBound : next.val ≤ groups.val := initialSpec.within_groups
  have multiple : next.val % 4 = 0 := by simpa [zero] using initialSpec.block_aligned
  have initialLength : initial.val.length = output.val.length := initialSpec.length_eq
  have prefixWrites : decodeFullGroups input.val (output.val.map UScalar.val) 0 next.val =
      (true, initial.val.map UScalar.val) := by
    simpa [zero] using initialSpec.groups_eq
  refine ⟨nextBound, multiple, ?_⟩
  have inputRoom : groups.val * 4 ≤ input.val.length := by omega
  obtain ⟨⟨resumedStatus, resumed⟩, resumedRun, resumedSpec⟩ :=
    returned (decode_groups_refines input initial groups next inputRoom (by omega))
  obtain ⟨⟨scalarStatus, scalar⟩, scalarRun, scalarSpec⟩ :=
    returned (decode_groups_refines input output groups 0#usize inputRoom outputRoom)
  rw [resumedRun, scalarRun]
  have combine :
      decodeFullGroups input.val (output.val.map UScalar.val) (0#usize : Usize).val
          (groups.val - (0#usize : Usize).val) =
        decodeFullGroups input.val (initial.val.map UScalar.val) next.val
          (groups.val - next.val) := by
    have split := decodeFullGroups_append input.val (output.val.map UScalar.val) 0 next.val
      (groups.val - next.val)
    rw [Nat.add_sub_of_le nextBound, prefixWrites] at split
    rw [zero, Nat.sub_zero, split]
    simp
  have resumedStatusEq := resumedSpec.statusEq
  have resumedBytes := resumedSpec.bytesEq
  have scalarStatusEq := scalarSpec.statusEq
  have scalarBytes := scalarSpec.bytesEq
  rw [combine] at scalarStatusEq scalarBytes
  rw [resumedStatusEq, scalarStatusEq,
    slice_eq_of_values (resumedBytes.trans scalarBytes.symm)]

/-- The translated tail decoder rejects invalid alphabet symbols and
nonzero unused bits before writing the one or two RFC octets. -/
private theorem decode_tail_refines (input output : Slice U8) (read write : Usize)
    (length : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length)
    (outputRoom : write.val + (input.val.length - read.val - 1) ≤ output.val.length) :
    WP.spec (base64.decode_tail input output read write) (fun (status, result) =>
      (status, result.val.map (fun (b : U8) => b.val)) =
        decodeTailBytes input.val (output.val.map (fun (b : U8) => b.val)) read.val write.val) := by
  unfold base64.decode_tail
  have inputBound : input.val.length ≤ Usize.max := input.length_ineq
  have outputBound : output.val.length ≤ Usize.max := output.length_ineq
  have firstBound : read.val < input.val.length := by omega
  have secondBound : read.val + 1 < input.val.length := by omega
  apply WP.spec_bind (Slice.index_usize_spec input read firstBound)
  intro firstByte firstVal
  subst firstByte
  apply WP.spec_bind (sextet_refines _)
  intro first resultFirst
  cases first with
  | Err error =>
    obtain ⟨rfl, invalid⟩ := digit_err_value resultFirst
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, decodeTailBytes,
      List.getElem?_eq_getElem firstBound, invalid]
  | Ok p =>
    obtain ⟨hp, bp⟩ := digit_ok_value resultFirst
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize) (by change read.val + 1 ≤ _; omega))
    intro secondIndex secondVal
    change secondIndex.val = read.val + 1 at secondVal
    apply WP.spec_bind (Slice.index_usize_spec input secondIndex (by change secondIndex.val < input.val.length; omega))
    intro secondByte secondByteVal
    subst secondByte
    apply WP.spec_bind (sextet_refines _)
    intro second resultSecond
    cases second with
    | Err error =>
      obtain ⟨rfl, invalid⟩ := digit_err_value resultSecond
      simp only [secondVal] at invalid
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok, decodeTailBytes,
        List.getElem?_eq_getElem firstBound, List.getElem?_eq_getElem secondBound, hp, invalid]
    | Ok q =>
      obtain ⟨hq, bq⟩ := digit_ok_value resultSecond
      simp only [secondVal] at hq
      simp only [bind_ok]
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := read)
        (by rw [Slice.len_val]; exact Nat.le_of_lt firstBound))
      intro tailLen tailLenVal
      have tailVal : tailLen.val = input.val.length - read.val := tailLenVal.1
      by_cases two : read.val + 2 = input.val.length
      · have isTwo : tailLen = 2#usize := UScalar.eq_of_val_eq (by change tailLen.val = 2; omega)
        simp only [isTwo, ↓reduceIte]
        apply WP.spec_bind (U8.rem_spec q (y := 16#u8) (by decide))
        intro unused unusedVal
        change unused.val = q.val % 16 at unusedVal
        by_cases zero : q.val % 16 = 0
        · have canonical : unused = 0#u8 := UScalar.eq_of_val_eq (unusedVal.trans zero)
          simp only [canonical, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          step*
          simp_all [decodeTailBytes]
        · have noncanonical : unused ≠ 0#u8 := fun h => zero (unusedVal.symm.trans (congrArg UScalar.val h))
          simp [noncanonical, decodeTailBytes, List.getElem?_eq_getElem firstBound,
            List.getElem?_eq_getElem secondBound, hp, hq, two, zero]
      · have notTwo : tailLen ≠ 2#usize := by
          intro h
          have eq : tailLen.val = 2 := congrArg UScalar.val h
          omega
        rw [ite_eq_right notTwo]
        have thirdBound : read.val + 2 < input.val.length := by omega
        apply WP.spec_bind (Usize.add_spec (x := read) (y := 2#usize)
          (by change read.val + 2 ≤ _; omega))
        intro thirdIndex thirdVal
        change thirdIndex.val = read.val + 2 at thirdVal
        apply WP.spec_bind (Slice.index_usize_spec input thirdIndex (by change thirdIndex.val < input.val.length; omega))
        intro thirdByte thirdByteVal
        subst thirdByte
        apply WP.spec_bind (sextet_refines _)
        intro third resultThird
        cases third with
        | Err error =>
          obtain ⟨rfl, invalid⟩ := digit_err_value resultThird
          simp only [thirdVal] at invalid
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, decodeTailBytes, two,
            List.getElem?_eq_getElem firstBound, List.getElem?_eq_getElem secondBound,
            List.getElem?_eq_getElem thirdBound, hp, hq, invalid]
        | Ok r =>
          obtain ⟨hr, br⟩ := digit_ok_value resultThird
          simp only [thirdVal] at hr
          simp only [bind_ok]
          apply WP.spec_bind (U8.rem_spec r (y := 4#u8) (by decide))
          intro unused unusedVal
          change unused.val = r.val % 4 at unusedVal
          by_cases zero : r.val % 4 = 0
          · have canonical : unused = 0#u8 := UScalar.eq_of_val_eq (unusedVal.trans zero)
            simp only [canonical, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            step*
            simp_all [decodeTailBytes]
          · have noncanonical : unused ≠ 0#u8 := fun h => zero (unusedVal.symm.trans (congrArg UScalar.val h))
            simp [noncanonical, decodeTailBytes, two, List.getElem?_eq_getElem firstBound,
              List.getElem?_eq_getElem secondBound, List.getElem?_eq_getElem thirdBound, hp, hq, hr, zero]

/-- The translated strict decoder terminates, returns the exact length or
refusal, and makes the buffer changes prescribed by the full groups and tail. -/
theorem decode_buffer_refines_with (blockSpec : DecodeBlockBytes) (input output : Slice U8) :
    WP.spec (base64.decode input output) (fun (status, result) =>
      (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        decodeBuffer input.val (output.val.map (fun (b : U8) => b.val))) := by
  by_cases framed : input.length % 4 = 1
  · apply WP.spec_mono (decode_invalid_length input output framed)
    intro result equality
    subst result
    have bad : input.val.length % 4 = 1 := framed
    simp [decodeCount, decodeBuffer, bad]
  · by_cases capacity : output.length < input.length * 3 / 4
    · apply WP.spec_mono (decode_output_too_small input output framed capacity)
      intro result equality
      subst result
      have good : input.val.length % 4 ≠ 1 := framed
      have insufficient : output.val.length < input.val.length * 3 / 4 := capacity
      simp [decodeCount, decodeBuffer, good, insufficient]
    · unfold base64.decode
      apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 4#usize) (by decide))
      intro groups hGroups
      apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 4#usize) (by decide))
      intro remainder hRemainder
      have groupsVal : groups.val = input.val.length / 4 := hGroups
      have remainderVal : remainder.val = input.val.length % 4 := hRemainder
      have good : input.val.length % 4 ≠ 1 := framed
      have sufficient : ¬ output.val.length < input.val.length * 3 / 4 := capacity
      have remainderNotOne : remainder ≠ 1#usize := fun eq =>
        good (remainderVal.symm.trans (congrArg UScalar.val eq))
      rw [ite_eq_right remainderNotOne]
      have inputBound : input.val.length ≤ Usize.max := input.length_ineq
      apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 3#usize) (by change groups.val * 3 ≤ _; omega))
      intro full hFull
      have fullVal : full.val = groups.val * 3 := hFull
      apply WP.spec_bind (Pₘ := fun tail => tail.val = remainder.val - 1)
      · split
        next hz => simp [hz]
        next hn =>
          have nonzero : remainder.val ≠ 0 := fun zero => hn (UScalar.eq_of_val_eq zero)
          apply WP.spec_mono (Usize.sub_spec (x := remainder) (y := 1#usize)
            (by change 1 ≤ remainder.val; omega))
          intro tail valid
          exact valid.1
      · intro tail tailVal
        have size : full.val + tail.val = input.val.length * 3 / 4 := by omega
        apply WP.spec_bind (Usize.add_spec (x := full) (y := tail) (by omega))
        intro written writtenVal
        have writtenLength : written.val = input.val.length * 3 / 4 := writtenVal.trans size
        have fits : ¬ written > Slice.len output := by
          simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, writtenLength]
          exact capacity
        rw [ite_eq_right fits]
        apply WP.spec_bind (decode_start_refines blockSpec input output groups groupsVal
          (by omega))
        rintro ⟨group, initial⟩ initialSpec
        have groupBound : group.val ≤ groups.val := initialSpec.within_groups
        have initialLength : initial.val.length = output.val.length := initialSpec.length_eq
        have prefixWrites : decodeFullGroups input.val (output.val.map UScalar.val) 0 group.val =
            (true, initial.val.map UScalar.val) := by simpa using initialSpec.groups_eq
        have combine :
            decodeFullGroups input.val (output.val.map UScalar.val) 0 groups.val =
              decodeFullGroups input.val (initial.val.map UScalar.val) group.val
                (groups.val - group.val) := by
          calc
            _ = decodeFullGroups input.val (output.val.map UScalar.val) 0
                (group.val + (groups.val - group.val)) := by congr 1; omega
            _ = _ := by rw [decodeFullGroups_append, prefixWrites]; simp
        apply WP.spec_bind (decode_groups_refines input initial groups group (by omega) (by omega))
        intro result outcomeSpec
        obtain ⟨status, current⟩ := result
        set expected := decodeFullGroups input.val
          (output.val.map (fun (b : U8) => b.val)) 0 (input.val.length / 4) with expectedEq
        have expectedRest : decodeFullGroups input.val (initial.val.map (fun b => b.val))
            group.val (groups.val - group.val) = expected := by
          change decodeFullGroups input.val (initial.val.map UScalar.val)
            group.val (groups.val - group.val) = expected
          rw [← combine, groupsVal]
        have statusSpec : status = (if expected.1 then .Ok () else .Err .InvalidCharacter) := by
          simpa only [expectedRest] using outcomeSpec.statusEq
        have currentSpec : current.val.map (fun (b : U8) => b.val) = expected.2 := by
          simpa only [expectedRest] using outcomeSpec.bytesEq
        have currentLength : current.val.length = output.val.length := by
          have equality := congrArg List.length currentSpec
          simpa [expectedEq, decodeFullGroups_length] using equality
        simp only [decodeBuffer, List.length_map, good, sufficient, ↓reduceIte]
        rw [← expectedEq]
        by_cases valid : expected.1 = true
        · have success : status = .Ok () := by simpa [valid] using statusSpec
          subst status
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          by_cases empty : input.val.length % 4 = 0
          · have remainderZero : remainder = 0#usize :=
              UScalar.eq_of_val_eq (remainderVal.trans empty)
            simp [remainderZero, empty, decodeCount, writtenLength, valid, currentSpec]
          · have remainderNonzero : remainder ≠ 0#usize := fun eq =>
              empty (remainderVal.symm.trans (congrArg UScalar.val eq))
            simp [remainderNonzero, empty, valid]
            apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 4#usize) (by change groups.val * 4 ≤ _; omega))
            intro read readVal
            have readOffset : read.val = input.val.length / 4 * 4 := by simpa [groupsVal] using readVal
            have tailRoom : read.val + 2 = input.val.length ∨ read.val + 3 = input.val.length := by omega
            have writeRoom : full.val + (input.val.length - read.val - 1) ≤ current.val.length := by omega
            apply WP.spec_bind (decode_tail_refines input current read full tailRoom writeRoom)
            intro tailResult tailSpec
            obtain ⟨tailStatus, finalOutput⟩ := tailResult
            have tailOffset : full.val = input.val.length / 4 * 3 := by omega
            change (tailStatus, finalOutput.val.map (fun (b : U8) => b.val)) = _ at tailSpec
            rw [← currentSpec, ← readOffset, ← tailOffset, ← tailSpec]
            cases tailStatus with
            | Ok ignored =>
              simp [decodeCount, writtenLength, bind_ok]
            | Err error =>
              simp [decodeCount,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok]
        · have invalid : expected.1 = false := Bool.eq_false_iff.mpr valid
          have refusal : status = .Err .InvalidCharacter := by simpa [invalid] using statusSpec
          subst status
          simp [invalid, currentSpec, decodeCount,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok]

end JsonProtoSpec.Base64
