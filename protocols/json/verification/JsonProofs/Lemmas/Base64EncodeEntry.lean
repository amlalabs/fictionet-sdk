module

public import JsonProofs.Lemmas.Base64Encode
public import JsonProofs.Lemmas.Base64Refines
public import JsonProofs.Lemmas.Base64SimdEncodePrefix
import all JsonProtoSpec.Base64
import all JsonProofs.Lemmas.Base64Refines
import all FictionetProtoJson.Groups.base64_encode_loop

public section

namespace JsonProtoSpec.Base64

open Aeneas Aeneas.Std Result fictionet_proto_json

private def encodeOne (output : List Nat) (write first : Nat) : List Nat :=
  (output.set write (symbol (first / 4))).set (write + 1) (symbol (first % 4 * 16))

private def encodeTwo (output : List Nat) (write first second : Nat) : List Nat :=
  ((output.set write (symbol (first / 4))).set (write + 1)
    (symbol (first % 4 * 16 + second / 16))).set (write + 2) (symbol (second % 16 * 4))

private def encodeTail (input : List U8) (output : List Nat) (read write remainder : Nat) :
    List Nat :=
  if remainder = 1 then encodeOne output write input[read]!.val
  else if remainder = 2 then encodeTwo output write input[read]!.val input[read + 1]!.val
  else output

/-- The expected caller buffer after encoding, together with its written length.
The capacity refusal preserves the original buffer. -/
def encodeBuffer (input : List U8) (output : List Nat) :
    core.result.Result Nat base64.Error × List Nat :=
  let size := (input.length * 4 + 2) / 3
  let groups := input.length / 3
  if output.length < size then (.Err .OutputTooSmall, output)
  else
    let current := encodeFullGroups input output 0 groups
    (.Ok size, encodeTail input current (groups * 3) (groups * 4) (input.length % 3))

private theorem encodeFullGroups_length (input : List U8) (output : List Nat)
    (group count : Nat) :
    (encodeFullGroups input output group count).length = output.length := by
  induction count generalizing group output with
  | zero => rfl
  | succ count ih =>
    simp [encodeFullGroups, ih, encodeGroup]

/-- The vector start leaves the buffer the scalar loop would leave after
the same complete blocks. Resuming the scalar loop where the vector start
stopped therefore returns exactly what the scalar loop returns from the
first group. -/
theorem encode_start_continues (input output : Slice U8) (groups : Usize)
    (groupsVal : groups.val = input.val.length / 3)
    (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_start input output groups ⦃ (next : Usize) (initial : Slice U8) =>
      next.val ≤ groups.val ∧ next.val % 4 = 0 ∧
        base64.encode_loop input initial groups next =
          base64.encode_loop input output groups 0#usize ⦄ := by
  apply WP.spec_mono (encode_start_refines encode_block_refines input output groups groupsVal
    outputRoom)
  rintro ⟨next, initial⟩ ⟨_, nextBound, multiple, initialLength, prefixWrites⟩
  have zero : (0#usize : Usize).val = 0 := rfl
  rw [zero, Nat.sub_zero] at multiple prefixWrites
  refine ⟨nextBound, multiple, ?_⟩
  have inputRoom : groups.val * 3 ≤ input.val.length := by omega
  have returned {α : Type} {call : Result α} {p : α → Prop}
      (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
    cases call <;> simp_all
  obtain ⟨resumed, resumedRun, resumedBytes⟩ :=
    returned (encode_groups_loop_refines input initial groups next inputRoom (by omega))
  obtain ⟨scalar, scalarRun, scalarBytes⟩ :=
    returned (encode_groups_loop_refines input output groups 0#usize inputRoom outputRoom)
  rw [resumedRun, scalarRun]
  have combine := encodeFullGroups_append input.val (output.val.map UScalar.val) 0 next.val
    (groups.val - next.val)
  rw [Nat.zero_add, Nat.add_sub_of_le nextBound] at combine
  rw [prefixWrites, ← combine] at resumedBytes
  rw [zero, Nat.sub_zero] at scalarBytes
  have same : resumed.val.map UScalar.val = scalar.val.map UScalar.val :=
    resumedBytes.trans scalarBytes.symm
  rw [Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ equal => UScalar.eq_of_val_eq equal) same)]

/-- The translated encoder checks capacity before writing, returns the exact
encoded length, and changes only the bytes prescribed by the groups and tail. -/
theorem encode_buffer_refines (input output : Slice U8) :
    WP.spec (base64.encode input output) (fun (status, result) =>
      (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        encodeBuffer input.val (output.val.map (fun (b : U8) => b.val))) := by
  by_cases capacity : output.length < (input.length * 4 + 2) / 3
  · apply WP.spec_mono (encode_output_too_small input output capacity)
    intro result equality
    subst result
    have insufficient : output.val.length < (input.val.length * 4 + 2) / 3 := capacity
    simp [encodeBuffer, decodeCount, insufficient]
  · have sufficient : ¬ output.val.length < (input.val.length * 4 + 2) / 3 := capacity
    unfold base64.encode
    apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 3#usize) (by decide))
    intro groups hGroups
    apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 3#usize) (by decide))
    intro remainder hRemainder
    have groupsVal : groups.val = input.val.length / 3 := hGroups
    have remainderVal : remainder.val = input.val.length % 3 := hRemainder
    have tailBound : remainder.val < 3 := by omega
    have inputBound : input.val.length ≤ Usize.max := input.length_ineq
    have outputBound : output.val.length ≤ Usize.max := output.length_ineq
    have maxThree : 3 ≤ Usize.max := by scalar_tac
    apply WP.spec_bind
      (Pₘ := fun tail => tail.val = if remainder.val = 0 then 0 else remainder.val + 1)
    · split
      next zero => simp [zero]
      next nonzero =>
        have nonzeroVal : remainder.val ≠ 0 := fun none => nonzero (UScalar.eq_of_val_eq none)
        apply WP.spec_mono (Usize.add_spec (x := remainder) (y := 1#usize)
          (by change remainder.val + 1 ≤ _; omega))
        intro tail spec
        simpa [nonzeroVal] using spec
    · intro tail tailVal
      have length : groups.val * 4 + tail.val = (input.val.length * 4 + 2) / 3 := by
        rw [tailVal]
        split <;> omega
      apply WP.spec_bind (Usize.div_spec (Slice.len output) (y := 4#usize) (by decide))
      intro available hAvailable
      have availableVal : available.val = output.val.length / 4 := hAvailable
      rw [ite_eq_right (show ¬ groups > available by simp only [gt_iff_lt, UScalar.lt_equiv]; omega)]
      apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 4#usize)
        (by change groups.val * 4 ≤ _; omega))
      intro full hFull
      have fullVal : full.val = groups.val * 4 := hFull
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len output) (y := full)
        (by rw [Slice.len_val]; change full.val ≤ output.val.length; omega))
      intro left hLeft
      have leftVal : left.val = output.val.length - full.val := hLeft.1
      rw [ite_eq_right (show ¬ tail > left by simp only [gt_iff_lt, UScalar.lt_equiv]; omega)]
      apply WP.spec_bind (encode_start_refines encode_block_refines input output groups groupsVal
        (by omega))
      rintro ⟨group, initial⟩ initialSpec
      unfold EncodePrefix at initialSpec
      obtain ⟨_, groupBound, _, initialLength, initialWrites⟩ := initialSpec
      have prefixWrites : initial.val.map UScalar.val =
          encodeFullGroups input.val (output.val.map UScalar.val) 0 group.val := by
        simpa using initialWrites
      have combine :
          encodeFullGroups input.val (output.val.map UScalar.val) 0 groups.val =
            encodeFullGroups input.val (initial.val.map UScalar.val) group.val
              (groups.val - group.val) := by
        calc
          _ = encodeFullGroups input.val (output.val.map UScalar.val) 0
              (group.val + (groups.val - group.val)) := by congr 1; omega
          _ = _ := by rw [encodeFullGroups_append, prefixWrites, Nat.zero_add]
      apply WP.spec_bind (encode_groups_loop_refines input initial groups group (by omega) (by omega))
      intro current currentVal
      set groupBytes := encodeFullGroups input.val (output.val.map (fun (b : U8) => b.val))
        0 (input.val.length / 3) with groupBytesEq
      have currentBytes : current.val.map (fun (b : U8) => b.val) = groupBytes := by
        change current.val.map UScalar.val =
          encodeFullGroups input.val (output.val.map UScalar.val) 0 (input.val.length / 3)
        rw [← groupsVal, combine]
        exact currentVal
      have currentLength : current.val.length = output.val.length := by
        have sizes := congrArg List.length currentBytes
        simpa [groupBytesEq, encodeFullGroups_length] using sizes
      apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 3#usize)
        (by change groups.val * 3 ≤ _; omega))
      intro read hRead
      have readVal : read.val = groups.val * 3 := hRead
      let afterOne : List Nat := if remainder.val = 1 then
        encodeOne groupBytes full.val input.val[read.val]!.val else groupBytes
      apply WP.spec_bind (Pₘ := fun result =>
        result.val.map (fun (b : U8) => b.val) = afterOne ∧ result.val.length = output.val.length)
      · by_cases one : remainder = 1#usize
        · rw [ite_eq_left one]
          have oneVal : remainder.val = 1 := congrArg UScalar.val one
          have readRoom : read.val < input.val.length := by omega
          have tailSize : tail.val = 2 := by simp [tailVal, oneVal]
          apply WP.spec_bind (Slice.index_usize_spec input read readRoom)
          intro first firstVal
          have firstInput : first.val = input.val[read.val]!.val := by
            rw [firstVal, getElem!_pos input.val read.val readRoom]
          have firstBound : first.val < 256 := by scalar_tac
          apply WP.spec_bind (U8.div_spec first (y := 4#u8) (by decide))
          intro high highVal
          change high.val = first.val / 4 at highVal
          rw [← Aeneas.Std.bind_assoc]
          apply WP.spec_bind (encode_symbol high (by omega))
          intro highSymbol highSymbolVal
          apply WP.spec_bind (write_symbol current full highSymbol (by omega))
          intro firstOutput ⟨firstWritten, firstLength⟩
          apply WP.spec_bind (U8.rem_spec first (y := 4#u8) (by decide))
          intro low lowVal
          change low.val = first.val % 4 at lowVal
          apply WP.spec_bind (U8.mul_spec (x := low) (y := 16#u8)
            (by change low.val * 16 ≤ U8.max; rw [U8.max_eq]; omega))
          intro shifted shiftedVal
          change shifted.val = low.val * 16 at shiftedVal
          rw [← Aeneas.Std.bind_assoc]
          apply WP.spec_bind (encode_symbol shifted (by omega))
          intro lowSymbol lowSymbolVal
          apply WP.spec_bind (Usize.add_spec (x := full) (y := 1#usize)
            (by change full.val + 1 ≤ _; omega))
          intro position positionVal
          change position.val = full.val + 1 at positionVal
          apply WP.spec_mono (write_symbol firstOutput position lowSymbol (by omega))
          intro result ⟨written, resultLength⟩
          simp only [afterOne, oneVal, ↓reduceIte, encodeOne]
          exact ⟨by simpa only [firstWritten, firstInput, currentBytes, lowSymbolVal, highSymbolVal,
            highVal, shiftedVal, lowVal, positionVal] using written,
            resultLength.trans (firstLength.trans currentLength)⟩
        · have notOne : remainder.val ≠ 1 := fun equal => one (UScalar.eq_of_val_eq equal)
          simp [one, notOne, afterOne, currentBytes, currentLength]
      · intro oneOutput ⟨oneBytes, oneLength⟩
        apply WP.spec_bind (Pₘ := fun result =>
          result.val.map (fun (b : U8) => b.val) =
            encodeTail input.val groupBytes read.val full.val remainder.val)
        · by_cases two : remainder = 2#usize
          · rw [ite_eq_left two]
            have twoVal : remainder.val = 2 := congrArg UScalar.val two
            have readRoom : read.val + 1 < input.val.length := by omega
            have tailSize : tail.val = 3 := by simp [tailVal, twoVal]
            have beforeTwo : oneOutput.val.map (fun (b : U8) => b.val) = groupBytes := by
              simpa [afterOne, twoVal] using oneBytes
            apply WP.spec_bind (Slice.index_usize_spec input read (by change read.val < input.val.length; omega))
            intro first firstVal
            apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize)
              (by change read.val + 1 ≤ _; omega))
            intro nextRead nextReadVal
            change nextRead.val = read.val + 1 at nextReadVal
            apply WP.spec_bind (Slice.index_usize_spec input nextRead
              (by change nextRead.val < input.val.length; omega))
            intro second secondVal
            have firstInput : first.val = input.val[read.val]!.val := by
              rw [firstVal, getElem!_pos input.val read.val (by omega)]
            have secondInput : second.val = input.val[read.val + 1]!.val := by
              rw [secondVal, getElem!_pos input.val (read.val + 1) readRoom]
              simp only [nextReadVal]
            have firstBound : first.val < 256 := by scalar_tac
            have secondBound : second.val < 256 := by scalar_tac
            apply WP.spec_bind (U8.div_spec first (y := 4#u8) (by decide))
            intro firstHigh firstHighVal
            change firstHigh.val = first.val / 4 at firstHighVal
            rw [← Aeneas.Std.bind_assoc]
            apply WP.spec_bind (encode_symbol firstHigh (by omega))
            intro firstSymbol firstSymbolVal
            apply WP.spec_bind (write_symbol oneOutput full firstSymbol (by omega))
            intro firstOutput ⟨firstWritten, firstLength⟩
            apply WP.spec_bind (U8.rem_spec first (y := 4#u8) (by decide))
            intro firstLow firstLowVal
            change firstLow.val = first.val % 4 at firstLowVal
            apply WP.spec_bind (U8.mul_spec (x := firstLow) (y := 16#u8)
              (by change firstLow.val * 16 ≤ U8.max; rw [U8.max_eq]; omega))
            intro firstShift firstShiftVal
            change firstShift.val = firstLow.val * 16 at firstShiftVal
            apply WP.spec_bind (U8.div_spec second (y := 16#u8) (by decide))
            intro secondHigh secondHighVal
            change secondHigh.val = second.val / 16 at secondHighVal
            apply WP.spec_bind (U8.add_spec (x := firstShift) (y := secondHigh)
              (by rw [U8.max_eq]; omega))
            intro middle middleVal
            rw [← Aeneas.Std.bind_assoc]
            apply WP.spec_bind (encode_symbol middle (by omega))
            intro middleSymbol middleSymbolVal
            apply WP.spec_bind (Usize.add_spec (x := full) (y := 1#usize)
              (by change full.val + 1 ≤ _; omega))
            intro middleWrite middleWriteVal
            change middleWrite.val = full.val + 1 at middleWriteVal
            apply WP.spec_bind (write_symbol firstOutput middleWrite middleSymbol (by omega))
            intro middleOutput ⟨middleWritten, middleLength⟩
            apply WP.spec_bind (U8.rem_spec second (y := 16#u8) (by decide))
            intro secondLow secondLowVal
            change secondLow.val = second.val % 16 at secondLowVal
            apply WP.spec_bind (U8.mul_spec (x := secondLow) (y := 4#u8)
              (by change secondLow.val * 4 ≤ U8.max; rw [U8.max_eq]; omega))
            intro secondShift secondShiftVal
            change secondShift.val = secondLow.val * 4 at secondShiftVal
            rw [← Aeneas.Std.bind_assoc]
            apply WP.spec_bind (encode_symbol secondShift (by omega))
            intro lastSymbol lastSymbolVal
            apply WP.spec_bind (Usize.add_spec (x := full) (y := 2#usize)
              (by change full.val + 2 ≤ _; omega))
            intro lastWrite lastWriteVal
            change lastWrite.val = full.val + 2 at lastWriteVal
            apply WP.spec_mono (write_symbol middleOutput lastWrite lastSymbol (by omega))
            intro result ⟨written, _⟩
            simpa only [middleWritten, firstWritten, beforeTwo, firstSymbolVal, middleSymbolVal,
              lastSymbolVal, firstHighVal, middleVal, firstShiftVal, firstLowVal, secondHighVal,
              secondShiftVal, secondLowVal, firstInput, secondInput, middleWriteVal, lastWriteVal,
              twoVal, encodeTail, encodeTwo, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] using written
          · have notTwo : remainder.val ≠ 2 := fun equal => two (UScalar.eq_of_val_eq equal)
            simpa [two, notTwo, encodeTail, afterOne] using oneBytes
        · intro final finalBytes
          apply WP.spec_bind (Usize.add_spec (x := full) (y := tail) (by omega))
          intro written writtenVal
          have exactSize : written.val = (input.val.length * 4 + 2) / 3 := by omega
          simp only [WP.spec_ok, decodeCount, encodeBuffer, List.length_map, sufficient, ↓reduceIte,
            exactSize, ← groupBytesEq]
          congr 1
          simpa only [readVal, fullVal, groupsVal, remainderVal] using finalBytes

private theorem encode_split_groups (input : List Nat) (count : Nat)
    (room : count * 3 ≤ input.length) :
    encode input = encode (input.take (count * 3)) ++ encode (input.drop (count * 3)) := by
  induction count generalizing input with
  | zero => simp [encode]
  | succ count ih =>
    match input with
    | [] => simp at room
    | [_] | [_, _] =>
      simp at room
      omega
    | first :: second :: third :: rest =>
      have remaining : count * 3 ≤ rest.length := by simp only [List.length_cons] at room; omega
      rw [show (count + 1) * 3 = count * 3 + 1 + 1 + 1 by omega]
      simp only [List.take_succ_cons, List.drop_succ_cons, encode, List.cons_append]
      rw [← ih rest remaining]

private theorem encodeTail_payload (input : List U8) (output : List Nat)
    (read write remainder : Nat) (tail : read + remainder = input.length)
    (short : remainder < 3) :
    encodeTail input output read write remainder =
      writeOctets output write (encode ((input.drop read).map (fun (b : U8) => b.val))) := by
  have cases : remainder = 0 ∨ remainder = 1 ∨ remainder = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · simp [encodeTail, show read = input.length by omega, encode, writeOctets]
  · have first : read < input.length := by omega
    have ending : input.drop read = [input[read]] := by
      rw [List.drop_eq_getElem_cons first, tail]
      simp
    simp [encodeTail, encodeOne, ending, getElem!_pos input read first, encode, writeOctets]
  · have first : read < input.length := by omega
    have second : read + 1 < input.length := by omega
    have ending : input.drop read = [input[read], input[read + 1]] := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
        show read + 1 + 1 = input.length by omega]
      simp
    simp [encodeTail, encodeTwo, ending, getElem!_pos input read first,
      getElem!_pos input (read + 1) second, encode, writeOctets]

private theorem encodeBuffer_payload (input : List U8) (output : List Nat)
    (capacity : (input.length * 4 + 2) / 3 ≤ output.length) :
    encodeBuffer input output =
      (.Ok (encode (input.map (fun (b : U8) => b.val))).length,
        writeOctets output 0 (encode (input.map (fun (b : U8) => b.val)))) := by
  set groups := input.length / 3 with groupsEq
  have fullRoom : groups * 3 ≤ input.length := by omega
  have tailRoom : groups * 3 + input.length % 3 = input.length := by omega
  have groupRoom : (0 + groups) * 3 ≤ input.length := by simpa using fullRoom
  have full := encode_full_groups_payload input output 0 groups groupRoom
  simp only [Nat.zero_mul, List.drop_zero] at full
  have split := encode_split_groups (input.map (fun (b : U8) => b.val)) groups (by simpa using fullRoom)
  rw [← List.map_take, ← List.map_drop] at split
  have fullLength : (encode ((input.take (groups * 3)).map (fun (b : U8) => b.val))).length =
      groups * 4 := by
    rw [encode_length, List.length_map, List.length_take, Nat.min_eq_left fullRoom]
    omega
  have size : (encode (input.map (fun (b : U8) => b.val))).length =
      (input.length * 4 + 2) / 3 := by rw [encode_length, List.length_map]
  simp only [encodeBuffer, Nat.not_lt.mpr capacity, ↓reduceIte, ← groupsEq, size]
  rw [encodeTail_payload _ _ _ _ _ tailRoom (by omega), full]
  rw [split, writeOctets_append, fullLength, Nat.zero_add]

/-- With sufficient space, the translated encoder writes exactly the
independent RFC encoding and returns the length of that encoding. -/
theorem encode_payload_refines (input output : Slice U8)
    (capacity : (input.length * 4 + 2) / 3 ≤ output.length) :
    WP.spec (base64.encode input output) (fun (status, result) =>
      (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        (.Ok (encode (input.val.map (fun (b : U8) => b.val))).length,
          writeOctets (output.val.map (fun (b : U8) => b.val)) 0
            (encode (input.val.map (fun (b : U8) => b.val))))) := by
  apply WP.spec_mono (encode_buffer_refines input output)
  intro outcome checked
  obtain ⟨status, result⟩ := outcome
  change (decodeCount status, result.val.map (fun (b : U8) => b.val)) = _ at checked ⊢
  rw [checked]
  exact encodeBuffer_payload input.val _ (by simpa using capacity)

theorem writeOctets_splice (output : List Nat) (start : Nat) (bytes : List Nat)
    (room : start + bytes.length ≤ output.length) :
    writeOctets output start bytes =
      output.take start ++ bytes ++ output.drop (start + bytes.length) := by
  induction bytes generalizing output start with
  | nil => simp [writeOctets]
  | cons byte rest ih =>
    have before : start < output.length := by simp only [List.length_cons] at room; omega
    have remaining : start + 1 + rest.length ≤ (output.set start byte).length := by
      simp only [List.length_set]
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using room
    have writtenPrefix : (output.set start byte).take (start + 1) = output.take start ++ [byte] := by
      rw [List.take_add_one, List.take_set_of_le (by omega), List.getElem?_set_self before]
      rfl
    rw [writeOctets, ih _ _ remaining, writtenPrefix, List.drop_set_of_lt (by omega)]
    simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1]

/-- Restrict an encoding buffer to the count returned by the encoder. -/
def encodedPrefix (output : Slice U8) (written : Usize) : Slice U8 :=
  Slice.from (output.val.take written.val) (by
    have size := output.length_ineq
    simp only [List.length_take]
    omega)

/-- Decoding the bytes written by the translated encoder succeeds and
restores every input octet, preserving the rest of the recovery buffer. -/
theorem encode_decode_roundtrip (input encoded recovered : Slice U8)
    (encodingRoom : (input.length * 4 + 2) / 3 ≤ encoded.length)
    (decodingRoom : input.length ≤ recovered.length) :
    WP.spec (do
      let (status, result) ← base64.encode input encoded
      match status with
      | .Err error => ok (core.result.Result.Err error, recovered)
      | .Ok written => base64.decode (encodedPrefix result written) recovered)
      (fun (status, result) =>
        successfulOutput (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
          some (writeOctets (recovered.val.map (fun (b : U8) => b.val)) 0
            (input.val.map (fun (b : U8) => b.val)))) := by
  apply WP.spec_bind (encode_payload_refines input encoded encodingRoom)
  intro outcome checked
  obtain ⟨status, result⟩ := outcome
  let raw := input.val.map (fun (b : U8) => b.val)
  let original := encoded.val.map (fun (b : U8) => b.val)
  have resultStatus := congrArg Prod.fst checked
  have resultBytes : result.val.map (fun (b : U8) => b.val) =
      writeOctets original 0 (encode raw) := congrArg Prod.snd checked
  cases status with
  | Err error => simp [decodeCount] at resultStatus
  | Ok written =>
    have writtenLength : written.val = (encode raw).length := by simpa [decodeCount] using resultStatus
    have bufferRoom : 0 + (encode raw).length ≤ original.length := by
      simpa [raw, original, encode_length, Slice.length] using encodingRoom
    have encodedBytes : (encodedPrefix result written).val.map (fun (b : U8) => b.val) =
        encode raw := by
      rw [encodedPrefix, Slice.from_val, List.map_take, resultBytes, writtenLength,
        writeOctets_splice _ _ _ bufferRoom]
      simp only [List.take_zero, List.nil_append, List.take_append_length]
    have prefixLength : (encodedPrefix result written).length = (encode raw).length := by
      simpa [Slice.length] using congrArg List.length encodedBytes
    have roundtrip : decode (encode raw) = some raw := by
      apply decode_encode
      intro octet member
      obtain ⟨byte, _, rfl⟩ := List.mem_map.mp member
      scalar_tac
    have framed : (encodedPrefix result written).length % 4 ≠ 1 := by
      rw [prefixLength, encode_length]
      omega
    have enough : (encodedPrefix result written).length * 3 / 4 ≤ recovered.length := by
      rw [prefixLength, ← decode_length roundtrip]
      simpa [raw, Slice.length] using decodingRoom
    change WP.spec (base64.decode (encodedPrefix result written) recovered) _
    simpa only [encodedBytes, roundtrip, Option.map_some] using
      decode_payload_refines (encodedPrefix result written) recovered framed enough

end JsonProtoSpec.Base64
