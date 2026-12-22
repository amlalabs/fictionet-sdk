module

public import JsonProofs.Record.Base64.Bytes
public import JsonProofs.Record.Base64.SimdStore
public import JsonProofs.Effect.Base64.Alphabet
public import SimdSpec.Transfer
public import FictionetProtoJson.Groups.base64_encode_loop
public import FictionetProtoJson.Groups.base64_repeated_word
import all FictionetProtoJson.Groups.base64_encode_loop
public import FictionetProtoJson.Groups.base64_encode_blocks_loop
public import FictionetProtoJson.Groups.base64_encode_start
import all FictionetProtoJson.Groups.base64_encode_blocks_loop
import all FictionetProtoJson.Groups.base64_encode_start

@[expose] public section

namespace JsonProtoSpec.Base64

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- An in-bounds output update is a single list write and preserves length. -/
theorem write_symbol (output : Slice U8) (position : Usize) (byte : U8)
    (room : position.val < output.val.length) :
    WP.spec (Slice.update output position byte) (fun next =>
      next.val.map (fun octet => octet.val) =
        (output.val.map (fun octet => octet.val)).set position.val byte.val ∧
      next.val.length = output.val.length) := by
  apply WP.spec_mono (Slice.update_spec output position byte room)
  intro next updated
  rw [updated, Slice.set_val_eq]
  simp [List.map_set]

/-- The translated full-group loop terminates for bounded buffers and writes
exactly the RFC symbols, preserving all bytes outside its output range. -/
theorem encode_groups_loop_refines (input output : Slice U8) (groups group : Usize)
    (inputRoom : groups.val * 3 ≤ input.val.length)
    (outputRoom : groups.val * 4 ≤ output.val.length) :
    WP.spec (base64.encode_loop input output groups group) (fun result =>
      result.val.map (fun byte => byte.val) =
        encodeFullGroups input.val (output.val.map (fun byte => byte.val))
          group.val (groups.val - group.val)) := by
  rw [base64.encode_loop]
  by_cases more : group.val < groups.val
  · rw [ite_eq_left (show group < groups from more)]
    have inputBound := input.length_ineq
    have outputBound := output.length_ineq
    apply WP.spec_bind (Usize.mul_spec (x := group) (y := 3#usize)
      (by change group.val * 3 ≤ _; omega))
    intro read readVal
    change read.val = group.val * 3 at readVal
    apply WP.spec_bind (Usize.mul_spec (x := group) (y := 4#usize)
      (by change group.val * 4 ≤ _; omega))
    intro write writeVal
    change write.val = group.val * 4 at writeVal
    have readRoom : read.val + 3 ≤ input.val.length := by omega
    have writeRoom : write.val + 4 ≤ output.val.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec input read
      (by change read.val < input.val.length; omega))
    intro first firstVal
    apply WP.spec_bind (Usize.add_spec (x := read) (y := 1#usize)
      (by change read.val + 1 ≤ _; omega))
    intro readSecond readSecondVal
    change readSecond.val = read.val + 1 at readSecondVal
    apply WP.spec_bind (Slice.index_usize_spec input readSecond
      (by change readSecond.val < input.val.length; omega))
    intro second secondVal
    apply WP.spec_bind (Usize.add_spec (x := read) (y := 2#usize)
      (by change read.val + 2 ≤ _; omega))
    intro readThird readThirdVal
    change readThird.val = read.val + 2 at readThirdVal
    apply WP.spec_bind (Slice.index_usize_spec input readThird
      (by change readThird.val < input.val.length; omega))
    intro third thirdVal
    have firstBound : first.val < 256 := by scalar_tac
    have secondBound : second.val < 256 := by scalar_tac
    have thirdBound : third.val < 256 := by scalar_tac
    apply WP.spec_bind (U8.div_spec first (y := 4#u8) (by decide))
    intro firstSextet firstSextetVal
    change firstSextet.val = first.val / 4 at firstSextetVal
    rw [← Aeneas.Std.bind_assoc]
    apply WP.spec_bind (encode_symbol firstSextet (by omega))
    intro firstSymbol firstSymbolVal
    apply WP.spec_bind (write_symbol output write firstSymbol (by omega))
    intro outFirst hFirst
    obtain ⟨firstWritten, firstLength⟩ := hFirst
    apply WP.spec_bind (U8.rem_spec first (y := 4#u8) (by decide))
    intro firstLow firstLowVal
    change firstLow.val = first.val % 4 at firstLowVal
    apply WP.spec_bind (U8.mul_spec (x := firstLow) (y := 16#u8)
      (by change firstLow.val * 16 ≤ U8.max; rw [U8.max_eq]; omega))
    intro firstHigh firstHighVal
    change firstHigh.val = firstLow.val * 16 at firstHighVal
    apply WP.spec_bind (U8.div_spec second (y := 16#u8) (by decide))
    intro secondHigh secondHighVal
    change secondHigh.val = second.val / 16 at secondHighVal
    apply WP.spec_bind (U8.add_spec (x := firstHigh) (y := secondHigh)
      (by rw [U8.max_eq]; omega))
    intro secondSextet secondSextetVal
    rw [← Aeneas.Std.bind_assoc]
    apply WP.spec_bind (encode_symbol secondSextet (by omega))
    intro secondSymbol secondSymbolVal
    apply WP.spec_bind (Usize.add_spec (x := write) (y := 1#usize)
      (by change write.val + 1 ≤ _; omega))
    intro writeSecond writeSecondVal
    change writeSecond.val = write.val + 1 at writeSecondVal
    apply WP.spec_bind (write_symbol outFirst writeSecond secondSymbol (by omega))
    intro outSecond hSecond
    obtain ⟨secondWritten, secondLength⟩ := hSecond
    apply WP.spec_bind (U8.rem_spec second (y := 16#u8) (by decide))
    intro secondLow secondLowVal
    change secondLow.val = second.val % 16 at secondLowVal
    apply WP.spec_bind (U8.mul_spec (x := secondLow) (y := 4#u8)
      (by change secondLow.val * 4 ≤ U8.max; rw [U8.max_eq]; omega))
    intro secondShift secondShiftVal
    change secondShift.val = secondLow.val * 4 at secondShiftVal
    apply WP.spec_bind (U8.div_spec third (y := 64#u8) (by decide))
    intro thirdHigh thirdHighVal
    change thirdHigh.val = third.val / 64 at thirdHighVal
    apply WP.spec_bind (U8.add_spec (x := secondShift) (y := thirdHigh)
      (by rw [U8.max_eq]; omega))
    intro thirdSextet thirdSextetVal
    rw [← Aeneas.Std.bind_assoc]
    apply WP.spec_bind (encode_symbol thirdSextet (by omega))
    intro thirdSymbol thirdSymbolVal
    apply WP.spec_bind (Usize.add_spec (x := write) (y := 2#usize)
      (by change write.val + 2 ≤ _; omega))
    intro writeThird writeThirdVal
    change writeThird.val = write.val + 2 at writeThirdVal
    apply WP.spec_bind (write_symbol outSecond writeThird thirdSymbol (by omega))
    intro outThird hThird
    obtain ⟨thirdWritten, thirdLength⟩ := hThird
    apply WP.spec_bind (U8.rem_spec third (y := 64#u8) (by decide))
    intro fourthSextet fourthSextetVal
    change fourthSextet.val = third.val % 64 at fourthSextetVal
    rw [← Aeneas.Std.bind_assoc]
    apply WP.spec_bind (encode_symbol fourthSextet (by omega))
    intro fourthSymbol fourthSymbolVal
    apply WP.spec_bind (Usize.add_spec (x := write) (y := 3#usize)
      (by change write.val + 3 ≤ _; omega))
    intro writeFourth writeFourthVal
    change writeFourth.val = write.val + 3 at writeFourthVal
    apply WP.spec_bind (write_symbol outThird writeFourth fourthSymbol (by omega))
    intro outFourth hFourth
    obtain ⟨fourthWritten, fourthLength⟩ := hFourth
    apply WP.spec_bind (Usize.add_spec (x := group) (y := 1#usize)
      (by change group.val + 1 ≤ _; omega))
    intro next nextVal
    change next.val = group.val + 1 at nextVal
    have firstInput : first.val = input.val[group.val * 3]!.val := by
      simpa only [getElem!_pos input.val (group.val * 3) (by omega), readVal] using
        congrArg (fun (byte : U8) => byte.val) firstVal
    have secondInput : second.val = input.val[group.val * 3 + 1]!.val := by
      simpa only [getElem!_pos input.val (group.val * 3 + 1) (by omega), readSecondVal, readVal]
        using congrArg (fun (byte : U8) => byte.val) secondVal
    have thirdInput : third.val = input.val[group.val * 3 + 2]!.val := by
      simpa only [getElem!_pos input.val (group.val * 3 + 2) (by omega), readThirdVal, readVal]
        using congrArg (fun (byte : U8) => byte.val) thirdVal
    have count : groups.val - group.val = (groups.val - (group.val + 1)) + 1 := by omega
    have loop := encode_groups_loop_refines input outFourth groups next inputRoom (by omega)
    rw [count]
    simp only [encodeFullGroups]
    simpa only [nextVal, fourthWritten, thirdWritten, secondWritten, firstWritten,
      firstSymbolVal, secondSymbolVal, thirdSymbolVal, fourthSymbolVal,
      firstSextetVal, secondSextetVal, thirdSextetVal, fourthSextetVal,
      firstHighVal, firstLowVal, secondHighVal, secondShiftVal, secondLowVal, thirdHighVal,
      writeSecondVal, writeThirdVal, writeFourthVal, writeVal, firstInput, secondInput, thirdInput,
      encodeGroup] using loop
  · rw [ite_eq_right (show ¬ group < groups from more)]
    have count : groups.val - group.val = 0 := by omega
    simp [count, encodeFullGroups]
termination_by groups.val - group.val
decreasing_by omega

/-- Every completed vector block has the effect of four scalar groups.
The recursion measure is the number of groups left. -/
theorem encode_blocks_loop_refines (blockSpec : EncodeBlockBytes) (input output : Slice U8)
    (groups group : Usize) (groupsVal : groups.val = input.val.length / 3)
    (groupBound : group.val ≤ groups.val) (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_blocks_loop input output groups group ⦃ (next : Usize) (result : Slice U8) =>
      EncodePrefix input output groups group next result ⦄ := by
  rw [base64.encode_blocks_loop]
  by_cases active : group.val < groups.val
  · rw [ite_eq_left (show group < groups from active)]
    have inputBound := input.length_ineq
    have outputBound := output.length_ineq
    step as ⟨read, readVal⟩
    apply WP.spec_bind (SimdSpec.load_spec 16#usize input read)
    intro loaded loadSpec
    by_cases fit : read.val + 16 ≤ input.val.length
    · have someBlock : ∃ block, loaded = some block ∧
          block.val = input.val.slice read.val (read.val + 16) := by simpa [fit] using loadSpec
      obtain ⟨block, rfl, blockBytes⟩ := someBlock
      apply WP.spec_bind (blockSpec block)
      intro symbols symbolsBytes
      step as ⟨write, writeVal⟩
      have fourGroups : group.val + 4 ≤ groups.val := by omega
      have writeRoom : write.val + 16 ≤ output.val.length := by omega
      apply WP.spec_bind (SimdSpec.store_spec output write symbols)
      rintro ⟨stored, current⟩ storeSpec
      obtain ⟨rfl, currentBytes⟩ : stored = some () ∧
          current.val = output.val.setSlice! write.val symbols.val := by
        simpa [writeRoom] using storeSpec
      have currentLength : current.val.length = output.val.length := by simp [currentBytes]
      have sourceBytes : block.val.take 12 =
          (input.val.drop (group.val * 3)).take 12 := by
        rw [blockBytes, List.slice]
        simp [List.take_take, readVal]
      have currentModel :
          current.val.map UScalar.val = encodeFullGroups input.val (output.val.map UScalar.val) group.val 4 := by
        rw [currentBytes, List.map_setSlice!, symbolsBytes, sourceBytes, writeVal,
          encode_full_groups_b64 _ _ _ _ (by omega), writeOctets_setSlice]
      step as ⟨advanced, advancedVal⟩
      have advancedGroup : advanced.val = group.val + 4 := advancedVal
      apply WP.spec_mono (encode_blocks_loop_refines blockSpec input current groups advanced
        groupsVal (by omega) (by omega))
      rintro ⟨next, result⟩ post
      exact
        { from_group := by have := post.from_group; omega
          within_groups := post.within_groups
          block_aligned := by have := post.from_group; have := post.block_aligned; omega
          length_eq := post.length_eq.trans currentLength
          bytes_eq := by
            have := post.from_group
            rw [post.bytes_eq, currentModel,
              show next.val - group.val = 4 + (next.val - advanced.val) by omega,
              encodeFullGroups_append, advancedGroup] }
    · have noBlock : loaded = none := by simpa [fit] using loadSpec
      simp [noBlock, encodePrefix_empty input output groups group groupBound]
  · rw [ite_eq_right (show ¬ group < groups from active)]
    simp [encodePrefix_empty input output groups group groupBound]
termination_by groups.val - group.val
decreasing_by omega

/-- Both build choices supply a prefix of the same scalar group sequence. -/
theorem encode_start_refines (blockSpec : EncodeBlockBytes) (input output : Slice U8)
    (groups : Usize) (groupsVal : groups.val = input.val.length / 3)
    (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_start input output groups ⦃ (next : Usize) (result : Slice U8) =>
      EncodePrefix input output groups 0#usize next result ⦄ := by
  rw [base64.encode_start]
  split
  · exact encode_blocks_loop_refines blockSpec input output groups 0#usize groupsVal (by simp) outputRoom
  · simp [encodePrefix_empty input output groups 0#usize (by simp)]

/-- The vector start leaves the buffer the scalar loop would leave after
the same complete blocks. Resuming the scalar loop where the vector start
stopped therefore returns exactly what the scalar loop returns from the
first group. -/
theorem encode_start_continues_with (blockSpec : EncodeBlockBytes)
    (input output : Slice U8) (groups : Usize)
    (groupsVal : groups.val = input.val.length / 3)
    (outputRoom : groups.val * 4 ≤ output.val.length) :
    base64.encode_start input output groups ⦃ (next : Usize) (initial : Slice U8) =>
      next.val ≤ groups.val ∧ next.val % 4 = 0 ∧
        base64.encode_loop input initial groups next =
          base64.encode_loop input output groups 0#usize ⦄ := by
  apply WP.spec_mono (encode_start_refines blockSpec input output groups groupsVal outputRoom)
  rintro ⟨next, initial⟩ initialSpec
  have zero : (0#usize : Usize).val = 0 := rfl
  have nextBound : next.val ≤ groups.val := initialSpec.within_groups
  have multiple : next.val % 4 = 0 := by simpa [zero] using initialSpec.block_aligned
  have initialLength : initial.val.length = output.val.length := initialSpec.length_eq
  have prefixWrites : initial.val.map UScalar.val =
      encodeFullGroups input.val (output.val.map UScalar.val) 0 next.val := by
    simpa [zero] using initialSpec.bytes_eq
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

/-- The translated encoder refuses an undersized buffer before writing. -/
theorem encode_output_too_small (input output : Slice U8)
    (capacity : output.length < (input.length * 4 + 2) / 3) :
    WP.spec (base64.encode input output)
      (fun outcome => outcome = (.Err .OutputTooSmall, output)) := by
  unfold base64.encode
  apply WP.spec_bind (Usize.div_spec (Slice.len input) (y := 3#usize) (by decide))
  intro groups hGroups
  apply WP.spec_bind (Usize.rem_spec (Slice.len input) (y := 3#usize) (by decide))
  intro remainder hRemainder
  have groupsVal : groups.val = input.length / 3 := hGroups
  have remainderVal : remainder.val = input.length % 3 := hRemainder
  have length : (input.length * 4 + 2) / 3 = groups.val * 4 +
      (if remainder.val = 0 then 0 else remainder.val + 1) := by
    split <;> omega
  apply WP.spec_bind
    (Pₘ := fun tail => tail.val = (if remainder.val = 0 then 0 else remainder.val + 1))
  · split
    next hz => simp [hz, WP.spec_ok]
    next hn =>
      have nonzero : remainder.val ≠ 0 := fun zero => hn (UScalar.eq_of_val_eq zero)
      have tailBound : remainder.val + (1#usize).val ≤ Usize.max := by
        have maxAtLeastThree : 3 ≤ Usize.max := by scalar_tac
        change remainder.val + 1 ≤ Usize.max
        omega
      apply WP.spec_mono (Usize.add_spec (x := remainder) (y := 1#usize) tailBound)
      intro tail valid
      simpa [nonzero] using valid
  · intro tail tailVal
    apply WP.spec_bind (Usize.div_spec (Slice.len output) (y := 4#usize) (by decide))
    intro available hAvailable
    have availableVal : available.val = output.length / 4 := hAvailable
    split
    next => simp [WP.spec_ok]
    next fits =>
      have fitsVal : groups.val ≤ available.val := by
        simp only [gt_iff_lt, UScalar.lt_equiv] at fits
        omega
      have outBound : output.length ≤ Usize.max := output.length_ineq
      have fullBound : groups.val * (4#usize).val ≤ Usize.max := by
        change groups.val * 4 ≤ Usize.max
        omega
      apply WP.spec_bind (Usize.mul_spec (x := groups) (y := 4#usize) fullBound)
      intro full hFull
      have fullVal : full.val = groups.val * 4 := hFull
      have subtractionBound : full.val ≤ (Slice.len output).val := by
        rw [Slice.len_val]
        omega
      apply WP.spec_bind (Usize.sub_spec (x := Slice.len output) (y := full) subtractionBound)
      intro left hLeft
      have leftVal : left.val = output.length - full.val := hLeft.1
      have tooSmall : left < tail := by
        rw [UScalar.lt_equiv]
        omega
      simp [tooSmall, WP.spec_ok]

/-- The translated encoder checks capacity before writing, returns the exact
encoded length, and changes only the bytes prescribed by the groups and tail. -/
theorem encode_buffer_refines_with (blockSpec : EncodeBlockBytes) (input output : Slice U8) :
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
      apply WP.spec_bind (encode_start_refines blockSpec input output groups groupsVal
        (by omega))
      rintro ⟨group, initial⟩ initialSpec
      have groupBound : group.val ≤ groups.val := initialSpec.within_groups
      have initialLength : initial.val.length = output.val.length := initialSpec.length_eq
      have prefixWrites : initial.val.map UScalar.val =
          encodeFullGroups input.val (output.val.map UScalar.val) 0 group.val := by
        simpa using initialSpec.bytes_eq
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

end JsonProtoSpec.Base64
