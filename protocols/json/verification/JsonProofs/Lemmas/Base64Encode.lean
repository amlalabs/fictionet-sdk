module

public import JsonProofs.Lemmas.Base64Alphabet
public import JsonProofs.Lemmas.Base64SimdStore
public import FictionetProtoJson.Groups.base64_encode_loop
import all JsonProtoSpec.Base64

@[expose] public section

namespace JsonProtoSpec.Base64

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- A translated symbol lookup returns the RFC alphabet byte for its sextet. -/
theorem encode_symbol (sextet : U8) (valid : sextet.val < 64) :
    WP.spec (do
      let index ← lift (UScalar.cast .Usize sextet)
      Aeneas.Std.Array.index_usize base64.ALPHABET index) (fun byte =>
      byte.val = symbol sextet.val) := by
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize sextet (by scalar_tac))
  intro index indexVal
  have within : index.val < base64.ALPHABET.val.length := by simpa [indexVal] using valid
  apply WP.spec_mono (Array.index_usize_spec base64.ALPHABET index within)
  intro byte byteEq
  have sequence := congrArg (fun alphabet : List Nat => alphabet[index.val]?) alphabet_refines
  have indexBound : index.val < 64 := by simpa [indexVal] using valid
  rw [byteEq, ← indexVal]
  simpa only [List.getElem?_map, List.getElem?_eq_getElem within, Option.map_some,
    List.getElem?_range, indexBound, ↓reduceIte, Option.some.injEq] using sequence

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

/-- Write the four RFC symbols for three octets into an existing buffer. -/
def encodeGroup (output : List Nat) (write first second third : Nat) : List Nat :=
  (((output.set write (symbol (first / 4))).set (write + 1)
      (symbol (first % 4 * 16 + second / 16))).set (write + 2)
      (symbol (second % 16 * 4 + third / 64))).set (write + 3) (symbol (third % 64))

/-- The RFC full-group encoder writes four symbols at consecutive positions
for each group and keeps the rest of the output buffer. -/
def encodeFullGroups (input : List U8) (output : List Nat) (group : Nat) : Nat → List Nat
  | 0 => output
  | count + 1 =>
      let read := group * 3
      let updated := encodeGroup output (group * 4)
        input[read]!.val input[read + 1]!.val input[read + 2]!.val
      encodeFullGroups input updated (group + 1) count

/-- A full-group prefix can be written before the remaining groups. -/
theorem encodeFullGroups_append (input : List U8) (output : List Nat)
    (group first rest : Nat) :
    encodeFullGroups input output group (first + rest) =
      encodeFullGroups input (encodeFullGroups input output group first) (group + first) rest := by
  induction first generalizing output group with
  | zero => simp [encodeFullGroups]
  | succ first ih =>
    simp only [Nat.succ_add, encodeFullGroups]
    rw [ih]
    congr 1
    omega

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

/-- The full-group buffer model writes the independent encoder's output for
the selected source octets at the group's destination offset. -/
theorem encode_full_groups_payload (input : List U8) (output : List Nat) (group count : Nat)
    (room : (group + count) * 3 ≤ input.length) :
    encodeFullGroups input output group count = writeOctets output (group * 4)
      (encode (((input.drop (group * 3)).take (count * 3)).map (fun (b : U8) => b.val))) := by
  induction count generalizing group output with
  | zero => simp [encodeFullGroups, encode, writeOctets]
  | succ count ih =>
    let read := group * 3
    let write := group * 4
    have first : read < input.length := by dsimp [read]; omega
    have second : read + 1 < input.length := by dsimp [read]; omega
    have third : read + 2 < input.length := by dsimp [read]; omega
    have sourceNext : read + 2 + 1 = (group + 1) * 3 := by dsimp [read]; omega
    have takeCount : (count + 1) * 3 = count * 3 + 1 + 1 + 1 := by omega
    have chunk : (input.drop read).take ((count + 1) * 3) =
        input[read] :: input[read + 1] :: input[read + 2] ::
          (input.drop ((group + 1) * 3)).take (count * 3) := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
        List.drop_eq_getElem_cons third, takeCount, sourceNext]
      rfl
    change encodeFullGroups input output group (count + 1) =
      writeOctets output write (encode (((input.drop read).take ((count + 1) * 3)).map
        (fun (b : U8) => b.val)))
    rw [chunk]
    simp only [List.map_cons, encode, encodeFullGroups,
      getElem!_pos input (group * 3) first, getElem!_pos input (group * 3 + 1) second,
      getElem!_pos input (group * 3 + 2) third, writeOctets]
    have nextWrite : write + 1 + 1 + 1 + 1 = (group + 1) * 4 := by dsimp [write]; omega
    have more := ih (output := encodeGroup output write input[read].val
      input[read + 1].val input[read + 2].val) (group := group + 1) (by omega)
    rw [nextWrite]
    simpa only [encodeGroup, show write + 1 + 1 = write + 2 by omega,
      show write + 1 + 1 + 1 = write + 3 by omega] using more

end JsonProtoSpec.Base64
