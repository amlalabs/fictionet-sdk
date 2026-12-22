module

public import HttpsigProofs.Lemmas.ByteSequenceEncode
import all HttpsigProofs.Lemmas.ByteSequenceEncode
public import FictionetProtoHttpsig.Groups.sf_payload_finish_base64
public import FictionetProtoHttpsig.Groups.sf_payload_finish_bytes
public import FictionetProtoHttpsig.Groups.sf_payload_write_bytes_loop
import all FictionetProtoHttpsig.Groups.sf_payload_finish_bytes
import all FictionetProtoHttpsig.Groups.sf_payload_write_bytes_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem high_sextet (buffer octet leftShift : Nat) (octetBound : octet < 256)
    (shiftBound : leftShift ≤ 6) :
    ((buffer <<< leftShift) % 256 ||| (octet >>> (8 - leftShift))) &&& 63 =
      buffer % 2 ^ (6 - leftShift) * 2 ^ leftShift + octet / 2 ^ (8 - leftShift) := by
  have narrowShift : 2 ^ (6 - leftShift) * 2 ^ leftShift = 64 := by
    rw [← Nat.pow_add, show 6 - leftShift + leftShift = 6 by omega]
  have totalShift : 2 ^ leftShift * 2 ^ (8 - leftShift) = 256 := by
    rw [← Nat.pow_add, show leftShift + (8 - leftShift) = 8 by omega]
  let right := octet / 2 ^ (8 - leftShift)
  have rightBound : right < 2 ^ leftShift := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rwa [totalShift]
  have rightSmall : right < 64 :=
    rightBound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) shiftBound)
  have lower : ((buffer <<< leftShift) % 256) % 64 =
      (buffer % 2 ^ (6 - leftShift)) <<< leftShift := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact narrowShift ▸ Nat.mul_mod_mul_right (2 ^ leftShift) buffer (2 ^ (6 - leftShift))
  change (((buffer <<< leftShift) % 256 ||| (octet >>> (8 - leftShift))) &&& (2 ^ 6 - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
  change (((buffer <<< leftShift) % 256) % 64 ||| (octet >>> (8 - leftShift)) % 64) = _
  rw [lower, Nat.shiftRight_eq_div_pow]
  change (((buffer % 2 ^ (6 - leftShift)) <<< leftShift) ||| right % 64) = _
  rw [Nat.mod_eq_of_lt rightSmall, ← Nat.shiftLeft_add_eq_or_of_lt rightBound, Nat.shiftLeft_eq]

private theorem masked_alphabet (word : U8) :
    ∃ digit, Array.index_usize sf.payload.BASE64 (UScalar.cast .Usize (word &&& 63#u8)) =
      .ok digit ∧ charOf digit = StructuredFields.base64Char (word.val % 64) := by
  let narrowed := word &&& 63#u8
  have sextet : narrowed.val = word.val % 64 := by
    change (word &&& 63#u8).val = word.val % 64
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod word.val 6
  have cast : (UScalar.cast .Usize narrowed).val = narrowed.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  have small : (UScalar.cast .Usize narrowed).val < 64 := by rw [cast, sextet]; omega
  obtain ⟨byte, run, printed⟩ := alphabet_index (UScalar.cast .Usize narrowed) small
  exact ⟨byte, run, by rwa [cast, sextet] at printed⟩

private theorem read_group_digit (buffer octet : U8) (leftShift rightShift : U32)
    (shiftBound : leftShift.val ≤ 6) (complement : rightShift.val = 8 - leftShift.val)
    (rightBound : rightShift.val < 8) :
    ∃ low high digit,
      (buffer <<< leftShift) = Result.ok low ∧ (octet >>> rightShift) = Result.ok high ∧
      Array.index_usize sf.payload.BASE64 (UScalar.cast .Usize ((low ||| high) &&& 63#u8)) = .ok digit ∧
      charOf digit = StructuredFields.base64Char
        (buffer.val % 2 ^ (6 - leftShift.val) * 2 ^ leftShift.val + octet.val / 2 ^ rightShift.val) := by
  obtain ⟨low, lowRun, lowValue, _⟩ := returns (U8.ShiftLeft_spec buffer leftShift (by omega))
  obtain ⟨high, highRun, highValue, _⟩ := returns (U8.ShiftRight_spec octet rightShift rightBound)
  obtain ⟨digit, run, chars⟩ := masked_alphabet (low ||| high)
  have value : (low ||| high).val % 64 =
      buffer.val % 2 ^ (6 - leftShift.val) * 2 ^ leftShift.val + octet.val / 2 ^ rightShift.val := by
    have byteSize : U8.size = 256 := by simp [U8.size, U8.numBits, UScalarTy.numBits]
    rw [UScalar.val_or, lowValue, highValue, byteSize]
    change ((buffer.val <<< leftShift.val) % 256 ||| (octet.val >>> rightShift.val)) % 64 = _
    rw [← Nat.and_two_pow_sub_one_eq_mod _ 6, complement]
    exact high_sextet buffer.val octet.val leftShift.val (by scalar_tac) shiftBound
  exact ⟨low, high, digit, lowRun, highRun, run, by rwa [value] at chars⟩

private theorem try_ok {α : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) value)
  exact run

private theorem finish_padding (writer : sf.payload.Writer) (out : Slice U8) (pad : Nat)
    (started : 1 ≤ writer.at.val) (modulus : (writer.at.val - 1) % 4 = pad)
    (supported : pad = 0 ∨ pad = 2 ∨ pad = 3)
    (room : writer.at.val + (closingBytes pad).length ≤ out.val.length) :
    ∃ count rest stop encoded,
      (writer.at - 1#usize) = Result.ok count ∧ (count % 4#usize) = Result.ok rest ∧
      sf.payload.finish_base64 writer out rest = .ok (.Ok (), stop, encoded) ∧
      stop.at.val = writer.at.val + (closingBytes pad).length ∧
      OutputAt out encoded writer.at.val (closingBytes pad) := by
  obtain ⟨count, subtract, subVal, _⟩ :=
    returns (Usize.sub_spec (x := writer.at) (y := 1#usize) (by scalar_tac))
  obtain ⟨rest, reduce, remVal⟩ := returns (Usize.rem_spec count (y := 4#usize) (by decide))
  have countVal : count.val = writer.at.val - 1 := subVal
  have restVal : rest.val = count.val % 4 := remVal
  have value : rest.val = pad := by rw [restVal, countVal, modulus]
  obtain ⟨stop, encoded, finish, position, layout⟩ :=
    finish_base64_writes writer out rest (by rwa [value]) (by rwa [value])
  exact ⟨count, rest, stop, encoded, subtract, reduce, finish, by rwa [value] at position,
    by rwa [value] at layout⟩

private theorem emit_pending (buffer : U8) (shift : U32) (bits : U32)
    (shiftVal : shift.val = 6 - bits.val) (shiftBound : shift.val < 8)
    (bitsBound : bits.val ≤ 6) :
    ∃ wrapped digit, (buffer <<< shift) = Result.ok wrapped ∧
      Array.index_usize sf.payload.BASE64 (UScalar.cast .Usize (wrapped &&& 63#u8)) = .ok digit ∧
      charOf digit = StructuredFields.base64Char (buffer.val % 2 ^ bits.val * 2 ^ (6 - bits.val)) := by
  obtain ⟨wrapped, shifted, wrappedVal, _⟩ := returns (U8.ShiftLeft_spec buffer shift shiftBound)
  obtain ⟨digit, read, chars⟩ := masked_alphabet wrapped
  have lowBits : wrapped.val % 64 = buffer.val % 2 ^ bits.val * 2 ^ (6 - bits.val) := by
    have byteSize : U8.size = 256 := by simp [U8.size, U8.numBits, UScalarTy.numBits]
    rw [wrappedVal, byteSize, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256), shiftVal, Nat.shiftLeft_eq]
    have width : 2 ^ bits.val * 2 ^ (6 - bits.val) = 64 := by
      rw [← Nat.pow_add, show bits.val + (6 - bits.val) = 6 by omega]
    exact width ▸ Nat.mul_mod_mul_right (2 ^ (6 - bits.val)) buffer.val (2 ^ bits.val)
  exact ⟨wrapped, digit, shifted, read, by rwa [lowBits] at chars⟩

private inductive Base64Phase where
  | first
  | second
  | third

private def Base64Phase.bits : Base64Phase → U32
  | .first => 0#u32
  | .second => 2#u32
  | .third => 4#u32

private def Base64Phase.offset : Base64Phase → Nat
  | .first => 0
  | .second => 1
  | .third => 2

private def Base64Phase.next : Base64Phase → Base64Phase
  | .first => .second
  | .second => .third
  | .third => .first

private def finalBase64Chars (phase : Base64Phase) (buffer : U8) : List Char :=
  match phase with
  | .first => [':']
  | .second => [StructuredFields.base64Char (buffer.val % 4 * 16), '=', '=', ':']
  | .third => [StructuredFields.base64Char (buffer.val % 16 * 4), '=', ':']

private def nextBase64Chars (phase : Base64Phase) (buffer byte : U8) : List Char :=
  match phase with
  | .first => [StructuredFields.base64Char (byte.val / 4)]
  | .second => [StructuredFields.base64Char (buffer.val % 4 * 16 + byte.val / 16)]
  | .third =>
    [StructuredFields.base64Char (buffer.val % 16 * 4 + byte.val / 64),
     StructuredFields.base64Char (byte.val % 64)]

private def base64Suffix (phase : Base64Phase) (buffer : U8) : List U8 → List Char
  | [] => finalBase64Chars phase buffer
  | byte :: rest => nextBase64Chars phase buffer byte ++ base64Suffix phase.next byte rest

private theorem finish_partial (writer : sf.payload.Writer) (out : Slice U8) (buffer : U8)
    (bits : U32) (partialBits : bits.val = 2 ∨ bits.val = 4) (pad : Nat)
    (validPad : pad = 2 ∨ pad = 3) (started : 1 ≤ writer.at.val)
    (offset : writer.at.val % 4 = pad)
    (room : writer.at.val + 1 + (closingBytes pad).length ≤ out.val.length) :
    ∃ stop encoded octets, sf.payload.finish_bytes writer out buffer bits = .ok (.Ok stop.at, stop, encoded) ∧
      (octets.map charOf) =
        StructuredFields.base64Char (buffer.val % 2 ^ bits.val * 2 ^ (6 - bits.val)) ::
          (closingBytes pad).map charOf ∧
      stop.at.val = writer.at.val + octets.length ∧ OutputAt out encoded writer.at.val octets := by
  have bound : bits.val ≤ 6 := by omega
  have nonzero : bits.val ≠ 0 := by omega
  obtain ⟨shift, subtract, subVal, _⟩ :=
    returns (U32.sub_spec (x := 6#u32) (y := bits) (by scalar_tac))
  have shiftVal : shift.val = 6 - bits.val := subVal
  obtain ⟨wrapped, digit, shifted, read, chars⟩ := emit_pending buffer shift bits shiftVal (by omega) bound
  obtain ⟨next, partialOut, pushed, position, first⟩ := push_output writer out digit (by omega)
  obtain ⟨_, _, stop, encoded, count, reduce, finish, endPos, final⟩ :=
    finish_padding next partialOut pad (by omega) (by omega) (.inr validPad)
      (by rw [first.1]; omega)
  refine ⟨stop, encoded, digit :: closingBytes pad, ?_, by simp [chars], by simp; omega, ?_⟩
  · simp [sf.payload.finish_bytes, nonzero, subtract, shifted, lift, read, pushed, try_ok, count, reduce, finish]
  · exact outputAt_prepend out partialOut encoded writer.at.val digit _ first (position ▸ final)

private theorem finish_raw_base64 (writer : sf.payload.Writer) (out : Slice U8) (buffer : U8)
    (phase : Base64Phase) (started : 1 ≤ writer.at.val)
    (offset : (writer.at.val - 1) % 4 = phase.offset)
    (room : writer.at.val + (finalBase64Chars phase buffer).length ≤ out.val.length) :
    ∃ stop encoded octets, sf.payload.finish_bytes writer out buffer phase.bits = .ok (.Ok stop.at, stop, encoded) ∧
      octets.map charOf = finalBase64Chars phase buffer ∧
      stop.at.val = writer.at.val + octets.length ∧ OutputAt out encoded writer.at.val octets := by
  cases phase with
  | first =>
    obtain ⟨_, _, stop, encoded, subtract, reduce, finish, position, layout⟩ :=
      finish_padding writer out 0 started offset (.inl rfl) (by simpa [closingBytes, finalBase64Chars] using room)
    exact ⟨stop, encoded, closingBytes 0, by
      simp [sf.payload.finish_bytes, Base64Phase.bits, subtract, reduce, try_ok, finish], rfl, position, layout⟩
  | second =>
    have offsetTwo : writer.at.val % 4 = 2 := by
      change (writer.at.val - 1) % 4 = 1 at offset
      omega
    have finish := finish_partial writer out buffer 2#u32 (.inl rfl) 2 (.inl rfl) started offsetTwo
      (by simpa [closingBytes, finalBase64Chars] using room)
    simpa [Base64Phase.bits, finalBase64Chars, closingBytes,
      show charOf 61#u8 = '=' by rfl, show charOf 58#u8 = ':' by rfl] using finish
  | third =>
    have offsetThree : writer.at.val % 4 = 3 := by
      change (writer.at.val - 1) % 4 = 2 at offset
      omega
    have finish := finish_partial writer out buffer 4#u32 (.inr rfl) 3 (.inr rfl) started offsetThree
      (by simpa [closingBytes, finalBase64Chars] using room)
    simpa [Base64Phase.bits, finalBase64Chars, closingBytes,
      show charOf 61#u8 = '=' by rfl, show charOf 58#u8 = ':' by rfl] using finish


private def Base64Phase.rightShift : Base64Phase → U32
  | .first => 2#u32
  | .second => 4#u32
  | .third => 6#u32

private def Base64Phase.leftShift : Base64Phase → U32
  | .first => 6#u32
  | .second => 4#u32
  | .third => 2#u32

private def Base64Phase.availableBits : Base64Phase → U32
  | .first => 8#u32
  | .second => 10#u32
  | .third => 12#u32

private theorem first_digit_phase (phase : Base64Phase) (buffer octet : U8) :
    ∃ low high digit,
      (phase.bits + 8#u32) = Result.ok phase.availableBits ∧
      (phase.availableBits - 6#u32) = Result.ok phase.rightShift ∧
      (8#u32 - phase.rightShift) = Result.ok phase.leftShift ∧
      (buffer <<< phase.leftShift) = Result.ok low ∧
      (octet >>> phase.rightShift) = Result.ok high ∧
      Array.index_usize sf.payload.BASE64 (UScalar.cast .Usize ((low ||| high) &&& 63#u8)) = .ok digit ∧
      (nextBase64Chars phase buffer octet).head? = some (charOf digit) := by
  obtain ⟨low, high, digit, shiftedLow, shiftedHigh, chosen, chars⟩ :=
    read_group_digit buffer octet phase.leftShift phase.rightShift
      (by cases phase <;> decide) (by cases phase <;> rfl) (by cases phase <;> decide)
  refine ⟨low, high, digit, ?_, ?_, ?_, shiftedLow, shiftedHigh, chosen, ?_⟩
  · have bound : phase.bits.val + (8#u32).val ≤ U32.max := by
      cases phase <;> simp only [Base64Phase.bits] <;> scalar_tac
    obtain ⟨total, add, count⟩ := returns (U32.add_spec (x := phase.bits) (y := 8#u32) bound)
    have resultVal : total.val = phase.availableBits.val := count.trans (by cases phase <;> rfl)
    have resultEq : total = phase.availableBits := by apply UScalar.eq_imp; exact resultVal
    rwa [resultEq] at add
  · cases phase <;> rfl
  · cases phase <;> rfl
  · cases phase <;>
      simp [chars, nextBase64Chars, Base64Phase.leftShift, Base64Phase.rightShift, Nat.mod_one]

private theorem raw_base64_loop (input : Slice U8) (work : Nat) :
    ∀ (out : Slice U8) (writer : sf.payload.Writer) (cursor : Usize) (buffer : U8) (phase : Base64Phase),
      cursor.val ≤ input.val.length → input.val.length - cursor.val = work →
      1 ≤ writer.at.val → (writer.at.val - 1) % 4 = phase.offset →
      writer.at.val + (base64Suffix phase buffer (input.val.drop cursor.val)).length ≤ out.val.length →
      ∃ stop encoded octets,
        sf.payload.write_bytes_loop input out writer cursor buffer phase.bits = .ok (.Ok stop, encoded) ∧
        octets.map charOf = base64Suffix phase buffer (input.val.drop cursor.val) ∧
        stop.val = writer.at.val + octets.length ∧ OutputAt out encoded writer.at.val octets := by
  induction work with
  | zero =>
    intro out writer cursor buffer phase inside remaining started offset room
    have ended : cursor = Slice.len input := by
      apply UScalar.eq_imp
      simpa using (show cursor.val = input.val.length by omega)
    have dropped : input.val.drop cursor.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [dropped, base64Suffix] at room ⊢
    obtain ⟨finish, encoded, octets, done, chars, count, layout⟩ :=
      finish_raw_base64 writer out buffer phase started offset room
    refine ⟨finish.at, encoded, octets, ?_, chars, count, layout⟩
    rw [sf.payload.write_bytes_loop.eq_1]
    simp [ended, done]
  | succ work ih =>
    intro out writer cursor buffer phase inside remaining started offset room
    have bound : cursor.val < input.val.length := by omega
    have more : cursor ≠ Slice.len input := by
      intro equal
      rw [equal] at bound
      simp at bound
    obtain ⟨byte, read, selected⟩ := returns (Slice.index_usize_spec input cursor bound)
    have max := Slice.length_ineq input
    obtain ⟨next, advance, nextPos⟩ :=
      returns (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    have step : next.val = cursor.val + 1 := nextPos
    have tail : input.val.drop cursor.val = byte :: input.val.drop next.val := by
      rw [step, List.drop_eq_getElem_cons bound, selected]
    rw [tail, base64Suffix] at room ⊢
    simp only [List.length_append] at room
    obtain ⟨low, high, digit, addBits, removeBits, complement, shiftedLow, shiftedHigh, chosen, chars⟩ :=
      first_digit_phase phase buffer byte
    have emits : 0 < (nextBase64Chars phase buffer byte).length := by cases phase <;> simp [nextBase64Chars]
    obtain ⟨afterDigit, partialOut, pushed, position, first⟩ := push_output writer out digit (by omega)
    by_cases secondDigit : 6#u32 ≤ phase.rightShift
    · have groupEnds : phase = .third := by
        cases phase <;> simp_all [Base64Phase.rightShift]
      subst phase
      have reduces : (6#u32 - 6#u32) = Result.ok 0#u32 := rfl
      have sameByte : (byte >>> 0#u32) = Result.ok byte := by
        obtain ⟨actual, run, val, _⟩ := returns (U8.ShiftRight_spec byte 0#u32 (by decide))
        have same : actual = byte := by apply UScalar.eq_imp; simpa using val
        rwa [same] at run
      obtain ⟨last, readLast, finalChar⟩ := masked_alphabet byte
      simp only [nextBase64Chars, List.length_cons, List.length_nil] at room
      obtain ⟨afterBoth, withBoth, pushedLast, endPosition, second⟩ :=
        push_output afterDigit partialOut last (by rw [first.1]; omega)
      have nextOffset : (afterBoth.at.val - 1) % 4 = Base64Phase.first.offset := by
        change (writer.at.val - 1) % 4 = 2 at offset
        change (afterBoth.at.val - 1) % 4 = 0
        omega
      obtain ⟨stop, encoded, octets, run, printed, written, layout⟩ :=
        ih withBoth afterBoth next byte .first (by omega) (by omega) (by omega) nextOffset
          (by rw [second.1, first.1]; simpa only [Base64Phase.next] using (show
            afterBoth.at.val + (base64Suffix Base64Phase.third.next byte (input.val.drop next.val)).length ≤ out.val.length by omega))
      have firstChar : charOf digit = StructuredFields.base64Char (buffer.val % 16 * 4 + byte.val / 64) := by
        simpa [nextBase64Chars] using (Option.some.inj chars).symm
      refine ⟨stop, encoded, digit :: last :: octets, ?_, ?_, by simp; omega, ?_⟩
      · simp only [Base64Phase.bits, Base64Phase.rightShift, Base64Phase.leftShift, Base64Phase.availableBits]
          at addBits removeBits complement shiftedLow shiftedHigh run
        rw [sf.payload.write_bytes_loop.eq_1]
        simp [more, read, advance, Base64Phase.bits, addBits, removeBits, complement, shiftedLow, shiftedHigh,
          lift, chosen, pushed, try_ok, reduces, sameByte, readLast, pushedLast, run]
      · simp [firstChar, finalChar, printed, nextBase64Chars, Base64Phase.next]
      · exact outputAt_prepend out partialOut encoded writer.at.val digit _ first
          (position ▸ outputAt_prepend partialOut withBoth encoded afterDigit.at.val last _ second
            (endPosition ▸ layout))
    · have one : nextBase64Chars phase buffer byte = [charOf digit] := by
        cases phase with
        | first => simpa [nextBase64Chars] using chars
        | second => simpa [nextBase64Chars] using chars
        | third => exact (secondDigit (by decide)).elim
      rw [one, List.length_singleton] at room
      have nextOffset : (afterDigit.at.val - 1) % 4 = phase.next.offset := by
        cases phase with
        | first =>
          change (writer.at.val - 1) % 4 = 0 at offset
          change (afterDigit.at.val - 1) % 4 = 1
          omega
        | second =>
          change (writer.at.val - 1) % 4 = 1 at offset
          change (afterDigit.at.val - 1) % 4 = 2
          omega
        | third => exact (secondDigit (by decide)).elim
      have nextBits : phase.next.bits = phase.rightShift := by
        cases phase with
        | first => rfl
        | second => rfl
        | third => exact (secondDigit (by decide)).elim
      obtain ⟨stop, encoded, octets, run, printed, written, layout⟩ :=
        ih partialOut afterDigit next byte phase.next (by omega) (by omega) (by omega) nextOffset
          (by rw [first.1]; omega)
      refine ⟨stop, encoded, digit :: octets, ?_, ?_, by simp; omega, ?_⟩
      · rw [nextBits] at run
        have noSecond : ¬ 6 ≤ phase.rightShift.val := fun bound =>
          secondDigit ((UScalar.le_equiv _ _).mpr bound)
        rw [sf.payload.write_bytes_loop.eq_1]
        simp [more, read, advance, addBits, removeBits, complement, shiftedLow, shiftedHigh,
          lift, chosen, pushed, try_ok, noSecond, run]
      · rw [one, List.map_cons, printed]
        rfl
      · exact outputAt_prepend out partialOut encoded writer.at.val digit _ first (position ▸ layout)

private theorem raw_base64_canonical (buffer : U8) (input : List U8) :
    base64Suffix .first buffer input =
      StructuredFields.encode64 (input.map (fun b => UInt8.ofNat b.val)) ++ [':'] := by
  cases input with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [base64Suffix, Base64Phase.next, nextBase64Chars, finalBase64Chars, StructuredFields.encode64]
    | cons b rest =>
      cases rest with
      | nil => simp [base64Suffix, Base64Phase.next, nextBase64Chars, finalBase64Chars, StructuredFields.encode64]
      | cons c rest =>
        simp [base64Suffix, Base64Phase.next, nextBase64Chars, StructuredFields.encode64,
          raw_base64_canonical c rest]
termination_by input.length

/-- The public translated raw Byte Sequence writer emits canonical RFC
    Base64 with padding and two colons, without changing the output suffix. -/
theorem write_raw_byte_sequence_refines (input out : Slice U8)
    (room : (StructuredFields.encode64 (input.val.map (fun b => UInt8.ofNat b.val))).length + 2 ≤ out.val.length) :
    ∃ written encoded octets, sf.payload.write_bytes input out = .ok (.Ok written, encoded) ∧
      written.val = octets.length ∧ OutputAt out encoded 0 octets ∧
      octets.map charOf = ':' :: StructuredFields.encode64 (input.val.map (fun b => UInt8.ofNat b.val)) ++ [':'] := by
  let initial : sf.payload.Writer := ⟨0#usize⟩
  obtain ⟨next, opened, putColon, position, startLayout⟩ :=
    push_output initial out 58#u8 (by simp [initial]; omega)
  have nextPos : next.at.val = 1 := by simpa [initial] using position
  have startMod : (next.at.val - 1) % 4 = Base64Phase.first.offset := by simp [nextPos, Base64Phase.offset]
  obtain ⟨written, encoded, body, run, chars, count, layout⟩ :=
    raw_base64_loop input input.val.length opened next 0#usize 0#u8 .first (by simp) (by simp)
      (by omega) startMod (by rw [startLayout.1]; simp [raw_base64_canonical, nextPos]; omega)
  refine ⟨written, encoded, 58#u8 :: body, ?_, by simp; omega, ?_, ?_⟩
  · simp [sf.payload.write_bytes, ← show initial = ⟨0#usize⟩ by rfl,
      putColon, try_ok, ← show Base64Phase.first.bits = 0#u32 by rfl, run]
  · exact outputAt_prepend out opened encoded 0 58#u8 body startLayout (by simpa [nextPos] using layout)
  · simpa [raw_base64_canonical, show charOf 58#u8 = ':' by rfl] using congrArg (List.cons ':') chars


theorem encoded_base64_length (value : List UInt8) :
    (StructuredFields.encode64 value).length = 4 * ((value.length + 2) / 3) := by
  cases value with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [StructuredFields.encode64]
    | cons b rest =>
      cases rest with
      | nil => simp [StructuredFields.encode64]
      | cons c rest =>
        simp only [StructuredFields.encode64, List.length_cons, encoded_base64_length rest]
        omega
termination_by value.length

/-- The raw Byte Sequence writer uses the exact RFC output capacity, with
    one four-octet group per three source octets plus the enclosing colons. -/
theorem raw_byte_sequence_output_bound (input out : Slice U8)
    (room : 4 * ((input.val.length + 2) / 3) + 2 ≤ out.val.length) :
    ∃ written encoded, sf.payload.write_bytes input out = .ok (.Ok written, encoded) ∧
      written.val = 4 * ((input.val.length + 2) / 3) + 2 ∧
      encoded.val.length = out.val.length := by
  obtain ⟨written, encoded, octets, run, count, layout, chars⟩ :=
    write_raw_byte_sequence_refines input out (by simpa [encoded_base64_length] using room)
  have width := congrArg List.length chars
  simp only [List.length_map, List.length_cons, List.length_append, List.length_nil,
    encoded_base64_length] at width
  exact ⟨written, encoded, run, by omega, layout.1⟩


end HttpsigInterface
