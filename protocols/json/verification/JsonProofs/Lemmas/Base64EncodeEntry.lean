module

public import JsonProofs.Lemmas.Base64Encode
public import JsonProofs.Lemmas.Base64Refines
public import JsonProofs.Lemmas.Base64SimdEncodePrefix
import all JsonProtoSpec.Base64

public section

namespace JsonProtoSpec.Base64

open Aeneas Aeneas.Std Result fictionet_proto_json

/-- The translated encoder checks capacity before writing, returns the exact
encoded length, and changes only the bytes prescribed by the groups and tail. -/
theorem encode_buffer_refines (input output : Slice U8) :
    WP.spec (base64.encode input output) (fun (status, result) =>
      (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        encodeBuffer input.val (output.val.map (fun (b : U8) => b.val))) :=
  encode_buffer_refines_with (encodeBlockBytes_of_refines encode_block_refines) input output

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
    simp [encodeTail, encodeOne, ending, getElem!_pos input read first, encode, writeOctets, b64Symbol_eq]
  · have first : read < input.length := by omega
    have second : read + 1 < input.length := by omega
    have ending : input.drop read = [input[read], input[read + 1]] := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
        show read + 1 + 1 = input.length by omega]
      simp
    simp [encodeTail, encodeTwo, ending, getElem!_pos input read first,
      getElem!_pos input (read + 1) second, encode, writeOctets, b64Symbol_eq]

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
