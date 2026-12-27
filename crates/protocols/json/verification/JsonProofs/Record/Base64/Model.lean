module

public import JsonProtoSpec.Base64
public import JsonProofs.Record.Base64.Bytes
import all JsonProtoSpec.Base64

public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

theorem b64Symbol_eq (d : Nat) : b64Symbol d = symbol d := by rfl

theorem b64Digit_eq (b : Nat) : b64Digit b = digit b := by rfl

theorem b64Encode_eq : ∀ xs : List Nat, b64Encode xs = encode xs
  | [] => by rfl
  | [_] => by rfl
  | [_, _] => by rfl
  | _ :: _ :: _ :: tail => by
    simp only [b64Encode, encode, b64Symbol_eq, b64Encode_eq tail]

theorem b64Unpack_eq : ∀ xs : List Nat, b64Unpack xs = unpack xs
  | [] => by rfl
  | [_] => by rfl
  | [_, _] => by rfl
  | [_, _, _] => by rfl
  | _ :: _ :: _ :: _ :: tail => by
    simp only [b64Unpack, unpack, b64Unpack_eq tail]

theorem b64Decode_eq (xs : List Nat) : b64Decode xs = decode xs := by
  simp only [b64Decode, decode]
  have hmap : xs.mapM b64Digit = xs.mapM digit := rfl
  rw [hmap]
  cases xs.mapM digit with
  | none => rfl
  | some digits => exact b64Unpack_eq digits

/-- A block produces sixteen symbols from its first twelve bytes. -/
@[expose] def EncodeBlockRefines : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.encode_block block ⦃ result =>
      result.val.map UScalar.val = encode ((block.val.take 12).map UScalar.val) ⦄

/-- A block produces twelve bytes for a valid alphabet block. An invalid block
is left to the scalar decoder. -/
@[expose] def DecodeBlockRefines : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.decode_block block ⦃ result =>
      result.map (fun bytes => bytes.val.map UScalar.val) = decode (block.val.map UScalar.val) ⦄

theorem encodeBlockBytes_of_refines (h : EncodeBlockRefines) : EncodeBlockBytes := by
  intro block
  apply WP.spec_mono (h block)
  intro result eq
  rw [b64Encode_eq]
  exact eq

theorem decodeBlockBytes_of_refines (h : DecodeBlockRefines) : DecodeBlockBytes := by
  intro block
  apply WP.spec_mono (h block)
  intro result eq
  rw [b64Decode_eq]
  exact eq

theorem encode_full_groups_payload (input : List U8) (output : List Nat) (group count : Nat)
    (room : (group + count) * 3 ≤ input.length) :
    encodeFullGroups input output group count = writeOctets output (group * 4)
      (encode (((input.drop (group * 3)).take (count * 3)).map (fun (b : U8) => b.val))) := by
  rw [← b64Encode_eq]
  exact encode_full_groups_b64 input output group count room

theorem decode_drop_group (input : List U8) (read : Nat)
    (room : read + 4 ≤ input.length) :
    decode ((input.drop read).map (fun (b : U8) => b.val)) =
      (groupDigits input read).bind fun (p, q, r, s) =>
        (decode ((input.drop (read + 4)).map (fun (b : U8) => b.val))).map fun rest =>
          [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s] ++ rest := by
  simp only [← b64Decode_eq]
  exact decode_drop_group_b64 input read room

theorem decode_take_group (input : List U8) (read count : Nat)
    (room : read + (count + 1) * 4 ≤ input.length) :
    decode (((input.drop read).take ((count + 1) * 4)).map UScalar.val) =
      (groupDigits input read).bind fun (p, q, r, s) =>
        (decode (((input.drop (read + 4)).take (count * 4)).map UScalar.val)).map fun rest =>
          [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s] ++ rest := by
  simp only [← b64Decode_eq]
  exact decode_take_group_b64 input read count room

theorem decodeFullGroups_success (input : List U8) (output : List Nat)
    (group count : Nat) (octets : List Nat)
    (room : (group + count) * 4 ≤ input.length)
    (decoded : decode (((input.drop (group * 4)).take (count * 4)).map UScalar.val) = some octets) :
    decodeFullGroups input output group count = (true, writeOctets output (group * 3) octets) := by
  rw [← b64Decode_eq] at decoded
  exact decodeFullGroups_success_b64 input output group count octets room decoded

end JsonProtoSpec.Base64
