module

public import JoseProtoSpec
public import JsonProtoSpec.Base64
import all JsonProtoSpec.Base64

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/-- RFC 7515 §2 base64url, using the shared codec's grammar. -/
def base64url (raw : Bytes) : Bytes :=
  (JsonProtoSpec.Base64.encode (raw.map UScalar.val)).map byte

theorem base64url_length (raw : Bytes) :
    (base64url raw).length = (4 * raw.length + 2) / 3 := by
  simp [base64url, JsonProtoSpec.Base64.encode_length, Nat.mul_comm]

private theorem symbol_not_dot (digit : Nat) :
    byte (JsonProtoSpec.Base64.symbol digit) ≠ dot := by
  intro same
  have hv := congrArg UScalar.val same
  rw [byte_val] at hv
  change JsonProtoSpec.Base64.symbol digit % 256 = 46 at hv
  have facts : JsonProtoSpec.Base64.symbol digit < 256 ∧ JsonProtoSpec.Base64.symbol digit ≠ 46 := by
    unfold JsonProtoSpec.Base64.symbol
    split
    · exact ⟨by omega, by omega⟩
    · split
      · exact ⟨by omega, by omega⟩
      · split
        · exact ⟨by omega, by omega⟩
        · split <;> decide
  exact facts.2 ((Nat.mod_eq_of_lt facts.1).symm.trans hv)

private theorem encoding_not_dot (raw : List Nat) :
    dot ∉ (JsonProtoSpec.Base64.encode raw).map byte := by
  match raw with
  | [] => simp [JsonProtoSpec.Base64.encode]
  | [a] => simp [JsonProtoSpec.Base64.encode, Ne.symm (symbol_not_dot _)]
  | [a, b] => simp [JsonProtoSpec.Base64.encode, Ne.symm (symbol_not_dot _)]
  | a :: b :: c :: tail =>
    simp [JsonProtoSpec.Base64.encode, Ne.symm (symbol_not_dot _), encoding_not_dot tail]

theorem base64url_no_dot (raw : Bytes) : dot ∉ base64url raw :=
  encoding_not_dot (raw.map UScalar.val)

private theorem symbol_ascii (digit : Nat) : (byte (JsonProtoSpec.Base64.symbol digit)).val ≤ 127 := by
  have bounded : JsonProtoSpec.Base64.symbol digit ≤ 127 := by
    unfold JsonProtoSpec.Base64.symbol
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> decide
  rw [byte_val]
  have inOctet : JsonProtoSpec.Base64.symbol digit < 256 := by omega
  simpa only [Nat.mod_eq_of_lt inOctet] using bounded

private theorem encoding_ascii (raw : List Nat) :
    ∀ encoded ∈ JsonProtoSpec.Base64.encode raw, (byte encoded).val ≤ 127 := by
  match raw with
  | [] => simp [JsonProtoSpec.Base64.encode]
  | [a] => simp [JsonProtoSpec.Base64.encode, symbol_ascii]
  | [a, b] => simp [JsonProtoSpec.Base64.encode, symbol_ascii]
  | a :: b :: c :: tail =>
    simp [JsonProtoSpec.Base64.encode, symbol_ascii]
    exact encoding_ascii tail

theorem base64url_ascii (raw : Bytes) : ∀ octet ∈ base64url raw, octet ≤ 127#u8 := by
  intro octet member
  obtain ⟨encoded, inside, rfl⟩ := List.mem_map.mp member
  rw [UScalar.le_equiv]
  exact encoding_ascii _ encoded inside

theorem base64url_key_length (key : Bytes) (h : key.length = 32) :
    (base64url key).length = 43 := by simp [base64url_length, h]

end JoseProtoSpec
