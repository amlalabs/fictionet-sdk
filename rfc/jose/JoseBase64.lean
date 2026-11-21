module

public import JoseProtoSpec
public import JsonProtoSpec.Base64
import all JsonProtoSpec.Base64

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/- RFC text (verbatim):
RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.  Note that the base64url encoding of the empty octet
        sequence is the empty string.  (See Appendix C for notes on
        implementing base64url encoding without padding.)

RFC 4648 5:
     This encoding may be referred to as "base64url".  This encoding
     should not be regarded as the same as the "base64" encoding and
     should not be referred to as only "base64".  Unless clarified
     otherwise, "base64" refers to the base 64 in the previous section.

     This encoding is technically identical to the previous one, except
     for the 62:nd and 63:rd alphabet character, as indicated in Table 2.

           Table 2: The "URL and Filename safe" Base 64 Alphabet

       Value Encoding  Value Encoding  Value Encoding  Value Encoding
           0 A            17 R            34 i            51 z
           1 B            18 S            35 j            52 0
           2 C            19 T            36 k            53 1
           3 D            20 U            37 l            54 2
           4 E            21 V            38 m            55 3
           5 F            22 W            39 n            56 4
           6 G            23 X            40 o            57 5
           7 H            24 Y            41 p            58 6
           8 I            25 Z            42 q            59 7
           9 J            26 a            43 r            60 8
          10 K            27 b            44 s            61 9
          11 L            28 c            45 t            62 - (minus)
          12 M            29 d            46 u            63 _
          13 N            30 e            47 v           (underline)
          14 O            31 f            48 w
          15 P            32 g            49 x
          16 Q            33 h            50 y         (pad) =

RFC 4648 3.5:
     The padding step in base 64 and base 32 encoding can, if improperly
     implemented, lead to non-significant alterations of the encoded data.
     For example, if the input is only one octet for a base 64 encoding,
     then all six bits of the first symbol are used, but only the first
     two bits of the next symbol are used.  These pad bits MUST be set to
     zero by conforming encoders, which is described in the descriptions
     on padding below.  If this property do not hold, there is no
     canonical representation of base-encoded data, and multiple base-
     encoded strings can be decoded to the same binary data.  If this
     property (and others discussed in this document) holds, a canonical
     encoding is guaranteed.
-/
/-- RFC 7515 §2 base64url: the unpadded base64url encoding of `rfc/json` (RFC 4648 §5). -/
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
