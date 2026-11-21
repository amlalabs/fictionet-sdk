module

public import Lean.Elab.Tactic.Omega

/-!
# Unpadded base64url wire requirements

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 4648 §5 | Use the URL-safe alphabet in the specified order. | `symbol`, `digit` |
| 7515 §2 and Appendix C | JWS omits padding, line breaks and whitespace. The last group has zero, two or three symbols. | `encode`, `decode`, `unpack` |
| 4648 §3.3 | Reject bytes outside the alphabet when the referring specification grants no exception. | `decode`, `digit` |
| 4648 §3.5 | Set unused encoded bits to zero. A decoder may refuse nonzero unused bits. | `encode`, `unpack` |
-/

public section

namespace JsonProtoSpec.Base64

/- RFC text (verbatim):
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
-/
/-- RFC 4648 §5 maps sextets to ASCII in this order. -/
def symbol (digit : Nat) : Nat :=
  if digit < 26 then 65 + digit
  else if digit < 52 then 97 + (digit - 26)
  else if digit < 62 then 48 + (digit - 52)
  else if digit = 62 then 45 else 95

/- RFC text (verbatim):
RFC 4648 3.3:
     Implementations MUST reject the encoded data if it contains
     characters outside the base alphabet when interpreting base-encoded
     data, unless the specification referring to this document explicitly
     states otherwise.  Such specifications may instead state, as MIME

RFC 4648 5:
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
-/
/-- Only the URL-safe alphabet is accepted. -/
def digit (byte : Nat) : Option Nat :=
  if 65 ≤ byte ∧ byte ≤ 90 then some (byte - 65)
  else if 97 ≤ byte ∧ byte ≤ 122 then some (byte - 97 + 26)
  else if 48 ≤ byte ∧ byte ≤ 57 then some (byte - 48 + 52)
  else if byte = 45 then some 62
  else if byte = 95 then some 63
  else none

theorem digit_symbol {d : Nat} (hd : d < 64) : digit (symbol d) = some d := by
  unfold symbol
  split <;> try split <;> try split <;> try split
  all_goals unfold digit
  all_goals repeat' first | omega | (congr 1 <;> omega) | split

theorem symbol_of_digit {byte d : Nat} (h : digit byte = some d) :
    d < 64 ∧ symbol d = byte := by
  unfold digit at h
  repeat' first
    | split at h
    | injection h with h
    | contradiction
  all_goals subst d
  all_goals unfold symbol
  all_goals repeat' first | split | omega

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

RFC 4648 4:
     The encoding process represents 24-bit groups of input bits as output
     strings of 4 encoded characters.  Proceeding from left to right, a
     24-bit input group is formed by concatenating 3 8-bit input groups.
     These 24 bits are then treated as 4 concatenated 6-bit groups, each
     of which is translated into a single character in the base 64
     alphabet.

     Each 6-bit group is used as an index into an array of 64 printable
     characters.  The character referenced by the index is placed in the
     output string.

RFC 4648 4:
     Special processing is performed if fewer than 24 bits are available
     at the end of the data being encoded.  A full encoding quantum is
     always completed at the end of a quantity.  When fewer than 24 input
     bits are available in an input group, bits with value zero are added
     (on the right) to form an integral number of 6-bit groups.  Padding

RFC 4648 3.5:
     The padding step in base 64 and base 32 encoding can, if improperly
     implemented, lead to non-significant alterations of the encoded data.
     For example, if the input is only one octet for a base 64 encoding,
     then all six bits of the first symbol are used, but only the first
     two bits of the next symbol are used.  These pad bits MUST be set to
     zero by conforming encoders, which is described in the descriptions
     on padding below.  If this property do not hold, there is no
-/
/-- Unpadded base64url over octet values, written as natural numbers for the
arithmetic that splits and recombines bits. -/
def encode : List Nat → List Nat
  | [] => []
  | [a] => [symbol (a / 4), symbol (a % 4 * 16)]
  | [a, b] => [symbol (a / 4), symbol (a % 4 * 16 + b / 16), symbol (b % 16 * 4)]
  | a :: b :: c :: tail =>
      symbol (a / 4) :: symbol (a % 4 * 16 + b / 16) ::
      symbol (b % 16 * 4 + c / 64) :: symbol (c % 64) :: encode tail

/- RFC text (verbatim):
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

     In some environments, the alteration is critical and therefore
     decoders MAY chose to reject an encoding if the pad bits have not
     been set to zero.  The specification referring to this may mandate a
     specific behaviour.

RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.  Note that the base64url encoding of the empty octet
        sequence is the empty string.  (See Appendix C for notes on
        implementing base64url encoding without padding.)
-/
/-- Decode sextets in groups of four. An incomplete group may contain two or
three sextets, but its unused low bits must be zero (RFC 4648 §3.5). -/
def unpack : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | [p, q] => if q % 16 = 0 then some [p * 4 + q / 16] else none
  | [p, q, r] =>
      if r % 4 = 0 then some [p * 4 + q / 16, q % 16 * 16 + r / 4] else none
  | p :: q :: r :: s :: tail => do
      let rest ← unpack tail
      some ((p * 4 + q / 16) :: (q % 16 * 16 + r / 4) :: (r % 4 * 64 + s) :: rest)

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

RFC 4648 3.3:
     Implementations MUST reject the encoded data if it contains
     characters outside the base alphabet when interpreting base-encoded
     data, unless the specification referring to this document explicitly
     states otherwise.  Such specifications may instead state, as MIME

RFC 7515 5.2:
     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.
-/
/-- RFC 7515 §2 excludes padding and every character outside the alphabet. -/
def decode (text : List Nat) : Option (List Nat) := do
  let digits ← text.mapM digit
  unpack digits

private theorem digit_encode (raw : List Nat) (h : ∀ n ∈ raw, n < 256) :
    (encode raw).mapM digit = some ((encode raw).filterMap digit) := by
  match raw with
  | [] => rfl
  | [a] =>
    have ha := h a (by simp)
    simp [encode, List.mapM_cons, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 < 64)]
  | [a, b] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp [encode, List.mapM_cons, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 < 64)]
  | a :: b :: c :: tail =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have ht := digit_encode tail (fun n hn => h n (by simp [hn]))
    simp [encode, List.mapM_cons, ht, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 + c / 64 < 64),
      digit_symbol (by omega : c % 64 < 64)]

theorem decode_encode (raw : List Nat) (h : ∀ n ∈ raw, n < 256) :
    decode (encode raw) = some raw := by
  match raw with
  | [] => rfl
  | [a] =>
    have ha := h a (by simp)
    simp [decode, encode, List.mapM_cons, unpack, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 < 64), show a % 4 * 16 % 16 = 0 by omega]
    omega
  | [a, b] =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp [decode, encode, List.mapM_cons, unpack, digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 < 64), show b % 16 * 4 % 4 = 0 by omega,
      show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega]
    omega
  | a :: b :: c :: tail =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hc := h c (by simp)
    have htail : ∀ n ∈ tail, n < 256 := fun n hn => h n (by simp [hn])
    have roundtrip := decode_encode tail htail
    rw [decode, digit_encode tail htail] at roundtrip
    change unpack ((encode tail).filterMap digit) = some tail at roundtrip
    simp [decode, encode, List.mapM_cons, unpack, digit_encode tail htail, roundtrip,
      digit_symbol (by omega : a / 4 < 64),
      digit_symbol (by omega : a % 4 * 16 + b / 16 < 64),
      digit_symbol (by omega : b % 16 * 4 + c / 64 < 64),
      digit_symbol (by omega : c % 64 < 64),
      show a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a by omega]
    constructor <;> omega

theorem encode_length (raw : List Nat) :
    (encode raw).length = (raw.length * 4 + 2) / 3 := by
  match raw with
  | [] | [_] | [_, _] => simp [encode]
  | a :: b :: c :: tail =>
    have ih := encode_length tail
    simp only [encode, List.length_cons]
    omega

private theorem unpack_sound (digits raw : List Nat) (h : ∀ n ∈ digits, n < 64)
    (decoded : unpack digits = some raw) :
    (∀ n ∈ raw, n < 256) ∧ encode raw = digits.map symbol := by
  match digits with
  | [] =>
    simp [unpack] at decoded
    subst raw
    simp [encode]
  | [_] => simp [unpack] at decoded
  | [p, q] =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    simp only [unpack] at decoded
    split at decoded
    next hz =>
      injection decoded with he
      subst raw
      simp [encode, show p * 4 + q / 16 < 256 by omega,
        show (p * 4 + q / 16) / 4 = p by omega]
      congr 1
      omega
    next => contradiction
  | [p, q, r] =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    have hr := h r (by simp)
    simp only [unpack] at decoded
    split at decoded
    next hz =>
      injection decoded with he
      subst raw
      simp [encode, show p * 4 + q / 16 < 256 by omega,
        show q % 16 * 16 + r / 4 < 256 by omega,
        show (p * 4 + q / 16) / 4 = p by omega]
      constructor <;> congr 1 <;> omega
    next => contradiction
  | p :: q :: r :: s :: tail =>
    have hp := h p (by simp)
    have hq := h q (by simp)
    have hr := h r (by simp)
    have hs := h s (by simp)
    cases ht : unpack tail with
    | none => simp [unpack, ht] at decoded
    | some rest =>
      simp [unpack, ht] at decoded
      subst raw
      obtain ⟨valid, reencoded⟩ := unpack_sound tail rest (fun n hn => h n (by simp [hn])) ht
      constructor
      · intro n hn
        simp only [List.mem_cons] at hn
        rcases hn with he | he | he | he
        · subst n
          omega
        · subst n
          omega
        · subst n
          omega
        · exact valid n he
      · simp [encode, reencoded, show (p * 4 + q / 16) / 4 = p by omega,
          show (r % 4 * 64 + s) % 64 = s by omega]
        constructor <;> congr 1 <;> omega

private theorem digits_sound (text digits : List Nat) (h : text.mapM digit = some digits) :
    (∀ n ∈ digits, n < 64) ∧ digits.map symbol = text := by
  induction text generalizing digits with
  | nil =>
    simp [List.mapM_nil] at h
    subst digits
    simp
  | cons byte tail ih =>
    cases hd : digit byte with
    | none => simp [List.mapM_cons, hd] at h
    | some d =>
      cases ht : tail.mapM digit with
      | none => simp [List.mapM_cons, hd, ht] at h
      | some ds =>
        simp [List.mapM_cons, hd, ht] at h
        subst digits
        obtain ⟨bound, symbol_eq⟩ := symbol_of_digit hd
        obtain ⟨bounds, text_eq⟩ := ih ds ht
        simpa [symbol_eq, text_eq, bound] using bounds

/-- Every accepted spelling is exactly the canonical spelling of its octets. -/
theorem decode_sound {text raw : List Nat} (h : decode text = some raw) :
    (∀ n ∈ raw, n < 256) ∧ encode raw = text := by
  cases hd : text.mapM digit with
  | none => simp [decode, hd] at h
  | some digits =>
    simp [decode, hd] at h
    obtain ⟨bounded, spelled⟩ := digits_sound text digits hd
    obtain ⟨octets, reencoded⟩ := unpack_sound digits raw bounded h
    exact ⟨octets, reencoded.trans spelled⟩

theorem decode_length {text raw : List Nat} (h : decode text = some raw) :
    raw.length = text.length * 3 / 4 := by
  have size := encode_length raw
  rw [(decode_sound h).2] at size
  omega

/- RFC text (verbatim):
RFC 4648 3.5:
     In some environments, the alteration is critical and therefore
     decoders MAY chose to reject an encoding if the pad bits have not
     been set to zero.  The specification referring to this may mandate a
     specific behaviour.
-/
/-- The two decoder choices RFC 4648 §3.5 allows for nonzero pad bits:
"decoders MAY chose to reject an encoding if the pad bits have not been set
to zero". `decode` is the decoder that rejects. -/
inductive PadBits where
  | reject
  | ignore
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4648 3.5:
     In some environments, the alteration is critical and therefore
     decoders MAY chose to reject an encoding if the pad bits have not
     been set to zero.  The specification referring to this may mandate a
     specific behaviour.
-/
/-- `unpack` for a decoder that ignores the unused low bits of a final
group of two or three symbols. -/
def unpackIgnoring : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | [p, q] => some [p * 4 + q / 16]
  | [p, q, r] => some [p * 4 + q / 16, q % 16 * 16 + r / 4]
  | p :: q :: r :: s :: tail => do
      let rest ← unpackIgnoring tail
      some ((p * 4 + q / 16) :: (q % 16 * 16 + r / 4) :: (r % 4 * 64 + s) :: rest)

/- RFC text (verbatim):
RFC 4648 3.5:
     In some environments, the alteration is critical and therefore
     decoders MAY chose to reject an encoding if the pad bits have not
     been set to zero.  The specification referring to this may mandate a
     specific behaviour.

RFC 4648 3.3:
     Implementations MUST reject the encoded data if it contains
     characters outside the base alphabet when interpreting base-encoded
     data, unless the specification referring to this document explicitly
     states otherwise.  Such specifications may instead state, as MIME

RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.  Note that the base64url encoding of the empty octet
        sequence is the empty string.  (See Appendix C for notes on
        implementing base64url encoding without padding.)
-/
/-- Unpadded base64url decoding (RFC 7515 §2) under either choice of
RFC 4648 §3.5. Both refuse every character outside the alphabet
(RFC 4648 §3.3). -/
def decodeWith : PadBits → List Nat → Option (List Nat)
  | .reject, text => decode text
  | .ignore, text => do
      let digits ← text.mapM digit
      unpackIgnoring digits

end JsonProtoSpec.Base64
