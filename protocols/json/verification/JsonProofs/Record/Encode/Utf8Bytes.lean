module

public import Aeneas

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result

/-- Construct an unsigned byte from a natural number modulo 256. -/
def octet (value : Nat) : U8 := U8.ofNatCore (value % 256) (by
  change value % 256 < 256
  omega)

theorem octet_value {value : Nat} (fits : value < 256) : (octet value).val = value := by
  simp [octet, Nat.mod_eq_of_lt fits, U8.ofNatCore_val_eq]

theorem and_value {ty : UScalarTy} (left right : UScalar ty) :
    (left &&& right).val = left.val &&& right.val := by
  change (left.bv &&& right.bv).toNat = _
  simp

theorem or_value {ty : UScalarTy} (left right : UScalar ty) :
    (left ||| right).val = left.val ||| right.val := by
  change (left.bv ||| right.bv).toNat = _
  simp

/-- One six-bit UTF-8 continuation octet at the given shift. -/
def continuation (scalar shift : Nat) : U8 :=
  octet (128 + (scalar / 2 ^ shift) % 64)

/-- Sequence of UTF-8 continuation octets in descending shift order. -/
def continuations (scalar : Nat) : Nat → List U8
  | 0 => []
  | count + 1 => continuation scalar (6 * count) :: continuations scalar count

theorem continuations_length (scalar count : Nat) :
    (continuations scalar count).length = count := by
  induction count <;> simp_all [continuations]

/-- UTF-8 payload for a scalar value, using the leading byte and six-bit
continuation groups in descending order of significance. -/
def utf8Bytes (scalar : Nat) : List U8 :=
  if scalar ≤ 127 then [octet scalar]
  else if scalar ≤ 2047 then octet (192 + scalar / 64) :: continuations scalar 1
  else if scalar ≤ 65535 then octet (224 + scalar / 4096) :: continuations scalar 2
  else octet (240 + scalar / 262144) :: continuations scalar 3

/-- On Unicode scalars the byte formula is the UTF-8 encoding used by the
independent renderer. -/
theorem utf8Bytes_agrees (scalar : Char) :
    (utf8Bytes scalar.toNat).map (fun byte => UInt8.ofNat byte.val) =
      String.utf8EncodeChar scalar := by
  let code := scalar.toNat
  have valid : code.isValidChar := scalar.valid
  have bounded : code < 0x110000 := by rcases valid with h | ⟨_, h⟩ <;> omega
  change (utf8Bytes code).map _ = String.utf8EncodeChar scalar
  unfold String.utf8EncodeChar
  change (utf8Bytes code).map _ = (if code ≤ 127 then _ else if code ≤ 2047 then _ else _)
  have byte (value : Nat) : UInt8.ofNat (octet value).val = UInt8.ofNat value := by
    rw [octet, U8.ofNatCore_val_eq]
    exact UInt8.ofNat_mod_size
  by_cases ascii : code ≤ 127
  · dsimp only [code] at ascii ⊢
    simp [utf8Bytes, ascii, byte]
  · by_cases two : code ≤ 2047
    · have lead : code / 64 % 32 = code / 64 := Nat.mod_eq_of_lt (by omega)
      dsimp only [code] at ascii two lead ⊢
      simp [utf8Bytes, ascii, two, continuations, continuation, byte, lead, Nat.add_comm]
    · by_cases three : code ≤ 65535
      · have lead : code / 4096 % 16 = code / 4096 := Nat.mod_eq_of_lt (by omega)
        dsimp only [code] at ascii two three lead ⊢
        simp [utf8Bytes, ascii, two, three, continuations, continuation, byte, lead, Nat.add_comm]
      · have lead : code / 262144 % 8 = code / 262144 := Nat.mod_eq_of_lt (by omega)
        dsimp only [code] at ascii two three lead ⊢
        simp [utf8Bytes, ascii, two, three, continuations, continuation, byte, lead, Nat.add_comm]

/-- Lowercase ASCII hexadecimal octet for a nibble. -/
def hexOctet (digit : Nat) : U8 :=
  octet (if digit < 10 then 48 + digit else 87 + digit)

/-- A canonical long escape writes four lowercase hexadecimal digits, with
two leading zeroes for the JSON control range. -/
def controlEscapeBytes (scalar : Nat) : List U8 :=
  [92#u8, 117#u8, 48#u8, 48#u8, hexOctet (scalar / 16), hexOctet (scalar % 16)]

theorem controlEscapeBytes_values (scalar : Nat) (control : scalar < 32) :
    (controlEscapeBytes scalar).map (·.val) =
      [92, 117, 48, 48, 48 + scalar / 16,
        if scalar % 16 < 10 then 48 + scalar % 16 else 87 + scalar % 16] := by
  have high : scalar / 16 < 10 := by omega
  simp only [controlEscapeBytes, hexOctet, high, ite_true, List.map_cons, List.map_nil,
    show (92#u8).val = 92 from rfl, show (117#u8).val = 117 from rfl,
    show (48#u8).val = 48 from rfl]
  rw [octet_value (by omega), octet_value (by split <;> omega)]

/-- Short escape letter for the seven JSON single-letter escapes. -/
def shortEscapeByte : Nat → Option U8
  | 8 => some 98#u8
  | 9 => some 116#u8
  | 10 => some 110#u8
  | 12 => some 102#u8
  | 13 => some 114#u8
  | 34 => some 34#u8
  | 92 => some 92#u8
  | _ => none

/-- Canonical encoding of one string scalar, without enclosing quotation marks. -/
def escapedBytes (scalar : Nat) : List U8 :=
  match shortEscapeByte scalar with
  | some byte => [92#u8, byte]
  | none => if scalar < 32 then controlEscapeBytes scalar else utf8Bytes scalar

/-- A scalar permitted literally in a string renders as its UTF-8 bytes. -/
theorem escapedBytes_of_literal (scalar : Nat) (lower : 32 ≤ scalar)
    (notQuote : scalar ≠ 34) (notSlash : scalar ≠ 92) : escapedBytes scalar = utf8Bytes scalar := by
  have ordinary : shortEscapeByte scalar = none := by
    unfold shortEscapeByte
    split <;> first | rfl | omega
  simp [escapedBytes, ordinary, Nat.not_lt_of_ge lower]

end JsonProtoSpec.Runtime
