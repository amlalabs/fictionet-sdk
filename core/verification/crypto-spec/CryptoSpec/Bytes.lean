module

public import WirePrelude

@[expose] public section

/-! # Byte helpers the crypto definitions share

Exclusive OR of octet strings, ASCII labels, and hexadecimal literals for the
RFC examples. Bytes, big-endian and little-endian numbers come from the wire
prelude. -/

namespace CryptoSpec

open Wire

/-- Octet-wise exclusive OR. The definitions apply it to strings of equal
length; past the shorter one the result stops. -/
def xorBytes : Bytes → Bytes → Bytes
  | a :: xs, b :: ys => byte (a.val ^^^ b.val) :: xorBytes xs ys
  | _, _ => []

@[simp] theorem length_xorBytes : ∀ (a b : Bytes),
    (xorBytes a b).length = min a.length b.length
  | [], _ => by simp [xorBytes]
  | _ :: _, [] => by simp [xorBytes]
  | _ :: xs, _ :: ys => by
      simp [xorBytes, length_xorBytes xs ys, Nat.add_min_add_right]

/-- The ASCII octets of a label, without quotes or a trailing NUL
(RFC 8446 7.1, RFC 9001 5.1). -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map fun c => byte c.toNat

/-- `n` zero octets. -/
def zeros (n : Nat) : Bytes := List.replicate n (byte 0)

@[simp] theorem length_zeros (n : Nat) : (zeros n).length = n := by simp [zeros]

/-- The value of one hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Octets written in hexadecimal, as the RFCs print them; spaces, colons and
line breaks between digits are skipped. Used only for the examples. -/
def hex (s : String) : Bytes :=
  let ds := s.toList.filterMap hexDigit
  let rec go : List Nat → Bytes
    | a :: b :: rest => byte (16 * a + b) :: go rest
    | _ => []
  go ds

end CryptoSpec
