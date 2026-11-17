import Http1Reference.Ip

/-! # Facts about the reference address machines

Nothing here needs the translation. The Rust reads an address piece by piece
(a run of digits or hex digits, then what follows it); the reference runs a
byte automaton. These facts say what the automaton does on a whole run. -/

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-- An arithmetic characterization of a whole run of decimal digits. -/
def decRunB : Bytes → Bool
  | [_] => true
  | [a, _] => a != 0x30
  | [a, b, c] => a != 0x30 && decide
      ((a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48) ≤ 255)
  | _ => false

/-- On digit runs the arithmetic length/leading-zero/value checks are exactly
the reference's RFC 3986 `dec-octet` alternatives. -/
theorem decRunB_eq (s : Bytes) (h : s.all isDigit = true) : decRunB s = decOctetB s := by
  match s with
  | [] => rfl
  | [a] => simpa [decRunB, decOctetB] using h.symm
  | [a, b] =>
    apply Bool.eq_iff_iff.mpr
    simp_all [decRunB, decOctetB, isDigit, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
    omega
  | [a, b, c] =>
    apply Bool.eq_iff_iff.mpr
    simp_all [decRunB, decOctetB, isDigit, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
    omega
  | _ :: _ :: _ :: _ :: _ => rfl

#print axioms decRunB_eq

end Http1Bridge
