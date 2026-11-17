module

public import SerialArithmetic

@[expose] public section

namespace SerialFacts

theorem modulus_bounds (bits : Nat) (h : bits ≤ 64) :
    0 < SerialArithmetic.modulus bits ∧ SerialArithmetic.modulus bits ≤ 2 ^ 64 := by
  constructor
  · exact Nat.two_pow_pos bits
  · exact Nat.pow_le_pow_right (by decide) h

theorem window_bounds (octets : Nat) (h : SerialArithmetic.Quic.FieldLength octets) :
    0 < SerialArithmetic.Quic.window octets ∧ SerialArithmetic.Quic.window octets ≤ 2 ^ 32 := by
  constructor
  · exact Nat.two_pow_pos _
  · apply Nat.pow_le_pow_right (by decide)
    have := h.2
    omega

end SerialFacts
