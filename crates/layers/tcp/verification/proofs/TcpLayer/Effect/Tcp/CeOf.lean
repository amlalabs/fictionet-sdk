import Aeneas

/-! # The ECN Congestion Experienced mark of a traffic class -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpEffect

/-- The traffic class carries the Congestion Experienced codepoint (`0b11`, RFC 3168 section 5). -/
def ceOf (traffic : U8) : Bool :=
  decide (traffic.val % 4 = 3)

/-- TCP's test of the low two bits is `ceOf`. -/
theorem low_bits_ce (traffic : U8) : (traffic &&& 3#u8 = 3#u8) ↔ ceOf traffic = true := by
  have low : (traffic &&& 3#u8).val = traffic.val % 4 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
  refine Iff.trans ?_ decide_eq_true_iff.symm
  rw [← low]
  exact ⟨fun same => by rw [same]; rfl, fun same => UScalar.eq_of_val_eq (by rw [same]; rfl)⟩

theorem traffic_ce (traffic : U8) : decide (traffic &&& 3#u8 = 3#u8) = ceOf traffic := by
  simp only [low_bits_ce, Bool.decide_eq_true]

theorem ceOf_zero : ceOf 0#u8 = false := rfl

end TcpEffect
