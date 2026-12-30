import Aeneas

/-! # What Rust can hold, Rust can count past -/

open Aeneas.Std

/-- `isize::MAX` octets, the most a slice has, leave a `usize` room for more than any message has. -/
theorem Library.room_after_isize {octets : Nat} (inRust : (octets : Int) ≤ Isize.max) : octets + 65600 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [Usize.max, Usize.numBits, Isize.max, Isize.numBits, UScalarTy.numBits, IScalarTy.numBits, bits] at inRust ⊢ <;> omega
