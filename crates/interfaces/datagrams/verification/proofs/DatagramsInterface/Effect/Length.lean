import FictionetInterfaceDatagrams.Groups.length

/-! # `length`, the one place proofs read it

`length_val` states its answer: a `usize` length as a `u32`, `u32::MAX` when
it is larger. It is the only proof that unfolds
`fictionet_interface_datagrams.length`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DatagramsEffect

/-- `length n` answers `n`, or `u32::MAX` when `n` is larger. -/
theorem length_val (n : Usize) :
    ∃ l, fictionet_interface_datagrams.length n = ok l ∧ l.val = min n.val 4294967295 := by
  have hu32 : core.num.U32.MAX.val = 4294967295 := by
    have h1 : core.num.U32.MAX.val = U32.max := by simp [U32.max, U32.numBits]; rfl
    rw [h1, U32.max_eq]
  have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq, hu32]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  unfold fictionet_interface_datagrams.length
  simp only [lift, bind_ok]
  split_ifs with hgt
  · refine ⟨core.num.U32.MAX, rfl, ?_⟩
    have : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < n.val := hgt
    omega
  · refine ⟨UScalar.cast .U32 n, rfl, ?_⟩
    have : ¬ (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < n.val := hgt
    have hlt : n.val < 2 ^ UScalarTy.U32.numBits := by
      have : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by simp [UScalarTy.numBits]
      omega
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]
    omega

end DatagramsEffect
