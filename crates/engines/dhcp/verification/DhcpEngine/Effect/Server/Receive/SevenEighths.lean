import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::seven_eighths`, the one place proofs read it

`seven_eighths n`: seven eighths of `n`, rounded down, computed in `u64` so
the product never overflows.

Form: straight-line. `seven_eighths_eq` is its equation lemma, with the
answer `sevenEighthsWord n`, whose value is `7 * n / 8`
(`sevenEighthsWord_val`). It is the only proof that unfolds
`receive::seven_eighths`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- Seven eighths of `n`, as a `u32`. -/
def sevenEighthsWord (n : U32) : U32 := ⟨BitVec.ofNat 32 (7 * n.val / 8)⟩

theorem sevenEighthsWord_val (n : U32) : (sevenEighthsWord n).val = 7 * n.val / 8 := by
  have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
  show (BitVec.ofNat 32 (7 * n.val / 8)).toNat = 7 * n.val / 8
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The effect lemma of `receive::seven_eighths`. -/
theorem seven_eighths_eq (n : U32) :
    server.receive.seven_eighths n = ok (sevenEighthsWord n) := by
  unfold server.receive.seven_eighths
  have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast .U64 n : U64).val = n.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [lift, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := DhcpServerEffect.ok_of_spec
    (U64.mul_spec (x := 7#u64) (y := UScalar.cast .U64 n) (by rw [hc]; scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := DhcpServerEffect.ok_of_spec (U64.div_spec i1 (y := 8#u64) (by simp))
  rw [hi2, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [sevenEighthsWord_val, UScalar.cast_val_eq, hi2v, hi1v, hc]
  simp only [UScalarTy.numBits]
  have : 7 * n.val / 8 < 2 ^ 32 := by omega
  change 7 * n.val / 8 % 2 ^ 32 = 7 * n.val / 8
  exact Nat.mod_eq_of_lt this

end DhcpServerRecv
