import FictionetLayerTcp
import Library

/-! # `Congestion::lowered_after_syn`, the one place proofs read it

`lowered_after_syn` lowers SMSS to `mss` and scales cwnd by the same factor,
`cwnd * mss / SMSS` rounded down (formed in 128 bits, so the product does not
overflow), so the window keeps its number of segments. With SMSS not zero it
always answers that.

`lowered_after_syn_eq` states the call. It is the only proof that unfolds
`congestion.Congestion.lowered_after_syn`. `afterSynCwnd_val` reads the new
window as a number while `mss` is at most SMSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The scaled window: `cwnd * mss / SMSS` rounded down, in 64 bits. -/
def afterSynCwnd (c : congestion.Congestion) (mss : U64) : U64 :=
  UScalar.cast .U64 (⟨BitVec.ofNat _ (c.cwnd.val * mss.val / c.mss.val)⟩ : U128)

/-- The congestion state `lowered_after_syn` answers. -/
def loweredAfterSyn (c : congestion.Congestion) (mss : U64) : congestion.Congestion :=
  { c with cwnd := afterSynCwnd c mss, mss }

private theorem below64 (x : U64) : x.val < 2 ^ 64 := x.hBounds

private theorem cast128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (below64 x) (Nat.pow_le_pow_right (by decide) (by decide)))

/-- The scaled window is at most cwnd while `mss` is at most SMSS. -/
private theorem scaled_le (c : congestion.Congestion) (mss : U64) (le : mss.val ≤ c.mss.val) :
    c.cwnd.val * mss.val / c.mss.val ≤ c.cwnd.val := by
  rcases Nat.eq_zero_or_pos c.mss.val with zero | pos
  · rw [zero, Nat.div_zero]; exact Nat.zero_le _
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm c.mss.val]
    exact Nat.mul_le_mul_left _ le

/-- The product, as the body forms it in 128 bits. -/
private theorem product_fits (a b : U64) : a.val * b.val ≤ U128.max := by
  have ha : a.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt (below64 a)
  have hb : b.val ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt (below64 b)
  exact (Nat.mul_le_mul ha hb).trans (by rw [U128.max_eq]; decide)

/-- `lowered_after_syn`, stated once: with SMSS not zero it answers
`loweredAfterSyn`. -/
theorem lowered_after_syn_eq (c : congestion.Congestion) (mss : U64) (positive : c.mss.val ≠ 0) :
    congestion.Congestion.lowered_after_syn c mss = ok (loweredAfterSyn c mss) := by
  unfold congestion.Congestion.lowered_after_syn
  simp only [lift, bind_ok]
  obtain ⟨product, productRun, productVal⟩ := Library.ok_of_spec (U128.mul_spec
    (x := UScalar.cast .U128 c.cwnd) (y := UScalar.cast .U128 mss)
    (by rw [cast128_val, cast128_val]; exact product_fits c.cwnd mss))
  obtain ⟨quotient, quotientRun, quotientVal⟩ := UScalar.div_spec product
    (y := UScalar.cast .U128 c.mss) (by rw [cast128_val]; exact positive)
  rw [productRun, bind_ok, quotientRun, bind_ok]
  have same : quotient = (⟨BitVec.ofNat _ (c.cwnd.val * mss.val / c.mss.val)⟩ : U128) := by
    apply UScalar.eq_of_val_eq
    rw [quotientVal, productVal, cast128_val, cast128_val, cast128_val]
    change _ = (BitVec.ofNat 128 _).toNat
    rw [BitVec.toNat_ofNat]
    refine (Nat.mod_eq_of_lt ?_).symm
    have fits := product_fits c.cwnd mss
    rw [U128.max_eq] at fits
    have := Nat.div_le_self (c.cwnd.val * mss.val) c.mss.val
    omega
  rw [same]
  rfl

/-- The scaled window as a number: `cwnd * mss / SMSS` while `mss` is at most
SMSS (then it is at most cwnd, so nothing is cut off). -/
theorem afterSynCwnd_val (c : congestion.Congestion) (mss : U64) (le : mss.val ≤ c.mss.val) :
    (afterSynCwnd c mss).val = c.cwnd.val * mss.val / c.mss.val := by
  have small : c.cwnd.val * mss.val / c.mss.val < 2 ^ 64 :=
    lt_of_le_of_lt (scaled_le c mss le) (below64 c.cwnd)
  have inner : (⟨BitVec.ofNat _ (c.cwnd.val * mss.val / c.mss.val)⟩ : U128).val =
      c.cwnd.val * mss.val / c.mss.val := by
    change (BitVec.ofNat 128 _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by decide)))
  unfold afterSynCwnd
  rw [UScalar.cast_val_eq, inner]
  exact Nat.mod_eq_of_lt small

end TcpEffect
