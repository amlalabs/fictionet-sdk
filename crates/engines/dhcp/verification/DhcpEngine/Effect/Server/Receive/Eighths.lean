import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::eighths`, the one place proofs read it

`eighths d`: duration `d` in eighths of a second, `none` for infinity. The
product never overflows: a `u32` of seconds times eight fits a `u64`.

Form: straight-line. `eighths_eq` is its equation lemma, with the answer
`inEighths d`; `inEighths_map` gives its value, `eighthsOf d`. It is the
only proof that unfolds `receive::eighths`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- A duration in eighths of a second, `none` for infinity. -/
def eighthsOf : Duration → Option Nat
  | .Seconds n => some (8 * n.val)
  | .Infinity => none

/-- `n` seconds in eighths, as a `u64`. -/
def eighthsWord (n : U32) : U64 := ⟨BitVec.ofNat 64 (8 * n.val)⟩

/-- What `eighths` answers. -/
def inEighths : Duration → Option U64
  | .Seconds n => some (eighthsWord n)
  | .Infinity => none

theorem inEighths_infinity : inEighths .Infinity = none := rfl

theorem eighthsWord_val (n : U32) : (eighthsWord n).val = 8 * n.val := by
  have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
  show (BitVec.ofNat 64 (8 * n.val)).toNat = 8 * n.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem inEighths_map (d : Duration) : (inEighths d).map UScalar.val = eighthsOf d := by
  cases d with
  | Infinity => rfl
  | Seconds n => simp only [inEighths, eighthsOf, Option.map_some, eighthsWord_val]

/-- The effect lemma of `receive::eighths`. -/
theorem eighths_eq (d : Duration) : server.receive.eighths d = ok (inEighths d) := by
  unfold server.receive.eighths
  cases d with
  | Infinity => rfl
  | Seconds n =>
    have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
    simp only [lift, bind_ok]
    obtain ⟨e, he, hev⟩ := DhcpServerEffect.ok_of_spec
      (U64.mul_spec (x := 8#u64) (y := UScalar.cast .U64 n)
        (by simp only [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac))
    rw [he, bind_ok]
    have hval : e = eighthsWord n := by
      apply UScalar.eq_of_val_eq
      rw [hev, eighthsWord_val]
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      have : n.val % 2 ^ 64 = n.val := Nat.mod_eq_of_lt (by omega)
      rw [this]; rfl
    rw [hval]
    all_goals rfl

end DhcpServerRecv
