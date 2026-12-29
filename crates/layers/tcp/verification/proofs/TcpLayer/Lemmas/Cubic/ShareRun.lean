import Library

/-! # A share of a `U64`, rounded down, without a wider product

`num * (x / den) + num * (x % den) / den` is `x * num / den`, and no step of it overflows. CUBIC takes
7/10 and 17/20 this way (RFC 9438 sections 4.6 and 4.7). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace CubicShare

/-- The whole parts and the rest, multiplied apart, give the share. -/
theorem parts (x num den : Nat) (positive : 0 < den) :
    num * (x / den) + num * (x % den) / den = x * num / den := by
  conv_rhs => rw [← Nat.div_add_mod x den, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div positive, Nat.mul_comm (x / den),
    Nat.mul_comm (x % den)]

/-- The run gives `y`, the share, for every `x`. -/
theorem run {x num den y : U64} (positive : 0 < den.val) (le : num.val ≤ den.val) (small : num.val * den.val ≤ UScalar.max .U64)
    (share : y.val = x.val * num.val / den.val) :
    (do
      let whole ← x / den
      let fromWhole ← num * whole
      let rest ← x % den
      let scaledRest ← num * rest
      let fromRest ← scaledRest / den
      fromWhole + fromRest) = ok y := by
  have sum := parts x.val num.val den.val positive
  have most : x.val * num.val / den.val ≤ x.val := Nat.div_le_of_le_mul (Nat.mul_comm den.val _ ▸ Nat.mul_le_mul_left _ le)
  have top : x.val ≤ UScalar.max .U64 := by scalar_tac
  obtain ⟨whole, wholeRun, wholeVal⟩ := UScalar.div_spec x (y := den) positive.ne'
  obtain ⟨fromWhole, fromWholeRun, fromWholeVal⟩ := Library.ok_of_spec (UScalar.mul_spec (x := num) (y := whole)
    (wholeVal ▸ (Nat.le_add_right _ _).trans ((sum.trans_le most).trans top)))
  obtain ⟨rest, restRun, restVal⟩ := Library.ok_of_spec (UScalar.rem_spec x (y := den) positive.ne')
  obtain ⟨scaledRest, scaledRestRun, scaledRestVal⟩ := Library.ok_of_spec (UScalar.mul_spec (x := num) (y := rest)
    ((Nat.mul_le_mul_left _ (restVal ▸ (Nat.mod_lt _ positive).le)).trans small))
  obtain ⟨fromRest, fromRestRun, fromRestVal⟩ := UScalar.div_spec scaledRest (y := den) positive.ne'
  rw [wholeRun, bind_ok, fromWholeRun, bind_ok, restRun, bind_ok, scaledRestRun, bind_ok, fromRestRun, bind_ok, Library.add_iff,
    share, ← sum, fromWholeVal, wholeVal, fromRestVal, scaledRestVal, restVal]

/-- `run`, with the steps that follow it. -/
theorem run_then {β : Type} {x num den y : U64} (next : U64 → Result β) (positive : 0 < den.val) (le : num.val ≤ den.val)
    (small : num.val * den.val ≤ UScalar.max .U64) (share : y.val = x.val * num.val / den.val) :
    (do
      let whole ← x / den
      let fromWhole ← num * whole
      let rest ← x % den
      let scaledRest ← num * rest
      let fromRest ← scaledRest / den
      let sum ← fromWhole + fromRest
      next sum) = next y := by
  simpa only [Std.bind_assoc, Std.bind_ok] using congrArg (Std.bind · next) (run positive le small share)

end CubicShare
