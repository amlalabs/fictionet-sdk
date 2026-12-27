import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::lease_half`, the one place proofs read it

`lease_half lease c2`: the T1 the server falls back to when it picks T1
itself: half the lease, or, when the reply also carries a T2 the server
does not pick, half of one second less than the lease; infinity for an
infinite lease.

Form: straight-line. `lease_half_eq` is its equation lemma, with the answer
`leaseHalfOf lease c2`. It is the only proof that unfolds
`receive::lease_half`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- Half of `x`, as a `u32`. -/
def halfWord (x : Nat) : U32 := ⟨BitVec.ofNat 32 (x / 2)⟩

/-- What `lease_half` answers. -/
def leaseHalfOf : Duration → Bool → Duration
  | .Seconds n, true => .Seconds (halfWord (n.val - 1))
  | .Seconds n, false => .Seconds (halfWord n.val)
  | .Infinity, _ => .Infinity

theorem halfWord_val (x : Nat) (h : x < 2 ^ 32) : (halfWord x).val = x / 2 := by
  show (BitVec.ofNat 32 (x / 2)).toNat = x / 2
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- `y / 2`. -/
theorem div_two_eq (y : U32) : y / 2#u32 = ok (halfWord y.val) := by
  have hy : y.val < 2 ^ 32 := by have := y.hmax; simpa [UScalarTy.numBits] using this
  obtain ⟨z, hz, hzv⟩ := DhcpServerEffect.ok_of_spec (U32.div_spec y (y := 2#u32) (by simp))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv, halfWord_val _ hy]
  rfl

theorem sat_sub_one (n : U32) : (core.num.U32.saturating_sub n 1#u32).val = n.val - 1 := by
  have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
  show (BitVec.ofNat 32 (max 0 (n.val - (1#u32 : U32).val))).toNat = n.val - 1
  rw [BitVec.toNat_ofNat]
  have h1 : (1#u32 : U32).val = 1 := rfl
  rw [h1, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The effect lemma of `receive::lease_half`. -/
theorem lease_half_eq (lease : Duration) (c2 : Bool) :
    server.receive.lease_half lease c2 = ok (leaseHalfOf lease c2) := by
  unfold server.receive.lease_half
  cases lease with
  | Infinity => rfl
  | Seconds n =>
    cases c2 with
    | true =>
      simp only [↓reduceIte, lift, bind_ok]
      rw [div_two_eq, bind_ok, sat_sub_one]
      all_goals rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [div_two_eq, bind_ok]
      all_goals rfl

end DhcpServerRecv
