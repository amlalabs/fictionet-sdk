import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::rank`, the one place proofs read it

`rank a b c1 c2`: how good it is to carry timer `a` (when `c1`) and timer
`b` (when `c2`): 100 for each carried value a rule selected that the client
asked for, 10 for each other selected value carried, and 1 for each timer
carried. The sum is at most 202, so it never overflows.

Form: straight-line. `rank_eq` is its equation lemma, with the answer
`rankWord a b c1 c2`, whose value is `rankN a b c1 c2` (`rankWord_val`). It
is the only proof that unfolds `receive::rank`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- The rank of carrying `c1` of `a` and `c2` of `b`. -/
def rankN (a b : server.select.Timer) (c1 c2 : Bool) : Nat :=
  (if (c1 && a.selected) = true then (if a.requested = true then 100 else 10) else 0) +
    (if (c2 && b.selected) = true then (if b.requested = true then 100 else 10) else 0) +
    (if c1 = true then 1 else 0) + (if c2 = true then 1 else 0)

/-- `rank` as a `u32`. -/
def rankWord (a b : server.select.Timer) (c1 c2 : Bool) : U32 :=
  ⟨BitVec.ofNat 32 (rankN a b c1 c2)⟩

theorem part_le (c s q : Bool) :
    (if (c && s) = true then (if q = true then 100 else 10) else 0) ≤ 100 := by
  split
  · split <;> omega
  · omega

theorem inc_le (c : Bool) : (if c = true then 1 else 0) ≤ 1 := by
  split <;> omega

theorem rankN_le (a b : server.select.Timer) (c1 c2 : Bool) : rankN a b c1 c2 ≤ 202 := by
  have := part_le c1 a.selected a.requested
  have := part_le c2 b.selected b.requested
  have := inc_le c1
  have := inc_le c2
  unfold rankN
  omega

theorem rankWord_val (a b : server.select.Timer) (c1 c2 : Bool) :
    (rankWord a b c1 c2).val = rankN a b c1 c2 := by
  have := rankN_le a b c1 c2
  show (BitVec.ofNat 32 (rankN a b c1 c2)).toNat = rankN a b c1 c2
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem add_ok (x y : U32) (h : x.val + y.val ≤ 4294967295) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  DhcpServerEffect.ok_of_spec (U32.add_spec (x := x) (y := y) (by scalar_tac))

private theorem part_spec (c s q : Bool) (r0 : U32) (hr0 : r0.val ≤ 200) :
    ∃ r, (if (c && s) = true then (do
        let i ← if q = true then ok 100#u32 else ok 10#u32
        r0 + i) else ok r0) = ok r ∧
      r.val = r0.val + (if (c && s) = true then (if q = true then 100 else 10) else 0) := by
  by_cases hc : (c && s) = true
  · simp only [hc, ↓reduceIte]
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      obtain ⟨z, hz, hzv⟩ := add_ok r0 10#u32 (by simp; omega)
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    · simp only [↓reduceIte, bind_ok]
      obtain ⟨z, hz, hzv⟩ := add_ok r0 100#u32 (by simp; omega)
      exact ⟨z, hz, by rw [hzv]; rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r0, rfl, by simp⟩

private theorem inc_spec (c : Bool) (r0 : U32) (hr0 : r0.val ≤ 300) :
    ∃ r, (if c = true then r0 + 1#u32 else ok r0) = ok r ∧
      r.val = r0.val + (if c = true then 1 else 0) := by
  cases c
  · exact ⟨r0, rfl, by simp⟩
  · simp only [↓reduceIte]
    obtain ⟨z, hz, hzv⟩ := add_ok r0 1#u32 (by simp; omega)
    exact ⟨z, hz, by rw [hzv]; rfl⟩

/-- The effect lemma of `receive::rank`. -/
theorem rank_eq (a b : server.select.Timer) (c1 c2 : Bool) :
    server.receive.rank a b c1 c2 = ok (rankWord a b c1 c2) := by
  unfold server.receive.rank
  have h0 : (0#u32 : U32).val = 0 := rfl
  obtain ⟨r, hr, hrv⟩ := part_spec c1 a.selected a.requested 0#u32 (by rw [h0]; omega)
  rw [h0] at hrv
  rw [hr, bind_ok]
  have h1 := part_le c1 a.selected a.requested
  obtain ⟨r1, hr1, hr1v⟩ := part_spec c2 b.selected b.requested r (by omega)
  rw [hr1, bind_ok]
  have h2 := part_le c2 b.selected b.requested
  obtain ⟨r2, hr2, hr2v⟩ := inc_spec c1 r1 (by omega)
  rw [hr2, bind_ok]
  have h3 := inc_le c1
  obtain ⟨r3, hr3, hr3v⟩ := inc_spec c2 r2 (by omega)
  rw [hr3]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [rankWord_val, hr3v, hr2v, hr1v, hrv]
  simp only [rankN, Nat.zero_add]

end DhcpServerRecv
