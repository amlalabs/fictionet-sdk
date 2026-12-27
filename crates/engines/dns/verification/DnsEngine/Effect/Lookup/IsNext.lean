import FictionetEngineDns
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.InRound

/-! # `lookup::is_next`, the one place proofs read it

RFC 1035 sections 4.2.1 and 7.2 (`NextServer`): server `j` is eligible, and
it is the server that sent TC when there is one, otherwise one not tried in
this round unless every eligible server was (`allIn`).

`is_next_eq` states what it does; this file is the only one that unfolds
`lookup.is_next`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `j` may be the next one to query. -/
def isNextAt (p : Pending S A) (j : Nat) (retry : U32) (allIn : Bool) : Bool :=
  eligibleAt p j retry &&
    match p.preferred with
    | some pr => decide (pr.val = j)
    | none => allIn || !inRound p j

/-- The effect of `lookup::is_next`. -/
theorem is_next_eq (p : Pending S A) (j : Usize) (retry : U32) (allIn : Bool) :
    lookup.is_next p j retry allIn = ok (isNextAt p j.val retry allIn) := by
  unfold lookup.is_next isNextAt
  rw [eligible_eq, bind_ok]
  cases eligibleAt p j.val retry
  · rfl
  · simp only [↓reduceIte, Bool.true_and]
    cases hpr : p.preferred with
    | none =>
      cases allIn
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, in_round_eq, bind_ok]
        cases inRound p j.val <;> rfl
      · rfl
    | some pr =>
      have hcast : (UScalar.cast .Usize pr).val = pr.val := by scalar_tac
      simp only [lift, bind_ok]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; rw [← hcast, h]
      · intro h; exact UScalar.eq_of_val_eq (by rw [hcast, h])

end DnsEffect.Lookup
