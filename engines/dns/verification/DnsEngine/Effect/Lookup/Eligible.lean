import FictionetEngineDns
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Lookup.Sends

/-! # `lookup::eligible`, the one place proofs read it

RFC 1035 section 7.1 (`eligibleServers`): server `j` is not removed and was
sent to fewer than `retry` times on the lookup's current transport.

`eligible_eq` states what it does; this file is the only one that unfolds
`lookup.eligible`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `j` is not removed and has sends left on the current transport. -/
def eligibleAt (p : Pending S A) (j : Nat) (retry : U32) : Bool :=
  !removedBit p j && decide (sendsAt p j p.tcp < retry)

/-- The effect of `lookup::eligible`. -/
theorem eligible_eq (p : Pending S A) (j : Usize) (retry : U32) :
    lookup.eligible p j retry = ok (eligibleAt p j.val retry) := by
  unfold lookup.eligible eligibleAt
  rw [removed_eq, bind_ok]
  cases removedBit p j.val
  · simp only [Bool.false_eq_true, ↓reduceIte, sends_eq, bind_ok, Bool.not_false, Bool.true_and]
  · rfl

end DnsEffect.Lookup
