import FictionetEngineDns
import DnsEngine.Effect.Lookup.RoundPlace

/-! # `lookup::in_round`, the one place proofs read it

Whether server `srv` was tried in this round: its place is below the round's
length. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `srv` was tried in this round. -/
def inRound (p : Pending S A) (srv : Nat) : Bool := decide (roundPlace p srv < p.round_count.val)

/-- The effect of `lookup::in_round`. -/
theorem in_round_eq (p : Pending S A) (srv : Usize) :
    lookup.in_round p srv = ok (inRound p srv.val) := by
  unfold lookup.in_round inRound
  obtain ⟨r, hr, hv⟩ := round_place_spec p srv
  rw [hr, bind_ok, ← hv]
  rfl

theorem inRound_iff (p : Pending S A) (srv : Nat) :
    inRound p srv = true ↔ ∃ j < p.round_count.val, roundHit p srv j = true := by
  unfold inRound; rw [decide_eq_true_iff]; exact roundPlace_lt_iff p srv

end DnsEffect.Lookup
