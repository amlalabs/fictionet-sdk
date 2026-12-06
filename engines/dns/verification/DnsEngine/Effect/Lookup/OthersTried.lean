import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Lookup.InRound
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::others_tried`, the one place proofs read it

Whether every server of the request other than `server` that is not removed
was tried in this round (`removeServer`'s test for a new round).

`others_tried_eq` states what it does; this file is the only one that unfolds
`lookup.others_tried`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `o` is `j`, is removed, or was tried in this round. -/
def triedOther (p : Pending S A) (j o : Nat) : Bool :=
  decide (o = j) || removedBit p o || inRound p o

/-- Every server of the request other than `j` not removed was tried in this round. -/
def othersTried (p : Pending S A) (j : Nat) : Bool :=
  (List.range (serverCount p.request).val).all (triedOther p j)

private theorem loop_eq (p : Pending S A) (server count other : Usize) :
    lookup.others_tried_loop p.request p.current p.attempts p.attempt_count p.removed p.round p.round_count
      p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining p.tcp p.edns
      p.udp_size p.middle_size_tried p.preferred server count other =
      ok ((List.range' other.val (count.val - other.val)).all (triedOther p server.val)) := by
  unfold lookup.others_tried_loop
  by_cases hc : other < count
  · have hcv : other.val < count.val := hc
    obtain ⟨o1, h1, hv⟩ := loopIndex_next other count hcv
    have ih := loop_eq p server count o1
    rw [hv] at ih
    rw [range_from_cons _ _ hcv, List.all_cons]
    simp only [hc, ↓reduceIte]
    by_cases he : other.val = server.val
    · have he' : other = server := UScalar.eq_of_val_eq he
      have hl : triedOther p server.val other.val = true := by simp [triedOther, he]
      subst he'
      simp [hl, h1, ih]
    · have he' : other ≠ server := fun h => he (by rw [h])
      cases hr : removedBit p other.val
      · cases hi : inRound p other.val
        · have hl : triedOther p server.val other.val = false := by simp [triedOther, he, hr, hi]
          simp [he', removed_eq, in_round_eq, hr, hi, hl]
        · have hl : triedOther p server.val other.val = true := by simp [triedOther, hi]
          simp [he', removed_eq, in_round_eq, hr, hi, hl, h1, ih]
      · have hl : triedOther p server.val other.val = true := by simp [triedOther, hr]
        simp [he', removed_eq, hr, hl, h1, ih]
  · have hcv : count.val ≤ other.val := by scalar_tac
    rw [range_from_nil _ _ hcv]
    simp [hc]
termination_by count.val - other.val
decreasing_by all_goals omega

/-- The effect of `lookup::others_tried`. -/
theorem others_tried_eq (p : Pending S A) (server : Usize) :
    lookup.others_tried p server = ok (othersTried p server.val) := by
  unfold lookup.others_tried othersTried
  rw [server_count_eq, bind_ok, loop_eq]
  simp [List.range_eq_range']

end DnsEffect.Lookup
