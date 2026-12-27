import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Removed
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::others_live`, the one place proofs read it

Whether a server of the request other than `server` is not removed.

`others_live_eq` states what it does; this file is the only one that unfolds
`lookup.others_live`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `o` is another server than `j` and is not removed. -/
def liveOther (p : Pending S A) (j o : Nat) : Bool := decide (o ≠ j) && !removedBit p o

/-- A server of the request other than `j` is not removed. -/
def othersLive (p : Pending S A) (j : Nat) : Bool :=
  (List.range (serverCount p.request).val).any (liveOther p j)

private theorem loop_eq (p : Pending S A) (server count other : Usize) :
    lookup.others_live_loop p.request p.current p.attempts p.attempt_count p.removed p.round p.round_count
      p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining p.tcp p.edns
      p.udp_size p.middle_size_tried p.preferred server count other =
      ok ((List.range' other.val (count.val - other.val)).any (liveOther p server.val)) := by
  unfold lookup.others_live_loop
  by_cases hc : other < count
  · have hcv : other.val < count.val := hc
    obtain ⟨o1, h1, hv⟩ := loopIndex_next other count hcv
    have ih := loop_eq p server count o1
    rw [hv] at ih
    rw [range_from_cons _ _ hcv, List.any_cons]
    simp only [hc, ↓reduceIte]
    by_cases he : other.val = server.val
    · have he' : other = server := UScalar.eq_of_val_eq he
      have hl : liveOther p server.val other.val = false := by simp [liveOther, he]
      subst he'
      simp [hl, h1, ih]
    · have he' : other ≠ server := fun h => he (by rw [h])
      cases hr : removedBit p other.val
      · have hl : liveOther p server.val other.val = true := by simp [liveOther, he, hr]
        simp [he', removed_eq, hr, hl]
      · have hl : liveOther p server.val other.val = false := by simp [liveOther, hr]
        simp [he', removed_eq, hr, hl, h1, ih]
  · have hcv : count.val ≤ other.val := by scalar_tac
    rw [range_from_nil _ _ hcv]
    simp [hc]
termination_by count.val - other.val
decreasing_by all_goals omega

/-- The effect of `lookup::others_live`. -/
theorem others_live_eq (p : Pending S A) (server : Usize) :
    lookup.others_live p server = ok (othersLive p server.val) := by
  unfold lookup.others_live othersLive
  rw [server_count_eq, bind_ok, loop_eq]
  simp [List.range_eq_range']

end DnsEffect.Lookup
