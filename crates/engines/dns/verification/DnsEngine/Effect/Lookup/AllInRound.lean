import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.InRound
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::all_in_round`, the one place proofs read it

Whether every eligible server of the request was tried in this round.

`all_in_round_eq` states what it does; this file is the only one that unfolds
`lookup.all_in_round`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Server `s` is not eligible, or was tried in this round. -/
def doneInRound (p : Pending S A) (retry : U32) (s : Nat) : Bool :=
  !eligibleAt p s retry || inRound p s

/-- Every eligible server of the request was tried in this round. -/
def allInRound (p : Pending S A) (retry : U32) : Bool :=
  (List.range (serverCount p.request).val).all (doneInRound p retry)

private theorem loop_eq (p : Pending S A) (retry : U32) (count srv : Usize) :
    lookup.all_in_round_loop p.request p.current p.attempts p.attempt_count p.removed p.round p.round_count
      p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining p.tcp p.edns
      p.udp_size p.middle_size_tried p.preferred retry count srv =
      ok ((List.range' srv.val (count.val - srv.val)).all (doneInRound p retry)) := by
  unfold lookup.all_in_round_loop
  by_cases hc : srv < count
  · have hcv : srv.val < count.val := hc
    obtain ⟨srv1, h1, hv⟩ := loopIndex_next srv count hcv
    have ih := loop_eq p retry count srv1
    rw [hv] at ih
    rw [range_from_cons _ _ hcv, List.all_cons]
    simp only [hc, ↓reduceIte]
    cases he : eligibleAt p srv.val retry
    · have hd : doneInRound p retry srv.val = true := by simp [doneInRound, he]
      simp [eligible_eq, he, hd, h1, ih]
    · cases hi : inRound p srv.val
      · have hd : doneInRound p retry srv.val = false := by simp [doneInRound, he, hi]
        simp [eligible_eq, in_round_eq, he, hi, hd]
      · have hd : doneInRound p retry srv.val = true := by simp [doneInRound, hi]
        simp [eligible_eq, in_round_eq, he, hi, hd, h1, ih]
  · have hcv : count.val ≤ srv.val := by scalar_tac
    rw [range_from_nil _ _ hcv]
    simp [hc]
termination_by count.val - srv.val
decreasing_by all_goals omega

/-- The effect of `lookup::all_in_round`. -/
theorem all_in_round_eq (p : Pending S A) (retry : U32) :
    lookup.all_in_round p retry = ok (allInRound p retry) := by
  unfold lookup.all_in_round allInRound
  rw [server_count_eq, bind_ok, loop_eq]
  simp [List.range_eq_range']

theorem allInRound_iff (p : Pending S A) (retry : U32) :
    allInRound p retry = true ↔
      ∀ s < (serverCount p.request).val, doneInRound p retry s = true := by
  unfold allInRound; simp [List.all_eq_true, List.mem_range]

end DnsEffect.Lookup
