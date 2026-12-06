import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.IsNext
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::first_next`, the one place proofs read it

The first server of the request that may be the next one (`isNextAt`), or
the server count when there is none.

`first_next_effect` states what it does; this file is the only one that unfolds
`lookup.first_next`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- The first next server, or the server count. -/
def firstNext (p : Pending S A) (retry : U32) (allIn : Bool) : Nat :=
  (List.range (serverCount p.request).val).findIdx (isNextAt p · retry allIn)

private theorem loop_spec (p : Pending S A) (retry : U32) (allIn : Bool) (count srv : Usize)
    (h : srv.val ≤ count.val) :
    ∃ r, lookup.first_next_loop p.request p.current p.attempts p.attempt_count p.removed p.round p.round_count
      p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining p.tcp p.edns
      p.udp_size p.middle_size_tried p.preferred retry allIn count srv = ok r ∧
      r.val = srv.val + (List.range' srv.val (count.val - srv.val)).findIdx
        (isNextAt p · retry allIn) := by
  unfold lookup.first_next_loop
  by_cases hc : srv < count
  · have hcv : srv.val < count.val := hc
    obtain ⟨srv1, h1, hv⟩ := loopIndex_next srv count hcv
    obtain ⟨r, hr, hrv⟩ := loop_spec p retry allIn count srv1 (by omega)
    rw [hv] at hrv
    rw [range_from_cons _ _ hcv, List.findIdx_cons]
    simp only [hc, ↓reduceIte]
    rw [is_next_eq]
    cases hn : isNextAt p srv.val retry allIn
    · refine ⟨r, ?_, by simp; omega⟩
      simp only [Bool.false_eq_true, ↓reduceIte, h1, bind_ok, hr]
    · exact ⟨srv, by simp, by simp⟩
  · have hcv : count.val ≤ srv.val := by scalar_tac
    refine ⟨count, by simp [hc], ?_⟩
    rw [range_from_nil _ _ hcv]; simp; omega
termination_by count.val - srv.val
decreasing_by all_goals omega

/-- The effect of `lookup::first_next`. -/
theorem first_next_effect (p : Pending S A) (retry : U32) (allIn : Bool) (r : Usize) :
    lookup.first_next p retry allIn = ok r ↔ r.val = firstNext p retry allIn := by
  apply usize_ok_iff _ r
  unfold lookup.first_next firstNext
  rw [server_count_eq, bind_ok]
  obtain ⟨r, hr, hv⟩ := loop_spec p retry allIn (serverCount p.request) 0#usize (by simp)
  exact ⟨r, hr, by rw [hv]; simp [List.range_eq_range']⟩

theorem firstNext_le (p : Pending S A) (retry : U32) (allIn : Bool) :
    firstNext p retry allIn ≤ (serverCount p.request).val := by
  have := List.findIdx_le_length (p := (isNextAt p · retry allIn))
    (xs := List.range (serverCount p.request).val)
  unfold firstNext; simpa using this

theorem firstNext_isNext (p : Pending S A) (retry : U32) (allIn : Bool)
    (h : firstNext p retry allIn < (serverCount p.request).val) :
    isNextAt p (firstNext p retry allIn) retry allIn = true := by
  have hl : (List.range (serverCount p.request).val).findIdx (isNextAt p · retry allIn) <
      (List.range (serverCount p.request).val).length := by simpa [firstNext] using h
  have := List.findIdx_getElem (w := hl)
  simpa [firstNext] using this

theorem not_isNext_before (p : Pending S A) (retry : U32) (allIn : Bool) (j : Nat)
    (h : j < firstNext p retry allIn) : isNextAt p j retry allIn = false := by
  have hj : j < (serverCount p.request).val := Nat.lt_of_lt_of_le h (firstNext_le p retry allIn)
  have := List.not_of_lt_findIdx (p := (isNextAt p · retry allIn))
    (xs := List.range (serverCount p.request).val) (i := j) (by simpa [firstNext] using h)
  simpa using this

end DnsEffect.Lookup
