import FictionetEngineDns
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::round_place`, the one place proofs read it

The position of server `srv` in the lookup's round (`roundPlace`): the first
position below `round_count` (and inside the table) naming it, or
`round_count` when none does. `round_place_effect` states it; this file is
the only one that unfolds `lookup.round_place`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- Whether position `j` of the round is inside the table and names server `srv`. -/
def roundHit (p : Pending S A) (srv : Nat) (j : Nat) : Bool :=
  decide (j < S.val ∧ (p.round.val.getD j 0#u8).val = srv)

/-- The position of server `srv` in the round, or the round's length. -/
def roundPlace (p : Pending S A) (srv : Nat) : Nat :=
  (List.range p.round_count.val).findIdx (roundHit p srv)

private theorem loop_spec (p : Pending S A) (srv at_ : Usize) (h : at_.val ≤ p.round_count.val) :
    ∃ r, lookup.round_place_loop p srv at_ = ok r ∧
      r.val = at_.val + (List.range' at_.val (p.round_count.val - at_.val)).findIdx
        (roundHit p srv.val) := by
  unfold lookup.round_place_loop
  by_cases hc : at_ < p.round_count
  · have hcv : at_.val < p.round_count.val := hc
    obtain ⟨at1, hat1, hv⟩ := loopIndex_next at_ p.round_count hcv
    obtain ⟨r, hr1, hrv⟩ := loop_spec p srv at1 (by omega)
    rw [hv] at hrv
    rw [range_from_cons _ _ hcv, List.findIdx_cons]
    by_cases hs : at_ < S
    · have hsv : at_.val < S.val := hs
      have hl : at_.val < p.round.val.length := by rw [p.round.property]; exact hsv
      have hidx : Array.index_usize p.round at_ = ok (p.round.val[at_.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      have hcast : (UScalar.cast .Usize (p.round.val[at_.val]'hl)).val =
          (p.round.val[at_.val]'hl).val := by scalar_tac
      have hget : p.round.val.getD at_.val 0#u8 = p.round.val[at_.val]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      by_cases heq : UScalar.cast .Usize (p.round.val[at_.val]'hl) = srv
      · have hhit : roundHit p srv.val at_.val = true := by
          unfold roundHit; rw [hget, ← hcast, heq]; simp [hsv]
        refine ⟨at_, ?_, by simp [hhit]⟩
        simp [hc, hs, hidx, lift, heq]
      · have hmiss : roundHit p srv.val at_.val = false := by
          unfold roundHit; rw [hget]
          simp only [decide_eq_false_iff_not, not_and]
          intro _ hv2; exact heq (UScalar.eq_of_val_eq (by rw [hcast, hv2]))
        refine ⟨r, ?_, by simp [hmiss]; omega⟩
        simp [hc, hs, hidx, lift, heq, hat1, hr1]
    · have hmiss : roundHit p srv.val at_.val = false := by
        unfold roundHit; simp only [decide_eq_false_iff_not, not_and]
        intro h1; exact absurd h1 hs
      refine ⟨r, ?_, by simp [hmiss]; omega⟩
      simp [hc, hs, hat1, hr1]
  · have hcv : p.round_count.val ≤ at_.val := by scalar_tac
    refine ⟨p.round_count, by simp [hc], ?_⟩
    rw [range_from_nil _ _ hcv]; simp; omega
termination_by p.round_count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `lookup::round_place`. -/
theorem round_place_effect (p : Pending S A) (srv r : Usize) :
    lookup.round_place p srv = ok r ↔ r.val = roundPlace p srv.val := by
  apply usize_ok_iff _ r
  obtain ⟨r, hr, hv⟩ := loop_spec p srv 0#usize (by simp)
  refine ⟨r, hr, ?_⟩
  rw [hv]; unfold roundPlace; simp [List.range_eq_range']

theorem roundPlace_le (p : Pending S A) (srv : Nat) : roundPlace p srv ≤ p.round_count.val := by
  have := List.findIdx_le_length (p := roundHit p srv) (xs := List.range p.round_count.val)
  unfold roundPlace; simpa using this

theorem roundPlace_lt_iff (p : Pending S A) (srv : Nat) :
    roundPlace p srv < p.round_count.val ↔ ∃ j < p.round_count.val, roundHit p srv j = true := by
  unfold roundPlace
  have := @List.findIdx_lt_length _ (roundHit p srv) (List.range p.round_count.val)
  simp only [List.length_range, List.mem_range] at this
  exact this

theorem roundHit_place (p : Pending S A) (srv : Nat) (h : roundPlace p srv < p.round_count.val) :
    roundHit p srv (roundPlace p srv) = true := by
  have hl : (List.range p.round_count.val).findIdx (roundHit p srv) <
      (List.range p.round_count.val).length := by simpa [roundPlace] using h
  have := List.findIdx_getElem (w := hl)
  simpa [roundPlace] using this

theorem roundHit_before (p : Pending S A) (srv j : Nat) (h : j < roundPlace p srv) :
    roundHit p srv j = false := by
  have hj : j < p.round_count.val := Nat.lt_of_lt_of_le h (roundPlace_le p srv)
  have := List.not_of_lt_findIdx (p := roundHit p srv) (xs := List.range p.round_count.val)
    (i := j) (by simpa [roundPlace] using h)
  simpa using this

end DnsEffect.Lookup
