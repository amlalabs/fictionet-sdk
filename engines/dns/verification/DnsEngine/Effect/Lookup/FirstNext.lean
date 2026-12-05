import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.IsNext

/-! # `lookup::first_next`, the one place proofs read it

The first server of the request that may be the next one (`isNextAt`), or
the server count when there is none. `first_next_effect` is the only proof
that reads the loop `lookup.first_next_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_succ (a b : Usize) (h : a.val < b.val) :
    ∃ c : Usize, a + 1#usize = ok c ∧ c.val = a.val + 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simpa using hv⟩

private theorem range_cons (a n : Nat) (h : a < n) :
    List.range' a (n - a) = a :: List.range' (a + 1) (n - (a + 1)) := by
  rw [show n - a = (n - (a + 1)) + 1 by omega]; rfl

private theorem range_nil (a n : Nat) (h : n ≤ a) : List.range' a (n - a) = [] := by
  rw [show n - a = 0 by omega]; rfl

private theorem usize_effect {m : Result Usize} {n : Nat} (h : ∃ r, m = ok r ∧ r.val = n)
    (r : Usize) : m = ok r ↔ r.val = n := by
  obtain ⟨r0, h0, hv⟩ := h
  rw [h0, ok.injEq]
  constructor
  · rintro rfl; exact hv
  · intro hr; exact UScalar.eq_of_val_eq (hv.trans hr.symm)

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
    obtain ⟨srv1, h1, hv⟩ := usize_succ srv count hcv
    obtain ⟨r, hr, hrv⟩ := loop_spec p retry allIn count srv1 (by omega)
    rw [hv] at hrv
    rw [range_cons _ _ hcv, List.findIdx_cons]
    simp only [hc, ↓reduceIte]
    rw [is_next_eq]
    cases hn : isNextAt p srv.val retry allIn
    · refine ⟨r, ?_, by simp; omega⟩
      simp only [Bool.false_eq_true, ↓reduceIte, h1, bind_ok, hr]
    · exact ⟨srv, by simp, by simp⟩
  · have hcv : count.val ≤ srv.val := by scalar_tac
    refine ⟨count, by simp [hc], ?_⟩
    rw [range_nil _ _ hcv]; simp; omega
termination_by count.val - srv.val
decreasing_by all_goals omega

/-- `lookup::first_next` answers `firstNext`. -/
theorem first_next_spec (p : Pending S A) (retry : U32) (allIn : Bool) :
    ∃ r, lookup.first_next p retry allIn = ok r ∧ r.val = firstNext p retry allIn := by
  unfold lookup.first_next firstNext
  rw [server_count_eq, bind_ok]
  obtain ⟨r, hr, hv⟩ := loop_spec p retry allIn (serverCount p.request) 0#usize (by simp)
  exact ⟨r, hr, by rw [hv]; simp [List.range_eq_range']⟩

/-- The effect of `lookup::first_next`. -/
theorem first_next_effect (p : Pending S A) (retry : U32) (allIn : Bool) (r : Usize) :
    lookup.first_next p retry allIn = ok r ↔ r.val = firstNext p retry allIn :=
  usize_effect (first_next_spec p retry allIn) r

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
