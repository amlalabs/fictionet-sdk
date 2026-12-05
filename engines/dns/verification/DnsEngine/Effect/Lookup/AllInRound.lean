import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.InRound

/-! # `lookup::all_in_round`, the one place proofs read it

Whether every eligible server of the request was tried in this round.
`all_in_round_eq` is the only proof that reads the loop
`lookup.all_in_round_loop`. -/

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
    obtain ⟨srv1, h1, hv⟩ := usize_succ srv count hcv
    have ih := loop_eq p retry count srv1
    rw [hv] at ih
    rw [range_cons _ _ hcv, List.all_cons]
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
    rw [range_nil _ _ hcv]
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
