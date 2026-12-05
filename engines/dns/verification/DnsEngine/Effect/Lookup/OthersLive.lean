import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Removed

/-! # `lookup::others_live`, the one place proofs read it

Whether a server of the request other than `server` is not removed.
`others_live_eq` is the only proof that reads the loop
`lookup.others_live_loop`. -/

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
    obtain ⟨o1, h1, hv⟩ := usize_succ other count hcv
    have ih := loop_eq p server count o1
    rw [hv] at ih
    rw [range_cons _ _ hcv, List.any_cons]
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
    rw [range_nil _ _ hcv]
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
