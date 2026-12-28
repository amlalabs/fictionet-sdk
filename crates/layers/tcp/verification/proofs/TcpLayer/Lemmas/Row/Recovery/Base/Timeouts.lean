import TcpProtoSpec.Endpoint.RetryClocks

/-! # Only a timer that runs out adds a counted timeout

And the timeouts that are counted take the time of their backoffs. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Message : Type}

/-- An entry that is no timer expiry adds no counted timeout. -/
theorem retransmissionTimeouts_snoc_le (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (y : UInt32) (nt : ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ [e]) y ≤ retransmissionTimeouts a tr y := by
  by_cases hr : ∃ r m, e = .received r m
  · obtain ⟨r, m, rfl⟩ := hr
    rw [retransmissionTimeouts_snoc_received]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · rw [retransmissionTimeouts_snoc_other a tr y e nt (fun r m h => hr ⟨r, m, h⟩)]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

/-- Entries that are no timer expiries add no counted timeout. -/
theorem retransmissionTimeouts_append_le (a : Agreed) (tr es : List (Entry Message)) (y : UInt32)
    (nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ es) y ≤ retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact Nat.le_trans (ih (tr ++ [e]) (fun x hx => nt x (List.mem_cons_of_mem e hx)))
      (retransmissionTimeouts_snoc_le a tr e y (nt e List.mem_cons_self))

/-- The RTO after `n` timeouts from the smallest RTO on (RFC 6298 5.5): each doubles it, up to the cap. -/
def backoff (n : Nat) : Nat := min 60000 (1000 * 2 ^ n)

/-- The time that `n` timeouts take from the smallest RTO on. -/
def backoffs : Nat → Nat
  | 0 => 0
  | n + 1 => backoffs n + backoff n

theorem backoff_mono {m n : Nat} (le : m ≤ n) : backoff m ≤ backoff n :=
  min_le_min le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))

theorem backoffs_mono : Monotone backoffs := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem backoff_succ (n : Nat) : backoff (n + 1) = min 60000 (2 * backoff n) := by
  unfold backoff
  omega

end TcpLayerTopRowRecovery
