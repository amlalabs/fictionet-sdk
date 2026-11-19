import TcpEngineSpec.RetryBelow

/-! # The retry duration with the RTO stopped at the clock's limit

RFC 9293 section 3.8.3. The R1 and R2 settings are checked against
`retryDuration`, the time `n` retransmissions take under RFC 6298's
backoff. Every retransmission waits at least the first RTO
(`rto_le_retryDuration`), so once the RTO is at least `2^64` the duration
of one or more retransmissions is at least `2^64`. Stopping the RTO at
`2^64` therefore never changes the comparison with a bound below `2^64`
(`retryDuration_clip`). The engine holds the RTO in 128 bits, stopped at
`2^64` (`RttRel.rto`), and compares with 64-bit settings.
-/

namespace TcpSpec

/-- RFC 6298 section 5.5: each of `n + 1` retransmissions waits at least
the first RTO. -/
theorem rto_le_retryDuration (r : Rtt) (n : Nat) : r.rto ≤ retryDuration r (n + 1) := by
  simp only [retryDuration]
  split
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  · split
    · have : 1 ≤ 2 ^ (n + 1) - 1 := by
        have := Nat.one_lt_two_pow (n := n + 1) (by omega)
        omega
      exact Nat.le_mul_of_pos_right _ this
    · exact Nat.le_add_right _ _

/-- The comparison of the retry duration with a bound below `2^64` does
not change when the RTO is stopped at `2^64`. -/
theorem retryDuration_clip (r : Rtt) (n x : Nat) (hx : x < 2 ^ 64) :
    retryDuration { r with rto := min (2 ^ 64) r.rto } n < x ↔ retryDuration r n < x := by
  by_cases h : r.rto ≤ 2 ^ 64
  · rw [Nat.min_eq_right h]
  · cases n with
    | zero => simp [retryDuration]
    | succ n =>
      have hlt : 2 ^ 64 < r.rto := Nat.lt_of_not_le h
      have h3 : min (2 ^ 64) r.rto = 2 ^ 64 := Nat.min_eq_left (Nat.le_of_lt hlt)
      rw [h3]
      have h1 : 2 ^ 64 ≤ retryDuration r (n + 1) :=
        Nat.le_trans (Nat.le_of_lt hlt) (rto_le_retryDuration r n)
      have h2 : 2 ^ 64 ≤ retryDuration { r with rto := 2 ^ 64 } (n + 1) :=
        rto_le_retryDuration { r with rto := 2 ^ 64 } n
      constructor
      · intro k; exact absurd (Nat.lt_of_le_of_lt h2 k) (Nat.not_lt.mpr (Nat.le_of_lt hx))
      · intro k; exact absurd (Nat.lt_of_le_of_lt h1 k) (Nat.not_lt.mpr (Nat.le_of_lt hx))

#print axioms rto_le_retryDuration
#print axioms retryDuration_clip

end TcpSpec
