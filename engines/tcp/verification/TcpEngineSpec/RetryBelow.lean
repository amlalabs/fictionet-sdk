import TcpEngineSpec

/-!
# The retry-duration comparison, as the engine makes it

RFC 9293 section 3.8.3 (RFC 1122 section 4.2.3.5): R2 must exceed the time
R1 retransmissions take. The spec states the check as
`retryDuration t.rtt r1 < x` (`setThresholds`, `setSynTimeout`,
`ValidConfig`). The engine never builds that sum: `control::retry_below`
(`engines/tcp/src/control.rs`) adds one backed-off RTO at a time and stops
as soon as the partial sum reaches the bound, or answers at once when the
backoff stops growing.

`retryBelow` is that comparison in the spec's terms. `retryBelow_eq` proves
it is the spec's `decide (retryDuration r n < x)` for every input, so using
it in the three places changes no meaning. `retryBelowWork_le` bounds its
work by the compared bound, not by the retry count: with no ceiling at most
`log2 (x / 1000) + 3` calls (every RTO from the second on is at least 1000
and doubles), with a ceiling at most `retryDurationWork_le`'s bound.

This answers Fable's round-10 finding 3 (`retryDurationWork` counts building
`2 ^ (n + 1)` as one unit, which says nothing about the Rust loop). Putting
`retryBelow` into `setThresholds`, `setSynTimeout` and `ValidConfig`, and
`retryBelowWork` into the work model's `retrySteps`, edits the frozen
`TcpEngineSpec.lean`: that is a request to the coordinator (HANDOFF.md).
-/

namespace TcpSpec

set_option autoImplicit false

local macro "tomega" : tactic => `(tactic| ((try simp only [Tick] at *) <;> omega))

/-- The comparison `control::retry_below` makes: whether `sum` plus the
`n` successive backed-off RTOs from `r` is below `x`. It stops once the
partial sum reaches `x`, and counts equal terms at once when the backoff
no longer changes the RTO. -/
def retryBelowFrom (r : Rtt) (sum x : Nat) : Nat → Bool
  | 0 => decide (sum < x)
  | n + 1 =>
    if x ≤ sum + r.rto then false
    else if boundRto r (2 * r.rto) = r.rto then decide (sum + (n + 1) * r.rto < x)
    else retryBelowFrom { r with rto := boundRto r (2 * r.rto) } (sum + r.rto) x n

/-- RFC 9293 section 3.8.3: whether `n` retransmissions under `r` take less
than `x` milliseconds. -/
def retryBelow (r : Rtt) (n x : Nat) : Bool := retryBelowFrom r 0 x n

/-- The calls `retryBelowFrom` makes, one unit each. -/
def retryBelowWork (r : Rtt) (sum x : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if x ≤ sum + r.rto then 1
    else if boundRto r (2 * r.rto) = r.rto then 1
    else 1 + retryBelowWork { r with rto := boundRto r (2 * r.rto) } (sum + r.rto) x n

theorem retryDuration_succ (r : Rtt) (n : Nat) :
    retryDuration r (n + 1) = r.rto + retryDuration { r with rto := boundRto r (2 * r.rto) } n := by
  rw [retryDuration_eq_old, retryDuration_eq_old]
  rfl

theorem retryDuration_fixed (r : Rtt) (fixed : boundRto r (2 * r.rto) = r.rto) (n : Nat) :
    retryDuration r n = n * r.rto := by
  induction n with
  | zero => simp [retryDuration]
  | succ n ih =>
    have e : ({ r with rto := boundRto r (2 * r.rto) } : Rtt) = r := by rw [fixed]
    rw [retryDuration_succ, e, ih, Nat.succ_mul, Nat.add_comm]

theorem retryBelowFrom_eq (n : Nat) : ∀ (r : Rtt) (sum x : Nat),
    retryBelowFrom r sum x n = decide (sum + retryDuration r n < x) := by
  induction n with
  | zero => intro r sum x; simp [retryBelowFrom, retryDuration]
  | succ n ih =>
    intro r sum x
    unfold retryBelowFrom
    rw [retryDuration_succ]
    split
    · rename_i over
      simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.not_lt]
      tomega
    · split
      · rename_i _ fixed
        have e : ({ r with rto := boundRto r (2 * r.rto) } : Rtt) = r := by rw [fixed]
        rw [e, retryDuration_fixed r fixed]
        congr 1
        simp only [Nat.succ_mul]
        apply propext
        tomega
      · rw [ih]
        congr 1
        apply propext
        tomega

/-- The engine's comparison is the spec's. -/
theorem retryBelow_eq (r : Rtt) (n x : Nat) : retryBelow r n x = decide (retryDuration r n < x) := by
  unfold retryBelow
  rw [retryBelowFrom_eq]
  simp

/-- With no ceiling, from an RTO of at least 1000: if the bound is within
`2 ^ j` RTOs of the sum, at most `j + 1` calls. -/
theorem retryBelowWork_doubling (n : Nat) : ∀ (r : Rtt) (sum x j : Nat), r.ceiling = none →
    1000 ≤ r.rto → x ≤ sum + 2 ^ j * r.rto → retryBelowWork r sum x n ≤ j + 1 := by
  induction n with
  | zero => intro r sum x j _ _ _; simp [retryBelowWork]
  | succ n ih =>
    intro r sum x j none low within
    have b : boundRto r (2 * r.rto) = 2 * r.rto := by rw [boundRto_none none]; tomega
    unfold retryBelowWork
    by_cases over : x ≤ sum + r.rto
    · simp only [over, ↓reduceIte]; tomega
    have nf : ¬boundRto r (2 * r.rto) = r.rto := by rw [b]; tomega
    simp only [over, nf, ↓reduceIte]
    cases j with
    | zero => rw [Nat.pow_zero, Nat.one_mul] at within; exact absurd within over
    | succ j =>
      have e : 2 ^ (j + 1) * r.rto = 2 ^ j * (2 * r.rto) := by rw [Nat.pow_succ]; ring
      rw [e] at within
      have := ih { r with rto := boundRto r (2 * r.rto) } (sum + r.rto) x j none
        (by show 1000 ≤ boundRto r (2 * r.rto); rw [b]; tomega)
        (by
          show x ≤ sum + r.rto + 2 ^ j * boundRto r (2 * r.rto)
          rw [b]
          generalize 2 ^ j * (2 * r.rto) = P at within ⊢
          tomega)
      tomega

/-- With a ceiling the comparison makes no more calls than `retryDuration`. -/
theorem retryBelowWork_capped (n : Nat) : ∀ (r : Rtt) (sum x : Nat) (cap : Tick),
    r.ceiling = some cap → retryBelowWork r sum x n ≤ retryDurationWork r n := by
  induction n with
  | zero => intro r sum x cap _; simp [retryBelowWork, retryDurationWork]
  | succ n ih =>
    intro r sum x cap hc
    unfold retryBelowWork retryDurationWork
    split
    · split
      · tomega
      · split <;> tomega
    · split
      · simp
      · have nd : ¬(r.ceiling = none ∧ 500 ≤ r.rto) := by rw [hc]; simp
        simp only [nd, ↓reduceIte]
        have := ih { r with rto := boundRto r (2 * r.rto) } (sum + r.rto) x cap hc
        tomega

/-- The work bound: with no ceiling at most `log2 (x / 1000) + 3` calls,
a function of the compared bound `x` and not of the retry count; with a
ceiling `cap`, at most `log2 (max 60000 cap / 1000) + 4`. -/
theorem retryBelowWork_le (r : Rtt) (n x : Nat) :
    retryBelowWork r 0 x n ≤ (match r.ceiling with
      | none => Nat.log2 (x / 1000) + 3
      | some cap => Nat.log2 (max 60000 cap / 1000) + 4) := by
  cases hc : r.ceiling with
  | some cap =>
    have := retryBelowWork_capped n r 0 x cap hc
    have le := retryDurationWork_le r n
    rw [hc] at le
    simp only at le ⊢
    tomega
  | none =>
    simp only
    have lt := Nat.lt_pow_succ_log_self (b := 2) (by decide) (x / 1000)
    rw [← Nat.log2_eq_log_two] at lt
    have within : x ≤ 2 ^ (Nat.log2 (x / 1000) + 1) * 1000 := by
      have := Nat.lt_mul_div_succ x (show 0 < 1000 by decide)
      have : x / 1000 + 1 ≤ 2 ^ (Nat.log2 (x / 1000) + 1) := lt
      tomega
    cases n with
    | zero => simp [retryBelowWork]
    | succ n =>
      unfold retryBelowWork
      by_cases over : x ≤ 0 + r.rto
      · simp only [over, ↓reduceIte]; tomega
      by_cases fixed : boundRto r (2 * r.rto) = r.rto
      · simp only [over, fixed, ↓reduceIte]; tomega
      simp only [over, fixed, ↓reduceIte]
      have low : 1000 ≤ boundRto r (2 * r.rto) := by rw [boundRto_none hc]; tomega
      have hP := Nat.mul_le_mul_left (2 ^ (Nat.log2 (x / 1000) + 1)) low
      have := retryBelowWork_doubling n { r with rto := boundRto r (2 * r.rto) } (0 + r.rto) x
        (Nat.log2 (x / 1000) + 1) hc low
        (by
          show x ≤ 0 + r.rto + 2 ^ (Nat.log2 (x / 1000) + 1) * boundRto r (2 * r.rto)
          generalize 2 ^ (Nat.log2 (x / 1000) + 1) * boundRto r (2 * r.rto) = Q at hP ⊢
          generalize 2 ^ (Nat.log2 (x / 1000) + 1) = P at hP within ⊢
          tomega)
      tomega

#print axioms retryBelow_eq
#print axioms retryBelowWork_le

end TcpSpec
