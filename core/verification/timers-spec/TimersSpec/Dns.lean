import TimersSpec.TickRate

/-!
# DNS query retransmission (RFC 1035, RFC 1123)

The retransmission intervals of RFC 1035 sections 4.2.1 and 7.2 and RFC 1123
section 6.1.3.3 item 5, all SHOULDs. The MUSTs of RFC 1123 section 6.1.3.3
items 1 and 2 (finite resources per request, give up with a soft error after
several retransmissions) are about a request's whole life; they stay in the
DNS engine specification.
-/

namespace TimersSpec

/-- RFC 9293 section 3.4.2: "the MSL is taken to be 2 minutes". -/
def tcpMsl (c : TickRate) : Nat := c.s 120

end TimersSpec

namespace TimersSpec.Dns

/-- RFC 1035 section 4.2.1: "the minimum retransmission interval should be
2-5 seconds". -/
abbrev MinIntervalOk (c : TickRate) (minimum : Nat) : Prop := c.s 2 ≤ minimum ∧ minimum ≤ c.s 5

/-- RFC 1035 section 7.2: for a server address with no history, "an expected
round trip time of 5-10 seconds should be the worst case". -/
abbrev NoHistoryRttOk (c : TickRate) (predicted : Nat) : Prop := c.s 5 ≤ predicted ∧ predicted ≤ c.s 10

/-- RFC 1035 section 7.2: "The timeout for each transmission should be
50-100% greater than the average predicted value", and no shorter than the
minimum of section 4.2.1. The lower bound rounds up to the tick. -/
abbrev TimeoutOk (minimum predicted timeout : Nat) : Prop :=
  max minimum ((3 * predicted + 1) / 2) ≤ timeout ∧ timeout ≤ max minimum (2 * predicted)

/-- RFC 1123 section 6.1.3.3 item 5: "the retry interval SHOULD be
constrained by an exponential backoff algorithm, and SHOULD also have upper
and lower bounds". `d k` is the interval before retry `k` to one server.
The first interval is below `upper` and each next one grows by at least
`num / den > 1` or reaches `upper`, so the interval grows strictly until it
reaches `upper` and then stays there. The lower bound is positive, so a
zero interval cannot stand still. -/
def BackoffOk (num den lower upper : Nat) (d : Nat → Nat) : Prop :=
  0 < den ∧ den < num ∧ 0 < lower ∧ d 0 < upper ∧
    ∀ k, lower ≤ d k ∧ d k ≤ upper ∧ (d (k + 1) = upper ∨ num * d k ≤ den * d (k + 1))

/-- Under `BackoffOk`, an interval below `upper` is followed by a strictly
longer one. -/
theorem BackoffOk.grows {num den lower upper : Nat} {d : Nat → Nat}
    (h : BackoffOk num den lower upper d) (k : Nat) (below : d k < upper) :
    d k < d (k + 1) := by
  obtain ⟨hden, hnum, hlow, _, hk⟩ := h
  obtain ⟨hl, _, hstep⟩ := hk k
  rcases hstep with e | e
  · omega
  · have hpos : 0 < d k := Nat.lt_of_lt_of_le hlow hl
    have : den * d k < num * d k := Nat.mul_lt_mul_of_pos_right hnum hpos
    have : den * d k < den * d (k + 1) := Nat.lt_of_lt_of_le this e
    exact Nat.lt_of_mul_lt_mul_left this

/-- Under `BackoffOk`, once the interval reaches `upper` it stays there. -/
theorem BackoffOk.stays_at_upper {num den lower upper : Nat} {d : Nat → Nat}
    (h : BackoffOk num den lower upper d) (k : Nat) (at_upper : d k = upper) :
    d (k + 1) = upper := by
  obtain ⟨hden, hnum, hlow, _, hk⟩ := h
  obtain ⟨hl, _, hstep⟩ := hk k
  obtain ⟨_, hu, _⟩ := hk (k + 1)
  rcases hstep with e | e
  · exact e
  · have hpos : 0 < d k := Nat.lt_of_lt_of_le hlow hl
    have : den * d k < num * d k := Nat.mul_lt_mul_of_pos_right hnum hpos
    have : den * upper < den * d (k + 1) := by rw [← at_upper]; omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega

/-- RFC 1123 section 6.1.3.3 item 5, IMPLEMENTATION: a limit on the interval
"must exceed twice the Internet maximum segment lifetime plus service delay
at the name server". -/
abbrev UpperBoundOk (c : TickRate) (serviceDelay upper : Nat) : Prop :=
  2 * tcpMsl c + serviceDelay < upper

/-- RFC 1123 section 6.1.3.3 item 5, IMPLEMENTATION: with no measured RTT
"a default of no less than 5 seconds should be used" for the first
interval. -/
abbrev DefaultIntervalOk (c : TickRate) (first : Nat) : Prop := c.s 5 ≤ first

end TimersSpec.Dns
