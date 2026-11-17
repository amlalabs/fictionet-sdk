module

public import TimersSpec.Backoff

@[expose] public section

/-!
# DNS query retransmission (RFC 1035, RFC 1123)

The retransmission intervals of RFC 1035 sections 4.2.1 and 7.2 and RFC 1123
section 6.1.3.3 item 5, all SHOULDs. The MUSTs of RFC 1123 section 6.1.3.3
items 1 and 2 also require finite resources and a soft error after bounded
retries. `RequestLimits` and `RetryExhaustionOk` state those obligations;
the DNS engine owns counting work and delivering the result.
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
Every interval lies between `lower` (positive) and `upper`. The backoff is
read as for RFC 2131 (`AboveEnvelope`): each interval is at or above an
exponential or at or above a level `floor`, with the growth factor and
span choices declared in `GrowthProfileOk`. Near the upper bound the
intervals may jitter below it. This is a sufficient implementation
profile, not an additional numeric requirement of the RFC. -/
def BackoffOk (lower upper : Nat) (d : Nat → Nat) : Prop :=
  0 < lower ∧ (∀ k, lower ≤ d k ∧ d k ≤ upper) ∧
    ∃ a num den floor, GrowthProfileOk a num den floor (d 0) ∧
      ∀ k, AboveEnvelope a num den floor k (d k)

/-- Under `BackoffOk`, from some retry on every interval is longer than the
first. -/
theorem BackoffOk.outgrows_first {lower upper : Nat} {d : Nat → Nat}
    (h : BackoffOk lower upper d) : ∃ K, ∀ k, K ≤ k → d 0 < d k := by
  obtain ⟨_, _, a, num, den, floor, hp, henv⟩ := h
  obtain ⟨K, hK⟩ := AboveEnvelope.eventually_floor_le (a := a) (num := num) (den := den)
    (floor := floor) hp.1 hp.2.1 (by
    have := hp.2.2.1; omega)
  exact ⟨K, fun k hk => Nat.lt_of_lt_of_le hp.2.2.2.2.2 (hK k (d k) hk (henv k))⟩

/-- The selected profile requires a real growth span, independent of the
number of ticks used to encode one second. -/
theorem BackoffOk.eventually_double_first {lower upper : Nat} {d : Nat → Nat}
    (h : BackoffOk lower upper d) : ∃ K, ∀ k, K ≤ k → 2 * d 0 ≤ d k := by
  obtain ⟨_, _, a, num, den, floor, hp, he⟩ := h
  obtain ⟨K, hK⟩ := AboveEnvelope.eventually_floor_le (a := a) (num := num) (den := den)
    (floor := floor) hp.1 hp.2.1 (by have := hp.2.2.1; omega)
  exact ⟨K, fun k hk => Nat.le_trans hp.2.2.2.2.1 (hK k (d k) hk (he k))⟩

/-- RFC 1123 section 6.1.3.3 items 1 and 2. The implementation chooses
finite work and retry budgets. This profile interprets several as at least
two retransmissions, in addition to the original query. -/
structure RequestLimits where
  work : Nat
  retries : Nat
  workPositive : 0 < work
  severalRetries : 2 ≤ retries

/-- A request that has exhausted its retries without a response stops
sending and returns a soft error, never an authoritative negative answer.
Work includes every operation charged by the engine, not only sends. -/
abbrev RetryExhaustionOk (limits : RequestLimits) (usedWork retries : Nat)
    (answered continues softError : Bool) : Prop :=
  usedWork ≤ limits.work ∧ retries ≤ limits.retries ∧
    (answered = false → retries = limits.retries ∨ usedWork = limits.work →
      continues = false ∧ softError = true)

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
