import TimersSpec.Backoff

/-!
# Neighbor Discovery timing (RFC 4861, RFC 4862, RFC 7559)

The protocol constants of RFC 4861 section 10, the random ReachableTime of
section 6.3.2, the per-neighbor spacing of Neighbor Solicitations (sections
7.2.2 and 7.3.3, and RFC 4862 section 5.4.2 for Duplicate Address Detection),
and the Router Solicitation backoff of RFC 7559. Which neighbor or address a
solicitation is for, and what failure does, are link engine rules.
-/

namespace TimersSpec.Nd

/-- RFC 4861 section 10, RETRANS_TIMER: 1,000 milliseconds. -/
def retransTimer (c : TickRate) : Nat := c.ms 1000

/-- RFC 4861 section 10, MAX_MULTICAST_SOLICIT: 3 transmissions. -/
def maxMulticastSolicit : Nat := 3

/-- RFC 4861 section 10, MAX_UNICAST_SOLICIT: 3 transmissions. -/
def maxUnicastSolicit : Nat := 3

/-- RFC 4861 section 10, MAX_RTR_SOLICITATION_DELAY: 1 second. -/
def maxRtrSolicitationDelay (c : TickRate) : Nat := c.s 1

/-- RFC 4861 section 10, RTR_SOLICITATION_INTERVAL: 4 seconds. -/
def rtrSolicitationInterval (c : TickRate) : Nat := c.s 4

/-- RFC 4861 section 10, MAX_RTR_SOLICITATIONS: 3 transmissions. RFC 7559
section 2 replaces this limit for hosts that follow it. -/
def maxRtrSolicitations : Nat := 3

/-- RFC 4861 section 10, REACHABLE_TIME: 30,000 milliseconds. -/
def reachableTime (c : TickRate) : Nat := c.ms 30000

/-- RFC 4861 section 10, DELAY_FIRST_PROBE_TIME: 5 seconds. -/
def delayFirstProbeTime (c : TickRate) : Nat := c.s 5

/-- RFC 4861 section 6.3.2: ReachableTime is "a uniformly distributed random
value between MIN_RANDOM_FACTOR and MAX_RANDOM_FACTOR times the
BaseReachableTime", the factors being .5 and 1.5 (section 10). The lower
bound allows rounding half the base down to the tick. -/
abbrev ReachableTimeOk (base t : Nat) : Prop := base ≤ 2 * t + 1 ∧ 2 * t ≤ 3 * base

/-- A ReachableTime for a draw of 0 to `base` ticks: half the base, rounded
down, plus the draw. -/
def reachableTimeSample (base : Nat) (draw : Fin (base + 1)) : Nat := base / 2 + draw.val

/-- Times at least `interval` apart, in the order they happened. -/
abbrev Spaced (interval : Nat) (times : List Nat) : Prop :=
  times.Pairwise (fun a b => a + interval ≤ b)

/-- RFC 4861 section 7.2.2: "Retransmissions MUST be rate-limited to at most
one solicitation per neighbor every RetransTimer milliseconds"; section 7.3.3:
"all Neighbor Solicitations are rate-limited on a per-neighbor basis". The
solicitations to one neighbor, at their send times. -/
abbrev NsRateLimited (retrans : Nat) (sends : List Nat) : Prop := Spaced retrans sends

/-- RFC 4862 section 5.4.2: "a node sends DupAddrDetectTransmits Neighbor
Solicitations, each separated by RetransTimer milliseconds". -/
abbrev DadSpaced (retrans : Nat) (sends : List Nat) : Prop := Spaced retrans sends

/-- RFC 4861 section 6.3.7 and RFC 4862 section 5.4.2: the SHOULD random
delay before the first solicitation, "between 0 and
MAX_RTR_SOLICITATION_DELAY". -/
abbrev FirstSolicitDelayOk (c : TickRate) (delay : Nat) : Prop := delay ≤ maxRtrSolicitationDelay c

/-- RFC 7559 section 2: "IRT (Initial Retransmission Time): 4 seconds". -/
def rsIrt (c : TickRate) : Nat := c.s 4

/-- RFC 7559 section 2: "MRT (Maximum Retransmission Time): 3600 seconds".
MRC and MRD are 0: Router Solicitations go on until a Router Advertisement
arrives (`exchangeFails 0 0` is always false). -/
def rsMrt (c : TickRate) : Nat := c.s 3600

/-- RFC 7559 section 2: the Router Solicitation intervals so far. The first
is `RtFirstOk` of IRT and each next one `RtNextOk` under MRT. -/
def RsSchedule (c : TickRate) : List Nat → Prop
  | [] => True
  | first :: rest => RtFirstOk (rsIrt c) first ∧ RtChain (rsMrt c) (first :: rest)

theorem reachableTimeSample_ok (base : Nat) (draw : Fin (base + 1)) :
    ReachableTimeOk base (reachableTimeSample base draw) := by
  have := draw.isLt
  unfold ReachableTimeOk reachableTimeSample
  omega

theorem rs_never_fails (sent elapsed : Nat) : exchangeFails 0 0 sent elapsed = false := by
  simp [exchangeFails]

end TimersSpec.Nd
