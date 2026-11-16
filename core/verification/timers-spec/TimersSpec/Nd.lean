import TimersSpec.Backoff

/-!
# Neighbor Discovery timing (RFC 4861, RFC 4862, RFC 7559)

The protocol constants of RFC 4861 section 10, the random ReachableTime of
section 6.3.2, the per-neighbor spacing of Neighbor Solicitations (sections
7.2.2 and 7.3.3, and RFC 4862 section 5.4.2 for Duplicate Address Detection),
the address resolution retransmissions of section 7.2.2, the DELAY timer and
PROBE retransmissions of section 7.3.3, the Router Solicitation spacing of
section 6.3.7 and when it stops, and the Router Solicitation backoff of RFC
7559 with its rules on when to keep retransmitting. Which neighbor or address
a solicitation is for, and what failure does, are link engine rules.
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

/-- Times in the order they happened, each from `interval` to
`interval + slack` after the one before. -/
def SpacedWithin (interval slack : Nat) : List Nat → Prop
  | a :: b :: rest =>
    (a + interval ≤ b ∧ b ≤ a + interval + slack) ∧ SpacedWithin interval slack (b :: rest)
  | _ => True

instance decidableSpacedWithin (interval slack : Nat) :
    (times : List Nat) → Decidable (SpacedWithin interval slack times)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have := decidableSpacedWithin interval slack (b :: rest)
    if h : a + interval ≤ b ∧ b ≤ a + interval + slack then
      if h' : SpacedWithin interval slack (b :: rest) then isTrue ⟨h, h'⟩
      else isFalse (fun e => h' e.2)
    else isFalse (fun e => h e.1)

/-- Times exactly `interval` apart, in the order they happened. -/
abbrev EvenlySpaced (interval : Nat) (times : List Nat) : Prop := SpacedWithin interval 0 times

/-- RFC 4861 section 7.2.2: "While awaiting a response, the sender SHOULD
retransmit Neighbor Solicitation messages approximately every RetransTimer
milliseconds". The solicitations to one neighbor during address resolution,
at their send times. How far past RetransTimer a retransmission may fall
(`slack`) is the implementation's choice; none may come earlier, by the MUST
of the same section (`NsRateLimited`). -/
abbrev NsRetransmitOk (retrans slack : Nat) (sends : List Nat) : Prop :=
  SpacedWithin retrans slack sends

/-- RFC 4861 section 7.3.3: on the first packet to a STALE neighbor, "the
sender changes the state to DELAY and sets a timer to expire in
DELAY_FIRST_PROBE_TIME seconds". When that timer expires, for an entry
that entered DELAY at `enteredDelay`. -/
def delayExpiresAt (c : TickRate) (enteredDelay : Nat) : Nat := enteredDelay + delayFirstProbeTime c

/-- RFC 4861 section 7.3.3: "If the entry is still in the DELAY state when
the timer expires, the entry's state changes to PROBE." "Upon entering the
PROBE state, a node sends a unicast Neighbor Solicitation message"; "While
in the PROBE state, a node retransmits Neighbor Solicitation messages every
RetransTimer milliseconds"; after "the MAX_UNICAST_SOLICIT solicitations,
retransmissions cease". The probes of an entry that entered DELAY at
`enteredDelay` and got no reachability confirmation, at their send times. -/
abbrev ProbeScheduleOk (c : TickRate) (retrans enteredDelay : Nat) (sends : List Nat) : Prop :=
  sends.head?.all (· == delayExpiresAt c enteredDelay) = true ∧ EvenlySpaced retrans sends ∧
    sends.length ≤ maxUnicastSolicit

/-- RFC 4861 section 7.3.3: "If no response is received after waiting
RetransTimer milliseconds after sending the MAX_UNICAST_SOLICIT
solicitations, retransmissions cease and the entry SHOULD be deleted." When
the probe fails, given the last probe's send time. -/
def probeFailsAt (retrans lastSend : Nat) : Nat := lastSend + retrans

/-- RFC 4862 section 5.4.2: "a node sends DupAddrDetectTransmits Neighbor
Solicitations, each separated by RetransTimer milliseconds". Separated by
exactly RetransTimer: a probe sent later would stretch the time a duplicate
address goes unnoticed. -/
abbrev DadSpaced (retrans : Nat) (sends : List Nat) : Prop := EvenlySpaced retrans sends

/-- RFC 4861 section 6.3.7: "a host SHOULD transmit up to
MAX_RTR_SOLICITATIONS Router Solicitation messages, each separated by at
least RTR_SOLICITATION_INTERVAL seconds". The Router Solicitations since the
event that started them, at their send times. A host following RFC 7559
with retransmission enabled uses `RsSchedule` instead. -/
abbrev RsLimited (c : TickRate) (sends : List Nat) : Prop :=
  sends.length ≤ maxRtrSolicitations ∧ Spaced (rtrSolicitationInterval c) sends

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

/-- RFC 7559 section 3: "If a configuration option is provided, it MUST
enable RS retransmissions by default." The default of the option. -/
def rsRetransmitEnabledDefault : Bool := true

/-- The Router Advertisements a host has received since it started
soliciting, as RFC 7559 section 2.1 tells them apart. -/
inductive RaSeen where
  /-- No Router Advertisement yet. -/
  | noRa
  /-- Only Router Advertisements with a Router Lifetime of zero, which give
  no default route. -/
  | noDefaultRoute
  /-- A Router Advertisement that results in a default route. -/
  | defaultRoute
  deriving DecidableEq, Repr

/-- RFC 7559 sections 2 and 2.1: when a host with RS retransmission enabled
MUST go on retransmitting. Section 2: "continuously retransmit the Router
Solicitations until a Router Advertisement is received". Section 2.1: "If an
RA is received from a router and it does not result in a default route ...
the host MUST continue retransmitting the RSs"; "On non-multicast links, the
hosts following this specification MUST continue retransmitting the RSs even
after an RA that results in a default route is received". -/
def rsMustContinue (multicastLink : Bool) : RaSeen → Bool
  | .noRa => true
  | .noDefaultRoute => true
  | .defaultRoute => !multicastLink

/-- RFC 4861 section 6.3.7: "Once the host sends a Router Solicitation, and
receives a valid Router Advertisement with a non-zero Router Lifetime, the
host MUST desist from sending additional solicitations on that interface,
until the next time one of the above events occurs." RFC 7559 section 2.1
replaces this for hosts following it, so it binds a host with RS
retransmission off (`enabled = false`). `seen` counts from the event that
started the solicitations. -/
def rsMustDesist (enabled : Bool) (seen : RaSeen) : Bool :=
  !enabled && seen == .defaultRoute

/-- RFC 4861 section 6.3.7 and RFC 7559 sections 2, 2.1 and 3: whether a host
keeps sending Router Solicitations is allowed. `enabled` is the
configuration option of RFC 7559 section 3 (`rsRetransmitEnabledDefault`
unless an operator changed it). With it on, the host keeps going whenever
RFC 7559 says it MUST; with it off, the host stops once an RA gives a default
route, and also limits its solicitations as `RsLimited` says. -/
abbrev RsContinuesOk (enabled multicastLink : Bool) (seen : RaSeen) (continues : Bool) : Prop :=
  (enabled = true → rsMustContinue multicastLink seen = true → continues = true) ∧
    (rsMustDesist enabled seen = true → continues = false)

/-- Whether a host goes on sending Router Solicitations. With RS
retransmission on, it follows RFC 7559 section 2.1: on multicast-capable
links the host "SHOULD stop retransmitting the RSs when Router Discovery is
successful (i.e., an RA with a non-zero Router Lifetime that results in a
default route is received)". With it off, it follows RFC 4861 section 6.3.7
and stops on such an RA. -/
def rsContinues (enabled multicastLink : Bool) (seen : RaSeen) : Bool :=
  if enabled then !(multicastLink && seen == .defaultRoute) else seen != .defaultRoute

theorem rsContinues_ok (enabled multicastLink : Bool) (seen : RaSeen) :
    RsContinuesOk enabled multicastLink seen (rsContinues enabled multicastLink seen) := by
  cases enabled <;> cases seen <;> cases multicastLink <;>
    simp [RsContinuesOk, rsMustContinue, rsMustDesist, rsContinues]

theorem reachableTimeSample_ok (base : Nat) (draw : Fin (base + 1)) :
    ReachableTimeOk base (reachableTimeSample base draw) := by
  have := draw.isLt
  unfold ReachableTimeOk reachableTimeSample
  omega

theorem rs_never_fails (sent elapsed : Nat) : exchangeFails 0 0 sent elapsed = false := by
  simp [exchangeFails]

end TimersSpec.Nd
