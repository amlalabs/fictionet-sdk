module

public import TimersSpec.Table
public import TimersSpec.TickRate
public import TimersSpec.Backoff
public import TimersSpec.Nd
public import TimersSpec.Dns
public import TimersSpec.Examples
public import TimersSpec.Obligations
public import TimersSpec.Satisfiable
public import TimersSpec.Runs
public import TimersSpec.Work

@[expose] public section

/-!
# Timers and retransmission schedules

One home for the timer table every engine keeps its deadlines in, and for the
retransmission delays of DHCP, DNS and Neighbor Discovery. Engine
specifications can import these definitions. Implementations must prove
`RequiredRefinement` for the generic key API or `RequiredRowRefinement`
for the public row API. The latter covers out-of-range machine indices
as well as valid rows.

TCP's RTO (RFC 6298) and QUIC's RTT estimate, loss delay and PTO (RFC 9002)
come from an RTT estimate and live with it in the shared RTT specification
(`RttSpec`). Their timers are kept in this table like every other.

## Rules

Every MUST and MUST NOT in scope, and the SHOULDs and MAYs that set a value
or leave a choice. "Choice" means the RFC leaves it to the implementation and
the definition takes it as a parameter. The timer table's names are in
`TimerTable`.

| Source | Rule | Kind | Stated by |
| --- | --- | --- | --- |
| Engine rule (no RFC) | At most one deadline per key; arming replaces it | rule | `Valid`, `arm`, `arm_valid`, `deadline_arm` |
| Engine rule (no RFC) | A new key in a full table gives `full` and leaves the table unchanged; a key already present can always be rearmed | rule | `arm`, `arm_full_iff`, `arm_full_unchanged` |
| Engine rule (no RFC) | Cancelling removes the key's timer and nothing else | rule | `cancel`, `cancel_valid`, `deadline_cancel` |
| Engine rule (no RFC) | The earliest deadline is readable without removing it | rule | `nextDeadline`, `nextDeadline_eq_some_iff`, `nextDeadline_eq_none_iff` |
| Engine rule (no RFC) | Due timers come out one at a time in deadline order, equal deadlines in ascending key order; none comes out before its deadline | rule | `popDue`, `popDue_first`, `popDue_none`, `popDue_valid`, `deadline_popDue` |
| Engine rule (no RFC) | Only the supplied time matters; the clock may go back | rule | `popDue` |
| Engine rule (no RFC) | A valid table is determined by its capacity and deadlines | rule | `ext_of_valid` |
| Engine rule (no RFC) | The caller sets the capacity; deadlines are any `u64` tick count, told apart exactly | rule | `RequiredRefinement` (`new_refines`, `ticks_injective`, `ticks_range`), `RequiredRefinementAtEveryCapacity` |
| RFC 6298 5.1; RFC 9293 3.8.1 | "if the timer is not running": a timer's state is readable | rule | `deadline` |
| RFC 9002 6.2.2.1, A.8 | A timer set in the past fires at once ("it is executed immediately") | rule | `popDue` |
| RFC 2131 4.1 | Randomized exponential backoff; this implementation profile chooses growth at least 3/2, an initial envelope at least half every initial delay, and a saturation level at least twice every initial delay | MUST with named implementation choices | `RetransmissionStrategy`, `GrowthProfileOk`, `RandomizedExponentialBackoff`, `RandomizedExponentialBackoff.eventually_double_first` |
| RFC 2131 4.1 | A first delay suited to the internetwork (4 s on a 10 Mb/s Ethernet), doubled up to 64 s, each randomized by -1 s to +1 s | SHOULD (choice) | `Dhcp.retransmitDelay`, `Dhcp.retransmitStrategy`, `Dhcp.ethernetFirstDelayMs`, `Dhcp.retransmitStrategy_randomized` |
| RFC 2131 4.4.5 | RENEWING and REBINDING wait half the remaining time, at least 60 s | SHOULD | `Dhcp.renewWait` |
| RFC 2131 4.4.1 | A random wait of 1 to 10 s at startup before DHCPDISCOVER | SHOULD (choice) | `Dhcp.StartupDelayOk`, `Dhcp.startupDelay`, `Dhcp.startupDelay_ok` |
| RFC 2131 3.1 (5) | At least 10 s after a DHCPDECLINE before restarting configuration | SHOULD | `Dhcp.DeclineWaitOk` |
| RFC 8415 15 | RT = IRT + RAND IRT; RT = 2 RTprev + RAND RTprev; past MRT, RT = MRT + RAND MRT; RAND in [-0.1, 0.1] | rule | `RandOffsetOk`, `RtFirstOk`, `RtNextOk`, `rtFirst_ok`, `rtNext_ok`, `rtStrategy`, `rtStrategy_randomized` |
| RFC 8415 15 | The exchange fails at MRC transmissions or MRD elapsed; with both 0 it never does | rule | `exchangeFails` |
| RFC 7559 2 | Router Solicitations retransmitted with the RFC 8415 section 15 backoff | MUST | `Nd.RsSchedule`, `RtChain` |
| RFC 7559 2 | IRT 4 s, MRT 3600 s, MRC 0, MRD 0 | SHOULD | `Nd.rsIrt`, `Nd.rsMrt`, `Nd.rs_never_fails` |
| RFC 7559 2 | Retransmit continuously until a Router Advertisement arrives | MUST | `Nd.rsMustContinue`, `Nd.RsContinuesOk` |
| RFC 7559 2.1 | After an RA with Router Lifetime zero, continue retransmitting | MUST | `Nd.RaSeen.noDefaultRoute`, `Nd.rsMustContinue`, `Nd.RsContinuesOk` |
| RFC 7559 2.1 | On non-multicast links, continue even after an RA that gives a default route | MUST | `Nd.rsMustContinue`, `Nd.RsContinuesOk` |
| RFC 7559 2.1 | On multicast-capable links, stop once an RA gives a default route | SHOULD | `Nd.rsContinues`, `Nd.rsContinues_ok` |
| RFC 7559 3 | A configuration option, if provided, enables RS retransmission by default | MUST | `Nd.rsRetransmitEnabledDefault`, the `enabled` argument of `Nd.RsContinuesOk` |
| RFC 4861 6.3.7 | After sending an RS and then receiving a valid RA with a non-zero Router Lifetime, desist until the next starting event (hosts without RFC 7559 retransmission) | MUST | `Nd.RaSeen`, `Nd.rsMustDesist`, `Nd.RsContinuesOk`, `Nd.rsContinues` |
| RFC 4861 6.3.7 | Up to MAX_RTR_SOLICITATIONS Router Solicitations, at least RTR_SOLICITATION_INTERVAL apart (hosts without RFC 7559 retransmission) | SHOULD | `Nd.RsLimited` |
| RFC 4861 6.3.2 | ReachableTime uniformly between 0.5 and 1.5 BaseReachableTime | rule | `Nd.ReachableTimeOk`, `Nd.reachableTimeSample`, `Nd.reachableTimeSample_ok` |
| RFC 4861 6.3.7 | Random delay of 0 to MAX_RTR_SOLICITATION_DELAY before the first RS | SHOULD | `Nd.FirstSolicitDelayOk` |
| RFC 4862 5.4.2 | Delay solicited-node multicast join/MLD report before the first interface message or for an address configured by multicast RA | SHOULD | `Nd.DadJoinDelayOk` |
| RFC 4861 6.2.6 | Random RA response delay up to MAX_RA_DELAY_TIME; all multicast RAs at least MIN_DELAY_BETWEEN_RAS apart; unsolicited sends respect MinRtrAdvInterval | MUST | `Nd.RaResponseDelayOk`, `Nd.RaMulticastScheduleOk`, `Nd.raResponseAt` |
| RFC 4861 7.2.6 | At most MAX_NEIGHBOR_ADVERTISEMENT unsolicited NAs per address, spaced by at least the RetransTimer duration | MAY, MUST spacing | `Nd.UnsolicitedNaScheduleOk`, `Nd.maxNeighborAdvertisement` |
| RFC 4861 7.2.2, 7.3.3 | Neighbor Solicitations at most one per neighbor per RetransTimer | MUST | `Nd.NsRateLimited`, `Nd.Spaced` |
| RFC 4861 7.2.2 | While awaiting a response, retransmit Neighbor Solicitations approximately every RetransTimer | SHOULD (choice of slack) | `Nd.NsRetransmitOk`, `Nd.SpacedWithin` |
| RFC 4861 7.3.3 | On the first packet to a STALE entry, enter DELAY with a timer of DELAY_FIRST_PROBE_TIME | rule | `Nd.delayExpiresAt`, `Nd.delayFirstProbeTime` |
| RFC 4861 7.3.3 | A failed PROBE episode sends on entry and every RetransTimer, exactly MAX_UNICAST_SOLICIT in all | rule | `Nd.ProbeScheduleOk`, `Nd.EvenlySpaced` |
| RFC 4861 7.3.3 | No response RetransTimer after the final required probe: retransmissions cease | rule | `Nd.ProbeFailureOk`, `Nd.probeFailsAt` |
| RFC 4862 5.4, 5.4.2 | Counted DAD probes exactly RetransTimer apart; completion follows the response window after the last required probe | rule | `Nd.DadSpaced`, `Nd.DadCompletionOk` |
| RFC 4861 10 | RETRANS_TIMER, MAX_MULTICAST_SOLICIT, MAX_UNICAST_SOLICIT, MAX_RTR_SOLICITATION_DELAY, RTR_SOLICITATION_INTERVAL, MAX_RTR_SOLICITATIONS, REACHABLE_TIME, DELAY_FIRST_PROBE_TIME | constants | `Nd.retransTimer` and the rest of `TimersSpec.Nd` |
| RFC 1035 4.2.1 | Minimum retransmission interval 2 to 5 s | SHOULD | `Dns.MinIntervalOk` |
| RFC 1035 7.2 | No history: expect 5 to 10 s; timeout 50 to 100 percent above the prediction | SHOULD | `Dns.NoHistoryRttOk`, `Dns.TimeoutOk` |
| RFC 1123 6.1.3.3 (5) | Exponential retry intervals with the same named growth/span profile and positive bounds; default at least 5 s; any limit above twice the MSL plus service delay | SHOULD | `Dns.BackoffOk`, `GrowthProfileOk`, `Dns.BackoffOk.eventually_double_first`, `Dns.DefaultIntervalOk`, `Dns.UpperBoundOk`, `tcpMsl` |
| RFC 1123 6.1.3.3 (1), (2) | Finite work and retry limits; exhaustion without a response returns a soft error and ends retries; several means at least two retransmissions in this profile | MUST with retry-count choice | `Dns.RequestLimits`, `Dns.RetryExhaustionOk` |

Rules near these that stay elsewhere:

| Source | Rule | Where |
| --- | --- | --- |
| RFC 6298 2 to 4 | SRTT, RTTVAR, RTO, its bounds, Karn's rule | `RttSpec.Tcp` (`measure`, `observe`, `bound`, `Sample.Eligible`) in `core/verification/rtt-spec` |
| RFC 6298 5, 5.1 to 5.7 | No retransmission before the RTO elapses; when the retransmission timer starts, restarts and stops; doubling on expiry; the 3 s SYN rule | `RttSpec.Tcp.timer`, `RttSpec.Tcp.mayRetransmit`, `RttSpec.Tcp.expire`, `RttSpec.Tcp.beginData`; the deadline is kept under one key in this table |
| RFC 9002 5 | RTT samples, min_rtt, smoothed_rtt, rttvar | `RttSpec.Quic` (`sample`, `update`, `adjusted`) |
| RFC 9002 6.1.2, 6.2 | Loss delay, PTO period/backoff, eligibility and earliest eligible absolute deadline, with loss-timer priority | `RttSpec.Quic.pto`, `RttSpec.Quic.arm`, `RttSpec.Quic.eligibleTimer`, `RttSpec.Quic.expire`; the caller arms only its selected deadline in this table |
| RFC 2131 4.1 | xid choice | DHCP engine |
| RFC 1123 6.1.3.3 (1), (2) | Charge finite work and deliver soft errors | `DnsEngine.Config.workLimit`, `eligibleServers`, `advance`, `ServiceOne`; engine `retryLimitPositive` admits one total transmission and must be strengthened to connect to `Dns.RequestLimits.severalRetries` |
| RFC 4861 6.2.6 | Apply router RA sender scheduling | Router engine has no implementation in this host-only link stack; timing obligations are stated here, not claimed proved by `LinkEngine` |
| RFC 4861 7.2.2, 7.3.3 | Resolution failure after MAX_MULTICAST_SOLICIT and its ICMP errors; deleting the entry after a failed probe; leaving DELAY or PROBE on reachability confirmation | link engine |

## INTERFACE

**Timer table.** A `TimerTable K` holds at most `capacity` timers, one per
key, in firing order. `TimerTable.arm cmp t k d` gives `(t', .armed)` with
`k`'s deadline set to `d`, or `(t, .full)` when `k` has no timer and the table
is full. `cancel t k` removes `k`'s timer. `deadline t k` reads one key's
deadline, `nextDeadline t` the earliest deadline, `len t` the count.
`popDue t now` removes and returns the first timer in firing order if its
deadline is at or before `now`, and otherwise returns `none` and `t`. Firing
order is by deadline, then by the key order `cmp`, which must satisfy
`Std.TransCmp` and `Std.LawfulEqCmp` (Rust's `Ord` laws). Times are the
world clock's `u64` ticks (`tickLimit`). The capacity is the caller's: an
implementation holding `capacity` timers proves
`TimersSpec.RequiredRefinement cmp capacity`. The generic family obligation
keeps its key domain independent of capacity. Row-index implementations
instead prove `RequiredRowRefinement rows capacity inputLimit`: every machine
index is covered, invalid rows return `outOfRange row`, a valid absent row
at capacity returns `full row`, and both preserve the state. Row count and
timer capacity are independent, making valid-row exhaustion reachable.
Invalid cancel leaves the state unchanged and invalid deadline returns none,
as follows from the view's row bound. A core row table may supply the row
numbers; cancellation before row reuse is the caller's duty. The contract
does not claim that a row allocation proof has already been supplied.
Reading the earliest deadline inspects only the head. `Work.every_schedule`
bounds the table evaluator's list visits and comparisons by configured
capacity times the number of calls; key comparison is a scalar operation
in this model. It does not claim a translated Rust instruction bound.

**Schedules.** Durations are ticks; a `TickRate` turns RFC milliseconds and
seconds into ticks. Choices the RFCs leave open are parameters: the draws of
`Dhcp.retransmitDelay`, `Dhcp.startupDelay`, `rtFirst`, `rtNext` and `Nd.reachableTimeSample`,
the bounds of the `Dns` predicates, the slack of `Nd.NsRetransmitOk`, and the
growth factor and level subject to the named `GrowthProfileOk` choices. Each engine specification states which
values its engine uses and when, and its own obligations cover them.
Randomness is a draw passed in by the caller, from its own entropy stream.

**Runs.** `TimersSpec.Runs` states what holds over every sequence of calls:
the table never holds more than its capacity (`run_bounded`,
`RequiredRefinement.reaches_bounded`), an implementation's reachable states
are the table's (`RequiredRefinement.reaches`), the row API's runs are the
key API's (`rowRun_refines`), a due timer is always returned
(`popDue_due`, `drain_quiet`), and a refused `arm` is accepted after one pop
or cancel (`full_then_pop_arms`, `full_then_cancel_arms`).

**Guarantees to the importing specifications.** The facts in
`TimersSpec.Table` (`TimerTable.arm_valid`, `TimerTable.deadline_arm`,
`TimerTable.popDue_first`, and the rest) and the schedule facts
(`Dhcp.retransmitStrategy_randomized`, `Dhcp.startupDelay_ok`, `rtFirst_ok`,
`rtNext_ok`, `rtStrategy_randomized`, `Nd.reachableTimeSample_ok`,
`Nd.rsContinues_ok`, `RandomizedExponentialBackoff.outgrows_first`,
`Dns.BackoffOk.outgrows_first`) hold for every input that meets their
hypotheses.
-/
