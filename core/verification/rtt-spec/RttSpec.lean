import Std
import Init.Data.Rat

/-!
# Shared RTT estimation

| RFC section | Rule | Definition |
| --- | --- | --- |
| 6298 1 | Retransmission cannot be more aggressive than the timer permits | `Tcp.mayRetransmit` |
| 6298 2.2 | Initialize SRTT, RTTVAR and RTO from the first measurement | `Tcp.measure` |
| 6298 2.3 | Update variation from the old SRTT, then SRTT, then RTO | `Tcp.measure` |
| 6298 2.1, 2.4, 2.5 | Admit only valid initial, minimum and optional maximum RTO | `Tcp.Config.check`, `Tcp.Config.Checked` |
| 6298 3 | Reject ambiguous retransmissions; timestamps can disambiguate | `Tcp.Sample.Eligible`, `Tcp.observe` |
| 6298 3 | Take a measurement each RTT when Karn permits one | `Tcp.Selection` |
| 6298 4 | The variation contribution is at least the clock granularity | `Tcp.rawRto` |
| 6298 5 | Do not retransmit a segment before its RTO has elapsed | `Tcp.mayRetransmit` |
| 6298 5.5 | Double the RTO on expiry, subject to the optional ceiling | `Tcp.expire` |
| 6298 5.7 | Restore three seconds at data start following a short SYN timeout | `Tcp.beginData` |
| 9002 5.1 | No sample without a newly acknowledged ack-eliciting packet | `Quic.sample` |
| 9002 5.2 | Initialize and update the unadjusted path minimum on every sample | `Quic.update` |
| 9002 5.3 | Clamp peer ACK delay after confirmation | `Quic.usedDelay` |
| 9002 5.3 | Never subtract ACK delay below the minimum | `Quic.adjusted` |
| 9002 6.2 | PTO expiry alone does not declare any packet lost | `Quic.expire` |
| 9002 6.2.1 | PTO is at least the timer granularity | `Quic.pto` |
| 9002 6.2.1 | Choose the earliest eligible packet number space | `Quic.arm` |
| 9002 6.2.1 | Do not arm Application Data before confirmation | `Quic.eligibleTimer` |
| 9002 6.2.1 | Double PTO on expiry across all packet number spaces | `Quic.expire` |
| 9002 6.2.1 | Do not arm PTO while a time-threshold loss timer is set | `Quic.arm` |

INTERFACE

All timestamps and timer durations are natural numbers of milliseconds, the
tick unit of the TCP, MPTCP and QUIC engines. TCP currently stores rational
seconds internally; importing this package requires an explicit change of
representation. No rational-second value is silently treated as milliseconds.
`ackDelayMillis` is the boundary conversion from QUIC's decoded microseconds.
Multiplication precedes division. TCP retains exact rational milliseconds in
SRTT and RTTVAR and rounds only the final RTO upward to a whole millisecond,
after applying the floor and optional ceiling. This preserves the RFC equations
through every subsequent sample. QUIC rounds moving averages down, matching
the existing engine's integer profile, and rounds the initial half RTT up. These are explicit precision
policies: neither RFC specifies how to represent fractional clock ticks.
No machine-word overflow or saturation is hidden in these mathematical naturals.
An implementation must prove its word arithmetic refines them or use wider
storage; a representation limit is not an RFC timer ceiling.

TCP configuration exposes the initial timeout, clock granularity, minimum and
optional maximum. The recommended minimum and initial timeout are one second;
larger values remain choices. The recommended weights are one eighth and one
quarter. Alternative weights and a lower minimum are SHOULD deviations, not
ordinary MAY choices, and are outside this recommended profile.
TCP operations accept only `Tcp.Config.Checked`; `Tcp.Config.check` rejects
invalid configuration, and `Conforms.tcpCheck` requires the implementation to
perform that check. Configuration validity is part of the formal interface.
Conservative timer scheduling, optional clearing after repeated backoff and
timestamp disambiguation remain explicit choices. Sample selection receives actual
transmission observations during one RTT; the integrating engine must call it
for every RTT with available measurements. Timer guards use the last actual
transmission time, not merely a scheduled deadline. Fast retransmit belongs to
the congestion controller, not this RTO guard.

QUIC state is per path and shared by all packet number spaces. The engine
supplies the actual sent-packet history for the ACK's space, the ACK ranges
expanded to packet numbers, previous acknowledgments, path identity, reception
and processing times, and decoded ACK delay. This package never chooses an
ACK's largest number or a packet's send time on the engine's behalf. The
largest packet need not be ack-eliciting. Delayed decryption processing is
removed before handshake confirmation. Initial ACK-delay omission, ignoring
an undercutting pre-confirmation sample, remembered initial RTT, and refreshing
min_rtt are choices. Refresh is a distinct event, including persistent
congestion, rather than an exception to the minimum rule on ordinary samples.

The QUIC variance assignment uses the old smoothed RTT, following the verified
RFC Editor correction to section 5.3 and Appendix A.7. The original printed
section reverses these assignments. The distinction is observable in the checks.
PTO arithmetic and timer selection are included; probe contents, amplification
limits, congestion control and loss declarations remain engine duties.
RFC 9002 sections 6.2.2 and 6.2.4 contain additional probe duties outside this
estimator interface. Neither a PTO expiry nor an RTO calculation declares loss.

RFC sources: https://www.rfc-editor.org/rfc/rfc6298.html and
https://www.rfc-editor.org/rfc/inline-errata/rfc9002.html . The checks below distinguish
published examples from additional arithmetic and rejection examples.
-/

namespace RttSpec

/-- RFC 6298 section 4: an explicit upward quantization to integer ticks. -/
def ceilDiv (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

/-- RFC 6298 section 2.3 and RFC 9002 section 5.3: unsigned absolute distance. -/
def distance (a b : Nat) : Nat := (a - b) + (b - a)

/-- RFC 9000 sections 18.2 and 19.3: ACK Delay is encoded in scaled microseconds.
Conversion discards sub-millisecond fractions once, at the recovery boundary. -/
def ackDelayMillis (exponent field : Nat) : Nat := field * 2 ^ exponent / 1000

namespace Tcp

/-- RFC 6298 sections 2 and 4: the recommended integer-millisecond profile. -/
structure Config where
  granularity : Nat := 1
  initialRto : Nat := 1000
  minimum : Nat := 1000
  maximum : Option Nat := some 60000
  deriving DecidableEq, Repr

/-- RFC 6298 sections 2.1, 2.4 and 2.5: conservative defaults may be increased.
A configured ceiling cannot defeat the configured floor. -/
def Config.Valid (cfg : Config) : Prop :=
  0 < cfg.granularity ∧ 1000 ≤ cfg.minimum ∧ cfg.minimum ≤ cfg.initialRto ∧
  ∀ cap, cfg.maximum = some cap → 60000 ≤ cap ∧ cfg.initialRto ≤ cap

instance (cfg : Config) : Decidable cfg.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- RFC 6298 sections 2.1, 2.4 and 2.5: operations require validated settings. -/
abbrev Config.Checked := { cfg : Config // cfg.Valid }

/-- RFC 6298 sections 2.1, 2.4 and 2.5: reject an invalid timer configuration. -/
def Config.check (cfg : Config) : Option Config.Checked :=
  if valid : cfg.Valid then some ⟨cfg, valid⟩ else none

/-- RFC 6298 sections 2.1, 2.4 and 2.5: the recommended valid defaults. -/
def Config.defaults : Config.Checked := ⟨{}, by decide⟩

/-- RFC 6298 sections 2 and 5.7: absence of an estimate is distinct from zero. -/
structure State where
  estimate : Option (Rat × Rat) := none
  rto : Nat := 1000
  backoffs : Nat := 0
  shortSynTimeout : Bool := false
  deriving DecidableEq, Repr

/-- RFC 6298 sections 2.4 and 2.5: floor and optional ceiling. -/
def bound (cfg : Config.Checked) (duration : Rat) : Rat :=
  match cfg.val.maximum with
  | none => max (cfg.val.minimum : Rat) duration
  | some cap => min (cap : Rat) (max (cfg.val.minimum : Rat) duration)

/-- RFC 6298 section 2.1: the configured initial RTO, without invented samples. -/
def initial (cfg : Config.Checked) : State := { rto := cfg.val.initialRto }

/-- RFC 6298 sections 2.2, 2.3 and 4: K is four, with the G floor. -/
def rawRto (cfg : Config.Checked) (smoothed variation : Rat) : Rat :=
  smoothed + max (cfg.val.granularity : Rat) (4 * variation)

/-- RFC 6298 sections 1, 2 and 5: quantize only the final bounded timeout up. -/
def timeout (cfg : Config.Checked) (duration : Rat) : Nat :=
  (bound cfg duration).ceil.toNat

/-- RFC 6298 sections 2.2 and 2.3: the old smoothed value feeds variation.
The estimator retains fractional milliseconds without per-assignment rounding. -/
def measure (cfg : Config.Checked) (before : State) (sample : Nat) : State :=
  let value : Rat := sample
  let (smoothed, variation) := match before.estimate with
    | none => (value, value / 2)
    | some (oldSmoothed, oldVariation) =>
      ((7 * oldSmoothed + value) / 8,
       (3 * oldVariation + max (oldSmoothed - value) (value - oldSmoothed)) / 4)
  { before with
    estimate := some (smoothed, variation)
    backoffs := 0
    rto := timeout cfg (rawRto cfg smoothed variation) }

/-- RFC 6298 section 3: an observation names an actual transmission instance.
The timestamp flag means a negotiated echoed timestamp identifies that instance. -/
structure Sample where
  sentAt : Nat
  acknowledgedAt : Nat
  retransmitted : Bool := false
  timestampDisambiguated : Bool := false
  deriving DecidableEq, Repr

/-- RFC 6298 section 3: Karn's exception requires timestamp disambiguation. -/
def Sample.Eligible (observation : Sample) : Prop :=
  observation.sentAt ≤ observation.acknowledgedAt ∧
  (observation.retransmitted = false ∨ observation.timestampDisambiguated = true)

instance (observation : Sample) : Decidable observation.Eligible :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 6298 section 3: an ineligible observation cannot change the estimator. -/
def observe (cfg : Config.Checked) (before : State) (observation : Sample) : State :=
  if observation.Eligible then
    measure cfg before (observation.acknowledgedAt - observation.sentAt)
  else before

/-- RFC 6298 section 3: one or more real eligible observations per RTT when
possible. Extra timestamp samples are permitted; fabricated samples are not. -/
def Selection (available selected : List Sample) : Prop :=
  (∀ observation ∈ selected, observation ∈ available ∧ observation.Eligible) ∧
  ((∃ observation ∈ available, observation.Eligible) → selected ≠ [])

/-- RFC 6298 section 3: one concrete lawful selection, not a mandated policy. -/
def select (available : List Sample) : List Sample :=
  available.filter (fun observation => decide observation.Eligible)

/-- RFC 6298 sections 5.5 and 5.7: record a short SYN expiry before doubling. -/
def expire (cfg : Config.Checked) (before : State) (syn : Bool) : State :=
  { before with
    rto := timeout cfg (2 * (before.rto : Rat))
    backoffs := before.backoffs + 1
    shortSynTimeout := before.shortSynTimeout || (syn && decide (before.rto < 3000)) }

/-- RFC 6298 section 5.7: the SYN timeout condition survives intervening ACKs. -/
def beginData (before : State) : State :=
  { before with
    rto := if before.shortSynTimeout then max 3000 before.rto else before.rto
    shortSynTimeout := false }

/-- RFC 6298 section 5: optional forgetting only after multiple backoffs.
The already backed-off RTO and the SYN fallback condition are retained. -/
def clear (before : State) (forget : Bool) : State :=
  if forget && decide (2 ≤ before.backoffs) then { before with estimate := none } else before

/-- RFC 6298 sections 1 and 5: conservative delays are permitted, early RTO
retransmission is not. Addition avoids accepting a wrapped subtraction. -/
def mayRetransmit (now lastTransmission rto : Nat) : Bool :=
  decide (lastTransmission + rto ≤ now)

/-- RFC 6298 sections 5.1 to 5.3 and 5.6: the recommended timer interface. -/
inductive TimerEvent where
  | dataSent
  | acknowledgment (newData outstanding : Bool)
  | restartedAfterExpiry
  deriving DecidableEq, Repr

/-- RFC 6298 sections 5.1 to 5.3 and 5.6: a stopped timer has no deadline.
An expiry restart uses the RTO after `expire`. The engine retransmits the
earliest unacknowledged segment, checking `mayRetransmit` for that segment. -/
def timer (deadline : Option Nat) (now rto : Nat) : TimerEvent → Option Nat
  | .dataSent => deadline.or (some (now + rto))
  | .acknowledgment newData outstanding =>
    if !outstanding then none else if newData then some (now + rto) else deadline
  | .restartedAfterExpiry => some (now + rto)

/-- RFC 6298 section 3: the concrete selection meets the sampling obligation. -/
theorem select_lawful (available : List Sample) : Selection available (select available) := by
  constructor
  · intro observation member
    simpa [select, List.mem_filter] using member
  · rintro ⟨observation, member, eligible⟩ empty
    have kept : observation ∈ select available := by simp [select, member, eligible]
    simp [empty] at kept

/-- RFC 6298 section 3: ambiguous retransmissions leave every field unchanged. -/
theorem karn (cfg : Config.Checked) (before : State) (observation : Sample)
    (ambiguous : observation.retransmitted = true)
    (noTimestamp : observation.timestampDisambiguated = false) :
    observe cfg before observation = before := by
  simp [observe, Sample.Eligible, ambiguous, noTimestamp]

/-- RFC 6298 sections 2.4 and 2.5: valid configuration preserves both bounds. -/
theorem bound_limits (cfg : Config.Checked) (duration : Rat) :
    (cfg.val.minimum : Rat) ≤ bound cfg duration ∧
      ∀ cap, cfg.val.maximum = some cap → bound cfg duration ≤ (cap : Rat) := by
  rcases cfg.property with ⟨_, _, initialFloor, caps⟩
  cases maximum : cfg.val.maximum with
  | none => simp only [bound, maximum, Rat.max_def]; split <;> simp_all
  | some cap =>
    have floorCap : (cfg.val.minimum : Rat) ≤ (cap : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans initialFloor (caps cap maximum).2)
    constructor
    · simp only [bound, maximum, Rat.min_def, Rat.max_def]
      split <;> split <;> grind [Rat.le_trans, Rat.le_total]
    · intro other same
      have equal : cap = other := Option.some.inj same
      subst other
      simp only [bound, maximum, Rat.min_def]
      split <;> grind [Rat.le_total]

/-- RFC 6298 sections 1 and 5: the integer timer never precedes the bounded RTO. -/
theorem timeout_conservative (cfg : Config.Checked) (duration : Rat) :
    bound cfg duration ≤ (timeout cfg duration : Rat) := by
  have rounded := Rat.le_ceil (x := bound cfg duration)
  have nonnegative : (bound cfg duration).ceil ≤
      ((bound cfg duration).ceil.toNat : Int) := by omega
  exact Rat.le_trans rounded (Rat.intCast_le_intCast.mpr nonnegative)

/-- RFC 6298 sections 2.4 and 2.5: upward timer rounding preserves integer bounds. -/
theorem timeout_limits (cfg : Config.Checked) (duration : Rat) :
    cfg.val.minimum ≤ timeout cfg duration ∧
      ∀ cap, cfg.val.maximum = some cap → timeout cfg duration ≤ cap := by
  have lower := Rat.le_trans (bound_limits cfg duration).1 (timeout_conservative cfg duration)
  constructor
  · exact Rat.natCast_le_natCast.mp lower
  · intro cap maximum
    have upper := Rat.ceil_le_iff.mpr ((bound_limits cfg duration).2 cap maximum)
    unfold timeout
    omega

/-- RFC 6298 sections 2.1, 2.4 and 2.5: admission succeeds exactly for valid settings. -/
theorem check_accepts (cfg : Config) :
    (Config.check cfg).isSome = true ↔ cfg.Valid := by
  simp [Config.check]

end Tcp

namespace Quic

/-- RFC 9002 section 4.1: RTT state is shared across the three spaces. -/
inductive Space where
  | initial | handshake | application
  deriving DecidableEq, Repr

/-- RFC 9002 sections 5.3, 6.1.2 and 6.2.2: initial RTT and clock resolution.
A remembered same-network RTT or a measured Retry RTT may replace 333 ms.
An observed RTT can quantize to zero; timer granularity still keeps PTO positive. -/
structure Config where
  initialRtt : Nat := 333
  granularity : Nat := 1
  deriving DecidableEq, Repr

/-- RFC 9002 sections 6.2.1 and 6.2.2: timers must have positive resolution. -/
def Config.Valid (cfg : Config) : Prop := 0 < cfg.granularity

/-- RFC 9002 sections 5 and 6.2.1: one path's estimates and a shared backoff. -/
structure State where
  sampled : Bool := false
  latest : Nat := 0
  minimum : Nat := 0
  smoothed : Nat := 333
  variation : Nat := 167
  count : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 9002 sections 5.3 and 6.2.2: no observed minimum exists before sampling. -/
def initial (cfg : Config) : State :=
  { smoothed := cfg.initialRtt, variation := ceilDiv cfg.initialRtt 2 }

/-- RFC 9002 section 5.3: the two explicit per-sample MAY choices. -/
structure Choice where
  ignoreInitialDelay : Bool := false
  skipUndercut : Bool := false
  deriving DecidableEq, Repr

/-- RFC 9002 section 5.3: only Initial delay can be ignored; Handshake delay
is still useful, even though it does not contribute to Handshake PTO. -/
def usedDelay (choice : Choice) (space : Space) (confirmed : Bool)
    (delay maxAckDelay : Nat) : Nat :=
  if space = .initial && choice.ignoreInitialDelay then 0
  else if confirmed then min delay maxAckDelay else delay

/-- RFC 9002 section 5.3: equality with the minimum permits subtraction. -/
def adjusted (sample minimum delay : Nat) : Nat :=
  if minimum + delay ≤ sample then sample - delay else sample

/-- RFC 9002 sections 5.2 and 5.3: update latest and minimum even when the
pre-confirmation MAY skips the moving averages. The first sample ignores ACK
delay. Subsequent variation uses the old smoothed RTT, as in the verified
RFC Editor correction to section 5.3 and Appendix A.7. -/
def update (before : State) (choice : Choice) (space : Space) (confirmed : Bool)
    (sample delay maxAckDelay : Nat) : State :=
  if !before.sampled then
    { before with
      sampled := true
      latest := sample
      minimum := sample
      smoothed := sample
      variation := sample / 2 }
  else
    let minimum := min before.minimum sample
    let used := usedDelay choice space confirmed delay maxAckDelay
    if !confirmed && choice.skipUndercut && decide (sample < minimum + used) then
      { before with latest := sample, minimum }
    else
      let value := adjusted sample minimum used
      let smoothed := (7 * before.smoothed + value) / 8
      { before with
        latest := sample
        minimum
        smoothed
        variation := (3 * before.variation + distance before.smoothed value) / 4 }

/-- RFC 9002 sections 5.1 and 5.3: an actual sent packet in an ACK's space. -/
structure Packet where
  number : Nat
  path : Nat
  sentAt : Nat
  eliciting : Bool
  deriving DecidableEq, Repr

/-- RFC 9002 sections 5.1 and 5.3: engine observations, not success verdicts.
`numbers` is the decoded ACK coverage; `previous` is prior acknowledgment
history for this packet number space. A path change supplies a fresh state. -/
structure Ack where
  space : Space
  path : Nat
  largest : Nat
  numbers : List Nat
  previous : List Nat
  sent : List Packet
  receivedAt : Nat
  processedAt : Nat
  delayedForKeys : Bool := false
  confirmed : Bool := false
  delay : Nat := 0
  maxAckDelay : Nat := 25
  client : Bool := false
  peerValidated : Bool := false
  deriving DecidableEq, Repr

/-- RFC 9002 section 5.1: actual newly acknowledged sent packets. -/
def newlyAcknowledged (ack : Ack) : List Packet :=
  ack.sent.filter (fun packet => decide (packet.number ∈ ack.numbers ∧ packet.number ∉ ack.previous))

/-- RFC 9002 sections 5.1 and 5.3: use only the largest packet's time, on
the current path, and require a newly acknowledged ack-eliciting packet.
Malformed chronology or inconsistent ACK coverage yields no sample. The
codec and connection separately reject acknowledgments of unsent numbers. -/
def sample (ack : Ack) : Option Nat :=
  if ack.receivedAt > ack.processedAt then none else
  if ack.largest ∉ ack.numbers then none else
  if ack.numbers.any (fun number => decide (ack.largest < number)) then none else
  if ack.largest ∈ ack.previous then none else
  if !(newlyAcknowledged ack).any (·.eliciting) then none else
  match ack.sent.find? (fun packet => packet.number == ack.largest) with
  | none => none
  | some packet =>
    if packet.path != ack.path then none else
    if ack.receivedAt < packet.sentAt then none else
    if !ack.confirmed && ack.delayedForKeys then some (ack.receivedAt - packet.sentAt)
    else some (ack.processedAt - packet.sentAt)

/-- RFC 9002 section 6.2.1: reset only on a new acknowledgment; a client still
unsure of server address validation retains backoff. `peerValidated` is the
client's knowledge that the server completed validation, not local validation
of the server's address. Receiving Initial ACKs alone cannot establish it. -/
def acknowledgedCount (before : State) (ack : Ack) : Nat :=
  if (newlyAcknowledged ack).isEmpty then before.count
  else if ack.client && !ack.peerValidated then before.count else 0

/-- RFC 9002 sections 5 and 6.2.1: a non-sampling ACK may still reset PTO
backoff. All spaces update the same path state. -/
def receive (before : State) (choice : Choice) (ack : Ack) : State :=
  let next := match sample ack with
    | none => before
    | some value => update before choice ack.space ack.confirmed value ack.delay ack.maxAckDelay
  { next with count := acknowledgedCount before ack }

/-- RFC 9002 section 5.2: a distinct refresh event, recommended after
persistent congestion and permitted at other infrequent observation points.
The engine supplies the newest sample from its actual observation history. -/
def refreshMinimum (before : State) (newest : Nat) : State :=
  { before with minimum := newest }

/-- RFC 9002 section 6.2.1: zero ACK-delay allowance outside confirmed
Application Data. The same exponential factor applies across all spaces. -/
def pto (cfg : Config) (before : State) (space : Space)
    (confirmed : Bool) (maxAckDelay : Nat) : Nat :=
  (before.smoothed + max (4 * before.variation) cfg.granularity +
    if space = .application ∧ confirmed = true then maxAckDelay else 0) * 2 ^ before.count

/-- RFC 9002 section 6.2.1: expiry changes only the shared backoff count. -/
def expire (before : State) : State := { before with count := before.count + 1 }

/-- RFC 9002 section 6.2.1: an eligible space's last ack-eliciting send time.
The engine removes entries when keys are discarded or no such packet remains. -/
structure TimerCandidate where
  space : Space
  lastSent : Nat
  deriving DecidableEq, Repr

/-- RFC 9002 section 6.2.1: Application Data cannot arm PTO before confirmation. -/
def eligibleTimer (confirmed : Bool) (candidate : TimerCandidate) : Bool :=
  candidate.space != .application || confirmed

/-- RFC 9002 section 6.2.1: time-threshold loss detection takes priority;
otherwise select the earliest absolute eligible deadline, not the shortest
period. Ties select the earlier list entry, an allowed implementation choice. -/
def arm (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (lossTimer : Option Nat) (candidates : List TimerCandidate) : Option (Space × Nat) :=
  if lossTimer.isSome then none else
  candidates.foldl (fun selected candidate =>
    if !eligibleTimer confirmed candidate then selected else
    let deadline := candidate.lastSent + pto cfg before candidate.space confirmed maxAckDelay
    match selected with
    | none => some (candidate.space, deadline)
    | some (_, earlier) =>
      if deadline < earlier then some (candidate.space, deadline) else selected) none

/-- RFC 9002 section 5.3: the adjusted sample stays at or above min_rtt. -/
theorem adjusted_floor (sample minimum delay : Nat) (floor : minimum ≤ sample) :
    minimum ≤ adjusted sample minimum delay := by
  unfold adjusted
  split <;> omega

/-- RFC 9002 section 5.1: an ACK without a new ack-eliciting packet never
produces a sample, regardless of its delay, largest packet or chronology. -/
theorem sample_requires_eliciting (ack : Ack)
    (absent : (newlyAcknowledged ack).any (·.eliciting) = false) : sample ack = none := by
  simp [sample, absent]

/-- RFC 9002 section 5.2: every sample sets the exact unadjusted minimum. -/
theorem update_minimum (before : State) (choice : Choice) (space : Space)
    (confirmed : Bool) (sample delay maxAckDelay : Nat) :
    (update before choice space confirmed sample delay maxAckDelay).minimum =
      if before.sampled then min before.minimum sample else sample := by
  simp only [update]
  split <;> rename_i h
  · simp_all
  · split <;> simp_all

/-- RFC 9002 section 6.2.1: timeout doubles the entire PTO in every space. -/
theorem pto_doubles (cfg : Config) (before : State) (space : Space)
    (confirmed : Bool) (maxAckDelay : Nat) :
    pto cfg (expire before) space confirmed maxAckDelay =
      2 * pto cfg before space confirmed maxAckDelay := by
  simp [pto, expire, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

/-- RFC 9002 section 6.2.1: a positive clock resolution prevents zero PTO. -/
theorem pto_granularity (cfg : Config) (before : State) (space : Space)
    (confirmed : Bool) (maxAckDelay : Nat) :
    cfg.granularity ≤ pto cfg before space confirmed maxAckDelay := by
  have positive : 1 ≤ 2 ^ before.count := Nat.one_le_two_pow
  have floor : cfg.granularity ≤ before.smoothed + max (4 * before.variation) cfg.granularity +
      (if space = .application ∧ confirmed = true then maxAckDelay else 0) := by
    have := Nat.le_max_right (4 * before.variation) cfg.granularity
    omega
  exact Nat.le_trans floor (Nat.le_mul_of_pos_right _ positive)

/-- RFC 9002 section 6.2.1: a valid clock gives positive PTO even when the
initial or measured RTT quantizes to zero milliseconds. -/
theorem pto_positive (cfg : Config) (valid : cfg.Valid) (before : State) (space : Space)
    (confirmed : Bool) (maxAckDelay : Nat) :
    0 < pto cfg before space confirmed maxAckDelay :=
  Nat.lt_of_lt_of_le valid (pto_granularity cfg before space confirmed maxAckDelay)

end Quic

/-! RFC 6298 contains no published numerical estimator vectors. The following
are worked examples of sections 2 to 5, including the existing TCP engine's
one-second then three-second example, converted to milliseconds. -/

example : Tcp.Config.Valid {} := by simp [Tcp.Config.Valid]
example : (Tcp.initial Tcp.Config.defaults).rto = 1000 := by decide
example :
    let first := Tcp.measure Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) 1000
    let next := Tcp.measure Tcp.Config.defaults first 3000
    first.estimate = some (1000, 500) ∧ first.rto = 3000 ∧
      next.estimate = some (1250, 875) ∧ next.rto = 4750 := by decide +kernel
example : (Tcp.measure Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) 1).estimate =
      some (1, 1 / 2) ∧
    (Tcp.measure Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) 0).rto = 1000 := by decide +kernel
example : Tcp.bound ⟨{ maximum := none }, by decide⟩ 120000 = 120000 ∧
    Tcp.bound Tcp.Config.defaults 120000 = 60000 ∧
    ¬ Tcp.Config.Valid { maximum := some 59999 } := by decide
example : Tcp.observe Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) ⟨10, 110, true, false⟩ =
      Tcp.initial Tcp.Config.defaults ∧
    (Tcp.observe Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults)
      ⟨10, 110, true, true⟩).estimate = some (100, 50) := by decide +kernel
example : Tcp.observe Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults)
    ⟨110, 10, false, false⟩ = Tcp.initial Tcp.Config.defaults := by decide
example : ¬ Tcp.Selection [⟨10, 110, false, false⟩] [] := by
  simp [Tcp.Selection, Tcp.Sample.Eligible]
example : ¬ Tcp.Selection [⟨10, 110, true, false⟩] [⟨10, 110, true, false⟩] := by
  simp [Tcp.Selection, Tcp.Sample.Eligible]
example : (Tcp.expire Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) true).rto = 2000 ∧
    (Tcp.beginData (Tcp.expire Tcp.Config.defaults (Tcp.initial Tcp.Config.defaults) true)).rto = 3000 ∧
    (Tcp.expire Tcp.Config.defaults { rto := 40000 } false).rto = 60000 := by decide +kernel

/-- RFC 6298 sections 2.2 and 2.3: consecutive millisecond samples retain
the fractional mean and variation needed by later updates. -/
private def increasingSamples : Tcp.State :=
  ((List.range 21).map (1000 + ·)).foldl (Tcp.measure Tcp.Config.defaults)
    (Tcp.initial Tcp.Config.defaults)

example : increasingSamples.rto = 1049 ∧
    Tcp.mayRetransmit 1048 0 increasingSamples.rto = false ∧
    Tcp.mayRetransmit 1049 0 increasingSamples.rto = true := by decide +kernel

example :
    let estimate := increasingSamples.estimate.getD (0, 0)
    increasingSamples.estimate.isSome = true ∧
      1048 < Tcp.rawRto Tcp.Config.defaults estimate.1 estimate.2 ∧
      Tcp.rawRto Tcp.Config.defaults estimate.1 estimate.2 < 1049 := by decide +kernel

example : Tcp.Config.check { maximum := some 0 } = none ∧
    Tcp.Config.check { maximum := some 59999 } = none ∧
    Tcp.Config.check { granularity := 0 } = none ∧
    Tcp.Config.check { minimum := 999 } = none ∧
    Tcp.Config.check { initialRto := 999 } = none ∧
    Tcp.Config.check { initialRto := 60001 } = none ∧
    (Tcp.Config.check {}).isSome = true ∧
    (Tcp.Config.check { maximum := none }).isSome = true := by decide +kernel
example : Tcp.clear { estimate := some (100, 50), rto := 4000, backoffs := 2 } true =
    { estimate := none, rto := 4000, backoffs := 2 } ∧
    (Tcp.clear { estimate := some (100, 50), backoffs := 1 } true).estimate = some (100, 50) := by decide
example : Tcp.mayRetransmit 1099 100 1000 = false ∧
    Tcp.mayRetransmit 1100 100 1000 = true ∧ Tcp.mayRetransmit 99 100 1000 = false := by decide
example : Tcp.timer none 10 1000 .dataSent = some 1010 ∧
    Tcp.timer (some 50) 10 1000 .dataSent = some 50 ∧
    Tcp.timer (some 50) 10 1000 (.acknowledgment true true) = some 1010 ∧
    Tcp.timer (some 50) 10 1000 (.acknowledgment true false) = none := by decide

/-! RFC 9002 section 6.2.2's 333 ms initial RTT gives approximately one
second PTO; the explicit initial-half rounding here gives 1001 ms. Section
7.6.3's published example assumes smoothed_rtt + max(4*rttvar, granularity)
+ max_ack_delay = 2; the second check instantiates that equation in seconds
converted to milliseconds. Other checks below are additional worked cases. -/

example : Quic.Config.Valid {} := by simp [Quic.Config.Valid]
example : ¬ Quic.Config.Valid { initialRtt := 0, granularity := 0 } := by
  simp [Quic.Config.Valid]
example : Quic.Config.Valid { initialRtt := 0 } ∧
    Quic.pto { initialRtt := 0 } (Quic.initial { initialRtt := 0 }) .initial false 0 = 1 := by
  constructor
  · simp [Quic.Config.Valid]
  · decide
example : Quic.initial {} = { smoothed := 333, variation := 167 } ∧
    Quic.pto {} (Quic.initial {}) .initial false 25 = 1001 := by decide
example : Quic.pto {} { smoothed := 1000, variation := 250 } .application true 0 = 2000 ∧
    3 * Quic.pto {} { smoothed := 1000, variation := 250 } .application true 0 = 6000 := by decide
example : ackDelayMillis 3 125 = 1 ∧ ackDelayMillis 3 124 = 0 := by decide
example : Quic.usedDelay {} .application true 90 25 = 25 ∧
    Quic.usedDelay {} .handshake false 90 25 = 90 ∧
    Quic.usedDelay { ignoreInitialDelay := true } .initial true 90 25 = 0 := by decide
example : Quic.adjusted 100 90 10 = 90 ∧ Quic.adjusted 100 90 11 = 100 := by decide
example :
    let first := Quic.update (Quic.initial {}) {} .application true 100 99 25
    let next := Quic.update first {} .application true 200 0 25
    first.minimum = 100 ∧ first.smoothed = 100 ∧ first.variation = 50 ∧
      next.smoothed = 112 ∧ next.variation = 62 ∧ next.variation ≠ 59 := by decide
example :
    let before : Quic.State :=
      { sampled := true, latest := 100, minimum := 100, smoothed := 100, variation := 50 }
    Quic.update before { skipUndercut := true } .handshake false 50 10 25 =
      { before with latest := 50, minimum := 50 } := by decide
example : Quic.pto {} { count := 2 } .handshake true 25 = 4004 ∧
    Quic.pto {} { count := 2 } .application true 25 = 4104 := by decide
example : Quic.arm {} {} false 25 none [.mk .application 0] = none ∧
    Quic.arm {} {} true 25 (some 10) [.mk .handshake 0] = none ∧
    Quic.arm {} {} false 25 none [.mk .initial 20, .mk .handshake 10] =
      some (.handshake, 1011) := by decide

/-- RFC 9002 section 5.1: the largest packet may be ACK-only. -/
private def ackExample : Quic.Ack :=
  { space := .handshake, path := 0, largest := 2, numbers := [1, 2], previous := [],
    sent := [⟨1, 0, 10, true⟩, ⟨2, 0, 20, false⟩], receivedAt := 120, processedAt := 150 }

example : Quic.sample ackExample = some 130 ∧
    Quic.sample { ackExample with delayedForKeys := true } = some 100 ∧
    Quic.sample { ackExample with previous := [2] } = none ∧
    Quic.sample { ackExample with numbers := [2] } = none ∧
    Quic.sample { ackExample with path := 1 } = none := by decide
example : Quic.acknowledgedCount { count := 3 } { ackExample with client := true } = 3 ∧
    Quic.acknowledgedCount { count := 3 } { ackExample with client := true, peerValidated := true } = 0 ∧
    Quic.acknowledgedCount { count := 3 } { ackExample with previous := [1, 2] } = 3 := by decide

#print axioms Tcp.select_lawful
#print axioms Tcp.karn
#print axioms Tcp.bound_limits
#print axioms Tcp.timeout_conservative
#print axioms Tcp.timeout_limits
#print axioms Tcp.check_accepts
#print axioms Quic.adjusted_floor
#print axioms Quic.sample_requires_eliciting
#print axioms Quic.update_minimum
#print axioms Quic.pto_doubles
#print axioms Quic.pto_granularity
#print axioms Quic.pto_positive

/-! Implementation obligations. The adapter supplies only representation
conversion. Each operation is total on every representable input; malformed
observations use the specified unchanged-state or no-sample outcome. The
engine retains responsibility for truthful transmission history, calling
selection each RTT, and enforcing the retransmission guard on actual sends.
These structures are requirements for future translation proofs, not claims
that a Rust implementation has already been proved. -/

/-- RFC 6298 sections 2 to 5: callable operations of the shared TCP helper. -/
structure TcpImplementation where
  check : Tcp.Config → Option Tcp.Config.Checked
  initial : Tcp.Config.Checked → Tcp.State
  observe : Tcp.Config.Checked → Tcp.State → Tcp.Sample → Tcp.State
  select : List Tcp.Sample → List Tcp.Sample
  expire : Tcp.Config.Checked → Tcp.State → Bool → Tcp.State
  beginData : Tcp.State → Tcp.State
  clear : Tcp.State → Bool → Tcp.State
  mayRetransmit : Nat → Nat → Nat → Bool
  timer : Option Nat → Nat → Nat → Tcp.TimerEvent → Option Nat

/-- RFC 9002 sections 5 and 6.2.1: callable operations of the shared QUIC helper. -/
structure QuicImplementation where
  initial : Quic.Config → Quic.State
  receive : Quic.State → Quic.Choice → Quic.Ack → Quic.State
  refreshMinimum : Quic.State → Nat → Quic.State
  pto : Quic.Config → Quic.State → Quic.Space → Bool → Nat → Nat
  expire : Quic.State → Quic.State
  arm : Quic.Config → Quic.State → Bool → Nat → Option Nat →
    List Quic.TimerCandidate → Option (Quic.Space × Nat)
  ackDelayMillis : Nat → Nat → Nat

/-- RFC 6298 sections 2 to 5 and RFC 9002 sections 5 and 6.2.1: the closing
contract. A translation proof must discharge every field using the real code.
Selection is relational because the RFC permits different lawful policies. -/
structure Conforms (tcp : TcpImplementation) (quic : QuicImplementation) : Prop where
  tcpCheck : ∀ cfg, tcp.check cfg = Tcp.Config.check cfg
  tcpInitial : ∀ cfg, tcp.initial cfg = Tcp.initial cfg
  tcpObserve : ∀ cfg before observation,
    tcp.observe cfg before observation = Tcp.observe cfg before observation
  tcpSelect : ∀ available, Tcp.Selection available (tcp.select available)
  tcpExpire : ∀ cfg before syn, tcp.expire cfg before syn = Tcp.expire cfg before syn
  tcpBeginData : ∀ before, tcp.beginData before = Tcp.beginData before
  tcpClear : ∀ before forget, tcp.clear before forget = Tcp.clear before forget
  tcpRetransmit : ∀ now last rto,
    tcp.mayRetransmit now last rto = Tcp.mayRetransmit now last rto
  tcpTimer : ∀ deadline now rto event,
    tcp.timer deadline now rto event = Tcp.timer deadline now rto event
  quicInitial : ∀ cfg, quic.initial cfg = Quic.initial cfg
  quicReceive : ∀ before choice ack, quic.receive before choice ack = Quic.receive before choice ack
  quicRefresh : ∀ before newest,
    quic.refreshMinimum before newest = Quic.refreshMinimum before newest
  quicPto : ∀ cfg before space confirmed delay,
    quic.pto cfg before space confirmed delay = Quic.pto cfg before space confirmed delay
  quicExpire : ∀ before, quic.expire before = Quic.expire before
  quicArm : ∀ cfg before confirmed delay loss candidates,
    quic.arm cfg before confirmed delay loss candidates =
      Quic.arm cfg before confirmed delay loss candidates
  quicAckDelay : ∀ exponent field,
    quic.ackDelayMillis exponent field = ackDelayMillis exponent field

end RttSpec
