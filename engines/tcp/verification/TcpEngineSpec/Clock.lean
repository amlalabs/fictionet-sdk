import TcpEngineSpec
import TcpEngineSpec.Timers

/-!
The engine stores whole-millisecond clocks and bounded fixed-precision RTT
endpoints. Rational values below are proof observations of RFC 6298's
exact recurrence; they are not fields in the live TCP state.
-/

namespace TcpSpec

def Rtt.Refines (r : Rtt) (exact : RttSpec.Tcp.State) : Prop :=
  RttSpec.Precision.ContainsEstimate r.estimate exact.estimate ∧ exact.rto ≤ r.rto

theorem sampleRtt_settings (r : Rtt) (sample : Tick) :
    (sampleRtt r sample).settings = r.settings := rfl

/-- Every measured update encloses the exact old-mean recurrence and
chooses a timeout no earlier than the exact, rounded RFC timeout. -/
theorem sampleRtt_refines (r : Rtt) (exact : RttSpec.Tcp.State) (sample : Tick)
    (before : r.Refines exact) :
    (sampleRtt r sample).Refines (RttSpec.Tcp.measure r.settings exact sample) := by
  have contains := RttSpec.Precision.measure_contains r.settings exact r.estimate sample before.1
  refine ⟨contains, ?_⟩
  cases he : exact.estimate with
  | none =>
    have contained : (RttSpec.Precision.update r.estimate sample).Contains
        sample ((sample : Rat) / 2) := by
      simpa [RttSpec.Tcp.measure, he, RttSpec.Precision.ContainsEstimate] using contains
    simpa only [RttSpec.Tcp.measure, sampleRtt, he] using
      RttSpec.Precision.timeout_refines r.settings _ _ _ contained
  | some pair =>
    have contained : (RttSpec.Precision.update r.estimate sample).Contains
        ((7 * pair.1 + sample) / 8)
        ((3 * pair.2 + max (pair.1 - sample) ((sample : Rat) - pair.1)) / 4) := by
      simpa [RttSpec.Tcp.measure, he, RttSpec.Precision.ContainsEstimate] using contains
    simpa only [RttSpec.Tcp.measure, sampleRtt, he] using
      RttSpec.Precision.timeout_refines r.settings _ _ _ contained

theorem boundRto_shared (r : Rtt) (duration : Tick) :
    boundRto r duration = RttSpec.Tcp.timeout r.settings duration := by
  rw [RttSpec.Tcp.timeout_nat]
  cases hc : r.ceiling <;> simp [boundRto, Rtt.settings, hc]

theorem boundRto_monotone (r : Rtt) {a b : Tick} (le : a ≤ b) :
    boundRto r a ≤ boundRto r b := by
  cases hc : r.ceiling with
  | none => simpa only [boundRto, hc] using max_le_max_left 1000 le
  | some cap => simpa only [boundRto, hc] using
      min_le_min_left (max 60000 cap) (max_le_max_left 1000 le)

/-- Doubling the conservative timer does not get ahead of the reference
timer, including the RFC-permitted maximum. -/
theorem backoff_refines (r : Rtt) (exact : RttSpec.Tcp.State) (syn : Bool)
    (before : r.Refines exact) :
    ({ r with rto := boundRto r (2 * r.rto) } : Rtt).Refines
      (RttSpec.Tcp.expire r.settings exact syn) := by
  refine ⟨before.1, ?_⟩
  change RttSpec.Tcp.timeout r.settings (2 * (exact.rto : Rat)) ≤ boundRto r (2 * r.rto)
  have cast : 2 * (exact.rto : Rat) = ((2 * exact.rto : Nat) : Rat) := by
    simp
  rw [cast, ← boundRto_shared]
  exact boundRto_monotone r (Nat.mul_le_mul_left 2 before.2)

/-- The connection's clock state against the exact RFC 6298 state: the RTT
estimate and timeout refine it, and whenever the exact state has recorded a
SYN expiry below three seconds (rule 5.7), the connection has recorded a SYN
retransmission (`Tcb.synRetransmitted`), which is what `finishHandshake`
reads. -/
def Tcb.ClockRefines (t : Tcb) (exact : RttSpec.Tcp.State) : Prop :=
  t.rtt.Refines exact ∧ (exact.shortSynTimeout = true → t.synRetransmitted = true)

/-- RFC 6298 section 5.7: `finishHandshake` raises the RTO to three seconds
whenever a SYN was retransmitted. The shared `RttSpec.Tcp.beginData` raises
it only after a SYN expiry while the RTO was below three seconds. The
engine's rule is never earlier: the pairing in `Tcb.ClockRefines` says the
shared rule raising implies the engine raising, and raising more often only
lengthens the timer. Afterwards the exact state has no pending SYN expiry,
so the pairing holds again. -/
theorem finishHandshake_refines (t : Tcb) (c : Choice) (exact : RttSpec.Tcp.State)
    (paired : t.ClockRefines exact) :
    (finishHandshake t c).ClockRefines (RttSpec.Tcp.beginData exact) := by
  have below := paired.1.2
  refine ⟨⟨?_, ?_⟩, fun short => absurd short (by simp [RttSpec.Tcp.beginData])⟩
  · unfold finishHandshake
    split
    · exact paired.1.1
    · exact paired.1.1
  · change (if exact.shortSynTimeout then max 3000 exact.rto else exact.rto) ≤
      (finishHandshake t c).rtt.rto
    unfold finishHandshake
    cases raised : t.synRetransmitted
    · have short : exact.shortSynTimeout = false := by
        cases h : exact.shortSynTimeout
        · rfl
        · exact absurd (paired.2 h) (by simp [raised])
      simp only [short, Bool.false_eq_true, ↓reduceIte]
      exact below
    · simp only [↓reduceIte]
      change _ ≤ max 3000 t.rtt.rto
      split
      · exact max_le_max_left 3000 below
      · exact le_trans below (le_max_right _ _)

/-- RFC 6298 section 2.1: a new SYN starts from the configured initial RTO
with no estimate and no SYN expiry, on both sides of the pairing. -/
theorem startSyn_clock (t : Tcb) (iss : Int) (passive : Bool) :
    (startSyn t iss passive).1.ClockRefines { rto := t.initialRto } :=
  ⟨⟨trivial, le_refl _⟩, fun short => by simp at short⟩

/-- A measurement keeps the pairing: RFC 6298 section 3 updates the
estimate and leaves the SYN-expiry record alone. -/
theorem sampleRtt_clock (t : Tcb) (exact : RttSpec.Tcp.State) (sample : Tick)
    (paired : t.ClockRefines exact) :
    ({ t with rtt := sampleRtt t.rtt sample } : Tcb).ClockRefines
      (RttSpec.Tcp.measure t.rtt.settings exact sample) :=
  ⟨sampleRtt_refines t.rtt exact sample paired.1, paired.2⟩

theorem retransmitHead_clock (t : Tcb) :
    (retransmitHead t).1.rtt = t.rtt ∧
      (retransmitHead t).1.synRetransmitted = t.synRetransmitted := by
  unfold retransmitHead
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    repeat' first | exact ⟨rfl, rfl⟩ | split

/-- RFC 6298 rules 5.5 and 5.7, through the actual timer service: when
`poll` takes its retransmission-timeout branch (the earlier deadlines are
not due and the timer is), the pairing holds against the exact `expire` of
the shared state, with the SYN flag `poll` itself reads from the head of
the retransmission queue. When the engine takes the MAY of RFC 6298
section 5 and clears SRTT and RTTVAR (`Choice.clearRtt`), the exact state
forgets its estimate too. -/
theorem poll_expire_clock (t : Tcb) (c : Choice) (exact : RttSpec.Tcp.State)
    (paired : t.ClockRefines exact)
    (notPending : ¬(t.state = .pending ∧ due t.now t.pendingUntil = true))
    (notApplication : due t.now t.applicationDeadline = false)
    (notUser : ¬(failureReady t = true ∧ due t.now t.userDeadline = true))
    (notTimeWait : ¬(t.state = .timeWait ∧ due t.now t.timeWaitUntil = true))
    (expiry : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext) :
    let expired := RttSpec.Tcp.expire t.rtt.settings exact
      (t.outstanding.head?.any (fun s => s.syn))
    (poll t c).1.ClockRefines
      (if c.clearRtt = true ∧ t.outstanding.head?.any (fun s => s.timeoutSent) = true
        then { expired with estimate := none } else expired) := by
  intro expired
  have backed := backoff_refines t.rtt exact (t.outstanding.head?.any (fun s => s.syn)) paired.1
  unfold poll
  simp only [notPending, notApplication, notUser, notTimeWait, expiry, Bool.false_eq_true,
    and_self, ↓reduceIte]
  unfold Tcb.ClockRefines
  dsimp only
  rw [(retransmitHead_clock _).1, (retransmitHead_clock _).2]
  dsimp only
  have flag : expired.shortSynTimeout = true →
      (t.synRetransmitted || t.outstanding.head?.any (fun s => s.syn)) = true := by
    intro short
    simp only [expired, RttSpec.Tcp.expire, Bool.or_eq_true, Bool.and_eq_true] at short
    rcases short with old | ⟨syn, _⟩
    · simp [paired.2 old]
    · simp [syn]
  split
  · exact ⟨⟨trivial, backed.2⟩, flag⟩
  · exact ⟨backed, flag⟩

theorem sampleRtt_bounded (r : Rtt) (sample : Tick)
    (bounded : ∀ e, r.estimate = some e → e.Bounded)
    (fits : sample < 2 ^ 64) :
    ∀ e, (sampleRtt r sample).estimate = some e → e.Bounded := by
  intro e he
  cases he
  cases old : r.estimate with
  | none => exact RttSpec.Precision.first_bounded sample fits
  | some estimate => exact RttSpec.Precision.next_bounded estimate sample (bounded estimate old) fits

theorem sampleRtt_tight (r : Rtt) (sample : Tick)
    (tight : ∀ e, r.estimate = some e → e.Tight) :
    ∀ e, (sampleRtt r sample).estimate = some e → e.Tight := by
  intro e he
  cases he
  cases old : r.estimate with
  | none => exact RttSpec.Precision.first_tight sample
  | some estimate => exact RttSpec.Precision.next_tight estimate sample (tight estimate old)

/-- The tick transition consumes the supplied milliseconds without a
second conversion or truncation. -/
theorem advance_milliseconds (t : Tcb) (elapsed : Nat) :
    (advance t (t.now + elapsed)).now = t.now + elapsed := by
  simp [advance]

theorem rto_floor (r : Rtt) (sample : Tick) : 1000 ≤ (sampleRtt r sample).rto := by
  simp only [sampleRtt, RttSpec.Precision.timeout, Rtt.settings]
  cases r.ceiling <;> simp

/-- The shared precision regression also passes through the actual TCP
update function, with the same final upward rounding. -/
example : (((List.range 21).map (1000 + ·)).foldl sampleRtt {}).rto = 1049 := by
  decide +kernel

example : (step { state := .established, keepAlive := true, keepAt := some 7200000 }
    {} 7199999 .poll).2 = [] := by decide +kernel

#print axioms sampleRtt_refines
#print axioms backoff_refines
#print axioms finishHandshake_refines
#print axioms poll_expire_clock
#print axioms startSyn_clock
#print axioms sampleRtt_bounded
#print axioms sampleRtt_tight
#print axioms rto_floor

namespace Clock

/-- Millisecond clock arithmetic agrees with the unbounded specification
only before the machine clock wraps. This premise also covers a deadline
formed by adding a duration to the current time. -/
theorem add_exact (now duration : UInt64)
    (fits : now.toNat + duration.toNat < 2 ^ 64) :
    (now + duration).toNat = now.toNat + duration.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]

/-- Subtraction is used only for forward observations of one clock. -/
theorem elapsed_exact (before after : UInt64) (forward : before ≤ after) :
    before.toNat + (after - before).toNat = after.toNat := by
  rw [UInt64.toNat_sub_of_le after before forward]
  exact Nat.add_sub_of_le (UInt64.le_iff_toNat_le.mp forward)

/-- Every actual public tick supplied by a machine duration has the exact
machine result and bounded output count, under the visible no-wrap premise.
The premise does not establish bounds on subsequently armed deadlines. -/
theorem tick_exact {src : IssSource} {s next : Engine} (now elapsed : UInt64)
    (clock : s.tcb.now = now.toNat)
    (fits : now.toNat + elapsed.toNat < 2 ^ 64)
    (taken : EngineStep src s (.tick elapsed.toNat) .none next) :
    next.tcb.now = (now + elapsed).toNat ∧ next.tcb.now < 2 ^ 64 ∧
      next.ipQueue.length + next.userQueue.length ≤
        s.ipQueue.length + s.userQueue.length + 4 := by
  cases taken with
  | tick _ _ _ timers =>
    have time := timerAdvance_now timers
    rw [clock] at time
    exact ⟨time.trans (add_exact now elapsed fits).symm, time ▸ fits,
      timerAdvance_outputs timers⟩

/-- A forward machine clock observation constructs a complete public tick.
The machine subtraction, semantic elapsed interval and resulting clock
agree even at the last representable value. -/
theorem tick_to (src : IssSource) (s : Engine) (before after : UInt64)
    (clock : s.tcb.now = before.toNat) (forward : before ≤ after)
    (batch : s.tcb.batchPending = false) :
    ∃ next, EngineStep src s (.tick (after - before).toNat) .none next ∧
      next.tcb.now = after.toNat ∧
      next.ipQueue.length + next.userQueue.length ≤
        s.ipQueue.length + s.userQueue.length + 4 := by
  have time : s.tcb.now + (after - before).toNat = after.toNat := by
    rw [clock, elapsed_exact before after forward]
  obtain ⟨next, timers⟩ := timer_enabled s after.toNat
    (by rw [clock]; exact UInt64.le_iff_toNat_le.mp forward)
  exact ⟨next, .tick s next _ batch (time.symm ▸ timers),
    timerAdvance_now timers, timerAdvance_outputs timers⟩

/-- Encoding an advertised wake is exact under the clock horizon. Its
machine subtraction constructs the actual timer-service transition, not
an unrelated clock-only step. An out-of-range wake must not be truncated
or silently turned into no wake by a future machine implementation. -/
theorem wake_service (src : IssSource) {s : Engine} (now : UInt64) {moment : Tick}
    (clock : s.tcb.now = now.toNat) (wake : timerWake s = some moment)
    (fits : moment < 2 ^ 64) :
    let deadline := UInt64.ofNat moment
    deadline.toNat = moment ∧ now ≤ deadline ∧
      ∃ next, EngineStep src s (.tick (deadline - now).toNat) .none next ∧
        next.tcb.now = deadline.toNat ∧
        ∃ choice, Allowed s.tcb choice ∧
          next = enqueue s (step s.tcb choice deadline.toNat .poll) := by
  dsimp only
  have encoded : (UInt64.ofNat moment).toNat = moment :=
    UInt64.toNat_ofNat_of_lt' fits
  have forward : now ≤ UInt64.ofNat moment := by
    obtain ⟨_, _, _, _, time, _, _⟩ := timerWake_spec wake
    rw [UInt64.le_iff_toNat_le, encoded, ← clock, time]
    exact le_max_left _ _
  obtain ⟨next, taken, time, choice, allowed, result⟩ := timerWake_service src wake
  refine ⟨encoded, forward, next, ?_, ?_, choice, allowed, ?_⟩
  · simpa only [UInt64.toNat_sub_of_le _ _ forward, encoded, clock] using taken
  · exact time.trans encoded.symm
  · simpa only [encoded] using result

/-- Deadline comparisons use the same ordering as the semantic timer,
provided the deadline was formed without overflow. -/
theorem due_exact (start duration observed : UInt64)
    (fits : start.toNat + duration.toNat < 2 ^ 64) :
    due observed.toNat (some (start.toNat + duration.toNat)) =
      decide (start + duration ≤ observed) := by
  simp only [due, Option.any_some, UInt64.le_iff_toNat_le, add_exact start duration fits]

example :
    (18446744073709551615 - 18446744073709551614 : UInt64).toNat = 1 ∧
      (18446744073709551614 + 1 : UInt64).toNat = 18446744073709551615 := by
  decide +kernel

/-- Dropping the no-wrap premise makes a future deadline look due. -/
example : due 18446744073709551615 (some (18446744073709551615 + 1)) = false ∧
    decide ((18446744073709551615 + 1 : UInt64) ≤ 18446744073709551615) = true := by
  decide +kernel

#print axioms tick_exact
#print axioms tick_to
#print axioms wake_service
#print axioms due_exact

end Clock

end TcpSpec
