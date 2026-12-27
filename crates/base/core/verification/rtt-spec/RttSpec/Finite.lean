module

public import RttSpec.Precision

@[expose] public section

namespace RttSpec

theorem ceil_nat (n : Nat) : (n : Rat).ceil.toNat = n := by
  rw [← Rat.intCast_natCast, Rat.ceil_intCast]
  rfl

theorem Tcp.timeout_nat (cfg : Tcp.Config.Checked) (n : Nat) :
    Tcp.timeout cfg n = match cfg.val.maximum with
      | none => max cfg.val.minimum n
      | some cap => min cap (max cfg.val.minimum n) := by
  unfold Tcp.timeout Tcp.bound
  cases cfg.val.maximum with
  | none => simp only; rw [← Precision.cast_max, ceil_nat]
  | some cap => simp only; rw [← Precision.cast_max, ← Precision.cast_min, ceil_nat]

/-- First duration beyond every representable absolute millisecond clock. -/
def clockLimit : Nat := 2^64

namespace FiniteTcp

structure State where
  estimate : Option Precision.Estimate := none
  rto : Nat := 1000
  backoffs : Nat := 0
  shortSynTimeout : Bool := false
  deriving DecidableEq, Repr

def initial (cfg : Tcp.Config.Checked) : State := { rto := cfg.val.initialRto }

def measure (cfg : Tcp.Config.Checked) (before : State) (sample : Nat) : State :=
  let estimate := Precision.update before.estimate sample
  { before with
    estimate := some estimate
    backoffs := 0
    rto := min clockLimit (Precision.timeout cfg estimate) }

def observe (cfg : Tcp.Config.Checked) (before : State) (observation : Tcp.Sample) : State :=
  if observation.Eligible then
    measure cfg before (observation.acknowledgedAt - observation.sentAt)
  else before

def expire (cfg : Tcp.Config.Checked) (before : State) (syn : Bool) : State :=
  { before with
    rto := min clockLimit (Tcp.timeout cfg (2 * (before.rto : Rat)))
    backoffs := min 2 (before.backoffs + 1)
    shortSynTimeout := before.shortSynTimeout || (syn && decide (cfg.val.initialRto < 3000)) }

def beginData (before : State) : State :=
  { before with
    rto := if before.shortSynTimeout then 3000 else before.rto
    shortSynTimeout := false }

def clear (before : State) (forget : Bool) : State :=
  if forget && decide (2 ≤ before.backoffs) then { before with estimate := none } else before

def timer (deadline : Option Nat) (now rto idleDeadline : Nat)
    (event : Tcp.TimerEvent) : Option TimerOutcome :=
  (Tcp.timer deadline now rto event).map fun time =>
    if time < idleDeadline then .deadline time else .lifetime idleDeadline

def State.Bounded (before : State) : Prop :=
  before.rto ≤ clockLimit ∧ before.backoffs ≤ 2 ∧
    ∀ estimate, before.estimate = some estimate → estimate.Bounded

/-- The stored endpoints enclose the exact recurrence. Backoff keeps only the
three observationally distinct cases: none, once, and multiple times. Durations
beyond the clock horizon are indistinguishable before connection expiry. -/
def Refines (bounds : State) (exact : Tcp.State) : Prop :=
  (match bounds.estimate, exact.estimate with
    | none, none => True
    | some estimate, some (mean, variance) => estimate.Contains mean variance
    | _, _ => False) ∧
  min clockLimit exact.rto ≤ bounds.rto ∧
  bounds.backoffs = min 2 exact.backoffs ∧
  bounds.shortSynTimeout = exact.shortSynTimeout

theorem initial_refines (cfg : Tcp.Config.Checked) : Refines (initial cfg) (Tcp.initial cfg) := by
  simp [Refines, initial, Tcp.initial]
  omega

theorem measure_refines (cfg : Tcp.Config.Checked) (before : State) (exact : Tcp.State)
    (sample : Nat) (refines : Refines before exact) :
    Refines (measure cfg before sample) (Tcp.measure cfg exact sample) := by
  have timer := Precision.timeout_refines cfg (Precision.update before.estimate sample)
  obtain ⟨enclosed, -, -, flag⟩ := refines
  cases he : exact.estimate with
  | none =>
    cases hb : before.estimate with
    | some estimate => simp [hb, he] at enclosed
    | none =>
      have contains : (Precision.update before.estimate sample).Contains sample ((sample : Rat)/2) := by
        rw [hb]; exact Precision.first_contains sample
      have timer := timer _ _ contains
      simp only [Refines, measure, Tcp.measure, he, Nat.min_zero]
      exact ⟨contains, by omega, trivial, flag⟩
  | some pair =>
    cases hb : before.estimate with
    | none => simp [hb, he] at enclosed
    | some estimate =>
      have contains : (Precision.update before.estimate sample).Contains
          ((7*pair.1+sample)/8)
          ((3*pair.2+max (pair.1-sample) ((sample : Rat)-pair.1))/4) := by
        rw [hb]
        exact Precision.next_contains estimate _ _ sample (by simpa [hb, he] using enclosed)
      have timer := timer _ _ contains
      simp only [Refines, measure, Tcp.measure, he, Nat.min_zero]
      exact ⟨contains, by omega, trivial, flag⟩

theorem observe_refines (cfg : Tcp.Config.Checked) (before : State) (exact : Tcp.State)
    (sample : Tcp.Sample) (refines : Refines before exact) :
    Refines (observe cfg before sample) (Tcp.observe cfg exact sample) := by
  unfold observe Tcp.observe
  split
  · exact measure_refines cfg before exact _ refines
  · exact refines

theorem expire_refines (cfg : Tcp.Config.Checked) (before : State) (exact : Tcp.State)
    (syn : Bool) (refines : Refines before exact) :
    Refines (expire cfg before syn) (Tcp.expire cfg exact syn) := by
  have casts (n : Nat) : 2 * (n : Rat) = ((2*n : Nat) : Rat) := by
    simp [Rat.natCast_mul]
  simp only [Refines, expire, Tcp.expire, casts, Tcp.timeout_nat] at *
  rcases refines with ⟨estimates, timer, count, flag⟩
  refine ⟨estimates, ?_, ?_, ?_⟩
  · cases cfg.val.maximum <;> simp only <;> omega
  · omega
  · rw [flag]

theorem beginData_refines (before : State) (exact : Tcp.State)
    (refines : Refines before exact) : Refines (beginData before) (Tcp.beginData exact) := by
  simp only [Refines, beginData, Tcp.beginData] at *
  rcases refines with ⟨estimates, timer, count, flag⟩
  refine ⟨estimates, ?_, count, trivial⟩
  rw [flag]
  cases hs : exact.shortSynTimeout <;> simp_all
  unfold clockLimit; omega

theorem clear_refines (before : State) (exact : Tcp.State) (forget : Bool)
    (refines : Refines before exact) : Refines (clear before forget) (Tcp.clear exact forget) := by
  rcases refines with ⟨estimates, timer, count, flag⟩
  unfold clear Tcp.clear
  have guard : (forget && decide (2 ≤ before.backoffs)) =
      (forget && decide (2 ≤ exact.backoffs)) := by
    rw [count]
    have same : (2 ≤ min 2 exact.backoffs) ↔ 2 ≤ exact.backoffs := by omega
    simp [same]
  rw [guard]
  split
  · exact ⟨by trivial, timer, count, flag⟩
  · exact ⟨estimates, timer, count, flag⟩

/-- A finite clock never turns the horizon sentinel into permission to send. -/
theorem retransmit_refines (before : State) (exact : Tcp.State) (now last : Nat)
    (refines : Refines before exact) (clock : now < clockLimit)
    (allowed : Tcp.mayRetransmit now last before.rto = true) :
    Tcp.mayRetransmit now last exact.rto = true := by
  have timer := refines.2.1
  simp only [Tcp.mayRetransmit, decide_eq_true_eq] at *
  omega

theorem deadline_refines (before : State) (exact : Tcp.State) (idle start time : Nat)
    (refines : Refines before exact) (clock : idle < clockLimit)
    (scheduled : withinLifetime idle start before.rto = .deadline time) :
    start + exact.rto ≤ time := by
  have timer := refines.2.1
  have selected := lifetime_exact idle start before.rto
  rw [scheduled] at selected
  dsimp only at selected
  omega

#print axioms observe_refines
#print axioms expire_refines
#print axioms beginData_refines
#print axioms clear_refines
#print axioms retransmit_refines
#print axioms deadline_refines

end FiniteTcp

namespace Quic

/-- A count of 64 already places every positive PTO beyond the full clock
horizon. Expiry does not extend connection lifetime. -/
def expireWithin (before : State) : State :=
  { before with count := min 64 (before.count + 1) }

inductive ArmOutcome where
  | deadline (space : Space) (time : Nat)
  | lifetime (time : Nat)
  deriving DecidableEq, Repr

/-- Preserve loss-timer priority and earliest eligible PTO before idle expiry. -/
def armWithin (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (lossTimer : Option Nat) (candidates : List TimerCandidate) (idleDeadline : Nat) :
    Option ArmOutcome :=
  (arm cfg before confirmed maxAckDelay lossTimer candidates).map fun (space, time) =>
    if time < idleDeadline then .deadline space time else .lifetime idleDeadline

theorem pto_count_horizon (cfg : Config) (before : State) (space : Space)
    (confirmed : Bool) (delay idleDeadline start : Nat)
    (clock : idleDeadline < clockLimit) :
    ptoWithin cfg { before with count := min 64 before.count } space confirmed delay
      idleDeadline start = ptoWithin cfg before space confirmed delay idleDeadline start := by
  by_cases count : before.count ≤ 64
  · simp [Nat.min_eq_right count]
  · have count' : 64 ≤ before.count := by omega
    simp only [Nat.min_eq_left count', ptoWithin, pto, withinLifetime]
    let base := before.smoothed + max (4 * before.variation) cfg.granularity +
      if space = .application ∧ confirmed = true then delay else 0
    change (if start + base * 2^64 < idleDeadline then TimerOutcome.deadline (start + base * 2^64)
      else TimerOutcome.lifetime idleDeadline) =
      (if start + base * 2^before.count < idleDeadline then
        TimerOutcome.deadline (start + base * 2^before.count) else TimerOutcome.lifetime idleDeadline)
    by_cases zero : base = 0
    · simp [zero]
    · have positive : 1 ≤ base := by omega
      have power : 2^64 ≤ 2^before.count := Nat.pow_le_pow_right (by decide) count'
      have lo : clockLimit ≤ base * 2^64 := Nat.le_mul_of_pos_left _ positive
      have hi : clockLimit ≤ base * 2^before.count :=
        Nat.le_trans lo (Nat.mul_le_mul_left _ power)
      simp only [clockLimit] at clock lo hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- RFC 9002 section 6.2.1: with an admitted granularity, a probe deadline
always lies strictly after its start, so the timer never expires at once. -/
theorem ptoWithin_after_start (cfg : Config.Checked) (before : State) (space : Space)
    (confirmed : Bool) (delay idleDeadline start time : Nat)
    (scheduled : ptoWithin cfg.val before space confirmed delay idleDeadline start = .deadline time) :
    start < time := by
  have positive := pto_positive cfg.val cfg.property before space confirmed delay
  unfold ptoWithin withinLifetime at scheduled
  split at scheduled
  · cases scheduled
    omega
  · cases scheduled

#print axioms pto_count_horizon
#print axioms ptoWithin_after_start

end Quic

example : Quic.ptoWithin {} { count := 54 } .initial false 0 (2^64-1) 0 =
    .deadline 18032412907991465984 ∧
    Quic.ptoWithin {} { count := 55 } .initial false 0 (2^64-1) 0 =
    .lifetime (2^64-1) := by decide +kernel

example : (Quic.expireWithin { count := 64 }).count = 64 ∧
    withinLifetime 100 99 1 = .lifetime 100 ∧
    withinLifetime 100 99 0 = .deadline 99 := by decide

example :
    let cfg : Tcp.Config.Checked := ⟨{ maximum := none }, by decide⟩
    let next := FiniteTcp.expire cfg { rto := 2^63 } false
    next.rto = clockLimit ∧
      FiniteTcp.timer none 0 next.rto (2^64-1) .dataSent = some (.lifetime (2^64-1)) := by
  decide +kernel

end RttSpec
