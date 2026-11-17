module

public import RttSpec.Reference

@[expose] public section

/-!
Finite TCP precision and connection lifetime.

The rational equations remain the reference, rather than a machine storage
requirement. Bounds use units of 1/65536 millisecond. Both endpoints round
outward on every update, including the distance from the old mean. The upper
RTO is consequently conservative across arbitrarily long observation histories.
This is the conservative implementation choice permitted by RFC 6298 sections
1 and 4, rather than independent rounding of SRTT and RTTVAR.

A connection supplies its actual idle deadline on each timer calculation. It
must service that deadline even when no retransmission timer can be represented
before it. A result of lifetime means service the idle deadline, never transmit
early or silently clamp the retransmission interval. RFC 9002 section 6.2.1
limits consecutive PTO expiry by that deadline. A new ACK may change the idle
deadline and resets backoff under the existing address-validation rule.
-/

namespace RttSpec
namespace Precision

def scale : Nat := 65536

/-- Endpoints in fixed fractional milliseconds. -/
structure Interval where
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

def Interval.Contains (bounds : Interval) (value : Rat) : Prop :=
  (bounds.lower : Rat) ≤ scale * value ∧ scale * value ≤ (bounds.upper : Rat)

/-- Directed rounding after a weighted update. -/
def average (weight denominator : Nat) (old : Interval) (sample : Interval) : Interval :=
  ⟨(weight * old.lower + sample.lower) / denominator,
    ceilDiv (weight * old.upper + sample.upper) denominator⟩

/-- Interval absolute deviation from a point, using the old mean's endpoints. -/
def deviation (old : Interval) (sample : Nat) : Interval :=
  ⟨max (old.lower - sample) (sample - old.upper),
    max (old.upper - sample) (sample - old.lower)⟩

def point (sample : Nat) : Interval := ⟨sample * scale, sample * scale⟩

structure Estimate where
  smoothed : Interval
  variation : Interval
  deriving DecidableEq, Repr

def Estimate.Contains (bounds : Estimate) (smoothed variation : Rat) : Prop :=
  bounds.smoothed.Contains smoothed ∧ bounds.variation.Contains variation

def first (sample : Nat) : Estimate :=
  let value := sample * scale
  ⟨⟨value, value⟩, ⟨value / 2, ceilDiv value 2⟩⟩

def next (before : Estimate) (sample : Nat) : Estimate :=
  ⟨average 7 8 before.smoothed (point sample),
    average 3 4 before.variation (deviation before.smoothed (sample * scale))⟩

theorem floor_eighth (n : Nat) : ((n / 8 : Nat) : Rat) ≤ (n : Rat) / 8 := by
  have h := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self n 8)
  simp only [Rat.natCast_mul] at h
  grind

theorem ceil_eighth (n : Nat) : (n : Rat) / 8 ≤ (ceilDiv n 8 : Rat) := by
  have h : n ≤ ceilDiv n 8 * 8 := by unfold ceilDiv; omega
  have h := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_mul] at h
  grind

theorem floor_quarter (n : Nat) : ((n / 4 : Nat) : Rat) ≤ (n : Rat) / 4 := by
  have h := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self n 4)
  simp only [Rat.natCast_mul] at h
  grind

theorem ceil_quarter (n : Nat) : (n : Rat) / 4 ≤ (ceilDiv n 4 : Rat) := by
  have h : n ≤ ceilDiv n 4 * 4 := by unfold ceilDiv; omega
  have h := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_mul] at h
  grind

theorem first_contains (sample : Nat) : (first sample).Contains sample ((sample : Rat) / 2) := by
  have lo := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (sample * scale) 2)
  have hi : sample * scale ≤ ceilDiv (sample * scale) 2 * 2 := by
    unfold ceilDiv; omega
  have hi := Rat.natCast_le_natCast.mpr hi
  simp only [Rat.natCast_mul] at lo hi
  simp only [first, Estimate.Contains, Interval.Contains]
  simp only [Rat.natCast_mul]
  unfold scale at *
  grind

theorem average_eighth (before sample : Interval) (a b : Rat)
    (ha : before.Contains a) (hb : sample.Contains b) :
    (average 7 8 before sample).Contains ((7*a+b)/8) := by
  have lo := floor_eighth (7 * before.lower + sample.lower)
  have hi := ceil_eighth (7 * before.upper + sample.upper)
  simp only [Rat.natCast_add, Rat.natCast_mul] at lo hi
  simp only [average, Interval.Contains] at *
  grind

theorem average_quarter (before sample : Interval) (a b : Rat)
    (ha : before.Contains a) (hb : sample.Contains b) :
    (average 3 4 before sample).Contains ((3*a+b)/4) := by
  have lo := floor_quarter (3 * before.lower + sample.lower)
  have hi := ceil_quarter (3 * before.upper + sample.upper)
  simp only [Rat.natCast_add, Rat.natCast_mul] at lo hi
  simp only [average, Interval.Contains] at *
  grind

theorem point_contains (sample : Nat) : (point sample).Contains sample := by
  simp [point, Interval.Contains, Rat.natCast_mul, Rat.mul_comm]

theorem cast_sub (a b : Nat) : ((a-b : Nat) : Rat) = max ((a : Rat)-b) 0 := by
  by_cases h : b ≤ a
  · have eq := Rat.natCast_inj.mpr (Nat.sub_add_cancel h)
    simp only [Rat.natCast_add] at eq
    have order := Rat.natCast_le_natCast.mpr h
    simp only [Rat.max_def]
    split <;> grind
  · have zero : a - b = 0 := by omega
    have order := Rat.natCast_le_natCast.mpr (show a ≤ b by omega)
    simp only [zero, Rat.max_def]
    split <;> grind

theorem cast_max (a b : Nat) : ((max a b : Nat) : Rat) = max (a : Rat) b := by
  by_cases h : a ≤ b
  · have order := Rat.natCast_le_natCast.mpr h
    simp [Nat.max_eq_right h, Rat.max_def, order]
  · have order := Rat.natCast_le_natCast.mpr (show b ≤ a by omega)
    simp only [Nat.max_eq_left (show b ≤ a by omega), Rat.max_def]
    split <;> grind

theorem cast_min (a b : Nat) : ((min a b : Nat) : Rat) = min (a : Rat) b := by
  by_cases h : a ≤ b
  · have order := Rat.natCast_le_natCast.mpr h
    simp [Nat.min_eq_left h, Rat.min_def, order]
  · have order := Rat.natCast_le_natCast.mpr (show b ≤ a by omega)
    simp only [Nat.min_eq_right (show b ≤ a by omega), Rat.min_def]
    split <;> grind

theorem deviation_contains (before : Interval) (a : Rat) (sample : Nat)
    (ha : before.Contains a) :
    (deviation before (sample * scale)).Contains
      (max (a - sample) ((sample : Rat) - a)) := by
  have hlo : (0 : Rat) ≤ before.lower := Rat.natCast_nonneg
  have hhi : (0 : Rat) ≤ before.upper := Rat.natCast_nonneg
  have hs : (0 : Rat) ≤ sample := Rat.natCast_nonneg
  simp only [Interval.Contains] at ha
  simp only [deviation, Interval.Contains]
  simp only [cast_max, cast_sub, Rat.natCast_mul, scale]
  simp only [scale] at ha
  grind

theorem next_contains (before : Estimate) (a b : Rat) (sample : Nat)
    (contains : before.Contains a b) :
    (next before sample).Contains ((7*a+sample)/8)
      ((3*b+max (a-sample) ((sample : Rat)-a))/4) := by
  exact ⟨average_eighth _ _ _ _ contains.1 (point_contains sample),
    average_quarter _ _ _ _ contains.2 (deviation_contains _ _ _ contains.1)⟩

/-- Upper endpoint timeout, with final upward rounding and the configured bounds. -/
def timeout (cfg : Tcp.Config.Checked) (bounds : Estimate) : Nat :=
  let raw := bounds.smoothed.upper + max (cfg.val.granularity * scale)
    (4 * bounds.variation.upper)
  let duration := max cfg.val.minimum (ceilDiv raw scale)
  match cfg.val.maximum with
  | none => duration
  | some cap => min cap duration

theorem timeout_conservative (cfg : Tcp.Config.Checked) (bounds : Estimate) (a b : Rat)
    (contains : bounds.Contains a b) :
    Tcp.bound cfg (Tcp.rawRto cfg a b) ≤ (timeout cfg bounds : Rat) := by
  have upper : bounds.smoothed.upper + max (cfg.val.granularity * scale)
      (4 * bounds.variation.upper) ≤
      ceilDiv (bounds.smoothed.upper + max (cfg.val.granularity * scale)
        (4 * bounds.variation.upper)) scale * scale := by
    unfold ceilDiv scale; omega
  have upper := Rat.natCast_le_natCast.mpr upper
  simp only [Rat.natCast_add, Rat.natCast_mul, cast_max] at upper
  rcases contains with ⟨mean, variance⟩
  simp only [Interval.Contains] at mean variance
  have raw : Tcp.rawRto cfg a b ≤
      (ceilDiv (bounds.smoothed.upper + max (cfg.val.granularity * scale)
        (4 * bounds.variation.upper)) scale : Rat) := by
    simp only [Tcp.rawRto]
    unfold scale at *
    grind
  simp only [timeout, Tcp.bound]
  cases cfg.val.maximum with
  | none => simp only [cast_max]; grind
  | some cap =>
    simp only
    rw [cast_min, cast_max]
    grind

def update (before : Option Estimate) (sample : Nat) : Estimate :=
  match before with
  | none => first sample
  | some bounds => next bounds sample

def ContainsEstimate (bounds : Option Estimate) (exact : Option (Rat × Rat)) : Prop :=
  match bounds, exact with
  | none, none => True
  | some estimate, some (mean, variation) => estimate.Contains mean variation
  | _, _ => False

theorem measure_contains (cfg : Tcp.Config.Checked) (before : Tcp.State)
    (bounds : Option Estimate) (sample : Nat)
    (contains : ContainsEstimate bounds before.estimate) :
    ContainsEstimate (some (update bounds sample)) (Tcp.measure cfg before sample).estimate := by
  cases hb : bounds with
  | none =>
    cases he : before.estimate with
    | none => simpa [update, Tcp.measure, he, ContainsEstimate] using first_contains sample
    | some value => simp [ContainsEstimate, hb, he] at contains
  | some estimate =>
    cases he : before.estimate with
    | none => simp [ContainsEstimate, hb, he] at contains
    | some value =>
      have contains : estimate.Contains value.1 value.2 := by
        simpa [ContainsEstimate, hb, he] using contains
      simpa [ContainsEstimate, update, Tcp.measure, he] using
        next_contains estimate value.1 value.2 sample contains

theorem timeout_refines (cfg : Tcp.Config.Checked) (bounds : Estimate) (a b : Rat)
    (contains : bounds.Contains a b) :
    Tcp.timeout cfg (Tcp.rawRto cfg a b) ≤ timeout cfg bounds := by
  have upper := Rat.ceil_le_iff.mpr (timeout_conservative cfg bounds a b contains)
  unfold Tcp.timeout
  omega

private def increasingBounds : Estimate :=
  ((List.range 21).map (1000 + ·)).foldl
    (fun before sample => some (update before sample)) none |>.getD (first 0)

example : timeout Tcp.Config.defaults increasingBounds = 1049 := by decide +kernel

/-- Endpoint storage needs at most 80 bits even for full-width millisecond samples. -/
def endpointLimit : Nat := (2^64-1) * scale

def Estimate.Bounded (bounds : Estimate) : Prop :=
  bounds.smoothed.lower ≤ endpointLimit ∧ bounds.smoothed.upper ≤ endpointLimit ∧
  bounds.variation.lower ≤ endpointLimit ∧ bounds.variation.upper ≤ endpointLimit

theorem first_bounded (sample : Nat) (fits : sample < 2^64) : (first sample).Bounded := by
  simp only [first, Estimate.Bounded, endpointLimit, ceilDiv, scale]
  omega

theorem next_bounded (before : Estimate) (sample : Nat)
    (bounded : before.Bounded) (fits : sample < 2^64) : (next before sample).Bounded := by
  simp only [next, average, point, deviation, Estimate.Bounded, endpointLimit, ceilDiv, scale] at *
  omega

/-- Uncertainty does not accumulate with connection age. -/
def Estimate.Tight (bounds : Estimate) : Prop :=
  bounds.smoothed.upper ≤ bounds.smoothed.lower + 7 ∧
  bounds.variation.upper ≤ bounds.variation.lower + 10

theorem first_tight (sample : Nat) : (first sample).Tight := by
  simp only [first, Estimate.Tight, ceilDiv]
  omega

theorem next_tight (before : Estimate) (sample : Nat) (tight : before.Tight) :
    (next before sample).Tight := by
  simp only [next, average, point, deviation, Estimate.Tight, ceilDiv] at *
  omega

#print axioms first_contains
#print axioms next_contains
#print axioms timeout_conservative
#print axioms first_bounded
#print axioms next_bounded
#print axioms measure_contains
#print axioms timeout_refines
#print axioms first_tight
#print axioms next_tight

end Precision

/-- A timer cannot authorize transmission at a truncated or wrapped deadline. -/
inductive TimerOutcome where
  | deadline (time : Nat)
  | lifetime (time : Nat)
  deriving DecidableEq, Repr

/-- Select the actual lifetime event when it precedes a retransmission. -/
def withinLifetime (idleDeadline start duration : Nat) : TimerOutcome :=
  if start + duration < idleDeadline then .deadline (start + duration)
  else .lifetime idleDeadline

theorem lifetime_exact (idleDeadline start duration : Nat) :
    match withinLifetime idleDeadline start duration with
    | .deadline time => time = start + duration ∧ time < idleDeadline
    | .lifetime time => time = idleDeadline ∧ idleDeadline ≤ start + duration := by
  by_cases h : start + duration < idleDeadline
  · simp [withinLifetime, h]
  · simp [withinLifetime, h]; omega

/-- An exact PTO is observable only before the connection's idle deadline. -/
def Quic.ptoWithin (cfg : Quic.Config) (before : Quic.State) (space : Quic.Space)
    (confirmed : Bool) (maxAckDelay idleDeadline start : Nat) : TimerOutcome :=
  withinLifetime idleDeadline start (Quic.pto cfg before space confirmed maxAckDelay)

#print axioms lifetime_exact

end RttSpec
