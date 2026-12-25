module

public import RttSpec.Precision

@[expose] public section

/-! # How far the finite estimate is above the exact one

The stored upper ends of SRTT and RTTVAR are at most 7 and 10 units of 1/65536 millisecond above the
exact values (`Contains` and `Tight`), and equal to them as long as SRTT and 4 * RTTVAR are whole: the
weights of the means are 7/8 and 3/4, so a mean is whole only if all before it were. -/

namespace RttSpec
namespace Precision

/-- A whole number. -/
def Whole (a : Rat) : Prop := ∃ n : Int, a = n

/-- A number of finitely many binary digits. -/
def Binary (a : Rat) : Prop := ∃ k : Nat, Whole (a * (2 ^ k : Nat))

/-- An odd multiple of a binary number is whole only if the number is. -/
theorem Binary.whole_of_odd {a : Rat} (binary : Binary a) (t : Int) (whole : Whole ((2 * t + 1) * a)) :
    Whole a := by
  obtain ⟨k, n, eq⟩ := binary
  induction k generalizing a n with
  | zero => exact ⟨n, by simpa using eq⟩
  | succ k ih =>
    obtain ⟨j, whole⟩ := whole
    have twice : Whole (2 * a) := by
      refine ih ⟨2 * j, ?_⟩ n ?_
      · simp only [Rat.intCast_mul]; grind
      · rw [Nat.pow_succ, Rat.natCast_mul] at eq
        grind
    obtain ⟨i, twice⟩ := twice
    refine ⟨j - t * i, ?_⟩
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    grind

/-- A weighted mean of binary numbers is binary. -/
theorem Binary.mix {a b : Rat} (ha : Binary a) (hb : Binary b) (p q : Int) (i : Nat) :
    Binary ((p * a + q * b) / (2 ^ i : Nat)) := by
  obtain ⟨j, n, eq⟩ := ha
  obtain ⟨k, m, eq'⟩ := hb
  refine ⟨i + (j + k), p * n * (2 ^ k : Nat) + q * m * (2 ^ j : Nat), ?_⟩
  have pos : ((2 ^ i : Nat) : Rat) ≠ 0 := by
    have : (2 ^ i : Nat) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos i)
    exact fun zero => this (Rat.natCast_inj.mp zero)
  simp only [Nat.pow_add, Rat.natCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
  rw [← eq, ← eq']
  grind

theorem Whole.binary {a : Rat} (whole : Whole a) : Binary a := ⟨0, by simpa using whole⟩

/-- A whole number that is not negative. -/
theorem Whole.nat {a : Rat} (whole : Whole a) (nonneg : 0 ≤ a) : ∃ n : Nat, a = n := by
  obtain ⟨n, rfl⟩ := whole
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Rat.intCast_nonneg.mp nonneg)
  exact ⟨m, rfl⟩

/-- What a finite estimate of the exact `mean` and `variance` keeps besides the enclosure. -/
structure Unrounded (bounds : Estimate) (mean variance : Rat) : Prop where
  mean_binary : Binary mean
  variance_binary : Binary variance
  /-- A whole SRTT was never rounded. -/
  whole : ∀ n : Nat, mean = n → bounds.smoothed = ⟨n * scale, n * scale⟩
  /-- With four times RTTVAR whole too, neither was RTTVAR. -/
  steady : ∀ n m : Nat, mean = n → 4 * variance = m → 4 * bounds.variation.upper = m * scale

theorem first_unrounded (sample : Nat) : Unrounded (first sample) sample ((sample : Rat) / 2) := by
  refine ⟨⟨0, sample, by simp [Rat.intCast_natCast]⟩,
    ⟨1, sample, by simp only [Rat.intCast_natCast]; change (sample : Rat) / 2 * 2 = sample; grind⟩, fun n eq => ?_, fun n m _ eq => ?_⟩
  · have : sample = n := Rat.natCast_inj.mp eq
    subst this
    rfl
  · have : 2 * sample = m := Rat.natCast_inj.mp (by simp only [Rat.natCast_mul]; grind)
    subst this
    simp only [first, ceilDiv, scale]
    omega

theorem next_unrounded {before : Estimate} {a b : Rat} (sample : Nat) (nonneg : 0 ≤ a ∧ 0 ≤ b)
    (kept : Unrounded before a b) :
    Unrounded (next before sample) ((7 * a + sample) / 8)
      ((3 * b + max (a - sample) ((sample : Rat) - a)) / 4) := by
  have sampleWhole : Whole (sample : Rat) := ⟨sample, rfl⟩
  have before_mean {n : Nat} (eq : (7 * a + sample) / 8 = n) : ∃ p : Nat, a = p ∧ 7 * p + sample = 8 * n := by
    obtain ⟨p, rfl⟩ := (kept.mean_binary.whole_of_odd 3 ⟨8 * n - sample, by
      simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast]; grind⟩).nat nonneg.1
    exact ⟨p, rfl, Rat.natCast_inj.mp (by simp only [Rat.natCast_add, Rat.natCast_mul]; grind)⟩
  refine ⟨?_, ?_, fun n eq => ?_, fun n m eq eq' => ?_⟩
  · have := kept.mean_binary.mix sampleWhole.binary 7 1 3
    simpa using this
  · have away := kept.mean_binary.mix sampleWhole.binary 1 (-1) 0
    have back := kept.mean_binary.mix sampleWhole.binary (-1) 1 0
    have spread : Binary (max (a - sample) ((sample : Rat) - a)) := by
      rw [Rat.max_def]
      split
      · rw [show (sample : Rat) - a = (((-1 : Int) : Rat) * a + ((1 : Int) : Rat) * sample) / (2 ^ 0 : Nat) by
          simp; grind]
        exact back
      · rw [show a - sample = (((1 : Int) : Rat) * a + ((-1 : Int) : Rat) * sample) / (2 ^ 0 : Nat) by
          simp; grind]
        exact away
    have := kept.variance_binary.mix spread 3 1 2
    simpa using this
  · obtain ⟨p, rfl, sum⟩ := before_mean eq
    simp only [next, average, point, kept.whole p rfl, scale, ceilDiv, Interval.mk.injEq]
    omega
  · obtain ⟨p, rfl, sum⟩ := before_mean eq
    have spread : max ((p : Rat) - sample) ((sample : Rat) - p) = ((max (p - sample) (sample - p) : Nat) : Rat) := by
      rw [cast_max, cast_sub, cast_sub]
      grind
    rw [spread] at eq'
    obtain ⟨q, rfl⟩ := (kept.variance_binary.whole_of_odd 1 ⟨m - (max (p - sample) (sample - p) : Nat), by
      simp only [Rat.intCast_sub, Rat.intCast_natCast]; grind⟩).nat nonneg.2
    have total : 3 * q + max (p - sample) (sample - p) = m :=
      Rat.natCast_inj.mp (by simp only [Rat.natCast_add, Rat.natCast_mul]; grind)
    have old := kept.steady p (4 * q) rfl (by simp only [Rat.natCast_mul]; grind)
    simp only [next, average, deviation, kept.whole p rfl, scale, ceilDiv] at old ⊢
    omega

/-- With SRTT and four times RTTVAR whole the timeout is exact. -/
theorem timeout_whole (cfg : Tcp.Config.Checked) {bounds : Estimate} {a b : Rat} (kept : Unrounded bounds a b)
    {n m : Nat} (mean : a = n) (variance : 4 * b = m) :
    (timeout cfg bounds : Rat) = Tcp.bound cfg (Tcp.rawRto cfg a b) := by
  have upper := kept.steady n m mean variance
  have rounded : ceilDiv (bounds.smoothed.upper + max (cfg.val.granularity * scale)
      (4 * bounds.variation.upper)) scale = n + max cfg.val.granularity m := by
    rw [kept.whole n mean, upper]
    simp only [ceilDiv, scale]
    omega
  have raw : Tcp.rawRto cfg a b = ((n + max cfg.val.granularity m : Nat) : Rat) := by
    simp only [Tcp.rawRto, Rat.natCast_add, cast_max]
    grind
  rw [raw]
  simp only [timeout, rounded, Tcp.bound]
  cases cfg.val.maximum with
  | none => simp only [cast_max]
  | some cap => simp only [cast_min, cast_max]

/-- Otherwise it is no longer than the exact one with a microsecond more, in whole milliseconds. -/
theorem timeout_near (cfg : Tcp.Config.Checked) {bounds : Estimate} {a b : Rat} (contains : bounds.Contains a b)
    (tight : bounds.Tight) {c : Nat} (above : Tcp.rawRto cfg a b + 1 / 1000 ≤ c) :
    (timeout cfg bounds : Rat) ≤ Tcp.bound cfg c := by
  obtain ⟨⟨mean, -⟩, ⟨variance, -⟩⟩ := contains
  obtain ⟨mean', variance'⟩ := tight
  have mean' := Rat.natCast_le_natCast.mpr mean'
  have variance' := Rat.natCast_le_natCast.mpr variance'
  have room : bounds.smoothed.upper + max (cfg.val.granularity * scale) (4 * bounds.variation.upper) ≤ c * scale := by
    apply Rat.natCast_le_natCast.mp
    simp only [Tcp.rawRto] at above
    simp only [Rat.natCast_add, Rat.natCast_mul, cast_max, scale] at *
    grind
  have rounded : ceilDiv (bounds.smoothed.upper + max (cfg.val.granularity * scale)
      (4 * bounds.variation.upper)) scale ≤ c := by
    simp only [ceilDiv, scale] at *
    omega
  simp only [timeout, Tcp.bound]
  cases cfg.val.maximum with
  | none =>
    simp only
    rw [← cast_max]
    exact Rat.natCast_le_natCast.mpr (by omega)
  | some cap =>
    simp only
    rw [← cast_max, ← cast_min]
    exact Rat.natCast_le_natCast.mpr (by omega)

/-- The stored estimate encloses the exact one, and is above it by rounding alone. -/
def ContainsEstimate (bounds : Option Estimate) (exact : Option (Rat × Rat)) : Prop :=
  match bounds, exact with
  | none, none => True
  | some estimate, some (mean, variation) =>
    estimate.Contains mean variation ∧ estimate.Tight ∧ Unrounded estimate mean variation
  | _, _ => False

theorem Interval.Contains.nonneg {bounds : Interval} {a : Rat} (contains : bounds.Contains a) : 0 ≤ a := by
  have below := contains.1
  have low : (0 : Rat) ≤ bounds.lower := Rat.natCast_nonneg
  simp only [scale] at below
  grind

theorem measure_contains (cfg : Tcp.Config.Checked) (before : Tcp.State)
    (bounds : Option Estimate) (sample : Nat)
    (contains : ContainsEstimate bounds before.estimate) :
    ContainsEstimate (some (update bounds sample)) (Tcp.measure cfg before sample).estimate := by
  cases hb : bounds with
  | none =>
    cases he : before.estimate with
    | none =>
      simpa [update, Tcp.measure, he, ContainsEstimate] using
        ⟨first_contains sample, first_tight sample, first_unrounded sample⟩
    | some value => simp [ContainsEstimate, hb, he] at contains
  | some estimate =>
    cases he : before.estimate with
    | none => simp [ContainsEstimate, hb, he] at contains
    | some value =>
      obtain ⟨contains, tight, unrounded⟩ : estimate.Contains value.1 value.2 ∧ estimate.Tight ∧
          Unrounded estimate value.1 value.2 := by
        simpa [ContainsEstimate, hb, he] using contains
      simpa [ContainsEstimate, update, Tcp.measure, he] using
        ⟨next_contains estimate value.1 value.2 sample contains, next_tight estimate sample tight,
          next_unrounded sample ⟨contains.1.nonneg, contains.2.nonneg⟩ unrounded⟩

end Precision
end RttSpec
