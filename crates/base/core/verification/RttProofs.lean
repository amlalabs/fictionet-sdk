module

public import FictionetCore
public import Table
public import RttSpec
public import RttFacts
import all Aeneas.Std.Scalar.SaturatingOps
import all FictionetCore.Groups.rtt_Eligible
import all FictionetCore.Groups.rtt_FAST_MS
import all FictionetCore.Groups.rtt_FAST_SCALED
import all FictionetCore.Groups.rtt_HORIZON
import all FictionetCore.Groups.rtt_SCALE
import all FictionetCore.Groups.rtt_TcpConfig_DEFAULT
import all FictionetCore.Groups.rtt_TcpConfig_Insts_CoreDefaultDefault_default
import all FictionetCore.Groups.rtt_TcpConfig_new
import all FictionetCore.Groups.rtt_TcpSample
import all FictionetCore.Groups.rtt_Tcp_begin_data
import all FictionetCore.Groups.rtt_Tcp_clear
import all FictionetCore.Groups.rtt_Tcp_expire
import all FictionetCore.Groups.rtt_Tcp_impl_rto
import all FictionetCore.Groups.rtt_Tcp_may_retransmit
import all FictionetCore.Groups.rtt_Tcp_measure
import all FictionetCore.Groups.rtt_Tcp_new
import all FictionetCore.Groups.rtt_Tcp_observe
import all FictionetCore.Groups.rtt_Tcp_smoothed_rtt
import all FictionetCore.Groups.rtt_Tcp_timer_closure
import all FictionetCore.Groups.rtt_TimerOutcome
import all FictionetCore.Groups.rtt_first
import all FictionetCore.Groups.rtt_limit_duration
import all FictionetCore.Groups.rtt_max64
import all FictionetCore.Groups.rtt_maximum
import all FictionetCore.Groups.rtt_minimum
import all FictionetCore.Groups.rtt_next
import all FictionetCore.Groups.rtt_next_wide
import all FictionetCore.Groups.rtt_plus
import all FictionetCore.Groups.rtt_select_tcp
import all FictionetCore.Groups.rtt_subtract
import all FictionetCore.Groups.rtt_timeout
import all FictionetCore.Groups.rtt_timeout_wide
import all FictionetCore.Groups.rtt_times
import FictionetCore.Groups.rtt_Tcp_timer
import all FictionetCore.Groups.rtt_Tcp_timer

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_core

namespace RttProofs

def interval (bounds : rtt.Interval) : RttSpec.Precision.Interval :=
  ⟨bounds.lower.val, bounds.upper.val⟩

def estimate (bounds : rtt.Estimate) : RttSpec.Precision.Estimate :=
  ⟨interval bounds.smoothed, interval bounds.variation⟩

def config (cfg : rtt.TcpConfig) : RttSpec.Tcp.Config :=
  ⟨cfg.granularity.val, cfg.initial_rto.val, cfg.minimum.val, cfg.maximum.map (·.val)⟩

def sample (observation : rtt.TcpSample) : RttSpec.Tcp.Sample :=
  ⟨observation.sent_at.val, observation.acknowledged_at.val,
    observation.retransmitted, observation.timestamp_disambiguated⟩

def tcp (before : rtt.Tcp) : RttSpec.FiniteTcp.State :=
  ⟨before.estimate.map estimate, before.rto.val, before.backoffs.val, before.short_syn_timeout⟩

def outcome : rtt.TimerOutcome → RttSpec.TimerOutcome
  | .Deadline time => .deadline time.val
  | .Lifetime time => .lifetime time.val

def event : rtt.TcpTimerEvent → RttSpec.Tcp.TimerEvent
  | .DataSent => .dataSent
  | .Acknowledgment newData outstanding => .acknowledgment newData outstanding
  | .RestartedAfterExpiry => .restartedAfterExpiry

/-- `u128::from` on a `u64` is the zero-extending cast `as u128`. -/
theorem from_u64 (x : U64) : core.convert.num.FromU128U64.from x = UScalar.cast .U128 x := rfl

/-- `saturating_sub` is natural-number (truncated) subtraction. -/
theorem saturating_sub_val (a b : U128) :
    (core.num.U128.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.bv.isLt)

/-- `div_ceil` rounds up: it is `(a + b - 1) / b`. -/
theorem ceilDiv_eq (a b : Nat) : a ⌈/⌉ b = (a + b - 1) / b := Nat.ceilDiv_eq_add_pred_div a b

theorem minimum_spec (a b : U128) :
    rtt.minimum a b ⦃ result => result.val = min a.val b.val ⦄ := by
  unfold rtt.minimum
  split <;> simp only [spec_ok] <;> scalar_tac

theorem maximum_spec (a b : U128) :
    rtt.maximum a b ⦃ result => result.val = max a.val b.val ⦄ := by
  unfold rtt.maximum
  split <;> simp only [spec_ok] <;> scalar_tac

theorem subtract_spec (a b : U128) :
    rtt.subtract a b ⦃ result => result.val = a.val - b.val ⦄ := by
  unfold rtt.subtract
  simp only [spec_ok]
  exact saturating_sub_val a b

/-- `times` is the product when it fits below 2^128, as the estimator's
bounds make it. -/
theorem times_spec (a b : U128) (fits : a.val * b.val < 2^128) :
    rtt.times a b ⦃ result => result.val = a.val * b.val ⦄ := by
  unfold rtt.times
  simp only [spec_ok, core.num.U128.wrapping_mul_val_eq]
  have size : UScalar.size .U128 = 2^128 := by
    simp only [UScalar.size, UScalarTy.U128_numBits_eq]
  exact Nat.mod_eq_of_lt (by rw [size]; exact fits)

/-- `plus` is the sum when it fits below 2^128, as the estimator's bounds
make it. -/
theorem plus_spec (a b : U128) (fits : a.val + b.val < 2^128) :
    rtt.plus a b ⦃ result => result.val = a.val + b.val ⦄ := by
  unfold rtt.plus
  simp only [spec_ok, core.num.U128.wrapping_add_val_eq]
  have size : UScalar.size .U128 = 2^128 := by
    simp only [UScalar.size, UScalarTy.U128_numBits_eq]
  exact Nat.mod_eq_of_lt (by rw [size]; exact fits)

theorem shl_u128_eq (x : U128) (k : I32) (hk : 0 ≤ k.val) (hk' : k.val < 128)
    (hfit : x.val * 2 ^ k.val.toNat < 2 ^ 128) :
    x <<< k ⦃ y => y.val = x.val * 2 ^ k.val.toNat ⦄ := by
  step as ⟨y, hy, _⟩
  have hsize : U128.size = 2 ^ 128 := by rw [U128.size_def, U128.numBits_def]; rfl
  rw [hy, Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt hfit]

theorem shr_u128_eq (x : U128) (k : I32) (hk : 0 ≤ k.val) (hk' : k.val < 128) :
    x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
  step as ⟨y, hy, _⟩
  rw [hy, Nat.shiftRight_eq_div_pow]

theorem first_spec (value : U64) :
    rtt.first value ⦃ result => estimate result = RttSpec.Precision.first value.val ⦄ := by
  unfold rtt.first
  simp only [lift, bind_ok]
  have hv : (UScalar.cast UScalarTy.U128 value).val = value.val := by scalar_tac
  step with shl_u128_eq (UScalar.cast .U128 value) 16#i32 (by decide) (by decide) (by rw [hv]; scalar_tac) as ⟨scaled, hs⟩
  step with shr_u128_eq scaled 1#i32 (by decide) (by decide) as ⟨half, hh⟩
  have scaled_value : scaled.val = value.val * 65536 := by
    rw [hs, hv]; norm_num
  have half_value : half.val = scaled.val / 2 := by
    rw [hh]; norm_num
  have rounding : value.val * 65536 / 2 = (value.val * 65536 + 2 - 1) / 2 := by omega
  simp only [estimate, interval, RttSpec.Precision.first, RttSpec.Precision.scale,
    RttSpec.ceilDiv, half_value, scaled_value, rounding]

theorem eligible_spec (observation : rtt.TcpSample) :
    rtt.eligible observation ⦃ result => result = decide (sample observation).Eligible ⦄ := by
  unfold rtt.eligible
  split
  · have chronology : ¬ observation.sent_at.val ≤ observation.acknowledged_at.val := by scalar_tac
    simp [sample, RttSpec.Tcp.Sample.Eligible, chronology]
  · have chronology : observation.sent_at.val ≤ observation.acknowledged_at.val := by scalar_tac
    cases hr : observation.retransmitted <;> cases ht : observation.timestamp_disambiguated <;>
      simp [sample, RttSpec.Tcp.Sample.Eligible, chronology, hr, ht]

attribute [step] minimum_spec maximum_spec
attribute [local step] subtract_spec times_spec plus_spec first_spec eligible_spec

theorem saturating_sub_u64_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.bv.isLt)

theorem max64_spec (a b : U64) :
    rtt.max64 a b ⦃ result => result.val = max a.val b.val ⦄ := by
  unfold rtt.max64
  split <;> simp only [spec_ok] <;> scalar_tac

theorem shl_u64_eq (x : U64) (k : I32) (hk : 0 ≤ k.val) (hk' : k.val < 64)
    (hfit : x.val * 2 ^ k.val.toNat < 2 ^ 64) :
    x <<< k ⦃ y => y.val = x.val * 2 ^ k.val.toNat ⦄ := by
  step as ⟨y, hy, _⟩
  have hsize : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; rfl
  rw [hy, Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt hfit]

theorem shr_u64_eq (x : U64) (k : I32) (hk : 0 ≤ k.val) (hk' : k.val < 64) :
    x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
  step as ⟨y, hy, _⟩
  rw [hy, Nat.shiftRight_eq_div_pow]

attribute [local step] max64_spec

theorem next_wide_spec (before : rtt.Estimate) (value : U64)
    (bounded : (estimate before).Bounded) :
    rtt.next_wide before value ⦃ result =>
      estimate result = RttSpec.Precision.next (estimate before) value.val ⦄ := by
  simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
    RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at bounded
  unfold rtt.next_wide
  simp only [from_u64, lift, bind_ok]
  have hv : (UScalar.cast UScalarTy.U128 value).val = value.val := by scalar_tac
  step with shl_u128_eq (UScalar.cast .U128 value) 16#i32 (by decide) (by decide) (by rw [hv]; scalar_tac) as ⟨val, hval⟩
  have hval' : val.val = value.val * 65536 := by rw [hval, hv]; norm_num
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨lower, hlower⟩
  have hlower_ub : lower.val < 2 ^ 82 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨upper, hupper⟩
  have hupper_ub : upper.val < 2 ^ 82 := by scalar_tac
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with shr_u128_eq i6 3#i32 (by decide) (by decide) as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step with shr_u128_eq i10 3#i32 (by decide) (by decide) as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step with shr_u128_eq i13 2#i32 (by decide) (by decide) as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩
  step with shr_u128_eq i17 2#i32 (by decide) (by decide) as ⟨i18, hi18⟩
  simp only [estimate, interval, RttSpec.Precision.next, RttSpec.Precision.average,
    RttSpec.Precision.point, RttSpec.Precision.deviation, RttSpec.Precision.scale,
    RttSpec.ceilDiv, hi7, hi11, hi14, hi18, hi6, hi10, hi13, hi17,
    hi5, hi9, hi12, hi16, hi8, hi15, hlower, hupper, hi1, hi2, hi3, hi4, hval']
  norm_num

theorem next_spec (before : rtt.Estimate) (value : U64)
    (bounded : (estimate before).Bounded) :
    rtt.next before value ⦃ result =>
      estimate result = RttSpec.Precision.next (estimate before) value.val ⦄ := by
  unfold rtt.next
  have hfm : rtt.FAST_MS = ok (17592186044416#u64) := by unfold rtt.FAST_MS; rfl
  have hfs : rtt.FAST_SCALED = ok (1152921504606846976#u128) := by unfold rtt.FAST_SCALED; rfl
  rw [hfm, hfs]
  simp only [bind_ok]
  split
  · rename_i hcond
    have h1 : value.val < 17592186044416 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h2 : before.smoothed.lower.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h3 : before.smoothed.upper.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h4 : before.variation.lower.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h5 : before.variation.upper.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have hsize : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.U64_numBits_eq]
    step with shl_u64_eq value 16#i32 (by decide) (by decide) (by change value.val * 2 ^ 16 < 2 ^ 64; omega) as ⟨val, hval⟩
    have hval' : val.val = value.val * 65536 := by rw [hval]; norm_num
    simp only [lift, bind_ok]
    have hsl : (UScalar.cast .U64 before.smoothed.lower).val = before.smoothed.lower.val := by scalar_tac
    have hsu : (UScalar.cast .U64 before.smoothed.upper).val = before.smoothed.upper.val := by scalar_tac
    have hvl : (UScalar.cast .U64 before.variation.lower).val = before.variation.lower.val := by scalar_tac
    have hvu : (UScalar.cast .U64 before.variation.upper).val = before.variation.upper.val := by scalar_tac
    step as ⟨lower, hlower⟩
    have hlower' : lower.val = max (before.smoothed.lower.val - val.val) (val.val - before.smoothed.upper.val) := by
      rw [hlower, saturating_sub_u64_val, saturating_sub_u64_val, hsl, hsu]
    step as ⟨upper, hupper⟩
    have hupper' : upper.val = max (before.smoothed.upper.val - val.val) (val.val - before.smoothed.lower.val) := by
      rw [hupper, saturating_sub_u64_val, saturating_sub_u64_val, hsl, hsu]
    have h7 : (7#u64 : U64).val = 7 := by rfl
    have h3 : (3#u64 : U64).val = 3 := by rfl
    have hm1 : (core.num.U64.wrapping_mul (UScalar.cast .U64 before.smoothed.lower) 7#u64).val =
        before.smoothed.lower.val * 7 := by
      rw [core.num.U64.wrapping_mul_val_eq, hsl, h7, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha1 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.smoothed.lower) 7#u64) val).val =
        before.smoothed.lower.val * 7 + val.val := by
      rw [core.num.U64.wrapping_add_val_eq, hm1, hsize]; exact Nat.mod_eq_of_lt (by omega)
    step with shr_u64_eq _ 3#i32 (by decide) (by decide) as ⟨i8, hi8⟩
    have hm2 : (core.num.U64.wrapping_mul (UScalar.cast .U64 before.smoothed.upper) 7#u64).val =
        before.smoothed.upper.val * 7 := by
      rw [core.num.U64.wrapping_mul_val_eq, hsu, h7, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.smoothed.upper) 7#u64) val).val =
        before.smoothed.upper.val * 7 + val.val := by
      rw [core.num.U64.wrapping_add_val_eq, hm2, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha2' : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.smoothed.upper) 7#u64) val) 7#u64).val =
        before.smoothed.upper.val * 7 + val.val + 7 := by
      rw [core.num.U64.wrapping_add_val_eq, ha2, h7, hsize]; exact Nat.mod_eq_of_lt (by omega)
    step with shr_u64_eq _ 3#i32 (by decide) (by decide) as ⟨i13, hi13⟩
    have hm3 : (core.num.U64.wrapping_mul (UScalar.cast .U64 before.variation.lower) 3#u64).val =
        before.variation.lower.val * 3 := by
      rw [core.num.U64.wrapping_mul_val_eq, hvl, h3, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha3 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.variation.lower) 3#u64) lower).val =
        before.variation.lower.val * 3 + lower.val := by
      rw [core.num.U64.wrapping_add_val_eq, hm3, hsize]; exact Nat.mod_eq_of_lt (by omega)
    step with shr_u64_eq _ 2#i32 (by decide) (by decide) as ⟨i17, hi17⟩
    have hm4 : (core.num.U64.wrapping_mul (UScalar.cast .U64 before.variation.upper) 3#u64).val =
        before.variation.upper.val * 3 := by
      rw [core.num.U64.wrapping_mul_val_eq, hvu, h3, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha4 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.variation.upper) 3#u64) upper).val =
        before.variation.upper.val * 3 + upper.val := by
      rw [core.num.U64.wrapping_add_val_eq, hm4, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have ha4' : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_mul (UScalar.cast .U64 before.variation.upper) 3#u64) upper) 3#u64).val =
        before.variation.upper.val * 3 + upper.val + 3 := by
      rw [core.num.U64.wrapping_add_val_eq, ha4, h3, hsize]; exact Nat.mod_eq_of_lt (by omega)
    step with shr_u64_eq _ 2#i32 (by decide) (by decide) as ⟨i22, hi22⟩
    have hc8 : (UScalar.cast UScalarTy.U128 i8).val = i8.val := by scalar_tac
    have hc13 : (UScalar.cast UScalarTy.U128 i13).val = i13.val := by scalar_tac
    have hc17 : (UScalar.cast UScalarTy.U128 i17).val = i17.val := by scalar_tac
    have hc22 : (UScalar.cast UScalarTy.U128 i22).val = i22.val := by scalar_tac
    simp only [estimate, interval, RttSpec.Precision.next, RttSpec.Precision.average,
      RttSpec.Precision.point, RttSpec.Precision.deviation, RttSpec.Precision.scale,
      RttSpec.ceilDiv, from_u64, hc8, hc13, hc17, hc22, hi8, hi13, hi17, hi22,
      ha1, ha2', ha3, ha4', hlower', hupper', hval',
      RttSpec.Precision.Estimate.mk.injEq, RttSpec.Precision.Interval.mk.injEq]
    norm_num
    omega
  · exact next_wide_spec before value bounded

theorem limit_duration_spec (cfg : rtt.TcpConfig) (duration : U128) :
    rtt.limit_duration cfg duration ⦃ result =>
      result.val = min RttSpec.clockLimit (match cfg.maximum with
        | none => max cfg.minimum.val duration.val
        | some cap => min cap.val (max cfg.minimum.val duration.val)) ⦄ := by
  unfold rtt.limit_duration
  simp only [rtt.HORIZON, from_u64]
  cases cfg.maximum <;> step* by scalar_tac
  all_goals simp_all [RttSpec.clockLimit]

attribute [local step] next_spec limit_duration_spec

theorem timeout_wide_spec (cfg : rtt.TcpConfig) (bounds : rtt.Estimate)
    (valid : (config cfg).Valid) (bounded : (estimate bounds).Bounded) :
    rtt.timeout_wide cfg bounds ⦃ result => result.val =
      min RttSpec.clockLimit (RttSpec.Precision.timeout ⟨config cfg, valid⟩ (estimate bounds)) ⦄ := by
  simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
    RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at bounded
  unfold rtt.timeout_wide
  simp only [rtt.SCALE, from_u64, lift, bind_ok]
  have hg : (UScalar.cast UScalarTy.U128 cfg.granularity).val = cfg.granularity.val := by scalar_tac
  step with shl_u128_eq (UScalar.cast .U128 cfg.granularity) 16#i32 (by decide) (by decide)
    (by rw [hg]; scalar_tac) as ⟨i1, hi1⟩
  have hi1' : i1.val = cfg.granularity.val * 65536 := by rw [hi1, hg]; norm_num
  step with shl_u128_eq bounds.variation.upper 2#i32 (by decide) (by decide)
    (by scalar_tac) as ⟨i2, hi2⟩
  have hi2' : i2.val = 4 * bounds.variation.upper.val := by rw [hi2]; norm_num; ring
  step as ⟨variation, hvar⟩
  have hvar_ub : variation.val < 2 ^ 84 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with shr_u128_eq i5 16#i32 (by decide) (by decide) as ⟨duration, hdur⟩
  step as ⟨res, hres⟩
  have hdur' : duration.val =
      (bounds.smoothed.upper.val + max (cfg.granularity.val * 65536) (4 * bounds.variation.upper.val) + 65536 - 1) / 65536 := by
    rw [hdur, hi5, hi4, hi3, hvar, hi1', hi2']; omega
  cases h : cfg.maximum <;>
    simp only [h, hres, hdur', RttSpec.Precision.timeout, config, estimate, interval,
      RttSpec.Precision.scale, RttSpec.ceilDiv, Option.map_none, Option.map_some]

theorem timeout_spec (cfg : rtt.TcpConfig) (bounds : rtt.Estimate)
    (valid : (config cfg).Valid) (bounded : (estimate bounds).Bounded) :
    rtt.timeout cfg bounds ⦃ result => result.val =
      min RttSpec.clockLimit (RttSpec.Precision.timeout ⟨config cfg, valid⟩ (estimate bounds)) ⦄ := by
  unfold rtt.timeout
  have hfm : rtt.FAST_MS = ok (17592186044416#u64) := by unfold rtt.FAST_MS; rfl
  have hfs : rtt.FAST_SCALED = ok (1152921504606846976#u128) := by unfold rtt.FAST_SCALED; rfl
  rw [hfm, hfs]
  simp only [bind_ok]
  split
  · rename_i hcond
    have h1 : cfg.granularity.val < 17592186044416 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h2 : bounds.smoothed.upper.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have h3 : bounds.variation.upper.val < 1152921504606846976 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
    have hsize : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.U64_numBits_eq]
    step with shl_u64_eq cfg.granularity 16#i32 (by decide) (by decide) (by change cfg.granularity.val * 2 ^ 16 < 2 ^ 64; omega) as ⟨i2, hi2⟩
    have hi2' : i2.val = cfg.granularity.val * 65536 := by rw [hi2]; norm_num
    simp only [lift, bind_ok]
    have hvu : (UScalar.cast .U64 bounds.variation.upper).val = bounds.variation.upper.val := by scalar_tac
    have hsu : (UScalar.cast .U64 bounds.smoothed.upper).val = bounds.smoothed.upper.val := by scalar_tac
    step with shl_u64_eq (UScalar.cast .U64 bounds.variation.upper) 2#i32 (by decide) (by decide) (by rw [hvu]; change bounds.variation.upper.val * 2 ^ 2 < 2 ^ 64; omega) as ⟨i4, hi4⟩
    have hi4' : i4.val = 4 * bounds.variation.upper.val := by rw [hi4, hvu]; norm_num; ring
    step as ⟨variation, hvar⟩
    have hvar' : variation.val = max (cfg.granularity.val * 65536) (4 * bounds.variation.upper.val) := by
      rw [hvar, hi2', hi4']
    have ha1 : (core.num.U64.wrapping_add (UScalar.cast .U64 bounds.smoothed.upper) variation).val =
        bounds.smoothed.upper.val + variation.val := by
      rw [core.num.U64.wrapping_add_val_eq, hsu, hsize]; exact Nat.mod_eq_of_lt (by omega)
    have h65 : (65535#u64 : U64).val = 65535 := by rfl
    have ha2 : (core.num.U64.wrapping_add (core.num.U64.wrapping_add (UScalar.cast .U64 bounds.smoothed.upper) variation) 65535#u64).val =
        bounds.smoothed.upper.val + variation.val + 65535 := by
      rw [core.num.U64.wrapping_add_val_eq, ha1, h65, hsize]; exact Nat.mod_eq_of_lt (by omega)
    step with shr_u64_eq _ 16#i32 (by decide) (by decide) as ⟨duration, hdur⟩
    have hdur' : duration.val =
        (bounds.smoothed.upper.val + max (cfg.granularity.val * 65536) (4 * bounds.variation.upper.val) + 65536 - 1) / 65536 := by
      rw [hdur, ha2, hvar']; omega
    step as ⟨floor, hfloor⟩
    have hclk : RttSpec.clockLimit = 2 ^ 64 := by rfl
    have hfl_lt : floor.val < 2 ^ 64 := by scalar_tac
    have hfl_cast : (UScalar.cast UScalarTy.U128 floor).val = floor.val := by scalar_tac
    cases h : cfg.maximum with
    | none =>
      simp only [bind_ok, spec_ok, from_u64, RttSpec.Precision.timeout, config, estimate, interval,
        RttSpec.Precision.scale, RttSpec.ceilDiv, Option.map_none, h, hclk, hfl_cast]
      omega
    | some cap =>
      have hcp_lt : cap.val < 2 ^ 64 := by scalar_tac
      have hcp_cast : (UScalar.cast UScalarTy.U128 cap).val = cap.val := by scalar_tac
      dsimp only
      split
      · rename_i hlt
        have hlt' : cap.val < floor.val := by scalar_tac
        simp only [bind_ok, spec_ok, from_u64, RttSpec.Precision.timeout, config, estimate, interval,
          RttSpec.Precision.scale, RttSpec.ceilDiv, Option.map_some, h, hclk, hcp_cast]
        omega
      · rename_i hnlt
        have hge' : floor.val ≤ cap.val := by scalar_tac
        simp only [bind_ok, spec_ok, from_u64, RttSpec.Precision.timeout, config, estimate, interval,
          RttSpec.Precision.scale, RttSpec.ceilDiv, Option.map_some, h, hclk, hfl_cast]
        omega
  · exact timeout_wide_spec cfg bounds valid bounded

theorem config_new_spec (granularity initial floor : U64) (ceiling : Option U64) :
    rtt.TcpConfig.new granularity initial floor ceiling ⦃ result =>
      result.map config = (RttSpec.Tcp.Config.check
        ⟨granularity.val, initial.val, floor.val, ceiling.map (·.val)⟩).map Subtype.val ⦄ := by
  unfold rtt.TcpConfig.new
  cases ceiling <;> repeat' split
  all_goals simp only [spec_ok, config, Option.map_none, Option.map_some]
  all_goals rw [RttFacts.check_raw]
  all_goals split <;> simp_all [RttSpec.Tcp.Config.Valid]
  all_goals scalar_tac

theorem config_default_spec :
    rtt.TcpConfig.Insts.CoreDefaultDefault.default ⦃ result => config result = {} ⦄ := by
  simp [rtt.TcpConfig.Insts.CoreDefaultDefault.default, rtt.TcpConfig.DEFAULT, config]

attribute [local step] timeout_spec

theorem tcp_new_spec (cfg : rtt.TcpConfig) (valid : (config cfg).Valid) :
    rtt.Tcp.new cfg ⦃ result => tcp result = RttSpec.FiniteTcp.initial ⟨config cfg, valid⟩ ⦄ := by
  unfold rtt.Tcp.new
  step* by scalar_tac
  all_goals simp_all [tcp, RttSpec.FiniteTcp.initial, config]

theorem tcp_measure_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (value : U64)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.measure cfg before value ⦃ result =>
      tcp result = RttSpec.FiniteTcp.measure ⟨config cfg, valid⟩ (tcp before) value.val ⦄ := by
  have ready : (match before.estimate with
      | none => rtt.first value
      | some old => rtt.next old value) ⦃ result =>
        estimate result = RttSpec.Precision.update (tcp before).estimate value.val ⦄ := by
    cases h : before.estimate with
    | none => simpa [tcp, h, RttSpec.Precision.update] using first_spec value
    | some old =>
      have oldBound : (estimate old).Bounded := bounded.2.2 (estimate old) (by simp [tcp, h])
      simpa [tcp, h, RttSpec.Precision.update] using next_spec old value oldBound
  obtain ⟨updated, hu, huv⟩ := TableProofs.ok_of_spec ready
  have updatedBound : (estimate updated).Bounded := by
    rw [huv]
    exact (RttSpec.FiniteTcp.measure_bounded ⟨config cfg, valid⟩ (tcp before) value.val
      bounded (by unfold RttSpec.clockLimit; scalar_tac)).2.2 _ rfl
  obtain ⟨duration, hd, hdv⟩ := TableProofs.ok_of_spec (timeout_spec cfg updated valid updatedBound)
  unfold rtt.Tcp.measure
  cases h : before.estimate <;> simp only [h] at hu ⊢ <;> rw [hu]
  all_goals simp only [bind_ok, hd, spec_ok]
  all_goals simp [tcp, RttSpec.FiniteTcp.measure, huv, hdv]

attribute [local step] tcp_measure_spec

theorem tcp_observe_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (observation : rtt.TcpSample)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.observe cfg before observation ⦃ result =>
      tcp result = RttSpec.FiniteTcp.observe ⟨config cfg, valid⟩ (tcp before) (sample observation) ⦄ := by
  obtain ⟨allowed, ha, hav⟩ := TableProofs.ok_of_spec (eligible_spec observation)
  unfold rtt.Tcp.observe
  simp only [ha, bind_ok, hav]
  by_cases h : (sample observation).Eligible
  · have chronology := h.1
    simp only [sample] at chronology
    simp only [h, decide_true, ↓reduceIte]
    step* by scalar_tac
    all_goals simp_all [RttSpec.FiniteTcp.observe, sample]
  · simp [h, RttSpec.FiniteTcp.observe]

theorem tcp_expire_spec (cfg : rtt.TcpConfig) (before : rtt.Tcp) (syn : Bool)
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) :
    rtt.Tcp.expire cfg before syn ⦃ result =>
      tcp result = RttSpec.FiniteTcp.expire ⟨config cfg, valid⟩ (tcp before) syn ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  simp only [RttFacts.expire_eq]
  unfold rtt.Tcp.expire
  step* by scalar_tac
  all_goals split
  all_goals step* by scalar_tac
  all_goals cases h : cfg.maximum <;>
    simp_all [tcp, config,
      RttSpec.clockLimit] <;> scalar_tac

theorem tcp_begin_data_spec (before : rtt.Tcp) :
    rtt.Tcp.begin_data before ⦃ result => tcp result = RttSpec.FiniteTcp.beginData (tcp before) ⦄ := by
  unfold rtt.Tcp.begin_data
  cases h : before.short_syn_timeout <;> simp [tcp, RttSpec.FiniteTcp.beginData, h]

theorem tcp_clear_spec (before : rtt.Tcp) (forget : Bool) :
    rtt.Tcp.clear before forget ⦃ result => tcp result = RttSpec.FiniteTcp.clear (tcp before) forget ⦄ := by
  unfold rtt.Tcp.clear
  cases forget
  · simp [RttSpec.FiniteTcp.clear]
  · simp only [↓reduceIte]
    split
    · have h : before.backoffs.val < 2 := by scalar_tac
      simp [tcp, RttSpec.FiniteTcp.clear, show ¬ 2 ≤ before.backoffs.val by omega]
    · have h : 2 ≤ before.backoffs.val := by scalar_tac
      simp [tcp, RttSpec.FiniteTcp.clear, h]

theorem tcp_rto_spec (before : rtt.Tcp) :
    rtt.Tcp.impl.rto before ⦃ result => result.val = (tcp before).rto ⦄ := by
  simp [rtt.Tcp.impl.rto, tcp]

theorem tcp_retransmit_spec (before : rtt.Tcp) (now last : U64) (bounded : (tcp before).Bounded) :
    rtt.Tcp.may_retransmit before now last ⦃ result =>
      result = RttSpec.Tcp.mayRetransmit now.val last.val (tcp before).rto ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  unfold rtt.Tcp.may_retransmit
  step* by scalar_tac
  all_goals simp_all [RttSpec.Tcp.mayRetransmit, tcp]
  all_goals rfl

theorem deadline_spec (time : U128) (idle : U64) :
    rtt.deadline time idle ⦃ result => outcome result =
      if time.val < idle.val then .deadline time.val else .lifetime idle.val ⦄ := by
  unfold rtt.deadline
  step* +splitIte by scalar_tac
  all_goals simp_all [outcome]
  all_goals scalar_tac

attribute [local step] deadline_spec

/-- `running.map(|time| deadline(u128::from(time), idle))` is the match it replaced. -/
theorem timer_map (running : Option U64) (idle : U64) :
    core.option.Option.map rtt.Tcp.timer.closure.Insts.CoreOpsFunctionFnOnceTupleU64TimerOutcome
      running idle =
    (match running with
    | none => ok none
    | some time => do
      let i ← lift (UScalar.cast .U128 time)
      let «to» ← rtt.deadline i idle
      ok (some «to»)) := by
  cases running with
  | none => rfl
  | some time =>
    simp only [core.option.Option.map, lift, bind_ok,
      rtt.Tcp.timer.closure.Insts.CoreOpsFunctionFnOnceTupleU64TimerOutcome.call_once, from_u64]
    rfl

theorem tcp_timer_spec (before : rtt.Tcp) (running : Option U64) (now idle : U64)
    (action : rtt.TcpTimerEvent) (bounded : (tcp before).Bounded) :
    rtt.Tcp.timer before running now idle action ⦃ result => result.map outcome =
      RttSpec.FiniteTcp.timer (running.map (·.val)) now.val (tcp before).rto idle.val (event action) ⦄ := by
  have bound := bounded.1
  simp only [tcp, RttSpec.clockLimit] at bound
  unfold rtt.Tcp.timer
  simp only [from_u64, timer_map]
  cases action <;> cases running <;> step* +splitIte by scalar_tac
  all_goals simp_all [RttSpec.FiniteTcp.timer, RttSpec.Tcp.timer, event, tcp]

theorem tcp_smoothed_spec (before : rtt.Tcp) (bounded : (tcp before).Bounded) :
    rtt.Tcp.smoothed_rtt before ⦃ result => result.map (·.val) =
      (tcp before).estimate.map (fun bounds => RttSpec.ceilDiv bounds.smoothed.upper RttSpec.Precision.scale) ⦄ := by
  unfold rtt.Tcp.smoothed_rtt
  cases h : before.estimate with
  | none => simp [tcp, h]
  | some bounds =>
    have hb : (estimate bounds).Bounded := bounded.2.2 (estimate bounds) (by simp [tcp, h])
    simp only [RttSpec.Precision.Estimate.Bounded, estimate, interval,
      RttSpec.Precision.endpointLimit, RttSpec.Precision.scale] at hb
    simp only [rtt.SCALE]
    step* by scalar_tac
    all_goals simp_all [tcp, estimate, interval, RttSpec.ceilDiv, ceilDiv_eq, RttSpec.Precision.scale]
    all_goals scalar_tac

theorem eligible_matches_spec (test : rtt.Eligible) (observation : rtt.TcpSample) :
    rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample.matches test observation ⦃
      result => result = decide (sample observation).Eligible ⦄ := by
  simpa [rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample.matches] using eligible_spec observation

theorem select_tcp_spec {N : Usize} (available : table.Table rtt.TcpSample Unit N) :
    rtt.select_tcp available ⦃ result => result.map (·.val) = available.rows.val.findIdx?
      (TableProofs.hit (fun observation => decide (sample observation).Eligible)) ⦄ := by
  have pure : TableProofs.Pure rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample ()
      (fun observation => decide (sample observation).Eligible) := by
    intro observation
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (eligible_matches_spec () observation)
    simpa only [hv] using hr
  obtain ⟨result, hr, hv⟩ := TableProofs.find_spec
    rtt.Eligible.Insts.Fictionet_coreTableMatchesTcpSample available () _ pure
  unfold rtt.select_tcp
  rw [hr]
  simpa only [spec_ok] using hv

theorem tcp_bounds (cfg : rtt.TcpConfig) (valid : (config cfg).Valid) :
    (rtt.Tcp.new cfg ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before observation, (tcp before).Bounded →
      rtt.Tcp.observe cfg before observation ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before syn, (tcp before).Bounded →
      rtt.Tcp.expire cfg before syn ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before, (tcp before).Bounded →
      rtt.Tcp.begin_data before ⦃ result => (tcp result).Bounded ⦄) ∧
    (∀ before forget, (tcp before).Bounded →
      rtt.Tcp.clear before forget ⦃ result => (tcp result).Bounded ⦄) := by
  have cfgFits : (config cfg).Representable := by
    cases h : cfg.maximum <;>
      simp [config, RttSpec.Tcp.Config.Representable, RttSpec.clockLimit, h] <;> scalar_tac
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_new_spec cfg valid)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.initial_bounded ⟨config cfg, valid⟩ cfgFits
  · intro before observation bounded
    have sampleFits : (sample observation).Representable := by
      simp only [sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      scalar_tac
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_observe_spec cfg before observation valid bounded)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.observe_bounded ⟨config cfg, valid⟩ (tcp before) _ bounded sampleFits
  · intro before syn bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_expire_spec cfg before syn valid bounded)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.expire_bounded ⟨config cfg, valid⟩ (tcp before) syn bounded
  · intro before bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_begin_data_spec before)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.beginData_bounded (tcp before) bounded
  · intro before forget bounded
    obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (tcp_clear_spec before forget)
    rw [hr]
    simp only [spec_ok, hv]
    exact RttSpec.FiniteTcp.clear_bounded (tcp before) forget bounded

#print axioms tcp_bounds

#print axioms tcp_timer_spec
#print axioms tcp_smoothed_spec
#print axioms select_tcp_spec

#print axioms tcp_measure_spec
#print axioms tcp_observe_spec
#print axioms tcp_expire_spec
#print axioms tcp_begin_data_spec
#print axioms tcp_clear_spec
#print axioms tcp_retransmit_spec

#print axioms timeout_spec
#print axioms config_new_spec
#print axioms next_spec
#print axioms limit_duration_spec
#print axioms first_spec
#print axioms eligible_spec

end RttProofs
