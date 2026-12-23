module

public import TcpProtoSpec.Cubic

@[expose] public section

namespace TcpProtoSpec.Cubic

/-! ## Positive and Negative Witnesses -/

section Witnesses

def exState : State where
  cwnd := 146000
  ssthresh := 102200
  smss := 1460
  wMax := 146000
  cwndPrior := 146000
  cwndEpoch := 102200
  wEst := 102200
  k := 5
  tEpoch := 10
  epochActive := true
  fastConvergence := true
  inTimeout := false

/-! ### Constants witnesses -/

/-- Positive witness: RFC 9438 constants match `C = 0.4`, `β_cubic = 0.7`,
`α_cubic = 9 / 17`, and `(1 + β_cubic) / 2 = 17 / 20`. -/
theorem witness_constants_pos :
    C = 4 / 10 ∧ betaCubic = 7 / 10 ∧ alphaCubic = 9 / 17 ∧ fastConvFactor = 17 / 20 := by
  exact ⟨rfl, rfl, alphaCubic_eq, fastConvFactor_eq⟩

/-- Negative witness: CUBIC constants are distinct from Reno (`β = 0.5`, `α = 1`). -/
theorem witness_constants_neg : betaCubic ≠ 1 / 2 ∧ alphaCubic ≠ 1 := by
  rw [alphaCubic_eq]
  unfold betaCubic
  constructor <;> norm_num

/-! ### `K` witnesses (RFC 9438 §4.2 Fig. 2) -/

/-- Positive witness: `IsCubicK` and `IsCubicKSegs` accept exact `K = 5 s` for
`W_max = 150 SMSS = 219000`, `cwnd_epoch = 100 SMSS = 146000`, `SMSS = 1460`
(`0.4 * 1460 * 5^3 = 73000 = 219000 - 146000`), and `cubicK` evaluates to `5`. -/
theorem witness_k_pos :
    IsCubicK 219000 146000 1460 5 ∧
    IsCubicKSegs 150 100 5 ∧
    cubicK 219000 146000 1460 = 5 := by
  have hk : IsCubicK 219000 146000 1460 5 := by
    unfold IsCubicK C
    norm_num
  have hks : IsCubicKSegs 150 100 5 := by
    unfold IsCubicKSegs C
    norm_num
  have hval : cubicK 219000 146000 1460 = 5 :=
    isCubicK_unique (cubicK_satisfies (by norm_num)) hk
  exact ⟨hk, hks, hval⟩

/-- Positive witness: `IsCubicK` accepts `K = 0` whenever `W_max ≤ cwnd_epoch`. -/
theorem witness_k_zero_pos : IsCubicK 100000 146000 1460 0 := by
  unfold IsCubicK C
  norm_num

/-- Negative witness: `IsCubicK` rejects wrong positive `K = 4 s` and negative `K = -5 s`. -/
theorem witness_k_neg :
    ¬ IsCubicK 219000 146000 1460 4 ∧ ¬ IsCubicK 219000 146000 1460 (-5) := by
  unfold IsCubicK C
  constructor
  · rintro ⟨_, _, heq⟩
    norm_num at heq
  · rintro ⟨_, hnn, _⟩
    linarith

/-! ### `W_cubic(t)` witnesses (RFC 9438 §4.2 Fig. 1) -/

/-- Positive witness: `WCubicOk` matches plateau at `t = K`, concave value at
`t = 3 < K`, and convex value at `t = 7 > K`. -/
theorem witness_wcubic_pos :
    WCubicOk 219000 5 1460 5 219000 ∧
    WCubicOk 219000 5 1460 3 214328 ∧
    WCubicOk 219000 5 1460 7 223672 := by
  unfold WCubicOk wCubic C
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Negative witness: `WCubicOk` rejects concave window exceeding `W_max` before `K`. -/
theorem witness_wcubic_neg : ¬ WCubicOk 219000 5 1460 3 220000 := by
  unfold WCubicOk wCubic C
  norm_num

/-! ### `target` witnesses (RFC 9438 §4.2) -/

/-- Positive witness: `TargetOk` clamps above `1.5 * cwnd` to `1.5 * cwnd`,
leaves interior `W_cubic(t + RTT)` unchanged, and clamps below `cwnd` to `cwnd`. -/
theorem witness_target_pos :
    TargetOk 14600 14600 0 1460 5 (1 / 10) 21900 ∧
    TargetOk 214328 219000 5 1460 3 1 218416 ∧
    TargetOk 219000 219000 5 1460 2 1 219000 := by
  unfold TargetOk targetWindow wCubic C
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num at *
  · dsimp only
    split_ifs <;> norm_num at *
  · dsimp only
    split_ifs <;> norm_num at *

/-- Negative witness: `TargetOk` rejects targets exceeding `1.5 * cwnd` (faster
than slow start) and targets below `cwnd` (decreasing window). -/
theorem witness_target_neg :
    ¬ TargetOk 14600 14600 0 1460 5 (1 / 10) 30000 ∧
    ¬ TargetOk 219000 219000 5 1460 2 1 214328 := by
  unfold TargetOk
  constructor
  · rintro ⟨_, _, hhi⟩
    norm_num at hhi
  · rintro ⟨_, hlo, _⟩
    norm_num at hlo

/-! ### `W_est` witnesses (RFC 9438 §4.3 Fig. 4) -/

/-- Positive witness: `WEstStepOk` uses `α_cubic = 9 / 17` while `W_est < cwnd_prior`
and switches to `α = 1` once `W_est ≥ cwnd_prior`. -/
theorem witness_west_pos :
    WEstStepOk 102200 146000 102200 1460 1460 (102200 + 1314 / 119) ∧
    WEstStepOk 146000 146000 146000 1460 1460 (146000 + 73 / 5) := by
  unfold WEstStepOk wEstStep effectiveAlpha
  rw [alphaCubic_eq]
  constructor
  · refine ⟨by norm_num, ?_⟩
    split_ifs <;> norm_num at *
  · refine ⟨by norm_num, ?_⟩
    split_ifs <;> norm_num at *

/-- Negative witness: `WEstStepOk` rejects using Reno's `α = 1` while
`W_est < cwnd_prior`. -/
theorem witness_west_neg :
    ¬ WEstStepOk 102200 146000 102200 1460 1460 (102200 + 1460 * 1460 / 102200) := by
  unfold WEstStepOk wEstStep effectiveAlpha
  rw [alphaCubic_eq]
  rintro ⟨_, heq⟩
  split_ifs at heq <;> norm_num at *

/-! ### Reno-friendly, concave, and convex region witnesses (RFC 9438 §§4.2–4.5) -/

/-- Positive witness: Reno-friendly region (`W_cubic(0) = 146000 < W_est' = 150000`)
sets `cwnd' = W_est' = 150000`. -/
theorem witness_reno_friendly_pos :
    classifyRegion 146000 219000 5 1460 0 150000 = .renoFriendly ∧
    RenoFriendlyOk 146000 219000 5 1460 0 150000 150000 ∧
    CaStepOk 146000 219000 5 1460 0 (1 / 10) 150000 150000 := by
  unfold classifyRegion RenoFriendlyOk CaStepOk wCubic C
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> norm_num at *
  · norm_num
  · refine ⟨by norm_num, ?_⟩
    split_ifs <;> norm_num at *

/-- Negative witness: `CaStepOk` rejects ignoring `W_est'` in the Reno-friendly region. -/
theorem witness_reno_friendly_neg :
    ¬ CaStepOk 146000 219000 5 1460 0 (1 / 10) 150000 146000 := by
  unfold CaStepOk wCubic C
  rintro ⟨_, hstep⟩
  split_ifs at hstep <;> norm_num at *

/-- Positive witness: Concave region (`cwnd = 214328 < W_max = 219000`,
`W_cubic(3) = 214328 ≥ W_est' = 200000`) increments `cwnd` by
`((target - cwnd) / cwnd) * SMSS` where `target = W_cubic(4) = 218416`. -/
theorem witness_concave_pos :
    classifyRegion 214328 219000 5 1460 3 200000 = .concave ∧
    ConcaveStepOk 214328 219000 5 1460 3 1 200000
      (214328 + ((218416 - 214328) / 214328) * 1460) ∧
    CaStepOk 214328 219000 5 1460 3 1 200000
      (214328 + ((218416 - 214328) / 214328) * 1460) := by
  unfold classifyRegion ConcaveStepOk CaStepOk caIncrement targetWindow wCubic C
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> norm_num at *
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only
    split_ifs <;> norm_num at *
  · refine ⟨by norm_num, ?_⟩
    dsimp only
    split_ifs <;> norm_num at *

/-- Negative witness: `ConcaveStepOk` rejects `cwnd = W_max` (convex boundary)
and `CaStepOk` rejects zero increment in the concave region when `target > cwnd`. -/
theorem witness_concave_neg :
    ¬ ConcaveStepOk 219000 219000 5 1460 5 1 200000
        (219000 + ((219584 - 219000) / 219000) * 1460) ∧
    ¬ CaStepOk 214328 219000 5 1460 3 1 200000 214328 := by
  constructor
  · unfold ConcaveStepOk
    rintro ⟨_, _, hlt, _⟩
    linarith
  · unfold CaStepOk caIncrement targetWindow wCubic C
    rintro ⟨_, hstep⟩
    dsimp only at hstep
    split_ifs at hstep <;> norm_num at *

/-- Positive witness: Convex region (`cwnd = 223672 ≥ W_max = 219000`,
`W_cubic(7) = 223672 ≥ W_est' = 200000`) increments `cwnd` by
`((target - cwnd) / cwnd) * SMSS` where `target = W_cubic(8) = 234768`. -/
theorem witness_convex_pos :
    classifyRegion 223672 219000 5 1460 7 200000 = .convex ∧
    ConvexStepOk 223672 219000 5 1460 7 1 200000
      (223672 + ((234768 - 223672) / 223672) * 1460) ∧
    CaStepOk 223672 219000 5 1460 7 1 200000
      (223672 + ((234768 - 223672) / 223672) * 1460) := by
  unfold classifyRegion ConvexStepOk CaStepOk caIncrement targetWindow wCubic C
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> norm_num at *
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only
    split_ifs <;> norm_num at *
  · refine ⟨by norm_num, ?_⟩
    dsimp only
    split_ifs <;> norm_num at *

/-- Negative witness: `ConvexStepOk` rejects `cwnd < W_max` (concave region)
and `CaStepOk` rejects zero increment in convex maximum probing. -/
theorem witness_convex_neg :
    ¬ ConvexStepOk 214328 219000 5 1460 3 1 200000
        (214328 + ((218416 - 214328) / 214328) * 1460) ∧
    ¬ CaStepOk 223672 219000 5 1460 7 1 200000 223672 := by
  constructor
  · unfold ConvexStepOk
    rintro ⟨_, _, hge, _⟩
    linarith
  · unfold CaStepOk caIncrement targetWindow wCubic C
    rintro ⟨_, hstep⟩
    dsimp only at hstep
    split_ifs at hstep <;> norm_num at *

/-! ### Fast convergence witnesses (RFC 9438 §4.7) -/

/-- Positive witness: `FastConvergenceOk` scales `cwnd` by `17 / 20` when
enabled and `cwnd < W_max`, and records `cwnd` unchanged otherwise. -/
theorem witness_fast_conv_pos :
    FastConvergenceOk 116800 146000 true 99280 ∧
    FastConvergenceOk 146000 146000 true 146000 ∧
    FastConvergenceOk 116800 146000 false 116800 := by
  unfold FastConvergenceOk fastConvergenceWMax
  rw [fastConvFactor_eq]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> norm_num at *

/-- Negative witness: `FastConvergenceOk` rejects skipping the `17 / 20`
reduction when fast convergence is enabled and `cwnd < W_max`. -/
theorem witness_fast_conv_neg : ¬ FastConvergenceOk 116800 146000 true 116800 := by
  unfold FastConvergenceOk fastConvergenceWMax
  rw [fastConvFactor_eq]
  split_ifs <;> norm_num at *

/-! ### `ssthresh`, loss decrease, and ECN-Echo decrease witnesses (RFC 9438 §4.6) -/

/-- Positive witness: `cubicSsthresh` computes `0.7 * flight` above `2 SMSS`
and enforces the `2 SMSS` floor below it. -/
theorem witness_ssthresh_pos :
    cubicSsthresh 146000 1460 = 102200 ∧
    cubicSsthresh 1460 1460 = 2920 := by
  unfold cubicSsthresh betaCubic
  constructor <;> norm_num

/-- Negative witness: `cubicSsthresh` rejects Reno's `0.5 * flight` and rejects
values below `2 SMSS`. -/
theorem witness_ssthresh_neg :
    cubicSsthresh 146000 1460 ≠ 73000 ∧
    cubicSsthresh 1460 1460 ≠ 1022 := by
  unfold cubicSsthresh betaCubic
  constructor <;> norm_num

/-- Positive witness: `LossDecreaseOk` sets `cwnd = ssthresh = 0.7 * flight`. -/
theorem witness_loss_decrease_pos :
    LossDecreaseOk exState 146000
      { exState with cwnd := 102200, ssthresh := 102200, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold LossDecreaseOk FastConvergenceOk fastConvergenceWMax cubicSsthresh exState betaCubic
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · split_ifs <;> norm_num at *
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Negative witness: `LossDecreaseOk` rejects Reno's `β = 0.5` halving (73000). -/
theorem witness_loss_decrease_neg :
    ¬ LossDecreaseOk exState 146000
      { exState with cwnd := 73000, ssthresh := 73000, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold LossDecreaseOk cubicSsthresh exState betaCubic
  rintro ⟨_, _, hss, _⟩
  norm_num at hss

/-- Positive witness: `EceDecreaseOk` allows `cwnd = 1 SMSS` while keeping
`ssthresh = 2 SMSS`. -/
theorem witness_ece_decrease_pos :
    EceDecreaseOk exState 1460
      { exState with cwnd := 1460, ssthresh := 2920, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold EceDecreaseOk FastConvergenceOk fastConvergenceWMax cubicEceCwnd cubicSsthresh
    exState betaCubic
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · split_ifs <;> norm_num at *
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Negative witness: `EceDecreaseOk` rejects `ssthresh < 2 SMSS`. -/
theorem witness_ece_decrease_neg :
    ¬ EceDecreaseOk exState 1460
      { exState with cwnd := 1460, ssthresh := 1460, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold EceDecreaseOk cubicSsthresh exState betaCubic
  rintro ⟨_, _, _, hss, _⟩
  norm_num at hss

/-! ### Timeout and epoch-start witnesses (RFC 9438 §§4.2, 4.8) -/

/-- Positive witness: `TimeoutOk` resets `cwnd = 1 SMSS`, `K = 0`, `W_max = 0`,
and sets `ssthresh = 0.7 * flight`. -/
theorem witness_timeout_pos :
    TimeoutOk exState 87600 false
      { exState with cwnd := 1460, ssthresh := 61320, k := 0, wMax := 0,
                     cwndPrior := 146000, epochActive := false, inTimeout := true } := by
  unfold TimeoutOk cubicSsthresh exState betaCubic
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  norm_num

/-- Negative witness: `TimeoutOk` rejects keeping `K ≠ 0` after a timeout. -/
theorem witness_timeout_neg :
    ¬ TimeoutOk exState 87600 false
      { exState with cwnd := 1460, ssthresh := 61320, k := 5, wMax := 0,
                     cwndPrior := 146000, epochActive := false, inTimeout := true } := by
  unfold TimeoutOk
  rintro ⟨_, hk, _⟩
  norm_num at hk

/-- Holding the threshold requires an emitted retransmission even when the
sender already entered timeout recovery. -/
theorem witness_timeout_resent_threshold :
    let before := { exState with
      smss := 60, cwnd := 1460, ssthresh := 2920, inTimeout := true }
    let after := { before with cwnd := 60, k := 0, wMax := 0, epochActive := false }
    TimeoutOk before 1000 true after ∧
      ¬ TimeoutOk before 1000 false after ∧
      TimeoutOk before 1000 false { after with ssthresh := 700 } := by
  norm_num [TimeoutOk, cubicSsthresh, betaCubic]

/-- Positive witness: `EpochStartOk` computes exact `K` after loss (`W_max > cwnd`)
and sets `W_max' = cwnd, K' = 0` after timeout (`W_max = 0 ≤ cwnd`). -/
theorem witness_epoch_start_pos :
    EpochStartOk { exState with cwnd := 146000, wMax := 219000, epochActive := false } 10
      { exState with cwnd := 146000, wMax := 219000, cwndEpoch := 146000,
                     wEst := 146000, k := 5, tEpoch := 10, epochActive := true } ∧
    EpochStartOk { exState with cwnd := 61320, wMax := 0, epochActive := false } 20
      { exState with cwnd := 61320, wMax := 61320, cwndEpoch := 61320,
                     wEst := 61320, k := 0, tEpoch := 20, epochActive := true } := by
  unfold EpochStartOk IsCubicK exState C
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    split_ifs with hle
    · norm_num at hle
    · refine ⟨rfl, ?_⟩
      norm_num
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    split_ifs with hle
    · exact ⟨rfl, rfl⟩
    · norm_num at hle

/-- Negative witness: `EpochStartOk` rejects nonzero `K` on the first congestion
avoidance epoch after a timeout (`W_max = 0`). -/
theorem witness_epoch_start_neg :
    ¬ EpochStartOk { exState with cwnd := 61320, wMax := 0, epochActive := false } 20
      { exState with cwnd := 61320, wMax := 61320, cwndEpoch := 61320,
                     wEst := 61320, k := 3, tEpoch := 20, epochActive := true } := by
  unfold EpochStartOk exState
  rintro ⟨_, _, _, _, hrest⟩
  split_ifs at hrest with hle
  · norm_num at hrest
  · norm_num at hle

/-! ### Slow start and HyStart++ witnesses (RFC 9438 §4.10) -/

/-- Positive witness: `SlowStartOk` increments `cwnd` by `min bytesAcked smss`. -/
theorem witness_slow_start_pos : SlowStartOk false 14600 102200 1460 2920 16060 := by
  unfold SlowStartOk
  intro _
  norm_num

/-- Negative witness: `SlowStartOk` rejects incrementing by more than `1 SMSS`. -/
theorem witness_slow_start_neg : ¬ SlowStartOk false 14600 102200 1460 2920 17520 := by
  unfold SlowStartOk
  intro h
  have := h (by norm_num)
  norm_num at this

/-- Positive witness: in Conservative Slow Start an ACK of two segments adds
a quarter of one SMSS. -/
theorem witness_css_pos : SlowStartOk true 14600 102200 1460 2920 14965 := by
  unfold SlowStartOk
  intro _
  norm_num

/-- Negative witness: in Conservative Slow Start the full slow start step is too
much. -/
theorem witness_css_neg : ¬ SlowStartOk true 14600 102200 1460 2920 16060 := by
  unfold SlowStartOk
  intro h
  have := h (by norm_num)
  norm_num at this

/-- Positive witness: the first avoidance epoch after a loss-free HyStart++
exit (`W_max = 0`) takes `K = 0` and `W_max = cwnd` (RFC 9438 §4.10). -/
theorem witness_hystart_epoch_pos :
    EpochStartOk { exState with wMax := 0 } 5
      { exState with wMax := 146000, k := 0, cwndEpoch := 146000, wEst := 146000,
                     tEpoch := 5, epochActive := true } := by
  unfold EpochStartOk exState
  norm_num

/-- Negative witness: that epoch rejects a nonzero `K`. -/
theorem witness_hystart_epoch_neg :
    ¬ EpochStartOk { exState with wMax := 0 } 5
      { exState with wMax := 146000, k := 1, cwndEpoch := 146000, wEst := 146000,
                     tEpoch := 5, epochActive := true } := by
  unfold EpochStartOk exState
  norm_num

/-! ### Application-limited and idle-restart witnesses (RFC 9438 §§4.2, 5.8) -/

/-- Positive witness: `AppLimitedOk` keeps `cwnd` frozen and excludes the
app-limited gap from `t` (either by advancing `tEpoch` or clearing the epoch). -/
theorem witness_app_limited_pos :
    AppLimitedCwndOk 146000 146000 ∧
    AppLimitedOk 146000 10 3 true 146000 13 true ∧
    AppLimitedOk 146000 10 3 true 146000 10 false := by
  unfold AppLimitedCwndOk AppLimitedOk
  refine ⟨rfl, ⟨rfl, fun _ => Or.inr ⟨rfl, by norm_num⟩⟩, ⟨rfl, fun _ => Or.inl rfl⟩⟩

/-- A stage begun at 10 with application-limited ACKs at 13 and 14 and the next
ACK that is not application-limited at 16: `t` is 3. -/
theorem witness_elapsed_pos :
    limitedSinceAfter (limitedSinceAfter none 13 true) 14 true = some 13 ∧
    LimitedInStage 10 16 (some 13) ∧ ElapsedOk 10 16 (some 13) 3 ∧ ElapsedOk 10 16 none 6 := by
  unfold limitedSinceAfter LimitedInStage ElapsedOk
  refine ⟨by norm_num, ⟨by norm_num, fun s h => ?_⟩, by norm_num, by norm_num⟩
  cases h
  norm_num

/-- `ElapsedOk` rejects the `t` of the same stage that counts the
application-limited time (6), and one that counts it from the second
application-limited ACK (4). -/
theorem witness_elapsed_neg :
    ¬ ElapsedOk 10 16 (some 13) 6 ∧ ¬ ElapsedOk 10 16 (some 13) 4 := by
  unfold ElapsedOk
  constructor <;> norm_num

/-- Negative witness: `AppLimitedOk` rejects increasing `cwnd` while app-limited
and rejects keeping the epoch active without excluding the app-limited gap. -/
theorem witness_app_limited_neg :
    ¬ AppLimitedCwndOk 146000 147460 ∧
    ¬ AppLimitedOk 146000 10 3 true 147460 13 true ∧
    ¬ AppLimitedOk 146000 10 3 true 146000 10 true := by
  unfold AppLimitedCwndOk AppLimitedOk
  refine ⟨by norm_num, ?_, ?_⟩
  · rintro ⟨hc, _⟩
    norm_num at hc
  · rintro ⟨_, hgap⟩
    rcases hgap rfl with hf | ⟨_, ht⟩
    · cases hf
    · norm_num at ht

/-- Positive witness: `IdleRestartOk` clamps `cwnd` to `IW(1460) = 4380` after
idle `5 s > rto 1 s` and excludes the idle gap from `t` (by shifting `tEpoch`
or clearing the epoch), and leaves state unchanged when `idle ≤ rto`. -/
theorem witness_idle_restart_pos :
    IdleRestartOk 146000 1460 10 5 1 true 4380 15 true ∧
    IdleRestartOk 146000 1460 10 5 1 true 4380 10 false ∧
    IdleRestartOk 146000 1460 10 (1 / 2) 1 true 146000 10 true := by
  have hiw : initialWindowBytes 1460 = 4380 := by
    unfold initialWindowBytes initialWindowSegs
    split_ifs <;> norm_num at *
  unfold IdleRestartOk
  refine ⟨?_, ?_, ?_⟩
  · rw [ite_eq_left (by norm_num), hiw]
    exact ⟨by norm_num, fun _ => Or.inr ⟨rfl, by norm_num⟩, fun h => by cases h⟩
  · rw [ite_eq_left (by norm_num), hiw]
    exact ⟨by norm_num, fun _ => Or.inl rfl, fun h => by cases h⟩
  · rw [ite_eq_right (by norm_num)]
    exact ⟨rfl, rfl, rfl⟩

/-- Negative witness: `IdleRestartOk` rejects failing to exclude the idle gap
from `t` and rejects failing to reduce `cwnd` to `IW` when `idle > rto`. -/
theorem witness_idle_restart_neg :
    ¬ IdleRestartOk 146000 1460 10 5 1 true 4380 10 true ∧
    ¬ IdleRestartOk 146000 1460 10 5 1 true 146000 15 true := by
  have hiw : initialWindowBytes 1460 = 4380 := by
    unfold initialWindowBytes initialWindowSegs
    split_ifs <;> norm_num at *
  unfold IdleRestartOk
  constructor
  · intro h
    rw [ite_eq_left (by norm_num)] at h
    rcases h.2.1 rfl with hf | ⟨_, ht⟩
    · cases hf
    · norm_num at ht
  · intro h
    rw [ite_eq_left (by norm_num), hiw] at h
    have hcw := h.1
    norm_num at hcw

end Witnesses

end TcpProtoSpec.Cubic
