module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# RFC 9438: CUBIC for Fast and Long-Distance Networks

Formal specification of RFC 9438 CUBIC congestion control in exact real
arithmetic (`ℝ`), with verbatim official RFC 9438 quotes and section numbers
directly above every rule, followed by algebraic properties and concrete
positive and negative machine-checked witnesses for every rule.

Window sizes are expressed in octets with explicit `smss > 0` (matching
RFC 9438 §4.1's byte-unit formulation) alongside segment-unit forms
(`*Segs`, recovered at `smss = 1`); all times are in seconds. Implementation
limits, fixed-point scaling, and integer quantization error bounds belong in
`crates/layers/tcp/verification/`, not in this protocol specification.

| RFC 9438 section | Requirement | Definition |
| --- | --- | --- |
| §§4.1.1, 4.3, 4.6, 4.7, 5.1 | `C = 0.4`, `β_cubic = 0.7`, `α_cubic = 3*(1-β)/(1+β) = 9/17`, fast convergence `(1+β)/2 = 17/20` | `C`, `betaCubic`, `alphaCubic`, `fastConvFactor` |
| §4.2 Fig. 2 | `K = cbrt((W_max - cwnd_epoch) / C)` | `IsCubicKSegs`, `cubicKSegs`, `IsCubicK`, `cubicK` |
| §4.2 Fig. 1 | `W_cubic(t) = C * (t - K)^3 + W_max` | `wCubicSegs`, `wCubic`, `WCubicOk` |
| §4.2 | `target = clamp(W_cubic(t + RTT), cwnd, 1.5 * cwnd)` | `targetSegs`, `targetWindow`, `TargetOk` |
| §4.3 Fig. 4 | `W_est = W_est + α_cubic * (segments_acked / cwnd)`, `α = 1` once `W_est ≥ cwnd_prior` | `effectiveAlpha`, `wEstStepSegs`, `wEstStep`, `WEstStepOk` |
| §§4.2–4.5 | Reno-friendly (`W_cubic(t) < W_est`), concave (`cwnd < W_max`), convex (`cwnd ≥ W_max`) | `Region`, `classifyRegion`, `RenoFriendlyOk`, `ConcaveStepOk`, `ConvexStepOk`, `CaStepOk` |
| §§4.2, 5.8 | Application-limited cwnd freeze and idle restart excluding inactive gaps from `t` | `AppLimitedCwndOk`, `AppLimitedOk`, `limitedSinceAfter`, `ElapsedOk`, `IdleRestartOk` |
| §§4.6 Fig. 5, 4.7 | Fast convergence `W_max`, `ssthresh = max(flight * β_cubic, 2 * SMSS)`, loss & ECE decrease | `FastConvergenceOk`, `cubicSsthresh`, `cubicEceCwnd`, `LossDecreaseOk`, `EceDecreaseOk` |
| §4.8 | Timeout: `cwnd = 1 SMSS`, `ssthresh` via `β_cubic`, `K = 0`, `W_max = 0`; post-timeout CA epoch | `TimeoutOk`, `EpochStartOk` |
| §4.10 | Slow start when `cwnd ≤ ssthresh`, with HyStart++'s Conservative Slow Start (RFC 9406 §4.2); after a loss-free HyStart++ exit the first avoidance epoch takes `K = 0`, `W_max = cwnd` (`EpochStartOk` with `W_max = 0`) | `SlowStartOk`, `EpochStartOk` |
-/

namespace TcpProtoSpec.Cubic

/-! ## Units and Constants (RFC 9438 §§4.1, 4.3, 4.6, 4.7, 5.1) -/

/- RFC 9438 §4.1, verbatim:

   The unit of all window sizes in this document is segments of the
   SMSS, and the unit of all times is seconds.  Implementations can use
   bytes to express window sizes, which would require factoring in the
   SMSS wherever necessary and replacing _segments_acked_ (Figure 4)
   with the number of acknowledged bytes.
-/

/- RFC 9438 §4.6, verbatim:

   The parameter β__cubic_ SHOULD be set to 0.7, which is different from
   the multiplicative decrease factor used in [RFC5681] (and [RFC6675])
   during fast recovery.
-/

/-- RFC 9438 §4.6 multiplicative decrease factor `β_cubic = 0.7`. -/
noncomputable def betaCubic : ℝ := (7 : ℝ) / 10

/- RFC 9438 §4.1.1, verbatim:

   *  _C_: Constant that determines the aggressiveness of CUBIC in
      competing with other congestion control algorithms in high-BDP
      networks.  Please see Section 5 for more explanation on how it is
      set.  The unit for _C_ is

                                  segment
                                  ───────
                                        3
                                  second
-/

/- RFC 9438 §5.1, verbatim:

   Based on these observations and extensive
   deployment experience, _C_=0.4 seems to provide a good balance
   between Reno-friendliness and aggressiveness of window increase.
   Therefore, _C_ SHOULD be set to 0.4.
-/

/-- RFC 9438 §§4.1.1, 5.1 scaling constant `C = 0.4` (segments / s³). -/
noncomputable def C : ℝ := (4 : ℝ) / 10

/- RFC 9438 §4.3, verbatim:

   Thus, CUBIC uses Figure 4 to estimate the window size _W_est_ in the
   Reno-friendly region with

                                       1 - β
                                            cubic
                          α      = 3 * ──────────
                           cubic       1 + β
                                            cubic
-/

/-- RFC 9438 §4.3 additive increase factor
`α_cubic = 3 * (1 - β_cubic) / (1 + β_cubic)`. -/
noncomputable def alphaCubic : ℝ := 3 * (1 - betaCubic) / (1 + betaCubic)

/-- Exact rational value `α_cubic = 9 / 17` for `β_cubic = 0.7` (RFC 9438 §4.3). -/
theorem alphaCubic_eq : alphaCubic = (9 : ℝ) / 17 := by
  unfold alphaCubic betaCubic
  norm_num

/- RFC 9438 §4.7, verbatim:

       ⎧       1 + β
       ⎪            cubic
       ⎪cwnd * ────────── if  cwnd < W     and fast convergence enabled,
W    = ⎨           2                  max
 max   ⎪                  further reduce  W
       ⎪                                   max
       ⎩cwnd             otherwise, remember cwnd before reduction
-/

/-- RFC 9438 §4.7 fast convergence factor `(1 + β_cubic) / 2`. -/
noncomputable def fastConvFactor : ℝ := (1 + betaCubic) / 2

/-- Exact rational value `(1 + β_cubic) / 2 = 17 / 20` for `β_cubic = 0.7` (RFC 9438 §4.7). -/
theorem fastConvFactor_eq : fastConvFactor = (17 : ℝ) / 20 := by
  unfold fastConvFactor betaCubic
  norm_num

/- RFC 5681 §3.1 (referenced by RFC 9438 §§4.8, 5.8), verbatim:

   If SMSS > 2190 bytes:
       IW = 2 * SMSS bytes and MUST NOT be more than 2 segments
   If (SMSS > 1095 bytes) and (SMSS <= 2190 bytes):
       IW = 3 * SMSS bytes and MUST NOT be more than 3 segments
   if SMSS <= 1095 bytes:
       IW = 4 * SMSS bytes and MUST NOT be more than 4 segments
-/

/-- RFC 5681 §3.1 initial congestion window in segments for a given SMSS (in octets). -/
noncomputable def initialWindowSegs (smss : ℝ) : ℝ :=
  if smss > 2190 then 2
  else if smss > 1095 then 3
  else 4

/-- RFC 5681 §3.1 initial congestion window in octets for a given SMSS (in octets). -/
noncomputable def initialWindowBytes (smss : ℝ) : ℝ :=
  initialWindowSegs smss * smss

/-! ## Abstract CUBIC State (RFC 9438 §4.1.2) -/

/- RFC 9438 §4.1.2, verbatim:

   This section defines the variables required to implement CUBIC:
   *  _RTT_: Smoothed round-trip time in seconds, calculated as
      described in [RFC6298].
   *  _cwnd_: Current congestion window in segments.
   *  _ssthresh_: Current slow start threshold in segments.
   *  _cwnd_prior_: Size of _cwnd_ in segments at the time of setting
      _ssthresh_ most recently, either upon exiting the first slow start
      or just before _cwnd_ was reduced in the last congestion event.
   *  _W_max_: Size of _cwnd_ in segments just before _cwnd_ was reduced
      in the last congestion event when fast convergence is disabled
      (same as _cwnd_prior_ on a congestion event).  However, if fast
      convergence is enabled, _W_max_ may be further reduced based on
      the current saturation point.
   *  _K_: The time period in seconds it takes to increase the
      congestion window size at the beginning of the current congestion
      avoidance stage to _W_max_.
   *  _t_current_: Current time of the system in seconds.
   *  _t_epoch_: The time in seconds at which the current congestion
      avoidance stage started.
   *  _cwnd_epoch_: The _cwnd_ at the beginning of the current
      congestion avoidance stage, i.e., at time _t_epoch_.
   *  W_cubic(_t_): The congestion window in segments at time _t_ in
      seconds based on the cubic increase function, as described in
      Section 4.2.
   *  _target_: Target value of the congestion window in segments after
      the next RTT -- that is, W_cubic(_t_ + _RTT_), as described in
      Section 4.2.
   *  _W_est_: An estimate for the congestion window in segments in the
      Reno-friendly region -- that is, an estimate for the congestion
      window of Reno.
-/

/-- Abstract RFC 9438 §4.1.2 CUBIC congestion control state in exact real
arithmetic (window sizes in octets with explicit `smss > 0`; times in seconds).
Setting `smss = 1` recovers exact segment units. -/
structure State where
  cwnd : ℝ
  ssthresh : ℝ
  smss : ℝ
  wMax : ℝ
  cwndPrior : ℝ
  cwndEpoch : ℝ
  wEst : ℝ
  k : ℝ
  tEpoch : ℝ
  epochActive : Bool
  fastConvergence : Bool
  inTimeout : Bool

/-! ## K and W_cubic (RFC 9438 §4.2) -/

/- RFC 9438 §4.2, verbatim:

   _K_ is the time period that the above
   function takes to increase the congestion window size at the
   beginning of the current congestion avoidance stage to _W_max_ if
   there are no further congestion events.  _K_ is calculated using the
   following equation:

                                ┌────────────────┐
                             3  │W    - cwnd
                             ╲  │ max       epoch
                         K =  ╲ │────────────────
                               ╲│       C

                                  Figure 2

   where _cwnd_epoch_ is the congestion window at the beginning of the
   current congestion avoidance stage.
-/

/-- RFC 9438 §4.2 Figure 2 in segments and seconds:
`K ≥ 0` and `C * K^3 = max 0 (W_max - cwnd_epoch)`. -/
def IsCubicKSegs (wMax cwndEpoch k : ℝ) : Prop :=
  0 ≤ k ∧ C * k ^ 3 = max 0 (wMax - cwndEpoch)

/-- Closed-form RFC 9438 §4.2 Figure 2 `K` in segments and seconds:
`((max 0 (W_max - cwnd_epoch)) / C)^(1/3)`. -/
noncomputable def cubicKSegs (wMax cwndEpoch : ℝ) : ℝ :=
  (max 0 (wMax - cwndEpoch) / C) ^ ((1 : ℝ) / 3)

/-- RFC 9438 §4.2 Figure 2 in octets (with `smss > 0`) and seconds:
`K ≥ 0` and `C * SMSS * K^3 = max 0 (W_max - cwnd_epoch)`. -/
def IsCubicK (wMax cwndEpoch smss k : ℝ) : Prop :=
  0 < smss ∧ 0 ≤ k ∧ C * smss * k ^ 3 = max 0 (wMax - cwndEpoch)

/-- Closed-form RFC 9438 §4.2 Figure 2 `K` in octets and seconds:
`((max 0 (W_max - cwnd_epoch)) / (C * SMSS))^(1/3)`. -/
noncomputable def cubicK (wMax cwndEpoch smss : ℝ) : ℝ :=
  (max 0 (wMax - cwndEpoch) / (C * smss)) ^ ((1 : ℝ) / 3)

private theorem c_pos : (0 : ℝ) < C := by
  unfold C
  norm_num

private theorem cube_eq_imp_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) :
    a = b := by
  have hfact : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
    linarith [show (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 by ring]
  rcases mul_eq_zero.mp hfact with hsub | hquad
  · linarith
  · have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have haz : a ^ 2 = 0 := by linarith
    have hbz : b ^ 2 = 0 := by linarith
    have ha0 : a = 0 := sq_eq_zero_iff.mp haz
    have hb0 : b = 0 := sq_eq_zero_iff.mp hbz
    linarith

/-- Existence: `cubicKSegs` satisfies `IsCubicKSegs`. -/
theorem cubicKSegs_satisfies (wMax cwndEpoch : ℝ) :
    IsCubicKSegs wMax cwndEpoch (cubicKSegs wMax cwndEpoch) := by
  unfold IsCubicKSegs cubicKSegs
  have hbase : 0 ≤ max 0 (wMax - cwndEpoch) / C :=
    div_nonneg (le_max_left _ _) (le_of_lt c_pos)
  refine ⟨Real.rpow_nonneg hbase _, ?_⟩
  have hcube : ((max 0 (wMax - cwndEpoch) / C) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
      max 0 (wMax - cwndEpoch) / C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  rw [hcube]
  have hcne : C ≠ 0 := ne_of_gt c_pos
  field_simp [hcne]

/-- Uniqueness of `K` in segments (RFC 9438 §4.2 Figure 2). -/
theorem isCubicKSegs_unique {wMax cwndEpoch k₁ k₂ : ℝ}
    (h₁ : IsCubicKSegs wMax cwndEpoch k₁) (h₂ : IsCubicKSegs wMax cwndEpoch k₂) :
    k₁ = k₂ := by
  have h3 : k₁ ^ 3 = k₂ ^ 3 := by
    have hmul : C * k₁ ^ 3 = C * k₂ ^ 3 := by linarith [h₁.2, h₂.2]
    exact mul_left_cancel₀ (ne_of_gt c_pos) hmul
  exact cube_eq_imp_eq h₁.1 h₂.1 h3

/-- Existence: `cubicK` satisfies `IsCubicK` for every `smss > 0`. -/
theorem cubicK_satisfies {wMax cwndEpoch smss : ℝ} (hsmss : 0 < smss) :
    IsCubicK wMax cwndEpoch smss (cubicK wMax cwndEpoch smss) := by
  unfold IsCubicK cubicK
  have hcs : 0 < C * smss := mul_pos c_pos hsmss
  have hbase : 0 ≤ max 0 (wMax - cwndEpoch) / (C * smss) :=
    div_nonneg (le_max_left _ _) (le_of_lt hcs)
  refine ⟨hsmss, Real.rpow_nonneg hbase _, ?_⟩
  have hcube : ((max 0 (wMax - cwndEpoch) / (C * smss)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
      max 0 (wMax - cwndEpoch) / (C * smss) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  rw [hcube]
  have hcne : C ≠ 0 := ne_of_gt c_pos
  have hsmss_ne : smss ≠ 0 := ne_of_gt hsmss
  field_simp [hcne, hsmss_ne]

/-- Uniqueness of `K` in octets (RFC 9438 §4.2 Figure 2). -/
theorem isCubicK_unique {wMax cwndEpoch smss k₁ k₂ : ℝ}
    (h₁ : IsCubicK wMax cwndEpoch smss k₁) (h₂ : IsCubicK wMax cwndEpoch smss k₂) :
    k₁ = k₂ := by
  have hcs : 0 < C * smss := mul_pos c_pos h₁.1
  have h3 : k₁ ^ 3 = k₂ ^ 3 := by
    have hmul : C * smss * k₁ ^ 3 = C * smss * k₂ ^ 3 := by linarith [h₁.2.2, h₂.2.2]
    exact mul_left_cancel₀ (ne_of_gt hcs) hmul
  exact cube_eq_imp_eq h₁.2.1 h₂.2.1 h3

/-- Exact correspondence between octet-unit and segment-unit `IsCubicK`. -/
theorem isCubicK_iff_segs {wMax cwndEpoch smss k : ℝ} (hsmss : 0 < smss) :
    IsCubicK (wMax * smss) (cwndEpoch * smss) smss k ↔ IsCubicKSegs wMax cwndEpoch k := by
  unfold IsCubicK IsCubicKSegs
  have hmax : max 0 (wMax * smss - cwndEpoch * smss) = max 0 (wMax - cwndEpoch) * smss := by
    rw [← sub_mul, max_mul_of_nonneg _ _ (le_of_lt hsmss), zero_mul]
  rw [hmax]
  constructor
  · rintro ⟨_, hk, heq⟩
    refine ⟨hk, ?_⟩
    have hmul : C * k ^ 3 * smss = max 0 (wMax - cwndEpoch) * smss := by linarith
    exact mul_right_cancel₀ (ne_of_gt hsmss) hmul
  · rintro ⟨hk, heq⟩
    refine ⟨hsmss, hk, ?_⟩
    calc C * smss * k ^ 3 = (C * k ^ 3) * smss := by ring
      _ = max 0 (wMax - cwndEpoch) * smss := by rw [heq]

/-- When `W_max ≤ cwnd_epoch`, `IsCubicK` forces `K = 0`. -/
theorem isCubicK_zero_of_le {wMax cwndEpoch smss k : ℝ}
    (h : IsCubicK wMax cwndEpoch smss k) (hle : wMax ≤ cwndEpoch) : k = 0 := by
  have h0 : IsCubicK wMax cwndEpoch smss 0 := by
    refine ⟨h.1, le_refl 0, ?_⟩
    have hsub : wMax - cwndEpoch ≤ 0 := by linarith
    rw [max_eq_left hsub]
    ring
  exact isCubicK_unique h h0

/- RFC 9438 §4.2, verbatim:

   CUBIC uses the following window increase function:

                                             3
                      W     (t) = C * (t - K)  + W
                       cubic                      max

                                  Figure 1

   where _t_ is the elapsed time in seconds from the beginning of the
   current congestion avoidance stage -- that is,

                           t = t        - t
                                current    epoch
-/

/-- RFC 9438 §4.2 Figure 1 in segments and seconds:
`W_cubic(t) = C * (t - K)^3 + W_max`. -/
noncomputable def wCubicSegs (wMax k t : ℝ) : ℝ :=
  C * (t - k) ^ 3 + wMax

/-- RFC 9438 §4.2 Figure 1 in octets (with SMSS `smss`) and seconds:
`W_cubic(t) = C * SMSS * (t - K)^3 + W_max`. -/
noncomputable def wCubic (wMax k smss t : ℝ) : ℝ :=
  C * smss * (t - k) ^ 3 + wMax

/-- Predicate form of RFC 9438 §4.2 Figure 1 (octets and seconds). -/
def WCubicOk (wMax k smss t out : ℝ) : Prop :=
  out = wCubic wMax k smss t

/-- Scaling identity linking octet-unit and segment-unit `W_cubic`. -/
theorem wCubic_eq_segs (wMax k smss t : ℝ) :
    wCubic (wMax * smss) k smss t = wCubicSegs wMax k t * smss := by
  unfold wCubic wCubicSegs
  ring

/-- At `t = K`, `W_cubic(K) = W_max` (the plateau of RFC 9438 §4.2 Figure 1). -/
theorem wCubic_at_k (wMax k smss : ℝ) : wCubic wMax k smss k = wMax := by
  unfold wCubic
  ring

/-- At `t = 0`, when `cwnd_epoch ≤ W_max` and `IsCubicK wMax cwndEpoch smss k`,
`W_cubic(0) = cwnd_epoch` (RFC 9438 §4.2 Figure 2 defining property). -/
theorem wCubic_at_zero_of_isCubicK {wMax cwndEpoch smss k : ℝ}
    (hle : cwndEpoch ≤ wMax) (hk : IsCubicK wMax cwndEpoch smss k) :
    wCubic wMax k smss 0 = cwndEpoch := by
  unfold wCubic
  have hsub : 0 ≤ wMax - cwndEpoch := by linarith
  have hk3 : C * smss * k ^ 3 = wMax - cwndEpoch := by
    have := hk.2.2
    rwa [max_eq_right hsub] at this
  have hneg : C * smss * (0 - k) ^ 3 = -(C * smss * k ^ 3) := by ring
  linarith

/-- `W_cubic(t)` is strictly increasing in elapsed time `t` for `smss > 0`. -/
theorem wCubic_strictMono_t {wMax k smss t₁ t₂ : ℝ} (hsmss : 0 < smss) (ht : t₁ < t₂) :
    wCubic wMax k smss t₁ < wCubic wMax k smss t₂ := by
  unfold wCubic
  have hcs : 0 < C * smss := mul_pos c_pos hsmss
  have ha : t₁ - k < t₂ - k := by linarith
  have hcube : (t₁ - k) ^ 3 < (t₂ - k) ^ 3 := by
    have hdiff : (t₂ - k) ^ 3 - (t₁ - k) ^ 3 =
        ((t₂ - k) - (t₁ - k)) *
          ((t₂ - k) ^ 2 + (t₂ - k) * (t₁ - k) + (t₁ - k) ^ 2) := by ring
    have hquad : 0 < (t₂ - k) ^ 2 + (t₂ - k) * (t₁ - k) + (t₁ - k) ^ 2 := by
      have hne : (t₂ - k) - (t₁ - k) ≠ 0 := by linarith
      have hsq : 0 < ((t₂ - k) - (t₁ - k)) ^ 2 := sq_pos_of_ne_zero hne
      nlinarith [hsq, sq_nonneg ((t₂ - k) + (t₁ - k))]
    nlinarith
  nlinarith

/- RFC 9438 §4.2, verbatim:

   Upon receiving a new ACK during congestion avoidance, CUBIC computes
   the _target_ congestion window size after the next _RTT_ using
   Figure 1 as follows, where _RTT_ is the smoothed round-trip time.
   The lower and upper bounds below ensure that CUBIC's congestion
   window increase rate is non-decreasing and is less than the increase
   rate of slow start [SXEZ19].

                 ⎧
                 ⎪cwnd            if  W     (t + RTT) < cwnd
                 ⎪                     cubic
                 ⎨1.5 * cwnd      if  W     (t + RTT) > 1.5 * cwnd
        target = ⎪                     cubic
                 ⎪W     (t + RTT) otherwise
                 ⎩ cubic
-/

/-- RFC 9438 §4.2 target congestion window after one RTT (segments and seconds),
clamped to `[cwnd, 1.5 * cwnd]`. -/
noncomputable def targetSegs (cwnd wMax k t rtt : ℝ) : ℝ :=
  let wNext := wCubicSegs wMax k (t + rtt)
  if wNext < cwnd then cwnd
  else if wNext > (3 / 2 : ℝ) * cwnd then (3 / 2 : ℝ) * cwnd
  else wNext

/-- RFC 9438 §4.2 target congestion window after one RTT (octets and seconds),
clamped to `[cwnd, 1.5 * cwnd]`. -/
noncomputable def targetWindow (cwnd wMax k smss t rtt : ℝ) : ℝ :=
  let wNext := wCubic wMax k smss (t + rtt)
  if wNext < cwnd then cwnd
  else if wNext > (3 / 2 : ℝ) * cwnd then (3 / 2 : ℝ) * cwnd
  else wNext

/-- Predicate form of RFC 9438 §4.2 target window computation and clamping bounds. -/
def TargetOk (cwnd wMax k smss t rtt target : ℝ) : Prop :=
  target = targetWindow cwnd wMax k smss t rtt ∧
  cwnd ≤ target ∧
  target ≤ (3 / 2 : ℝ) * cwnd

/-- For `cwnd ≥ 0`, `targetWindow` always lies in `[cwnd, 1.5 * cwnd]`. -/
theorem targetWindow_bounds {cwnd wMax k smss t rtt : ℝ} (hcwnd : 0 ≤ cwnd) :
    cwnd ≤ targetWindow cwnd wMax k smss t rtt ∧
    targetWindow cwnd wMax k smss t rtt ≤ (3 / 2 : ℝ) * cwnd := by
  unfold targetWindow
  dsimp only
  split_ifs with h1 h2
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

/-- Scaling identity linking octet-unit and segment-unit `targetWindow`. -/
theorem targetWindow_eq_segs {cwnd wMax k smss t rtt : ℝ} (hsmss : 0 < smss) :
    targetWindow (cwnd * smss) (wMax * smss) k smss t rtt =
      targetSegs cwnd wMax k t rtt * smss := by
  unfold targetWindow targetSegs
  dsimp only
  rw [wCubic_eq_segs]
  have hlt1 : wCubicSegs wMax k (t + rtt) * smss < cwnd * smss ↔
      wCubicSegs wMax k (t + rtt) < cwnd := by
    constructor <;> intro h <;> nlinarith
  have hgt2 : wCubicSegs wMax k (t + rtt) * smss > (3 / 2 : ℝ) * (cwnd * smss) ↔
      wCubicSegs wMax k (t + rtt) > (3 / 2 : ℝ) * cwnd := by
    constructor <;> intro h <;> nlinarith
  by_cases h1 : wCubicSegs wMax k (t + rtt) < cwnd
  · simp [hlt1.mpr h1, h1]
  · have h1' : ¬ (wCubicSegs wMax k (t + rtt) * smss < cwnd * smss) := mt hlt1.mp h1
    by_cases h2 : wCubicSegs wMax k (t + rtt) > (3 / 2 : ℝ) * cwnd
    · simp [h1', h1, hgt2.mpr h2, h2]
      ring
    · have h2' : ¬ (wCubicSegs wMax k (t + rtt) * smss > (3 / 2 : ℝ) * (cwnd * smss)) :=
        mt hgt2.mp h2
      simp [h1', h1, h2', h2]

/-! ## Reno-Friendly, Concave, and Convex Regions (RFC 9438 §§4.2–4.5) -/

/- RFC 9438 §4.3, verbatim:

   _W_est_ is set equal to _cwnd_epoch_ at the start of the congestion
   avoidance stage.  After that, on every new ACK, _W_est_ is updated
   using Figure 4.  Note that this equation uses _segments_acked_ and
   _cwnd_ is measured in segments.  An implementation that measures
   _cwnd_ in bytes should adjust the equation accordingly using the
   number of acknowledged bytes and the SMSS.

                                          segments_acked
                   W    = W    + α      * ──────────────
                    est    est    cubic        cwnd

                                  Figure 4

   Once _W_est_ has grown to reach the _cwnd_ at the time of most
   recently setting _ssthresh_ -- that is, _W_est_ >= _cwnd_prior_ --
   the sender SHOULD set α__cubic_ to 1 to ensure that it can achieve
   the same congestion window increment rate as Reno, which uses AIMD(1,
   0.5).
-/

/-- RFC 9438 §4.3 effective additive increase factor: `α_cubic = 9 / 17` while
`W_est < cwnd_prior`, and `1` once `W_est ≥ cwnd_prior`. -/
noncomputable def effectiveAlpha (wEst cwndPrior : ℝ) : ℝ :=
  if wEst ≥ cwndPrior then 1 else alphaCubic

/-- RFC 9438 §4.3 Figure 4 `W_est` step in segments:
`W_est' = W_est + α * (segments_acked / cwnd)`. -/
noncomputable def wEstStepSegs (wEst cwndPrior cwnd segsAcked : ℝ) : ℝ :=
  wEst + effectiveAlpha wEst cwndPrior * (segsAcked / cwnd)

/-- RFC 9438 §4.3 Figure 4 `W_est` step in octets (with SMSS `smss`):
`W_est' = W_est + α * (bytes_acked * SMSS / cwnd)`. -/
noncomputable def wEstStep (wEst cwndPrior cwnd smss bytesAcked : ℝ) : ℝ :=
  wEst + effectiveAlpha wEst cwndPrior * (bytesAcked * smss / cwnd)

/-- Predicate form of RFC 9438 §4.3 Figure 4 `W_est` update (requires `cwnd > 0`). -/
def WEstStepOk (wEst cwndPrior cwnd smss bytesAcked wEst' : ℝ) : Prop :=
  0 < cwnd ∧ wEst' = wEstStep wEst cwndPrior cwnd smss bytesAcked

/-- Scaling identity linking octet-unit and segment-unit `wEstStep`. -/
theorem wEstStep_eq_segs {wEst cwndPrior cwnd smss segsAcked : ℝ}
    (hsmss : 0 < smss) (hcwnd : cwnd ≠ 0) :
    wEstStep (wEst * smss) (cwndPrior * smss) (cwnd * smss) smss (segsAcked * smss) =
      wEstStepSegs wEst cwndPrior cwnd segsAcked * smss := by
  unfold wEstStep wEstStepSegs effectiveAlpha
  have hge : wEst * smss ≥ cwndPrior * smss ↔ wEst ≥ cwndPrior := by
    constructor <;> intro h <;> nlinarith
  have hsmss_ne : smss ≠ 0 := ne_of_gt hsmss
  by_cases h : wEst ≥ cwndPrior
  · simp only [hge.mpr h, h, ↓reduceIte]
    field_simp [hsmss_ne, hcwnd]
  · simp only [mt hge.mp h, h, ↓reduceIte]
    field_simp [hsmss_ne, hcwnd]

/- RFC 9438 §4.2, verbatim:

   Depending on the value of the current congestion window size _cwnd_,
   CUBIC runs in three different regions:
   1.  The Reno-friendly region, which ensures that CUBIC achieves at
       least the same throughput as Reno.
   2.  The concave region, if CUBIC is not in the Reno-friendly region
       and _cwnd_ is less than _W_max_.
   3.  The convex region, if CUBIC is not in the Reno-friendly region
       and _cwnd_ is greater than _W_max_.

   To summarize, CUBIC computes both W_cubic(_t_) and _W_est_ (see
   Section 4.3) on receiving a new ACK in congestion avoidance and
   chooses the larger of the two values.
-/

/- RFC 9438 §4.3, verbatim:

   When receiving a new ACK in congestion avoidance (where
   _cwnd_ could be greater than or less than _W_max_), CUBIC checks
   whether W_cubic(_t_) is less than _W_est_.  If so, CUBIC is in the
   Reno-friendly region and _cwnd_ SHOULD be set to _W_est_ at each
   reception of a new ACK.
-/

/- RFC 9438 §4.4, verbatim:

   When receiving a new ACK in congestion avoidance, if CUBIC is not in
   the Reno-friendly region and _cwnd_ is less than _W_max_, then CUBIC
   is in the concave region.  In this region, _cwnd_ MUST be incremented
   by

                              target - cwnd
                              ─────────────
                                   cwnd

   for each received new ACK, where _target_ is calculated as described
   in Section 4.2.
-/

/- RFC 9438 §4.5, verbatim:

   When receiving a new ACK in congestion avoidance, if CUBIC is not in
   the Reno-friendly region and _cwnd_ is larger than or equal to
   _W_max_, then CUBIC is in the convex region.
   ...
   In this region, _cwnd_ MUST be incremented by

                              target - cwnd
                              ─────────────
                                   cwnd

   for each received new ACK, where _target_ is calculated as described
   in Section 4.2.
-/

/-- The three RFC 9438 §§4.2–4.5 congestion avoidance operating regions. -/
inductive Region where
  | renoFriendly
  | concave
  | convex
  deriving DecidableEq, Repr

/-- RFC 9438 §§4.2–4.5 operating region on a new ACK at elapsed time `t`. -/
noncomputable def classifyRegion (cwnd wMax k smss t wEst' : ℝ) : Region :=
  if wCubic wMax k smss t < wEst' then .renoFriendly
  else if cwnd < wMax then .concave
  else .convex

/-- RFC 9438 §§4.4–4.5 per-ACK increment in segments: `(target - cwnd) / cwnd`. -/
noncomputable def caIncrementSegs (cwnd target : ℝ) : ℝ :=
  (target - cwnd) / cwnd

/-- RFC 9438 §§4.4–4.5 per-ACK increment in octets:
`((target - cwnd) / cwnd) * SMSS`. -/
noncomputable def caIncrement (cwnd target smss : ℝ) : ℝ :=
  ((target - cwnd) / cwnd) * smss

/-- Scaling identity linking octet-unit and segment-unit `caIncrement`. -/
theorem caIncrement_eq_segs {cwnd target smss : ℝ} (hsmss : 0 < smss) (hcwnd : cwnd ≠ 0) :
    caIncrement (cwnd * smss) (target * smss) smss = caIncrementSegs cwnd target * smss := by
  unfold caIncrement caIncrementSegs
  have hsmss_ne : smss ≠ 0 := ne_of_gt hsmss
  field_simp [hsmss_ne, hcwnd]

/-- RFC 9438 §4.3 Reno-friendly region step: when `W_cubic(t) < W_est'`,
`cwnd` follows `W_est'` (non-decreasing: `max cwnd W_est'`, equal to `W_est'`
whenever `cwnd ≤ W_est'`). -/
def RenoFriendlyOk (cwnd wMax k smss t wEst' cwnd' : ℝ) : Prop :=
  0 < cwnd ∧
  wCubic wMax k smss t < wEst' ∧
  cwnd' = max cwnd wEst'

/-- RFC 9438 §4.4 concave region step: not Reno-friendly and `cwnd < W_max`;
`cwnd` is incremented by `((target - cwnd) / cwnd) * SMSS`. -/
def ConcaveStepOk (cwnd wMax k smss t rtt wEst' cwnd' : ℝ) : Prop :=
  0 < cwnd ∧
  ¬ (wCubic wMax k smss t < wEst') ∧
  cwnd < wMax ∧
  cwnd' = cwnd + caIncrement cwnd (targetWindow cwnd wMax k smss t rtt) smss

/-- RFC 9438 §4.5 convex region step: not Reno-friendly and `cwnd ≥ W_max`;
`cwnd` is incremented by `((target - cwnd) / cwnd) * SMSS`. -/
def ConvexStepOk (cwnd wMax k smss t rtt wEst' cwnd' : ℝ) : Prop :=
  0 < cwnd ∧
  ¬ (wCubic wMax k smss t < wEst') ∧
  wMax ≤ cwnd ∧
  cwnd' = cwnd + caIncrement cwnd (targetWindow cwnd wMax k smss t rtt) smss

/-- RFC 9438 §§4.2–4.5 combined congestion avoidance new-ACK `cwnd` update. -/
def CaStepOk (cwnd wMax k smss t rtt wEst' cwnd' : ℝ) : Prop :=
  0 < cwnd ∧
  if wCubic wMax k smss t < wEst' then
    cwnd' = max cwnd wEst'
  else
    cwnd' = cwnd + caIncrement cwnd (targetWindow cwnd wMax k smss t rtt) smss

/-- `CaStepOk` partitions cleanly into `RenoFriendlyOk`, `ConcaveStepOk`, and
`ConvexStepOk`. -/
theorem caStepOk_iff_regions (cwnd wMax k smss t rtt wEst' cwnd' : ℝ) :
    CaStepOk cwnd wMax k smss t rtt wEst' cwnd' ↔
      RenoFriendlyOk cwnd wMax k smss t wEst' cwnd' ∨
      ConcaveStepOk cwnd wMax k smss t rtt wEst' cwnd' ∨
      ConvexStepOk cwnd wMax k smss t rtt wEst' cwnd' := by
  unfold CaStepOk RenoFriendlyOk ConcaveStepOk ConvexStepOk
  by_cases hreno : wCubic wMax k smss t < wEst'
  · simp only [hreno, ↓reduceIte]
    tauto
  · simp only [hreno, ↓reduceIte]
    by_cases hlt : cwnd < wMax
    · have hnotle : ¬ (wMax ≤ cwnd) := not_le.mpr hlt
      tauto
    · have hle : wMax ≤ cwnd := not_lt.mp hlt
      tauto

/-- In concave/convex CA, the per-ACK increment is bounded in `[0, 0.5 * SMSS]`
(RFC 9438 §4.2: non-decreasing and strictly slower than slow start). -/
theorem caIncrement_bounds {cwnd wMax k smss t rtt : ℝ}
    (hcwnd : 0 < cwnd) (hsmss : 0 ≤ smss) :
    0 ≤ caIncrement cwnd (targetWindow cwnd wMax k smss t rtt) smss ∧
    caIncrement cwnd (targetWindow cwnd wMax k smss t rtt) smss ≤ (1 / 2 : ℝ) * smss := by
  unfold caIncrement
  obtain ⟨hlo, hhi⟩ := targetWindow_bounds (wMax := wMax) (k := k) (smss := smss)
    (t := t) (rtt := rtt) (le_of_lt hcwnd)
  constructor
  · exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hcwnd)) hsmss
  · have hdiv : (targetWindow cwnd wMax k smss t rtt - cwnd) / cwnd ≤ 1 / 2 := by
      rw [div_le_iff₀ hcwnd]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv hsmss

/-! ## Application-Limited and Idle Periods (RFC 9438 §§4.2, 5.8) -/

/- RFC 9438 §4.2, verbatim:

   The elapsed time _t_ in Figure 1 MUST NOT include periods during
   which _cwnd_ has not been updated due to application-limited behavior
   (see Section 5.8).
-/

/- RFC 9438 §5.8, verbatim:

   A flow is application limited if it is currently sending less than
   what is allowed by the congestion window.  This can happen if the
   flow is limited by either the sender application or the receiver
   application (via the receiver's advertised window) and thus sends
   less data than what is allowed by the sender's congestion window.

   CUBIC does not increase its congestion window if a flow is
   application limited.  Per Section 4.2, it is required that _t_ in
   Figure 1 not include application-limited periods, such as idle
   periods; otherwise, W_cubic(_t_) might be very high after restarting
   from these periods.
-/

/-- RFC 9438 §5.8: when an ACK arrives while application-limited, `cwnd` MUST
NOT increase. -/
def AppLimitedCwndOk (cwnd cwnd' : ℝ) : Prop :=
  cwnd' = cwnd

/-- RFC 9438 §§4.2 and 5.8: when application-limited over an interval `gap ≥ 0`,
`cwnd` MUST NOT increase and `gap` MUST NOT be counted in `t = t_current - t_epoch`
(either `t_epoch` advances by `gap` or the epoch is deactivated so `t` restarts
after the app-limited period). -/
def AppLimitedOk (cwnd tEpoch gap : ℝ) (epochActive : Bool)
    (cwnd' tEpoch' : ℝ) (epochActive' : Bool) : Prop :=
  cwnd' = cwnd ∧
  (epochActive = true →
    epochActive' = false ∨ (epochActive' = true ∧ tEpoch' = tEpoch + gap))

/-- When the application-limited period open after an ACK at `now` began, `since`
being when the one open before the ACK did (`none`: none is open). An
application-limited ACK begins one if none is open, and an ACK that is not
application-limited ends it. RFC 9438 does not say when such a period begins;
that it begins at the first application-limited ACK is our reading
(`DEVIATIONS.md`). -/
def limitedSinceAfter (since : Option ℝ) (now : ℝ) (appLimited : Bool) : Option ℝ :=
  if appLimited then some (since.elim now (min · now)) else none

/-- The stage began at `tEpoch`, no later than `now`, and the open
application-limited period began within it. -/
def LimitedInStage (tEpoch now : ℝ) (since : Option ℝ) : Prop :=
  tEpoch ≤ now ∧ ∀ s, since = some s → tEpoch ≤ s ∧ s ≤ now

/-- RFC 9438 §4.2: "The elapsed time _t_ in Figure 1 MUST NOT include periods
during which _cwnd_ has not been updated due to application-limited behavior
(see Section 5.8)." At the ACK at `now` that ends the application-limited period
begun at `since`, `t` is the time from `tEpoch` to `now` less that period. -/
def ElapsedOk (tEpoch now : ℝ) (since : Option ℝ) (t : ℝ) : Prop :=
  t = (now - tEpoch) - since.elim 0 (now - ·)

/-- RFC 9438 §§4.2 and 5.8 (with RFC 5681 §4.1): after an idle period `idle`
exceeding `rto`, `cwnd` is reduced toward `initialWindowBytes smss`
(`min cwnd (initialWindowBytes smss)`) and `idle` is excluded from `t` (either
`epochActive' = false` or `tEpoch' = tEpoch + idle`). When `idle ≤ rto`, state
is unchanged. -/
def IdleRestartOk (cwnd smss tEpoch idle rto : ℝ) (epochActive : Bool)
    (cwnd' tEpoch' : ℝ) (epochActive' : Bool) : Prop :=
  if idle > rto then
    cwnd' = min cwnd (initialWindowBytes smss) ∧
    (epochActive = true →
      epochActive' = false ∨ (epochActive' = true ∧ tEpoch' = tEpoch + idle)) ∧
    (epochActive = false → epochActive' = false ∧ tEpoch' = tEpoch)
  else
    cwnd' = cwnd ∧ tEpoch' = tEpoch ∧ epochActive' = epochActive

/-! ## Multiplicative Decrease and Fast Convergence (RFC 9438 §§4.6, 4.7) -/

/- RFC 9438 §4.7, verbatim:

   With fast convergence, when a congestion event occurs, _W_max_ is
   updated as follows, before the window reduction described in
   Section 4.6.

       ⎧       1 + β
       ⎪            cubic
       ⎪cwnd * ────────── if  cwnd < W     and fast convergence enabled,
W    = ⎨           2                  max
 max   ⎪                  further reduce  W
       ⎪                                   max
       ⎩cwnd             otherwise, remember cwnd before reduction
-/

/-- RFC 9438 §4.7 fast convergence `W_max` value before multiplicative decrease. -/
noncomputable def fastConvergenceWMax (cwnd wMax : ℝ) (fastConvergence : Bool) : ℝ :=
  if fastConvergence = true ∧ cwnd < wMax then
    cwnd * fastConvFactor
  else
    cwnd

/-- Predicate form of RFC 9438 §4.7 fast convergence `W_max` update. -/
def FastConvergenceOk (cwnd wMax : ℝ) (fastConvergence : Bool) (wMax' : ℝ) : Prop :=
  wMax' = fastConvergenceWMax cwnd wMax fastConvergence

/- RFC 9438 §4.6, verbatim:

   In the case of packet loss, the
   sender MUST reduce _cwnd_ and _ssthresh_ immediately upon entering
   loss recovery, similar to [RFC5681] (and [RFC6675]).
   ...
    ssthresh =  flight_size * β      new  ssthresh
                               cubic
    cwnd      = cwnd                 save  cwnd
        prior
                ⎧max(ssthresh, 2)    reduction on loss, cwnd >= 2 SMSS
    cwnd =      ⎨max(ssthresh, 1)    reduction on ECE, cwnd >= 1 SMSS
                ⎩
    ssthresh =  max(ssthresh, 2)     ssthresh >= 2 SMSS

                                  Figure 5
-/

/-- RFC 9438 §4.6 Figure 5 `ssthresh = max(flight_size * β_cubic, 2 * SMSS)`. -/
noncomputable def cubicSsthresh (flight smss : ℝ) : ℝ :=
  max (flight * betaCubic) (2 * smss)

/-- RFC 9438 §4.6 Figure 5 post-ECE congestion window
`cwnd = max(flight_size * β_cubic, 1 * SMSS)`. -/
noncomputable def cubicEceCwnd (flight smss : ℝ) : ℝ :=
  max (flight * betaCubic) smss

/-- RFC 9438 §§4.6 and 4.7: multiplicative decrease on packet loss. -/
def LossDecreaseOk (s : State) (flight : ℝ) (s' : State) : Prop :=
  FastConvergenceOk s.cwnd s.wMax s.fastConvergence s'.wMax ∧
  s'.cwndPrior = s.cwnd ∧
  s'.ssthresh = cubicSsthresh flight s.smss ∧
  s'.cwnd = cubicSsthresh flight s.smss ∧
  s'.cwnd ≥ 2 * s.smss ∧
  s'.ssthresh ≥ 2 * s.smss ∧
  s'.epochActive = false

/-- RFC 9438 §§4.6 and 4.7 (with RFC 3168): multiplicative decrease on ECN-Echo
(`cwnd ≥ 1 SMSS`, `ssthresh ≥ 2 SMSS`). -/
def EceDecreaseOk (s : State) (flight : ℝ) (s' : State) : Prop :=
  FastConvergenceOk s.cwnd s.wMax s.fastConvergence s'.wMax ∧
  s'.cwndPrior = s.cwnd ∧
  s'.cwnd = cubicEceCwnd flight s.smss ∧
  s'.ssthresh = cubicSsthresh flight s.smss ∧
  s'.cwnd ≥ s.smss ∧
  s'.ssthresh ≥ 2 * s.smss ∧
  s'.epochActive = false

/-! ## Timeout, Epoch Entry, and Slow Start / HyStart++ (RFC 9438 §§4.8, 4.10) -/

/- RFC 9438 §4.8, verbatim:

   In the case of a timeout, CUBIC follows Reno to reduce _cwnd_
   [RFC5681] but sets _ssthresh_ using β__cubic_ (same as in
   Section 4.6) in a way that is different from Reno TCP [RFC5681].

   During the first congestion avoidance stage after a timeout, CUBIC
   increases its congestion window size using Figure 1, where _t_ is the
   elapsed time since the beginning of the current congestion avoidance
   stage, _K_ is set to 0, and _W_max_ is set to the congestion window
   size at the beginning of the current congestion avoidance stage.  In
   addition, for the Reno-friendly region, _W_est_ SHOULD be set to the
   congestion window size at the beginning of the current congestion
   avoidance stage.
-/

/-- RFC 9438 §4.8 sets the loss window and resets the avoidance epoch.
RFC 5681 §3.1 keeps `ssthresh` when the outstanding segment was already
retransmitted by the timer. The timeout episode separately controls
whether to update `cwndPrior`. -/
def TimeoutOk (s : State) (flight : ℝ) (resentByTimer : Bool) (s' : State) : Prop :=
  s'.cwnd = s.smss ∧
  s'.k = 0 ∧
  s'.wMax = 0 ∧
  s'.epochActive = false ∧
  s'.inTimeout = true ∧
  s'.cwndPrior = (if s.inTimeout then s.cwndPrior else s.cwnd) ∧
  s'.ssthresh = (if resentByTimer then s.ssthresh else cubicSsthresh flight s.smss)

/-- RFC 9438 §§4.2, 4.3, and 4.8: initializing a congestion avoidance epoch at
time `now` with current window `cwnd`. Sets `t_epoch = now`, `cwnd_epoch = cwnd`,
`W_est = cwnd`, `epochActive = true`. If `W_max ≤ cwnd` (including post-timeout
where `W_max = 0`), sets `W_max' = cwnd` and `K' = 0`; otherwise keeps `W_max`
and sets `K'` per Figure 2 (`IsCubicK`). -/
def EpochStartOk (s : State) (now : ℝ) (s' : State) : Prop :=
  s'.tEpoch = now ∧
  s'.cwndEpoch = s.cwnd ∧
  s'.wEst = s.cwnd ∧
  s'.epochActive = true ∧
  if s.wMax ≤ s.cwnd then
    s'.wMax = s.cwnd ∧ s'.k = 0
  else
    s'.wMax = s.wMax ∧ IsCubicK s.wMax s.cwnd s.smss s'.k

/- RFC 9438 §4.10, verbatim:

   When _cwnd_ is no more than _ssthresh_, CUBIC MUST employ a slow
   start algorithm.  In general, CUBIC SHOULD use the HyStart++ slow
   start algorithm [RFC9406] or MAY use the Reno TCP slow start
   algorithm [RFC5681] in the rare cases when HyStart++ is not suitable.
   ...
   When CUBIC uses HyStart++ [RFC9406], it may exit the first slow start
   without incurring any packet loss and thus _W_max_ is undefined.  In
   this special case, CUBIC sets _cwnd_prior = cwnd_ and switches to
   congestion avoidance.  It then increases its congestion window size
   using Figure 1, where _t_ is the elapsed time since the beginning of
   the current congestion avoidance stage, _K_ is set to 0, and _W_max_
   is set to the congestion window size at the beginning of the current
   congestion avoidance stage.
-/

/- RFC 9406 §4.2, verbatim:

   For each arriving ACK in CSS, where N is the number of previously
   unacknowledged bytes acknowledged in the arriving ACK:

   Update the cwnd:

   cwnd = cwnd + (min(N, L * SMSS) / CSS_GROWTH_DIVISOR)
-/

/-- RFC 9438 §4.10 (with RFC 5681 §3.1 and RFC 9406 §4.2, L = 1): slow
start when `cwnd ≤ ssthresh` increments `cwnd` by `min bytesAcked smss`
per new ACK, and in HyStart++'s Conservative Slow Start (`css`) by that over
`CSS_GROWTH_DIVISOR` = 4. A loss-free exit from HyStart++ sets ssthresh to
cwnd (RFC 9406 §4.2), after which the epoch that starts the avoidance stage
has `W_max = 0 ≤ cwnd`, so `EpochStartOk` gives it (RFC 9438 §4.10) "_K_ is
set to 0, and _W_max_ is set to the congestion window size at the beginning
of the current congestion avoidance stage". -/
def SlowStartOk (css : Bool) (cwnd ssthresh smss bytesAcked cwnd' : ℝ) : Prop :=
  cwnd ≤ ssthresh →
  cwnd' = cwnd + (if css then min bytesAcked smss / 4 else min bytesAcked smss)

end TcpProtoSpec.Cubic
