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
`layers/tcp/verification/`, not in this protocol specification.

| RFC 9438 section | Requirement | Definition |
| --- | --- | --- |
| §§4.1.1, 4.3, 4.6, 4.7, 5.1 | `C = 0.4`, `β_cubic = 0.7`, `α_cubic = 3*(1-β)/(1+β) = 9/17`, fast convergence `(1+β)/2 = 17/20` | `C`, `betaCubic`, `alphaCubic`, `fastConvFactor` |
| §4.2 Fig. 2 | `K = cbrt((W_max - cwnd_epoch) / C)` | `IsCubicKSegs`, `cubicKSegs`, `IsCubicK`, `cubicK` |
| §4.2 Fig. 1 | `W_cubic(t) = C * (t - K)^3 + W_max` | `wCubicSegs`, `wCubic`, `WCubicOk` |
| §4.2 | `target = clamp(W_cubic(t + RTT), cwnd, 1.5 * cwnd)` | `targetSegs`, `targetWindow`, `TargetOk` |
| §4.3 Fig. 4 | `W_est = W_est + α_cubic * (segments_acked / cwnd)`, `α = 1` once `W_est ≥ cwnd_prior` | `effectiveAlpha`, `wEstStepSegs`, `wEstStep`, `WEstStepOk` |
| §§4.2–4.5 | Reno-friendly (`W_cubic(t) < W_est`), concave (`cwnd < W_max`), convex (`cwnd ≥ W_max`) | `Region`, `classifyRegion`, `RenoFriendlyOk`, `ConcaveStepOk`, `ConvexStepOk`, `CaStepOk` |
| §§4.2, 5.8 | Application-limited cwnd freeze and idle restart excluding inactive gaps from `t` | `AppLimitedCwndOk`, `AppLimitedOk`, `IdleRestartOk` |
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
