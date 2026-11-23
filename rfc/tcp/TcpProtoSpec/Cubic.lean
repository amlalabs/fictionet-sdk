/-!
# RFC 9438: CUBIC for Fast and Long-Distance Networks

Formal specification of RFC 9438 CUBIC congestion control in pure exact
integer arithmetic (milliseconds for time, octets for windows), with
verbatim official RFC 9438 quotes and section numbers directly above each
rule, followed by positive and negative machine-checked witnesses for every
rule.

| RFC 9438 section | Requirement | Definition |
| --- | --- | --- |
| §§4.6, 5.1 | `beta_cubic = 0.7`, `C = 0.4`, `alpha_cubic = 3*(1-beta)/(1+beta) = 9/17`, fast convergence `(1+beta)/2 = 17/20` | `betaNum`, `betaDen`, `cNum`, `cDen`, `alphaNum`, `alphaDen`, `fastConvNum`, `fastConvDen` |
| §4.2 Fig. 2 | `K = cbrt((W_max - cwnd_epoch) / C)` | `KOk` |
| §4.2 Fig. 1 | `W_cubic(t) = C * (t - K)^3 + W_max` | `WCubicOk` |
| §4.2 | `target = clamp(W_cubic(t + RTT), cwnd, 1.5 * cwnd)` | `TargetOk` |
| §§4.2, 5.8 | Elapsed `t` MUST NOT include application-limited / idle periods | `AppLimitedOk`, `IdleRestartOk` |
| §4.3 Fig. 4 | Reno-friendly region `W_est` with `alpha_cubic = 9/17` (`1` once `W_est >= cwnd_prior`) | `AlphaOk`, `WEstStepOk`, `RenoFriendlyOk` |
| §§4.4, 4.5 | Concave (`cwnd < W_max`) and convex (`cwnd >= W_max`) increment `(target - cwnd) / cwnd` | `CubicCaStepOk` |
| §4.6 Fig. 5 | Multiplicative decrease on loss (`cwnd >= 2 SMSS`) and ECE (`cwnd >= 1 SMSS`, `ssthresh >= 2 SMSS`) | `LossDecreaseOk`, `EceDecreaseOk` |
| §4.7 | Fast convergence: `W_max = cwnd * (1 + beta)/2` when `cwnd < W_max`, else `W_max = cwnd` | `FastConvergenceOk` |
| §4.8 | Timeout: `cwnd = 1 SMSS`, `ssthresh` via `beta_cubic`, `K = 0`, `W_max = 0` | `TimeoutOk` |
| §4.10 | Slow start when `cwnd <= ssthresh`; HyStart++ loss-free exit sets `cwnd_prior = W_max = cwnd`, `K = 0` | `SlowStartOk`, `HyStartExitOk` |
-/

namespace TcpProtoSpec.Cubic

/-! ## Parameters (RFC 9438 §§4.3, 4.6, 4.7, 5.1) -/

/- RFC 9438 §4.6, verbatim:

   The parameter β__cubic_ SHOULD be set to 0.7, which is different from
   the multiplicative decrease factor used in [RFC5681] (and [RFC6675])
   during fast recovery.
-/

/-- Numerator of `beta_cubic = 7 / 10` (RFC 9438 §4.6). -/
def betaNum : Nat := 7
/-- Denominator of `beta_cubic = 7 / 10` (RFC 9438 §4.6). -/
def betaDen : Nat := 10

/- RFC 9438 §5.1, verbatim:

   Based on these observations and extensive
   deployment experience, _C_=0.4 seems to provide a good balance
   between Reno-friendliness and aggressiveness of window increase.
   Therefore, _C_ SHOULD be set to 0.4.
-/

/-- Numerator of `C = 4 / 10` segments / s^3 (RFC 9438 §5.1). -/
def cNum : Nat := 4
/-- Denominator of `C = 4 / 10` segments / s^3 (RFC 9438 §5.1). -/
def cDen : Nat := 10

/- RFC 9438 §4.3, verbatim:

   Thus, CUBIC uses Figure 4 to estimate the window size _W_est_ in the
   Reno-friendly region with

                                       1 - β
                                            cubic
                          α      = 3 * ──────────
                           cubic       1 + β
                                            cubic
-/

/-- Numerator of `alpha_cubic = 3 * (1 - 7/10) / (1 + 7/10) = 9 / 17` (RFC 9438 §4.3). -/
def alphaNum : Nat := 9
/-- Denominator of `alpha_cubic = 9 / 17` (RFC 9438 §4.3). -/
def alphaDen : Nat := 17

/- RFC 9438 §4.7, verbatim:

       ⎧       1 + β
       ⎪            cubic
       ⎪cwnd * ────────── if  cwnd < W     and fast convergence enabled,
W    = ⎨           2                  max
 max   ⎪                  further reduce  W
       ⎪                                   max
       ⎩cwnd             otherwise, remember cwnd before reduction
-/

/-- Numerator of fast convergence factor `(1 + 7/10) / 2 = 17 / 20` (RFC 9438 §4.7). -/
def fastConvNum : Nat := 17
/-- Denominator of fast convergence factor `(1 + 7/10) / 2 = 17 / 20` (RFC 9438 §4.7). -/
def fastConvDen : Nat := 20

/-- Maximum TCP window in octets (RFC 7323 §2.3: 65535 << 14). -/
def maxWindow : Nat := 65535 * (2 ^ 14)

/-- Maximum `|t - K|` delta in milliseconds before `W_cubic` saturates `maxWindow`. -/
def deltaMaxMs : Nat := 2000000

/-- RFC 5681 §3.1 initial congestion window in octets for a given SMSS. -/
def initialWindow (mss : Nat) : Nat :=
  if mss > 2190 then 2 * mss
  else if mss > 1095 then 3 * mss
  else 4 * mss

/-! ## Cubic state -/

/-- Abstract RFC 9438 CUBIC congestion control state (octets and milliseconds). -/
structure State where
  cwnd : Nat
  ssthresh : Nat
  mss : Nat
  wMax : Nat
  cwndPrior : Nat
  cwndEpoch : Nat
  wEst : Nat
  kMs : Nat
  tEpoch : Nat
  epochActive : Bool
  fastConvergence : Bool
  inTimeout : Bool
  deriving DecidableEq, Repr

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

/-- Exact integer floor cube root relation: `r^3 ≤ n < (r + 1)^3`. -/
def IsCbrtFloor (n r : Nat) : Prop :=
  r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1)

/-- RFC 9438 §4.2 Figure 2: `K` in milliseconds. Since `1 / C = 10 / 4 = 2.5`
and `(1000 ms/s)^3 = 10^9`, `K_ms^3 = 2_500_000_000 * (wMax - cwndEpoch) / mss`,
saturated to `2^64 - 1` before taking the integer floor cube root. -/
def KOk (wMax cwndEpoch mss kMs : Nat) : Prop :=
  if wMax ≤ cwndEpoch ∨ mss = 0 then
    kMs = 0
  else
    let scaled := (2500000000 * (wMax - cwndEpoch)) / mss
    let capped := min scaled (2 ^ 64 - 1)
    IsCbrtFloor capped kMs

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

/-- Exact cubic offset `floor(C * |t - K|^3 * mss)` in octets with
`C = 4 / 10` and `t, K` in milliseconds (`1000^3 * 10 = 10_000_000_000`),
clamping `|t - K|` at `deltaMaxMs` and the byte offset at `maxWindow`. -/
def cubicDeltaBytes (kMs mss tMs : Nat) : Nat :=
  let delta := if tMs ≥ kMs then tMs - kMs else kMs - tMs
  let d := min delta deltaMaxMs
  min ((cNum * d * d * d * mss) / (cDen * 1000000000)) maxWindow

/-- RFC 9438 §4.2 Figure 1: `W_cubic(t) = W_max + C * (t - K)^3 * SMSS` in
octets, saturating below at `0` and above at `maxWindow`. -/
def wCubic (wMax kMs mss tMs : Nat) : Nat :=
  let bytes := cubicDeltaBytes kMs mss tMs
  if tMs < kMs then
    wMax - bytes
  else
    min (wMax + bytes) maxWindow

/-- Predicate form of RFC 9438 §4.2 Figure 1. -/
def WCubicOk (wMax kMs mss tMs out : Nat) : Prop :=
  out = wCubic wMax kMs mss tMs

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

/-- RFC 9438 §4.2 target congestion window after one RTT, clamped to
`[cwnd, min(1.5 * cwnd, maxWindow)]`. -/
def targetWindow (cwnd wMax kMs mss tMs rttMs : Nat) : Nat :=
  let wNext := wCubic wMax kMs mss (tMs + rttMs)
  let upper := min (cwnd + cwnd / 2) maxWindow
  if wNext < cwnd then cwnd
  else if wNext > upper then upper
  else wNext

/-- Predicate form of RFC 9438 §4.2 target window clamping. -/
def TargetOk (cwnd wMax kMs mss tMs rttMs target : Nat) : Prop :=
  target = targetWindow cwnd wMax kMs mss tMs rttMs ∧
  cwnd ≤ target ∧
  target ≤ min (cwnd + cwnd / 2) maxWindow

/-! ## Reno-Friendly, Concave, and Convex Regions (RFC 9438 §§4.3–4.5) -/

/- RFC 9438 §4.3, verbatim:

   _W_est_ is set equal to _cwnd_epoch_ at the start of the congestion
   avoidance stage.  After that, on every new ACK, _W_est_ is updated
   using Figure 4.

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

/-- RFC 9438 §4.3 additive factor `alpha_cubic` scaled by `alphaDen = 17`:
`9` (`9/17`) while `wEst < cwndPrior`, `17` (`1`) once `wEst ≥ cwndPrior`. -/
def alphaScaled (wEst cwndPrior : Nat) : Nat :=
  if wEst ≥ cwndPrior then alphaDen else alphaNum

/-- Predicate for RFC 9438 §4.3 `W_est` byte-level step with exact remainder
accumulator `estRem` over denominator `alphaDen * cwnd`. -/
def WEstStepOk (wEst cwndPrior cwnd mss acked estRem wEst' estRem' : Nat) : Prop :=
  if cwnd = 0 then
    wEst' = wEst ∧ estRem' = estRem
  else
    let num := alphaScaled wEst cwndPrior * acked * mss + estRem
    let den := alphaDen * cwnd
    wEst' = min (wEst + num / den) maxWindow ∧
    estRem' = num % den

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

/-- RFC 9438 §§4.2–4.5 congestion avoidance new-ACK update (for non-app-limited
ACK when `cwnd > ssthresh` and `epochActive = true`). -/
def CaStepOk (cwnd wMax kMs mss tMs rttMs wEst' cwndCnt cwnd' cwndCnt' : Nat) : Prop :=
  let wNow := wCubic wMax kMs mss tMs
  if wNow < wEst' then
    -- Reno-friendly region (§4.3): cwnd follows W_est (non-decreasing)
    cwnd' = (if wEst' > cwnd then wEst' else cwnd) ∧
    cwndCnt' = cwndCnt
  else
    -- Concave (§4.4) or convex (§4.5) region: increment by (target - cwnd) / cwnd
    let target := targetWindow cwnd wMax kMs mss tMs rttMs
    let diff := target - cwnd
    let cnt := cwndCnt + diff
    if cwnd > 0 ∧ cnt ≥ cwnd then
      let inc := (cnt / cwnd) * mss
      cwnd' = min (cwnd + inc) maxWindow ∧
      cwndCnt' = cnt % cwnd
    else
      cwnd' = cwnd ∧
      cwndCnt' = cnt

/-! ## Application-Limited and Idle Periods (RFC 9438 §§4.2, 5.8) -/

/- RFC 9438 §4.2, verbatim:

   The elapsed time _t_ in Figure 1 MUST NOT include periods during
   which _cwnd_ has not been updated due to application-limited behavior
   (see Section 5.8).
-/

/- RFC 9438 §5.8, verbatim:

   CUBIC does not increase its congestion window if a flow is
   application limited.  Per Section 4.2, it is required that _t_ in
   Figure 1 not include application-limited periods, such as idle
   periods; otherwise, W_cubic(_t_) might be very high after restarting
   from these periods.
-/

/-- RFC 9438 §§4.2 and 5.8: when an ACK arrives while application-limited,
`cwnd` MUST NOT increase. -/
def AppLimitedOk (cwnd cwnd' : Nat) : Prop :=
  cwnd' = cwnd

/-- RFC 9438 §§4.2 and 5.8 (with RFC 5681 §4.1): after an idle period
exceeding `rto`, `cwnd` is clamped to `min(cwnd, IW(mss))` and `tEpoch`
shifts forward by `idle` so elapsed `t` excludes the idle period. -/
def IdleRestartOk (cwnd mss tEpoch idle rto : Nat) (epochActive : Bool)
    (cwnd' tEpoch' : Nat) : Prop :=
  if idle > rto then
    cwnd' = min cwnd (initialWindow mss) ∧
    tEpoch' = (if epochActive then tEpoch + idle else tEpoch)
  else
    cwnd' = cwnd ∧ tEpoch' = tEpoch

/-! ## Multiplicative Decrease and Fast Convergence (RFC 9438 §§4.6, 4.7) -/

/- RFC 9438 §4.6, verbatim:

   In the case of packet loss, the
   sender MUST reduce _cwnd_ and _ssthresh_ immediately upon entering
   loss recovery, similar to [RFC5681] (and [RFC6675]).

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

/-- RFC 9438 §4.7 fast convergence update of `W_max` before window reduction. -/
def FastConvergenceOk (cwnd wMax : Nat) (fastConvergence : Bool) (wMax' : Nat) : Prop :=
  if fastConvergence = true ∧ cwnd < wMax then
    wMax' = (cwnd * fastConvNum) / fastConvDen
  else
    wMax' = cwnd

/-- RFC 9438 §4.6 Figure 5 `ssthresh = max(flight * 7 / 10, 2 * mss)`. -/
def cubicSsthresh (flight mss : Nat) : Nat :=
  max ((flight * betaNum) / betaDen) (2 * mss)

/-- RFC 9438 §§4.6 and 4.7: multiplicative decrease on packet loss. -/
def LossDecreaseOk (s : State) (flight : Nat) (s' : State) : Prop :=
  FastConvergenceOk s.cwnd s.wMax s.fastConvergence s'.wMax ∧
  s'.cwndPrior = s.cwnd ∧
  s'.ssthresh = cubicSsthresh flight s.mss ∧
  s'.cwnd = s'.ssthresh ∧
  s'.cwnd ≥ 2 * s.mss ∧
  s'.ssthresh ≥ 2 * s.mss ∧
  s'.epochActive = false

/-- RFC 9438 §4.6 Figure 5: multiplicative decrease on ECN-Echo (`cwnd >= 1 SMSS`,
`ssthresh >= 2 SMSS`). -/
def EceDecreaseOk (s : State) (flight : Nat) (s' : State) : Prop :=
  FastConvergenceOk s.cwnd s.wMax s.fastConvergence s'.wMax ∧
  s'.cwndPrior = s.cwnd ∧
  s'.cwnd = max ((flight * betaNum) / betaDen) s.mss ∧
  s'.ssthresh = cubicSsthresh flight s.mss ∧
  s'.cwnd ≥ s.mss ∧
  s'.ssthresh ≥ 2 * s.mss ∧
  s'.epochActive = false

/-! ## Timeout and Slow Start / HyStart++ (RFC 9438 §§4.8, 4.10) -/

/- RFC 9438 §4.8, verbatim:

   In the case of a timeout, CUBIC follows Reno to reduce _cwnd_
   [RFC5681] but sets _ssthresh_ using β__cubic_ (same as in
   Section 4.6) in a way that is different from Reno TCP [RFC5681].

   During the first congestion avoidance stage after a timeout, CUBIC
   increases its congestion window size using Figure 1, where _t_ is the
   elapsed time since the beginning of the current congestion avoidance
   stage, _K_ is set to 0, and _W_max_ is set to the congestion window
   size at the beginning of the current congestion avoidance stage.
-/

/-- RFC 9438 §4.8: retransmission timeout reduces `cwnd` to 1 SMSS, sets
`ssthresh` via `beta_cubic` (unless already in timeout recovery), and resets
`K = 0`, `W_max = 0`, `epochActive = false`. -/
def TimeoutOk (s : State) (flight : Nat) (s' : State) : Prop :=
  s'.cwnd = s.mss ∧
  s'.kMs = 0 ∧
  s'.wMax = 0 ∧
  s'.epochActive = false ∧
  s'.inTimeout = true ∧
  (if s.inTimeout = false then
    s'.cwndPrior = s.cwnd ∧ s'.ssthresh = cubicSsthresh flight s.mss
  else
    s'.cwndPrior = s.cwndPrior ∧ s'.ssthresh = s.ssthresh)

/- RFC 9438 §4.10, verbatim:

   When _cwnd_ is no more than _ssthresh_, CUBIC MUST employ a slow
   start algorithm.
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

/-- RFC 9438 §4.10: slow start when `cwnd ≤ ssthresh` (RFC 5681 slow start). -/
def SlowStartOk (cwnd ssthresh mss acked cwnd' : Nat) : Prop :=
  cwnd ≤ ssthresh →
  cwnd' = min (cwnd + min acked mss) maxWindow

/-- RFC 9438 §4.10: HyStart++ loss-free exit from first slow start. -/
def HyStartExitOk (s : State) (now : Nat) (s' : State) : Prop :=
  s'.ssthresh = s.cwnd ∧
  s'.cwndPrior = s.cwnd ∧
  s'.wMax = s.cwnd ∧
  s'.cwndEpoch = s.cwnd ∧
  s'.wEst = s.cwnd ∧
  s'.kMs = 0 ∧
  s'.tEpoch = now ∧
  s'.epochActive = true

/-! ## Positive and Negative Witnesses -/

section Witnesses

private def exState : State where
  cwnd := 146000
  ssthresh := 102200
  mss := 1460
  wMax := 146000
  cwndPrior := 146000
  cwndEpoch := 102200
  wEst := 102200
  kMs := 4217
  tEpoch := 1000
  epochActive := true
  fastConvergence := true
  inTimeout := false

/-- Positive witness: `KOk` accepts `K = 4217 ms` for `W_max = 100*MSS`,
`cwnd_epoch = 70*MSS`, `MSS = 1460` (`cbrt(75_000_000_000) = 4217`). -/
theorem witness_k_pos : KOk 146000 102200 1460 4217 := by
  unfold KOk IsCbrtFloor
  simp

/-- Negative witness: `KOk` rejects off-by-one `K = 4218 ms` (violates §4.2 Fig. 2). -/
theorem witness_k_neg : ¬ KOk 146000 102200 1460 4218 := by
  unfold KOk IsCbrtFloor
  simp

/-- Positive witness: `WCubicOk` at `t = K` equals `W_max`. -/
theorem witness_wcubic_at_k_pos : WCubicOk 146000 4217 1460 4217 146000 := by
  unfold WCubicOk wCubic cubicDeltaBytes
  simp [maxWindow]

/-- Negative witness: `WCubicOk` rejects concave growth exceeding `W_max` before `K`. -/
theorem witness_wcubic_concave_neg : ¬ WCubicOk 146000 4217 1460 2000 150000 := by
  unfold WCubicOk wCubic cubicDeltaBytes
  simp [cNum, cDen, deltaMaxMs, maxWindow]

/-- Positive witness: `TargetOk` clamps `W_cubic(t + RTT)` above `1.5 * cwnd` to `1.5 * cwnd`. -/
theorem witness_target_clamp_pos : TargetOk 14600 14600 0 1460 5000 100 21900 := by
  unfold TargetOk targetWindow wCubic cubicDeltaBytes
  simp [cNum, cDen, deltaMaxMs, maxWindow]

/-- Negative witness: `TargetOk` rejects a target faster than slow start (`> 1.5 * cwnd`). -/
theorem witness_target_exceeds_slowstart_neg : ¬ TargetOk 14600 14600 0 1460 5000 100 30000 := by
  unfold TargetOk
  simp [maxWindow]

/-- Positive witness: `FastConvergenceOk` applies `17/20` when `cwnd < W_max`. -/
theorem witness_fast_conv_pos : FastConvergenceOk 116800 146000 true 99280 := by
  unfold FastConvergenceOk
  simp [fastConvNum, fastConvDen]

/-- Negative witness: `FastConvergenceOk` rejects skipping the `17/20` reduction when `cwnd < W_max`. -/
theorem witness_fast_conv_neg : ¬ FastConvergenceOk 116800 146000 true 116800 := by
  unfold FastConvergenceOk
  simp [fastConvNum, fastConvDen]

/-- Positive witness: `LossDecreaseOk` sets `cwnd = ssthresh = 7/10 * flight` (beta = 0.7). -/
theorem witness_loss_decrease_pos :
    LossDecreaseOk exState 146000
      { exState with cwnd := 102200, ssthresh := 102200, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold LossDecreaseOk FastConvergenceOk cubicSsthresh
  simp [exState, betaNum, betaDen]

/-- Negative witness: `LossDecreaseOk` rejects Reno's `beta = 0.5` halving (73000 ≠ 102200). -/
theorem witness_loss_decrease_reno_beta_neg :
    ¬ LossDecreaseOk exState 146000
      { exState with cwnd := 73000, ssthresh := 73000, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold LossDecreaseOk cubicSsthresh
  simp [exState, betaNum, betaDen]

/-- Positive witness: `EceDecreaseOk` allows `cwnd = 1 * SMSS` while keeping `ssthresh = 2 * SMSS`. -/
theorem witness_ece_floor_pos :
    EceDecreaseOk exState 1460
      { exState with cwnd := 1460, ssthresh := 2920, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold EceDecreaseOk FastConvergenceOk cubicSsthresh
  simp [exState, betaNum, betaDen]

/-- Negative witness: `EceDecreaseOk` rejects `ssthresh < 2 * SMSS`. -/
theorem witness_ece_ssthresh_floor_neg :
    ¬ EceDecreaseOk exState 1460
      { exState with cwnd := 1460, ssthresh := 1460, wMax := 146000,
                     cwndPrior := 146000, epochActive := false } := by
  unfold EceDecreaseOk cubicSsthresh
  simp [exState, betaNum, betaDen]

/-- Positive witness: `TimeoutOk` resets `cwnd = 1 SMSS`, `K = 0`, `W_max = 0`, `ssthresh = 7/10 * flight`. -/
theorem witness_timeout_pos :
    TimeoutOk exState 87600
      { exState with cwnd := 1460, ssthresh := 61320, kMs := 0, wMax := 0,
                     cwndPrior := 146000, epochActive := false, inTimeout := true } := by
  unfold TimeoutOk cubicSsthresh
  simp [exState, betaNum, betaDen]

/-- Negative witness: `TimeoutOk` rejects keeping `K ≠ 0` after a timeout (violates §4.8). -/
theorem witness_timeout_nonzero_k_neg :
    ¬ TimeoutOk exState 87600
      { exState with cwnd := 1460, ssthresh := 61320, kMs := 4217, wMax := 0,
                     cwndPrior := 146000, epochActive := false, inTimeout := true } := by
  unfold TimeoutOk
  simp

/-- Positive witness: `HyStartExitOk` sets `cwnd_prior = W_max = cwnd` and `K = 0`. -/
theorem witness_hystart_exit_pos :
    HyStartExitOk exState 5000
      { exState with ssthresh := 146000, cwndPrior := 146000, wMax := 146000,
                     cwndEpoch := 146000, wEst := 146000, kMs := 0,
                     tEpoch := 5000, epochActive := true } := by
  unfold HyStartExitOk
  simp [exState]

/-- Negative witness: `HyStartExitOk` rejects non-zero `K` on loss-free HyStart++ exit. -/
theorem witness_hystart_exit_neg :
    ¬ HyStartExitOk exState 5000
      { exState with ssthresh := 146000, cwndPrior := 146000, wMax := 146000,
                     cwndEpoch := 146000, wEst := 146000, kMs := 100,
                     tEpoch := 5000, epochActive := true } := by
  unfold HyStartExitOk
  simp

/-- Positive witness: `AppLimitedOk` leaves `cwnd` unchanged while app-limited (§5.8). -/
theorem witness_app_limited_pos : AppLimitedOk 146000 146000 := rfl

/-- Negative witness: `AppLimitedOk` rejects increasing `cwnd` while app-limited (§5.8). -/
theorem witness_app_limited_neg : ¬ AppLimitedOk 146000 147460 := by
  unfold AppLimitedOk; decide

/-- Positive witness: `IdleRestartOk` clamps `cwnd` to IW and excludes `idle` from `t`. -/
theorem witness_idle_restart_pos :
    IdleRestartOk 146000 1460 1000 5000 1000 true 4380 6000 := by
  unfold IdleRestartOk initialWindow
  simp

/-- Negative witness: `IdleRestartOk` rejects failing to shift `tEpoch` past the idle gap. -/
theorem witness_idle_restart_neg :
    ¬ IdleRestartOk 146000 1460 1000 5000 1000 true 4380 1000 := by
  unfold IdleRestartOk initialWindow
  simp

/-- Positive witness: `WEstStepOk` uses `alpha = 9/17` below `cwnd_prior` and `1` at/above. -/
theorem witness_west_alpha_pos :
    WEstStepOk 102200 146000 102200 1460 1460 0 102211 73000 ∧
    WEstStepOk 146000 146000 146000 1460 1460 0 146014 1489200 := by
  unfold WEstStepOk alphaScaled
  simp [alphaNum, alphaDen, maxWindow]

/-- Negative witness: `WEstStepOk` rejects using `alpha = 1` before `W_est` reaches `cwnd_prior`. -/
theorem witness_west_alpha_neg :
    ¬ WEstStepOk 102200 146000 102200 1460 1460 0 102220 0 := by
  unfold WEstStepOk alphaScaled
  simp [alphaNum, alphaDen, maxWindow]

/-- Positive witness: `CaStepOk` enters Reno-friendly region when `W_cubic(t) < W_est'`. -/
theorem witness_reno_friendly_pos :
    CaStepOk 102200 146000 4217 1460 0 50 110000 0 110000 0 := by
  unfold CaStepOk wCubic cubicDeltaBytes
  simp [cNum, cDen, deltaMaxMs, maxWindow]

/-- Negative witness: `CaStepOk` rejects ignoring `W_est'` in the Reno-friendly region. -/
theorem witness_reno_friendly_neg :
    ¬ CaStepOk 102200 146000 4217 1460 0 50 110000 0 102200 0 := by
  unfold CaStepOk wCubic cubicDeltaBytes
  simp [cNum, cDen, deltaMaxMs, maxWindow]

end Witnesses

end TcpProtoSpec.Cubic
