import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.SlowStartStep
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Sub0

/-! # `congestion::cubic_new_ack`, the one place proofs read it

CUBIC on an ACK of `acked` new octets up to `ack`, at `now` with smoothed RTT
`rtt_ms` (RFC 9438 sections 4.2 to 4.5 and 4.10). In order:

1. In fast recovery the ACK is full or partial (`recovery_ack`) and the epoch
   ends (`fast`).
2. Otherwise the duplicate count and the recovery mark clear; an ACK of no
   octets keeps the rest (`nothing`); an application-limited one keeps cwnd,
   the epoch and `W_est`, and `limited_since` keeps the time of the first such
   ACK (`appLimited`).
3. While cwnd is no more than ssthresh, slow start: cwnd grows by
   `slowStartStep`, with HyStart++'s CSS (RFC 9406), and the epoch ends
   (`slow`).
4. Above ssthresh, the time since `limited_since` leaves `t` (`resumed`); then
   the avoidance epoch (`CubicEpoch`: the running one, or one started at
   `now`), `W_est` updated (`cubic_update_est`) and `W_cubic(t)` (`cubic_w`). In the Reno-friendly region cwnd becomes `W_est` if larger
   (`friendly`); otherwise it grows by `(target - cwnd) * SMSS / cwnd`, at
   most SMSS, with the remainder carried (`concave`), or stays when the
   target is not above it (`flat`).

`cubic_new_ack_effect` states a run as `CubicNewAckRun`; it is the only proof
that unfolds `congestion.cubic_new_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The state with the time since `limited_since` added to `t_epoch`, so that
`t` leaves it out, and no application-limited period open. -/
def resumed (cb : congestion.Cubic) (now : U64) : congestion.Cubic :=
  { cb with
    t_epoch := core.num.U64.saturating_add cb.t_epoch
      (core.num.U64.saturating_sub now cb.limited_since)
    limited_since := seq.FAR }

theorem resumed_t_epoch (cb : congestion.Cubic) (now : U64) :
    (resumed cb now).t_epoch.val =
      min (cb.t_epoch.val + (now.val - cb.limited_since.val)) (2 ^ 64 - 1) := by
  show (core.num.U64.saturating_add _ _).val = _
  rw [Library.u64_saturating_add_val, Library.u64_saturating_sub_val, U64.max_eq]
  omega

/-- The avoidance epoch an ACK above ssthresh runs in. -/
inductive CubicEpoch (c : congestion.Congestion) (cb : congestion.Cubic) (now : U64) :
    congestion.Cubic → Prop
  /-- The running epoch. -/
  | running (active : cb.epoch_active = true) : CubicEpoch c cb now (resumed cb now)
  /-- A new epoch at `now`, `W_max` no more than cwnd: `W_max = cwnd`, `K = 0`. -/
  | fresh (inactive : cb.epoch_active = false) (below : cb.w_max ≤ c.cwnd) :
      CubicEpoch c cb now
        { cb with
          w_max := c.cwnd, cwnd_epoch := c.cwnd, w_est := c.cwnd, k_ms := 0#u64,
          t_epoch := now, epoch_active := true, cwnd_cnt := 0#u64, est_rem := 0#u64,
          limited_since := seq.FAR }
  /-- A new epoch at `now` below `W_max`, with `K` from `cubic_k_ms`. -/
  | freshK {k : U64} (inactive : cb.epoch_active = false) (above : c.cwnd < cb.w_max)
      (kOf : congestion.cubic_k_ms cb.w_max c.cwnd c.mss = ok k) :
      CubicEpoch c cb now
        { cb with
          cwnd_epoch := c.cwnd, w_est := c.cwnd, k_ms := k, t_epoch := now,
          epoch_active := true, cwnd_cnt := 0#u64, est_rem := 0#u64,
          limited_since := seq.FAR }

/-- The congestion state of an ACK outside fast recovery that leaves cwnd at `w`. -/
def acked (c : congestion.Congestion) (w : U64) : congestion.Congestion :=
  { c with cwnd := w, duplicate_acks := 0#u64, recovery := .None }

/-- A run of `cubic_new_ack`. -/
inductive CubicNewAckRun (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked_ ack rtt_ms now : U64) (app_limited : Bool) :
    congestion.Congestion × congestion.Cubic → Prop
  /-- Fast recovery: a full or partial ACK, and the epoch ends. -/
  | fast {c1 : congestion.Congestion} (inFast : c.recovery = .Fast)
      (recovery : congestion.recovery_ack c acked_ ack = ok c1) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited (c1, { cb with epoch_active := false })
  /-- No octets acknowledged. -/
  | nothing (notFast : c.recovery ≠ .Fast) (zero : acked_ = 0#u64) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited (acked c c.cwnd, cb)
  /-- Application-limited: cwnd and the epoch are kept. -/
  | appLimited (notFast : c.recovery ≠ .Fast) (nonzero : acked_ ≠ 0#u64) (app : app_limited = true) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited
        (acked c c.cwnd, { cb with limited_since := TcpEffect.lesser cb.limited_since now })
  /-- Slow start: cwnd grows by `slowStartStep`, the epoch ends. -/
  | slow (notFast : c.recovery ≠ .Fast) (nonzero : acked_ ≠ 0#u64) (notApp : app_limited = false)
      (slowStart : c.cwnd ≤ c.ssthresh) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited
        (acked c (grown c (slowStartStep c acked_)), { cb with epoch_active := false })
  /-- The Reno-friendly region: cwnd becomes `W_est` when larger. -/
  | friendly {e cb1 : congestion.Cubic} {t w : U64}
      (notFast : c.recovery ≠ .Fast) (nonzero : acked_ ≠ 0#u64) (notApp : app_limited = false)
      (avoid : c.ssthresh < c.cwnd) (epoch : CubicEpoch c cb now e)
      (elapsed : seq.sub0 now e.t_epoch = ok t)
      (est : congestion.cubic_update_est e c.cwnd c.mss acked_ = ok cb1)
      (curve : congestion.cubic_w cb1.w_max cb1.k_ms c.mss t = ok w) (below : w < cb1.w_est) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited
        (acked c (TcpEffect.greater c.cwnd cb1.w_est), cb1)
  /-- The concave and convex regions: cwnd grows by `(target - cwnd) * SMSS / cwnd`,
  at most SMSS, and the remainder is carried. -/
  | concave {e cb1 : congestion.Cubic} {t w target delta : U64} {p num q r : U128}
      (notFast : c.recovery ≠ .Fast) (nonzero : acked_ ≠ 0#u64) (notApp : app_limited = false)
      (avoid : c.ssthresh < c.cwnd) (epoch : CubicEpoch c cb now e)
      (elapsed : seq.sub0 now e.t_epoch = ok t)
      (est : congestion.cubic_update_est e c.cwnd c.mss acked_ = ok cb1)
      (curve : congestion.cubic_w cb1.w_max cb1.k_ms c.mss t = ok w) (atLeast : ¬ w < cb1.w_est)
      (targetOf : congestion.cubic_target c.cwnd cb1.w_max cb1.k_ms c.mss t rtt_ms = ok target)
      (deltaOf : seq.sub0 target c.cwnd = ok delta) (grows : 0#u64 < delta ∧ 0#u64 < c.cwnd)
      (mul : UScalar.cast .U128 delta * UScalar.cast .U128 c.mss = ok p)
      (add : UScalar.cast .U128 cb1.cwnd_cnt + p = ok num)
      (div : num / UScalar.cast .U128 c.cwnd = ok q)
      (rem : num % UScalar.cast .U128 c.cwnd = ok r) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited
        (acked c (grown c (TcpEffect.lesser (UScalar.cast .U64 q) c.mss)),
          { cb1 with cwnd_cnt := UScalar.cast .U64 r })
  /-- The concave and convex regions with the target not above cwnd: cwnd stays. -/
  | flat {e cb1 : congestion.Cubic} {t w target delta : U64}
      (notFast : c.recovery ≠ .Fast) (nonzero : acked_ ≠ 0#u64) (notApp : app_limited = false)
      (avoid : c.ssthresh < c.cwnd) (epoch : CubicEpoch c cb now e)
      (elapsed : seq.sub0 now e.t_epoch = ok t)
      (est : congestion.cubic_update_est e c.cwnd c.mss acked_ = ok cb1)
      (curve : congestion.cubic_w cb1.w_max cb1.k_ms c.mss t = ok w) (atLeast : ¬ w < cb1.w_est)
      (targetOf : congestion.cubic_target c.cwnd cb1.w_max cb1.k_ms c.mss t rtt_ms = ok target)
      (deltaOf : seq.sub0 target c.cwnd = ok delta) (stays : ¬ (0#u64 < delta ∧ 0#u64 < c.cwnd)) :
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited (acked c c.cwnd, cb1)

/-- The epoch block of the avoidance arm answers the fields of a `CubicEpoch`. -/
theorem epoch_block (c : congestion.Congestion) (cb : congestion.Cubic) (now : U64)
    (i i1 i2 i3 i4 : U64) (b1 : Bool) (i5 i6 : U64)
    (h : (if cb.epoch_active then
        ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, (resumed cb now).t_epoch,
          cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
      else do
        let (i7, i8) ←
          if cb.w_max <= c.cwnd then ok (c.cwnd, 0#u64)
          else do
            let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss
            ok (cb.w_max, i9)
        ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) =
      ok (i, i1, i2, i3, i4, b1, i5, i6)) :
    CubicEpoch c cb now
      { cb with
        w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3, t_epoch := i4, epoch_active := b1,
        cwnd_cnt := i5, est_rem := i6, limited_since := seq.FAR } := by
  cases ha : cb.epoch_active
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    by_cases below : cb.w_max ≤ c.cwnd
    · simp only [below, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := by simpa using (Library.ok_inj h).symm
      exact .fresh ha below
    · simp only [below, ↓reduceIte] at h
      obtain ⟨p, hp, h⟩ := Library.bind_ok_inv h
      obtain ⟨k, hk, hp⟩ := Library.bind_ok_inv hp
      obtain rfl := (Library.ok_inj hp).symm
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := by simpa using (Library.ok_inj h).symm
      exact .freshK ha (not_le.mp below) hk
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := by simpa using (Library.ok_inj h).symm
    rw [← ha]
    exact .running ha

/-- A `CubicEpoch` is what the epoch block answers. -/
theorem epoch_block_of (c : congestion.Congestion) (cb e : congestion.Cubic) (now : U64)
    (epoch : CubicEpoch c cb now e) :
    (if cb.epoch_active then
        ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, (resumed cb now).t_epoch,
          cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
      else do
        let (i7, i8) ←
          if cb.w_max <= c.cwnd then ok (c.cwnd, 0#u64)
          else do
            let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss
            ok (cb.w_max, i9)
        ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) =
      ok (e.w_max, e.cwnd_epoch, e.w_est, e.k_ms, e.t_epoch, e.epoch_active, e.cwnd_cnt,
        e.est_rem) ∧
    ({ cb with
        w_max := e.w_max, cwnd_epoch := e.cwnd_epoch, w_est := e.w_est, k_ms := e.k_ms,
        t_epoch := e.t_epoch, epoch_active := e.epoch_active, cwnd_cnt := e.cwnd_cnt,
        est_rem := e.est_rem, limited_since := seq.FAR } : congestion.Cubic) = e := by
  cases epoch with
  | running active => exact ⟨by simp [active, resumed], rfl⟩
  | fresh inactive below => exact ⟨by simp [inactive, below], rfl⟩
  | freshK inactive above kOf =>
    refine ⟨?_, rfl⟩
    have nb : ¬ cb.w_max ≤ c.cwnd := not_le.mpr above
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, nb, kOf, bind_ok, uncurry_apply_pair]

/-- The effect lemma of `congestion::cubic_new_ack`. -/
theorem cubic_new_ack_effect (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked_ ack rtt_ms now : U64) (app_limited : Bool)
    (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_new_ack c cb acked_ ack rtt_ms now app_limited = ok out ↔
      CubicNewAckRun c cb acked_ ack rtt_ms now app_limited out := by
  have recEq : ∀ r : congestion.Recovery, r = c.recovery →
      ({ c with recovery := r } : congestion.Congestion) = c := by
    intro r e; rw [e]
  unfold congestion.cubic_new_ack
  cases hr : c.recovery
  case Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, recEq _ hr.symm]
    constructor
    · intro h
      obtain ⟨c1, h1, h⟩ := Library.bind_ok_inv h
      rw [← Library.ok_inj h]
      exact .fast hr h1
    · intro run
      cases run with
      | fast _ recovery => rw [recovery, bind_ok]
      | nothing notFast => exact absurd hr notFast
      | appLimited notFast => exact absurd hr notFast
      | slow notFast => exact absurd hr notFast
      | friendly notFast => exact absurd hr notFast
      | concave notFast => exact absurd hr notFast
      | flat notFast => exact absurd hr notFast
  all_goals
    have notFast : c.recovery ≠ .Fast := by rw [hr]; intro h; cases h
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, recEq _ hr.symm]
    by_cases zero : acked_ = 0#u64
    · simp only [zero, ↓reduceIte]
      constructor
      · intro h; rw [← Library.ok_inj h]; exact .nothing notFast rfl
      · intro run
        cases run with
        | fast inFast => exact absurd inFast notFast
        | nothing => rfl
        | appLimited _ nonzero => exact absurd rfl nonzero
        | slow _ nonzero => exact absurd rfl nonzero
        | friendly _ nonzero => exact absurd rfl nonzero
        | concave _ nonzero => exact absurd rfl nonzero
        | flat _ nonzero => exact absurd rfl nonzero
    simp only [zero, ↓reduceIte]
    cases happ : app_limited
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases slowStart : c.cwnd ≤ c.ssthresh
      · simp only [slowStart, ↓reduceIte, slow_start_step_eq, bind_ok, lift,
          congestion.LARGEST_WINDOW_eq, TcpEffect.min64_eq]
        constructor
        · intro h; rw [← Library.ok_inj h]; exact .slow notFast zero rfl slowStart
        · intro run
          cases run with
          | fast inFast => exact absurd inFast notFast
          | nothing _ z => exact absurd z zero
          | appLimited _ _ app => cases app
          | slow => rfl
          | friendly _ _ _ avoid => exact absurd slowStart (not_le.mpr avoid)
          | concave _ _ _ avoid => exact absurd slowStart (not_le.mpr avoid)
          | flat _ _ _ avoid => exact absurd slowStart (not_le.mpr avoid)
      · have avoid : c.ssthresh < c.cwnd := not_le.mp slowStart
        simp only [slowStart, ↓reduceIte]
        rw [TcpEffect.sub0_eq, bind_ok,
          show lift (core.num.U64.saturating_add cb.t_epoch
            (core.num.U64.saturating_sub now cb.limited_since)) =
              ok (resumed cb now).t_epoch from rfl, bind_ok]
        constructor
        · intro h
          obtain ⟨⟨i, i1, i2, i3, i4, b1, i5, i6⟩, hb, h⟩ := Library.bind_ok_inv h
          have epoch := epoch_block c cb now i i1 i2 i3 i4 b1 i5 i6 hb
          simp only [uncurry_apply_pair] at h
          obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
          obtain ⟨cb1, hcb1, h⟩ := Library.bind_ok_inv h
          obtain ⟨w, hw, h⟩ := Library.bind_ok_inv h
          by_cases below : w < cb1.w_est
          · simp only [below, ↓reduceIte, TcpEffect.max64_eq, bind_ok] at h
            rw [← Library.ok_inj h]
            exact .friendly notFast zero rfl avoid epoch ht hcb1 hw below
          · simp only [below, ↓reduceIte] at h
            obtain ⟨target, htarget, h⟩ := Library.bind_ok_inv h
            obtain ⟨delta, hdelta, h⟩ := Library.bind_ok_inv h
            by_cases grows : (0#u64 < delta ∧ 0#u64 < c.cwnd)
            · have gb : ((delta > 0#u64) && (c.cwnd > 0#u64)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact grows
              simp only [gb, lift, bind_ok] at h
              obtain ⟨p, hp, h⟩ := Library.bind_ok_inv h
              obtain ⟨num, hnum, h⟩ := Library.bind_ok_inv h
              obtain ⟨q, hq, h⟩ := Library.bind_ok_inv h
              simp only [TcpEffect.min64_eq, bind_ok, congestion.LARGEST_WINDOW_eq] at h
              obtain ⟨r, hrem, h⟩ := Library.bind_ok_inv h
              rw [← Library.ok_inj h]
              exact .concave notFast zero rfl avoid epoch ht hcb1 hw below htarget hdelta grows
                hp hnum hq hrem
            · have gb : ¬ ((delta > 0#u64) && (c.cwnd > 0#u64)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact grows
              simp only [gb] at h
              rw [← Library.ok_inj h]
              exact .flat notFast zero rfl avoid epoch ht hcb1 hw below htarget hdelta grows
        · intro run
          cases run with
          | fast inFast => exact absurd inFast notFast
          | nothing _ z => exact absurd z zero
          | appLimited _ _ app => cases app
          | slow _ _ _ ss => exact absurd ss slowStart
          | friendly _ _ _ _ epoch elapsed est curve below =>
            obtain ⟨hb, he⟩ := epoch_block_of c cb _ now epoch
            rw [hb, bind_ok]
            simp only [uncurry_apply_pair, he, elapsed, est, curve, below, ↓reduceIte, bind_ok,
              TcpEffect.max64_eq]
            rfl
          | concave _ _ _ _ epoch elapsed est curve atLeast targetOf deltaOf grows mul add div rem =>
            obtain ⟨hb, he⟩ := epoch_block_of c cb _ now epoch
            rw [hb, bind_ok]
            simp only [uncurry_apply_pair, he, elapsed, est, curve, atLeast, ↓reduceIte, bind_ok,
              targetOf, deltaOf, Bool.and_eq_true, decide_eq_true_eq, grows, and_self, lift, mul,
              add, div, rem, TcpEffect.min64_eq, congestion.LARGEST_WINDOW_eq]
            rfl
          | flat _ _ _ _ epoch elapsed est curve atLeast targetOf deltaOf stays =>
            obtain ⟨hb, he⟩ := epoch_block_of c cb _ now epoch
            rw [hb, bind_ok]
            simp only [uncurry_apply_pair, he, elapsed, est, curve, atLeast, ↓reduceIte, bind_ok,
              targetOf, deltaOf, Bool.and_eq_true, decide_eq_true_eq, stays]
            rfl
    · simp only [↓reduceIte, TcpEffect.min64_eq, bind_ok]
      constructor
      · intro h; rw [← Library.ok_inj h]; exact .appLimited notFast zero rfl
      · intro run
        cases run with
        | fast inFast => exact absurd inFast notFast
        | nothing _ z => exact absurd z zero
        | appLimited => rfl
        | slow _ _ notApp => cases notApp
        | friendly _ _ notApp => cases notApp
        | concave _ _ notApp => cases notApp
        | flat _ _ notApp => cases notApp

/-- `cubic_new_ack` always answers, given that the calls it makes answer: `recovery_ack`
on `c`, `cubic_k_ms` for a new epoch below `W_max`, `cubic_update_est`, `cubic_w`,
`cubic_target` and `seq::sub0`. Its own 128-bit arithmetic never overflows, and it
divides by cwnd only when cwnd is positive. -/
theorem cubic_new_ack_ok (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked_ ack rtt_ms now : U64) (app_limited : Bool)
    (recovery : ∃ c1, congestion.recovery_ack c acked_ ack = ok c1)
    (kOf : ∃ k, congestion.cubic_k_ms cb.w_max c.cwnd c.mss = ok k)
    (est : ∀ e : congestion.Cubic, ∃ cb1, congestion.cubic_update_est e c.cwnd c.mss acked_ = ok cb1)
    (curve : ∀ w_max k_ms t : U64, ∃ w, congestion.cubic_w w_max k_ms c.mss t = ok w)
    (targetOf : ∀ w_max k_ms t : U64, ∃ target,
      congestion.cubic_target c.cwnd w_max k_ms c.mss t rtt_ms = ok target)
    (sub0 : ∀ a b : U64, ∃ r, seq.sub0 a b = ok r) :
    ∃ out, congestion.cubic_new_ack c cb acked_ ack rtt_ms now app_limited = ok out := by
  have cast128 : ∀ x : U64, (UScalar.cast .U128 x).val = x.val := by
    intro x
    rw [UScalar.cast_val_eq]
    have hb : x.val < 2 ^ 64 := x.hBounds
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  have max128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have run : ∀ out, CubicNewAckRun c cb acked_ ack rtt_ms now app_limited out →
      ∃ out, congestion.cubic_new_ack c cb acked_ ack rtt_ms now app_limited = ok out :=
    fun out r => ⟨out, (cubic_new_ack_effect c cb acked_ ack rtt_ms now app_limited out).mpr r⟩
  by_cases inFast : c.recovery = .Fast
  · obtain ⟨c1, h1⟩ := recovery
    exact run _ (.fast inFast h1)
  by_cases zero : acked_ = 0#u64
  · exact run _ (.nothing inFast zero)
  by_cases appT : app_limited = true
  · exact run _ (.appLimited inFast zero appT)
  have app : app_limited = false := Bool.eq_false_iff.mpr appT
  by_cases slowStart : c.cwnd ≤ c.ssthresh
  · exact run _ (.slow inFast zero app slowStart)
  have avoid : c.ssthresh < c.cwnd := not_le.mp slowStart
  have epoch : ∃ e, CubicEpoch c cb now e := by
    cases active : cb.epoch_active
    · by_cases below : cb.w_max ≤ c.cwnd
      · exact ⟨_, .fresh active below⟩
      · obtain ⟨k, hk⟩ := kOf
        exact ⟨_, .freshK active (not_le.mp below) hk⟩
    · exact ⟨_, .running active⟩
  obtain ⟨e, epoch⟩ := epoch
  obtain ⟨t, ht⟩ := sub0 now e.t_epoch
  obtain ⟨cb1, hcb1⟩ := est e
  obtain ⟨w, hw⟩ := curve cb1.w_max cb1.k_ms t
  by_cases below : w < cb1.w_est
  · exact run _ (.friendly inFast zero app avoid epoch ht hcb1 hw below)
  obtain ⟨target, htarget⟩ := targetOf cb1.w_max cb1.k_ms t
  obtain ⟨delta, hdelta⟩ := sub0 target c.cwnd
  by_cases grows : 0#u64 < delta ∧ 0#u64 < c.cwnd
  · have hd : delta.val < 2 ^ 64 := delta.hBounds
    have hm : c.mss.val < 2 ^ 64 := c.mss.hBounds
    have hn : cb1.cwnd_cnt.val < 2 ^ 64 := cb1.cwnd_cnt.hBounds
    have hprod : delta.val * c.mss.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨p, hp, hpv⟩ := Library.ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .U128 delta) (y := UScalar.cast .U128 c.mss) (by
        rw [max128, cast128, cast128]; omega))
    obtain ⟨num, hnum, -⟩ := Library.ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U128 cb1.cwnd_cnt) (y := p) (by
        rw [max128, cast128, hpv, cast128, cast128]; omega))
    have den : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by
      have : 0 < c.cwnd.val := grows.2
      rw [cast128]; omega
    obtain ⟨q, hq, -⟩ := UScalar.div_spec (x := num) (y := UScalar.cast .U128 c.cwnd) den
    obtain ⟨r, hr, -⟩ := Library.ok_of_spec (UScalar.rem_spec (x := num) (y := UScalar.cast .U128 c.cwnd) den)
    exact run _ (.concave inFast zero app avoid epoch ht hcb1 hw below htarget hdelta grows hp hnum
      hq hr)
  · exact run _ (.flat inFast zero app avoid epoch ht hcb1 hw below htarget hdelta grows)

end TcpEffect.Congestion
