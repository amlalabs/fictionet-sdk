import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::cubic_new_ack`, the one place proofs read it

`cubic_new_ack` updates CUBIC on a new acknowledgment (RFC 9438 sections
4.2–4.5, 4.10 and 5.8):
- in fast recovery, runs `recovery_ack` and clears `epoch_active`;
- on zero acknowledged bytes, clears `duplicate_acks` and `recovery` only;
- when `app_limited`, clears `duplicate_acks`, `recovery` and `epoch_active`;
- in slow start (`cwnd ≤ ssthresh`), grows `cwnd` by `min(acked, mss)` capped
  at `LARGEST_WINDOW` and clears `epoch_active`;
- in congestion avoidance, prepares the epoch (`EpochPrepared`), updates
  `W_est` (`cubic_update_est`), evaluates `W_cubic(t_ms)` (`cubic_w`), and
  either follows the Reno-friendly estimate (`tcpFriendly`), grows `cwnd`
  toward `cubic_target` (`cubicGrow`), or holds `cwnd` (`cubicHold`).

`cubic_new_ack_effect` states a run as `CubicNewAckRun`. It is the only proof
that unfolds `congestion.cubic_new_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- Unclamped `u128` numerator `cwnd_cnt + delta * mss` for concave/convex growth. -/
def caNum (cwnd_cnt delta mss : U64) : Nat :=
  cwnd_cnt.val + delta.val * mss.val

/-- Quotient `(cwnd_cnt + delta * mss) / cwnd` truncated to `U64`. -/
def caQuot (cwnd_cnt delta mss cwnd : U64) : U64 :=
  UScalar.ofNatCore ((caNum cwnd_cnt delta mss / cwnd.val) % 2 ^ 64) (by
    simp
    exact Nat.mod_lt _ (by decide))

/-- Remainder `(cwnd_cnt + delta * mss) % cwnd` truncated to `U64`. -/
def caRem (cwnd_cnt delta mss cwnd : U64) : U64 :=
  UScalar.ofNatCore ((caNum cwnd_cnt delta mss % cwnd.val) % 2 ^ 64) (by
    simp
    exact Nat.mod_lt _ (by decide))

/-- Numeric value of `caQuot`. -/
theorem caQuot_val (cwnd_cnt delta mss cwnd : U64) :
    (caQuot cwnd_cnt delta mss cwnd).val =
      (caNum cwnd_cnt delta mss / cwnd.val) % 2 ^ 64 := rfl

/-- Numeric value of `caRem`. -/
theorem caRem_val (cwnd_cnt delta mss cwnd : U64) :
    (caRem cwnd_cnt delta mss cwnd).val =
      (caNum cwnd_cnt delta mss % cwnd.val) % 2 ^ 64 := rfl

/-- How the congestion-avoidance epoch is prepared before advancing `W_est`. -/
inductive EpochPrepared (c : congestion.Congestion) (cb : congestion.Cubic) (now : U64) :
    congestion.Cubic → Prop
  /-- Epoch already active: kept as is. -/
  | active (isActive : cb.epoch_active = true) :
      EpochPrepared c cb now cb
  /-- New epoch with `w_max ≤ cwnd`: sets `w_max := cwnd` and `k_ms := 0`. -/
  | startAtCwnd
      (inactive : cb.epoch_active = false)
      (le : cb.w_max.val ≤ c.cwnd.val) :
      EpochPrepared c cb now
        { cb with
          w_max := c.cwnd,
          cwnd_epoch := c.cwnd,
          w_est := c.cwnd,
          k_ms := 0#u64,
          t_epoch := now,
          epoch_active := true,
          cwnd_cnt := 0#u64,
          est_rem := 0#u64 }
  /-- New epoch with `cwnd < w_max`: computes `k_ms` via `cubic_k_ms`. -/
  | startBelowWMax {k : U64}
      (inactive : cb.epoch_active = false)
      (lt : c.cwnd.val < cb.w_max.val)
      (kCall : congestion.cubic_k_ms cb.w_max c.cwnd c.mss = ok k) :
      EpochPrepared c cb now
        { cb with
          cwnd_epoch := c.cwnd,
          w_est := c.cwnd,
          k_ms := k,
          t_epoch := now,
          epoch_active := true,
          cwnd_cnt := 0#u64,
          est_rem := 0#u64 }

/-- What a run of `congestion::cubic_new_ack` answered. -/
inductive CubicNewAckRun (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) :
    congestion.Congestion × congestion.Cubic → Prop
  /-- In fast recovery: delegates to `recovery_ack` and clears `epoch_active`. -/
  | fastRecovery {c' : congestion.Congestion}
      (inRecovery : c.recovery = .Fast)
      (call : congestion.recovery_ack c acked ack = ok c') :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        (c', { cb with epoch_active := false })
  /-- Zero acknowledged bytes outside fast recovery. -/
  | zeroAcked
      (notFast : c.recovery ≠ .Fast)
      (isZero : acked = 0#u64) :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with duplicate_acks := 0#u64, recovery := .None }, cb)
  /-- Application-limited ACK outside fast recovery: holds `cwnd` and ends epoch. -/
  | appLimited
      (notFast : c.recovery ≠ .Fast)
      (nonZero : acked ≠ 0#u64)
      (limited : app_limited = true) :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with duplicate_acks := 0#u64, recovery := .None },
         { cb with epoch_active := false })
  /-- Slow start (`cwnd ≤ ssthresh`): grows `cwnd` by `min(acked, mss)` capped at `LARGEST_WINDOW`. -/
  | slowStart {inc cwnd' : U64}
      (notFast : c.recovery ≠ .Fast)
      (nonZero : acked ≠ 0#u64)
      (notLimited : app_limited = false)
      (slow : c.cwnd.val ≤ c.ssthresh.val)
      (step : seq.min64 acked c.mss = ok inc)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64 = ok cwnd') :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with cwnd := cwnd', duplicate_acks := 0#u64, recovery := .None },
         { cb with epoch_active := false })
  /-- Congestion avoidance, TCP-friendly region (`w_now < w_est`): raises `cwnd` to `max(cwnd, w_est)`. -/
  | tcpFriendly {cb1 cb2 : congestion.Cubic} {t_ms w_now cwnd' : U64}
      (notFast : c.recovery ≠ .Fast)
      (nonZero : acked ≠ 0#u64)
      (notLimited : app_limited = false)
      (avoid : c.ssthresh.val < c.cwnd.val)
      (epoch : EpochPrepared c cb now cb1)
      (elapsed : seq.sub0 now cb1.t_epoch = ok t_ms)
      (est : congestion.cubic_update_est cb1 c.cwnd c.mss acked = ok cb2)
      (wCall : congestion.cubic_w cb2.w_max cb2.k_ms c.mss t_ms = ok w_now)
      (friendly : w_now.val < cb2.w_est.val)
      (raised : seq.max64 c.cwnd cb2.w_est = ok cwnd') :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with cwnd := cwnd', duplicate_acks := 0#u64, recovery := .None }, cb2)
  /-- Congestion avoidance, concave/convex growth (`w_est ≤ w_now`, `delta > 0`, `cwnd > 0`). -/
  | cubicGrow {cb1 cb2 : congestion.Cubic} {t_ms w_now target delta inc cwnd' : U64}
      (notFast : c.recovery ≠ .Fast)
      (nonZero : acked ≠ 0#u64)
      (notLimited : app_limited = false)
      (avoid : c.ssthresh.val < c.cwnd.val)
      (epoch : EpochPrepared c cb now cb1)
      (elapsed : seq.sub0 now cb1.t_epoch = ok t_ms)
      (est : congestion.cubic_update_est cb1 c.cwnd c.mss acked = ok cb2)
      (wCall : congestion.cubic_w cb2.w_max cb2.k_ms c.mss t_ms = ok w_now)
      (notFriendly : cb2.w_est.val ≤ w_now.val)
      (targetCall : congestion.cubic_target c.cwnd cb2.w_max cb2.k_ms c.mss t_ms rtt_ms = ok target)
      (deltaCall : seq.sub0 target c.cwnd = ok delta)
      (posDelta : 0 < delta.val)
      (posCwnd : 0 < c.cwnd.val)
      (fits : caNum cb2.cwnd_cnt delta c.mss ≤ U128.max)
      (step : seq.min64 (caQuot cb2.cwnd_cnt delta c.mss c.cwnd) c.mss = ok inc)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64 = ok cwnd') :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with cwnd := cwnd', duplicate_acks := 0#u64, recovery := .None },
         { cb2 with cwnd_cnt := caRem cb2.cwnd_cnt delta c.mss c.cwnd })
  /-- Congestion avoidance, concave/convex hold (`w_est ≤ w_now`, `delta = 0` or `cwnd = 0`). -/
  | cubicHold {cb1 cb2 : congestion.Cubic} {t_ms w_now target delta : U64}
      (notFast : c.recovery ≠ .Fast)
      (nonZero : acked ≠ 0#u64)
      (notLimited : app_limited = false)
      (avoid : c.ssthresh.val < c.cwnd.val)
      (epoch : EpochPrepared c cb now cb1)
      (elapsed : seq.sub0 now cb1.t_epoch = ok t_ms)
      (est : congestion.cubic_update_est cb1 c.cwnd c.mss acked = ok cb2)
      (wCall : congestion.cubic_w cb2.w_max cb2.k_ms c.mss t_ms = ok w_now)
      (notFriendly : cb2.w_est.val ≤ w_now.val)
      (targetCall : congestion.cubic_target c.cwnd cb2.w_max cb2.k_ms c.mss t_ms rtt_ms = ok target)
      (deltaCall : seq.sub0 target c.cwnd = ok delta)
      (noStep : delta = 0#u64 ∨ c.cwnd = 0#u64) :
      CubicNewAckRun c cb acked ack rtt_ms now app_limited
        ({ c with duplicate_acks := 0#u64, recovery := .None }, cb2)

private theorem cubic_rebuild_eq (cb : congestion.Cubic) :
    { cb with
      w_max := cb.w_max,
      cwnd_epoch := cb.cwnd_epoch,
      w_est := cb.w_est,
      k_ms := cb.k_ms,
      t_epoch := cb.t_epoch,
      epoch_active := cb.epoch_active,
      cwnd_cnt := cb.cwnd_cnt,
      est_rem := cb.est_rem } = cb := by
  cases cb; rfl

private theorem cong_rec_eq (c : congestion.Congestion) :
    { c with recovery := c.recovery } = c := by
  cases c; rfl

private theorem epoch_of_tuple {c : congestion.Congestion} {cb : congestion.Cubic} {now : U64}
    {i i1 i2 i3 i4 i5 i6 : U64} {b1 : Bool}
    (htup :
      (if cb.epoch_active then
        ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch,
            cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
      else
        do
        let (i7, i8) ←
          if cb.w_max ≤ c.cwnd then ok (c.cwnd, 0#u64)
          else do
            let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss
            ok (cb.w_max, i9)
        ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) =
      ok (i, i1, i2, i3, i4, b1, i5, i6)) :
    EpochPrepared c cb now
      { cb with
        w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3,
        t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 } := by
  cases hact : cb.epoch_active with
  | true =>
    simp only [hact, ↓reduceIte] at htup
    have hEq := Library.ok_inj htup
    rcases Prod.mk.inj hEq with ⟨hi, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi1, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi2, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi3, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi4, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hb1, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi5, hi6⟩
    rw [← hi, ← hi1, ← hi2, ← hi3, ← hi4, ← hb1, ← hi5, ← hi6, ← hact, cubic_rebuild_eq cb]
    exact .active hact
  | false =>
    simp only [hact, Bool.false_eq_true, ↓reduceIte] at htup
    by_cases hle : cb.w_max.val ≤ c.cwnd.val
    · have hle' : cb.w_max ≤ c.cwnd := hle
      simp only [hle', ↓reduceIte, Library.bind_ok_pair] at htup
      have hEq := Library.ok_inj htup
      rcases Prod.mk.inj hEq with ⟨hi, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi2, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi3, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi4, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hb1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi5, hi6⟩
      rw [← hi, ← hi1, ← hi2, ← hi3, ← hi4, ← hb1, ← hi5, ← hi6]
      exact .startAtCwnd hact hle
    · have hle' : ¬ (cb.w_max ≤ c.cwnd) := hle
      simp only [hle', ↓reduceIte] at htup
      obtain ⟨i7, i8, hpair, hok⟩ := Library.bind_pair_ok_inv htup
      obtain ⟨k, hk, hpairOk⟩ := Library.bind_ok_inv hpair
      rcases Prod.mk.inj (Library.ok_inj hpairOk) with ⟨hi7, hi8⟩
      have hEq := Library.ok_inj hok
      rcases Prod.mk.inj hEq with ⟨hi, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi2, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi3, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi4, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hb1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hi5, hi6⟩
      rw [← hi, ← hi1, ← hi2, ← hi3, ← hi4, ← hb1, ← hi5, ← hi6, ← hi7, ← hi8]
      exact .startBelowWMax hact (by omega) hk

private theorem notFast_eq (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) (hnf : c.recovery ≠ .Fast) :
    congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited =
      congestion.cubic_new_ack { c with recovery := .None } cb acked ack rtt_ms now app_limited := by
  have hcases : c.recovery = .None ∨ c.recovery = .Fast ∨ c.recovery = .Timeout := by
    cases c.recovery <;> simp
  rcases hcases with h | h | h
  · cases c; dsimp only at h; subst h; rfl
  · exact absurd h hnf
  · unfold congestion.cubic_new_ack
    rw [h]
    simp only [bind_ok]
    rfl

/-- The effect lemma of `congestion::cubic_new_ack`, the only proof that unfolds it. -/
theorem cubic_new_ack_effect (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok out ↔
      CubicNewAckRun c cb acked ack rtt_ms now app_limited out := by
  constructor
  · intro h
    by_cases hfast : c.recovery = .Fast
    · unfold congestion.cubic_new_ack at h
      rw [hfast] at h
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      have hceq : { c with recovery := congestion.Recovery.Fast } = c := by
        cases c; dsimp only at hfast; subst hfast; rfl
      rw [hceq] at h
      obtain ⟨c', hc', hok⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hok
      exact .fastRecovery hfast hc'
    · rw [notFast_eq c cb acked ack rtt_ms now app_limited hfast] at h
      unfold congestion.cubic_new_ack at h
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hz : acked = 0#u64
      · simp only [hz, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .zeroAcked hfast hz
      · simp only [hz, ↓reduceIte] at h
        by_cases happ : app_limited = true
        · simp only [happ, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .appLimited hfast hz happ
        · have happF : app_limited = false := Bool.eq_false_iff.mpr happ
          simp only [happF, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hslow : c.cwnd.val ≤ c.ssthresh.val
          · have hslow' : c.cwnd ≤ c.ssthresh := hslow
            simp only [hslow', ↓reduceIte] at h
            obtain ⟨inc, hstep, h1⟩ := Library.bind_ok_inv h
            simp only [lift, bind_ok] at h1
            rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h1
            obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h1
            cases Library.ok_inj hok
            exact .slowStart hfast hz happF hslow hstep hcap
          · have hslow' : ¬ (c.cwnd ≤ c.ssthresh) := hslow
            simp only [hslow', ↓reduceIte] at h
            obtain ⟨tup, htup, h1⟩ := Library.bind_ok_inv h
            rcases tup with ⟨i, i1, i2, i3, i4, b1, i5, i6⟩
            have hep := epoch_of_tuple htup
            obtain ⟨t_ms, htms, h2⟩ := Library.bind_ok_inv h1
            obtain ⟨cb2, hcb2, h3⟩ := Library.bind_ok_inv h2
            obtain ⟨w_now, hw, h4⟩ := Library.bind_ok_inv h3
            by_cases hfr : w_now.val < cb2.w_est.val
            · have hfr' : w_now < cb2.w_est := hfr
              simp only [hfr', ↓reduceIte] at h4
              obtain ⟨cwnd', hmax, hok⟩ := Library.bind_ok_inv h4
              cases Library.ok_inj hok
              exact .tcpFriendly hfast hz happF (by omega) hep htms hcb2 hw hfr hmax
            · have hfr' : ¬ (w_now < cb2.w_est) := hfr
              simp only [hfr', ↓reduceIte] at h4
              obtain ⟨target, htgt, h5⟩ := Library.bind_ok_inv h4
              obtain ⟨delta, hdel, h6⟩ := Library.bind_ok_inv h5
              by_cases hpos : 0 < delta.val ∧ 0 < c.cwnd.val
              · rcases hpos with ⟨hposDelta, hposCwnd⟩
                have hcond : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = true := by
                  have h1' : delta > 0#u64 := hposDelta
                  have h2' : c.cwnd > 0#u64 := hposCwnd
                  simp [h1', h2']
                simp only [hcond, ↓reduceIte, lift, bind_ok] at h6
                obtain ⟨i10, hi10, h7⟩ := Library.bind_ok_inv h6
                obtain ⟨num, hnum, h8⟩ := Library.bind_ok_inv h7
                have hi10_val : i10.val = delta.val * c.mss.val := by
                  rw [Library.mul_val hi10, Library.cast_u64_u128_val, Library.cast_u64_u128_val]
                have hnum_val : num.val = caNum cb2.cwnd_cnt delta c.mss := by
                  rw [Library.add_val hnum, Library.cast_u64_u128_val, hi10_val]; rfl
                have hfits : caNum cb2.cwnd_cnt delta c.mss ≤ U128.max := by
                  rw [← hnum_val]
                  have := num.hBounds
                  simp [U128.max, U128.numBits] at *
                  omega
                have hden_ne : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by
                  rw [Library.cast_u64_u128_val]; omega
                obtain ⟨q, hq, hqv⟩ := UScalar.div_spec num (y := UScalar.cast .U128 c.cwnd) hden_ne
                rw [hq, bind_ok] at h8
                have hqEq : UScalar.cast .U64 q = caQuot cb2.cwnd_cnt delta c.mss c.cwnd := by
                  apply UScalar.eq_of_val_eq
                  rw [UScalar.cast_val_eq, hqv, hnum_val, Library.cast_u64_u128_val, caQuot_val]
                  simp
                rw [hqEq] at h8
                obtain ⟨inc, hinc, h9⟩ := Library.bind_ok_inv h8
                rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h9
                obtain ⟨cwnd', hcap, h10⟩ := Library.bind_ok_inv h9
                obtain ⟨rem, hrem, hremv⟩ :=
                  Library.ok_of_spec (UScalar.rem_spec num (y := UScalar.cast .U128 c.cwnd) hden_ne)
                rw [hrem, bind_ok] at h10
                have hremEq : UScalar.cast .U64 rem = caRem cb2.cwnd_cnt delta c.mss c.cwnd := by
                  apply UScalar.eq_of_val_eq
                  rw [UScalar.cast_val_eq, hremv, hnum_val, Library.cast_u64_u128_val, caRem_val]
                  simp
                rw [hremEq] at h10
                cases Library.ok_inj h10
                exact .cubicGrow hfast hz happF (by omega) hep htms hcb2 hw (by omega)
                  htgt hdel hposDelta hposCwnd hfits hinc hcap
              · have hcond : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = false := by
                  by_cases hd0 : 0 < delta.val
                  · have hc0 : ¬ (c.cwnd > 0#u64) := by show ¬ (0 < c.cwnd.val); omega
                    simp [hc0]
                  · have hd0' : ¬ (delta > 0#u64) := hd0
                    simp [hd0']
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h6
                cases Library.ok_inj h6
                have hno : delta = 0#u64 ∨ c.cwnd = 0#u64 := by
                  by_cases hd0 : delta.val = 0
                  · exact Or.inl (UScalar.eq_of_val_eq hd0)
                  · exact Or.inr (UScalar.eq_of_val_eq (by change c.cwnd.val = 0; omega))
                exact .cubicHold hfast hz happF (by omega) hep htms hcb2 hw (by omega) htgt hdel hno
  · intro run
    have hepoch_ok : ∀ {cb1 : congestion.Cubic}, EpochPrepared c cb now cb1 →
        (if cb.epoch_active then
          ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch,
              cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
        else
          do
          let (i7, i8) ←
            if cb.w_max ≤ c.cwnd then ok (c.cwnd, 0#u64)
            else do
              let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss
              ok (cb.w_max, i9)
          ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) =
          ok (cb1.w_max, cb1.cwnd_epoch, cb1.w_est, cb1.k_ms, cb1.t_epoch,
              cb1.epoch_active, cb1.cwnd_cnt, cb1.est_rem) ∧
        { cb with
          w_max := cb1.w_max, cwnd_epoch := cb1.cwnd_epoch, w_est := cb1.w_est,
          k_ms := cb1.k_ms, t_epoch := cb1.t_epoch, epoch_active := cb1.epoch_active,
          cwnd_cnt := cb1.cwnd_cnt, est_rem := cb1.est_rem } = cb1 := by
      intro cb1 ep
      cases ep with
      | active isActive =>
        refine ⟨by simp [isActive], cubic_rebuild_eq cb⟩
      | startAtCwnd inactive le =>
        have hle' : cb.w_max ≤ c.cwnd := le
        refine ⟨by simp [inactive, hle'], rfl⟩
      | startBelowWMax inactive lt kCall =>
        have hle' : ¬ (cb.w_max ≤ c.cwnd) := by show ¬ (cb.w_max.val ≤ c.cwnd.val); omega
        refine ⟨?_, rfl⟩
        simp only [inactive, Bool.false_eq_true, ↓reduceIte, hle']
        rw [kCall, bind_ok, Library.bind_ok_pair]
    cases run with
    | fastRecovery inRecovery call =>
      unfold congestion.cubic_new_ack
      rw [inRecovery]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      have hceq : { c with recovery := congestion.Recovery.Fast } = c := by
        cases c; dsimp only at inRecovery; subst inRecovery; rfl
      rw [hceq, call, bind_ok]
    | zeroAcked notFast isZero =>
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, isZero]
    | appLimited notFast nonZero limited =>
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, nonZero, limited]
    | slowStart notFast nonZero notLimited slow step capped =>
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      have hslow' : c.cwnd ≤ c.ssthresh := slow
      simp only [bind_ok, uncurry_apply_pair, nonZero, notLimited, Bool.false_eq_true, hslow', ↓reduceIte]
      rw [step, bind_ok]
      simp only [lift, bind_ok]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
    | tcpFriendly notFast nonZero notLimited avoid epoch elapsed est wCall friendly raised =>
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      have hslow' : ¬ (c.cwnd ≤ c.ssthresh) := by show ¬ (c.cwnd.val ≤ c.ssthresh.val); omega
      simp only [bind_ok, uncurry_apply_pair, nonZero, notLimited, Bool.false_eq_true, hslow', ↓reduceIte]
      obtain ⟨htup, hcb1Eq⟩ := hepoch_ok epoch
      rw [htup, bind_ok]
      simp only [uncurry_apply_pair]
      rw [elapsed, bind_ok, hcb1Eq, est, bind_ok, wCall, bind_ok]
      have hfr' : (· < · : U64 → U64 → Prop) _ _ := friendly
      simp only [hfr', ↓reduceIte]
      rw [raised, bind_ok]
    | cubicGrow notFast nonZero notLimited avoid epoch elapsed est wCall notFriendly
        targetCall deltaCall posDelta posCwnd fits step capped =>
      rename_i cb1 cb2 t_ms w_now target delta inc cwnd'
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      simp only [bind_ok, uncurry_apply_pair]
      have hslow' : ¬ (c.cwnd ≤ c.ssthresh) := by show ¬ (c.cwnd.val ≤ c.ssthresh.val); omega
      simp only [nonZero, notLimited, Bool.false_eq_true, hslow', ↓reduceIte]
      obtain ⟨htup, hcb1Eq⟩ := hepoch_ok epoch
      rw [htup, bind_ok]
      simp only [uncurry_apply_pair]
      rw [elapsed, bind_ok, hcb1Eq, est, bind_ok, wCall, bind_ok]
      have hfr' : ¬ (w_now < cb2.w_est) := by show ¬ (w_now.val < cb2.w_est.val); omega
      simp only [hfr', ↓reduceIte]
      rw [targetCall, bind_ok, deltaCall, bind_ok]
      have hcond : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = true := by
        have h1' : delta > 0#u64 := posDelta
        have h2' : c.cwnd > 0#u64 := posCwnd
        simp [h1', h2']
      simp only [hcond, ↓reduceIte, lift, bind_ok]
      have hi10_le : (UScalar.cast .U128 delta).val * (UScalar.cast .U128 c.mss).val ≤
          UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, Library.cast_u64_u128_val, Library.u128_max_eq]
        unfold caNum at fits
        omega
      obtain ⟨i10, hi10, hi10v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := UScalar.cast .U128 delta) (y := UScalar.cast .U128 c.mss) hi10_le)
      rw [hi10, bind_ok]
      have hi10_val : i10.val = delta.val * c.mss.val := by
        rw [hi10v, Library.cast_u64_u128_val, Library.cast_u64_u128_val]
      have hnum_le : (UScalar.cast .U128 cb2.cwnd_cnt).val + i10.val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, hi10_val, Library.u128_max_eq]; exact fits
      obtain ⟨num, hnum, hnumv⟩ := Library.add_ok (UScalar.cast .U128 cb2.cwnd_cnt) i10 hnum_le
      rw [hnum, bind_ok]
      have hnum_val : num.val = caNum cb2.cwnd_cnt delta c.mss := by
        rw [hnumv, Library.cast_u64_u128_val, hi10_val]; rfl
      have hden_ne : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by
        rw [Library.cast_u64_u128_val]; omega
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec num (y := UScalar.cast .U128 c.cwnd) hden_ne
      rw [hq, bind_ok]
      have hqEq : UScalar.cast .U64 q = caQuot cb2.cwnd_cnt delta c.mss c.cwnd := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hqv, hnum_val, Library.cast_u64_u128_val, caQuot_val]
        simp
      rw [hqEq, step, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
      obtain ⟨rem, hrem, hremv⟩ :=
        Library.ok_of_spec (UScalar.rem_spec num (y := UScalar.cast .U128 c.cwnd) hden_ne)
      rw [hrem, bind_ok]
      have hremEq : UScalar.cast .U64 rem = caRem cb2.cwnd_cnt delta c.mss c.cwnd := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hremv, hnum_val, Library.cast_u64_u128_val, caRem_val]
        simp
      rw [hremEq]
    | cubicHold notFast nonZero notLimited avoid epoch elapsed est wCall notFriendly
        targetCall deltaCall noStep =>
      rename_i cb1 cb2 t_ms w_now target delta
      rw [notFast_eq c cb acked ack rtt_ms now app_limited notFast]
      unfold congestion.cubic_new_ack
      simp only [bind_ok, uncurry_apply_pair]
      have hslow' : ¬ (c.cwnd ≤ c.ssthresh) := by show ¬ (c.cwnd.val ≤ c.ssthresh.val); omega
      simp only [nonZero, notLimited, Bool.false_eq_true, hslow', ↓reduceIte]
      obtain ⟨htup, hcb1Eq⟩ := hepoch_ok epoch
      rw [htup, bind_ok]
      simp only [uncurry_apply_pair]
      rw [elapsed, bind_ok, hcb1Eq, est, bind_ok, wCall, bind_ok]
      have hfr' : ¬ (w_now < cb2.w_est) := by show ¬ (w_now.val < cb2.w_est.val); omega
      simp only [hfr', ↓reduceIte]
      rw [targetCall, bind_ok, deltaCall, bind_ok]
      have hcond : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = false := by
        rcases noStep with hd0 | hc0
        · subst hd0; simp
        · rw [hc0]; simp
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]

end TcpEffect.Congestion
