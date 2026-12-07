import FictionetLayerTcp
import Library
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::handle_ece`, the one place proofs read it

`arrive.Conn.handle_ece` handles an incoming ECN-Echo (RFC 3168 section 6.1):

- `guarded`: when `SND.UNA = ISS`, `SND.UNA < reduced_until`, or
  `data_end ≤ reduced_until`, leaves `self` unchanged.
- `minCwnd`: when `cwnd ≤ mss`, records `cwr_owed := true`,
  `reduced_until := data_end`, and `timer_hold := true`, rearms the
  retransmission timer to `saturating_add self.now (rtoMs self)` when disarmed
  without a hold or when the new deadline is later, shrinks `ssthresh` and sets
  `round_end := SND.MAX` without shrinking `cwnd` (using Reno or Cubic), and
  refreshes the cold mask.
- `aboveMss`: when `mss < cwnd`, runs the Reno or Cubic ECN congestion
  reduction, records `cwr_owed := true` and `reduced_until := data_end` without
  setting `timer_hold`, and refreshes the cold mask.

`handle_ece_effect` states a run as `HandleEceRun`. This is the only file that
unfolds `arrive.Conn.handle_ece`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv bind_pair_ok_inv ok_inj ok_pair_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with ECN reduction recorded and the retransmission timer hold set,
used on the at-most-one-MSS path. -/
def handleEceHold (self : conn.Conn B E) (dataEnd : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        ecn :=
          { self.incarnation.ecn with
            cwr_owed := true,
            reduced_until := dataEnd,
            timer_hold := true } } }

/-- The row passed to `refresh_cold_mask` on the at-most-one-MSS path: updates
`ssthresh` and sets `round_end` to `SND.MAX`. -/
def handleEceMinCwndPreRefresh (self1 : conn.Conn B E) (newSsthresh : U64) :
    conn.Conn B E :=
  { self1 with
    incarnation :=
      { self1.incarnation with
        congestion :=
          { self1.incarnation.congestion with
            ssthresh := newSsthresh,
            round_end := self1.incarnation.send.max } } }

/-- The row passed to `refresh_cold_mask` on the above-MSS path: installs `c`
and `cc` and records ECN reduction up to `dataEnd` without setting
`timer_hold`. -/
def handleEceAboveMssPreRefresh (self : conn.Conn B E) (dataEnd : U64)
    (c : congestion.Congestion) (cc : conn.Cc) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        congestion := c,
        ecn :=
          { self.incarnation.ecn with
            cwr_owed := true,
            reduced_until := dataEnd },
        cc := cc } }

/-- Retransmission timer step on the at-most-one-MSS path: records ECN
reduction and `timer_hold := true`, and rearms the retransmission timer to
`saturating_add self.now (rtoMs self)` when disarmed without a hold or when
the new deadline is later than the current one. -/
inductive HandleEceHoldTimer (self : conn.Conn B E) (dataEnd : U64) : conn.Conn B E → Prop
  /-- Rearms the retransmission timer after recording the ECN hold. -/
  | rearm {self1 : conn.Conn B E}
      (rearm_needed :
        (self.incarnation.timers.retransmit = seq.FAR ∧ self.incarnation.ecn.timer_hold = false) ∨
        self.incarnation.timers.retransmit < core.num.U64.saturating_add self.now (rtoMs self))
      (set_ok : conn.Conn.set_retransmit iR iM eR eM (handleEceHold self dataEnd)
        (core.num.U64.saturating_add self.now (rtoMs self)) = ok self1) :
      HandleEceHoldTimer self dataEnd self1
  /-- Keeps the existing retransmission timer after recording the ECN hold. -/
  | keep
      (no_rearm :
        (self.incarnation.timers.retransmit ≠ seq.FAR ∨ self.incarnation.ecn.timer_hold = true) ∧
        core.num.U64.saturating_add self.now (rtoMs self) ≤ self.incarnation.timers.retransmit) :
      HandleEceHoldTimer self dataEnd (handleEceHold self dataEnd)

/-- Congestion-control `ssthresh` update on the at-most-one-MSS path. -/
inductive HandleEceMinCwndCc (self self1 : conn.Conn B E) (flight : U64) : U64 → Prop
  /-- Reno: caps `ssthresh` by `loss_threshold flight self1.incarnation.congestion.mss`
  and `self1.incarnation.congestion.cwnd`. -/
  | reno {threshold : U64}
      (alg : self.settings.algorithm = congestion.Algorithm.Reno)
      (thresh_ok : congestion.loss_threshold flight self1.incarnation.congestion.mss = ok threshold) :
      HandleEceMinCwndCc self self1 flight
        (lesser (lesser self.incarnation.congestion.ssthresh threshold)
          self1.incarnation.congestion.cwnd)
  /-- Cubic: caps `ssthresh` by the threshold from `cubic_on_ece`. -/
  | cubic {c1 : congestion.Congestion} {cb : congestion.Cubic}
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (cubic_ok : congestion.cubic_on_ece self1.incarnation.congestion
        self1.incarnation.cc.cubic flight = ok (c1, cb)) :
      HandleEceMinCwndCc self self1 flight
        (lesser self.incarnation.congestion.ssthresh c1.ssthresh)

/-- Congestion-control update on the above-MSS path. -/
inductive HandleEceAboveMssCc (self : conn.Conn B E) (flight : U64) :
    congestion.Congestion → conn.Cc → Prop
  /-- Reno: halves `cwnd` (floored at `mss`), caps `ssthresh` at
  `loss_threshold flight mss` and the new `cwnd`, and updates `round_end` to
  `SND.MAX`. -/
  | reno {half threshold : U64}
      (alg : self.settings.algorithm = congestion.Algorithm.Reno)
      (half_ok : self.incarnation.congestion.cwnd / 2#u64 = ok half)
      (thresh_ok : congestion.loss_threshold flight self.incarnation.congestion.mss = ok threshold) :
      HandleEceAboveMssCc self flight
        { self.incarnation.congestion with
          cwnd := greater half self.incarnation.congestion.mss,
          ssthresh := lesser (lesser self.incarnation.congestion.ssthresh threshold)
            (greater half self.incarnation.congestion.mss),
          round_end := self.incarnation.send.max }
        self.incarnation.cc
  /-- Cubic: runs `cubic_on_ece`, caps `cwnd` and `ssthresh` to at most their
  prior values, and updates `cc.cubic`. -/
  | cubic {c1 : congestion.Congestion} {cb : congestion.Cubic}
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (cubic_ok : congestion.cubic_on_ece self.incarnation.congestion
        self.incarnation.cc.cubic flight = ok (c1, cb)) :
      HandleEceAboveMssCc self flight
        { c1 with
          cwnd := lesser self.incarnation.congestion.cwnd c1.cwnd,
          ssthresh := lesser self.incarnation.congestion.ssthresh c1.ssthresh }
        { cubic := cb }

/-- What a run of `arrive.Conn.handle_ece` produces. -/
inductive HandleEceRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Guarded (`SND.UNA = ISS`, `SND.UNA < reduced_until`, or
  `dataEnd ≤ reduced_until`): leaves `self` unchanged. -/
  | guarded {dataEnd : U64}
      (data_end_ok : conn.Sending.data_end self.incarnation.send = ok dataEnd)
      (guarded :
        self.incarnation.send.una = self.incarnation.send.iss ∨
        self.incarnation.send.una < self.incarnation.ecn.reduced_until ∨
        dataEnd ≤ self.incarnation.ecn.reduced_until) :
      HandleEceRun self self
  /-- At most one MSS (`cwnd ≤ mss`): records ECN reduction and `timer_hold`,
  updates the retransmission timer, shrinks `ssthresh` and updates `round_end`
  without shrinking `cwnd`, and refreshes the cold mask. -/
  | minCwnd {dataEnd flight newSsthresh : U64} {self1 out : conn.Conn B E}
      (data_end_ok : conn.Sending.data_end self.incarnation.send = ok dataEnd)
      (not_iss : self.incarnation.send.una ≠ self.incarnation.send.iss)
      (past_reduced : self.incarnation.ecn.reduced_until ≤ self.incarnation.send.una)
      (more_data : self.incarnation.ecn.reduced_until < dataEnd)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max = ok flight)
      (cwnd_le_mss : self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss)
      (timer : HandleEceHoldTimer iR iM eR eM self dataEnd self1)
      (cc_step : HandleEceMinCwndCc self self1 flight newSsthresh)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (handleEceMinCwndPreRefresh self1 newSsthresh) = ok out) :
      HandleEceRun self out
  /-- Above one MSS (`mss < cwnd`): runs Reno or Cubic ECN congestion reduction,
  records ECN reduction without setting `timer_hold`, and refreshes the cold mask. -/
  | aboveMss {dataEnd flight : U64} {c : congestion.Congestion} {cc : conn.Cc} {out : conn.Conn B E}
      (data_end_ok : conn.Sending.data_end self.incarnation.send = ok dataEnd)
      (not_iss : self.incarnation.send.una ≠ self.incarnation.send.iss)
      (past_reduced : self.incarnation.ecn.reduced_until ≤ self.incarnation.send.una)
      (more_data : self.incarnation.ecn.reduced_until < dataEnd)
      (flight_ok : congestion.flight self.incarnation.send.una self.incarnation.send.max = ok flight)
      (mss_lt_cwnd : self.incarnation.congestion.mss < self.incarnation.congestion.cwnd)
      (cc_step : HandleEceAboveMssCc self flight c cc)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (handleEceAboveMssPreRefresh self dataEnd c cc) = ok out) :
      HandleEceRun self out

private theorem not_guarded_of_active {self : conn.Conn B E} {dataEnd : U64}
    (not_iss : self.incarnation.send.una ≠ self.incarnation.send.iss)
    (past_reduced : self.incarnation.ecn.reduced_until ≤ self.incarnation.send.una)
    (more_data : self.incarnation.ecn.reduced_until < dataEnd)
    (guarded :
      self.incarnation.send.una = self.incarnation.send.iss ∨
      self.incarnation.send.una < self.incarnation.ecn.reduced_until ∨
      dataEnd ≤ self.incarnation.ecn.reduced_until) : False := by
  rcases guarded with hiss | hlt | hle
  · exact not_iss hiss
  · exact Nat.not_lt_of_le past_reduced hlt
  · exact Nat.not_le_of_gt more_data hle

private theorem guard_flag_false {self : conn.Conn B E} {dataEnd : U64}
    (not_iss : self.incarnation.send.una ≠ self.incarnation.send.iss)
    (past_reduced : self.incarnation.ecn.reduced_until ≤ self.incarnation.send.una)
    (more_data : self.incarnation.ecn.reduced_until < dataEnd) :
    (((self.incarnation.send.una = self.incarnation.send.iss) ||
      (self.incarnation.send.una < self.incarnation.ecn.reduced_until)) ||
     (dataEnd <= self.incarnation.ecn.reduced_until)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  exact not_guarded_of_active not_iss past_reduced more_data h

private theorem not_rearm_of_keep {self : conn.Conn B E} {rearmAt : U64}
    (rearm_needed :
      (self.incarnation.timers.retransmit = seq.FAR ∧ self.incarnation.ecn.timer_hold = false) ∨
      self.incarnation.timers.retransmit < rearmAt)
    (no_rearm :
      (self.incarnation.timers.retransmit ≠ seq.FAR ∨ self.incarnation.ecn.timer_hold = true) ∧
      rearmAt ≤ self.incarnation.timers.retransmit) : False := by
  obtain ⟨hkeep, hle⟩ := no_rearm
  rcases rearm_needed with ⟨hfar, hhold⟩ | hlt
  · rcases hkeep with hne | htrue
    · exact hne hfar
    · rw [hhold] at htrue
      cases htrue
  · exact Nat.not_lt_of_le hle hlt

/-- The retransmission rearm test on the at-most-one-MSS path as the
translation writes it. -/
private def rearmCondFlag (self : conn.Conn B E) (rearmAt : U64) : Bool :=
  ((self.incarnation.timers.retransmit = seq.FAR) && (¬ self.incarnation.ecn.timer_hold)) ||
    (rearmAt > self.incarnation.timers.retransmit)

private theorem rearmCondFlag_iff (self : conn.Conn B E) (rearmAt : U64) :
    rearmCondFlag self rearmAt = true ↔
      (self.incarnation.timers.retransmit = seq.FAR ∧ self.incarnation.ecn.timer_hold = false) ∨
        self.incarnation.timers.retransmit < rearmAt := by
  unfold rearmCondFlag
  rw [Bool.or_eq_true, Bool.and_eq_true]
  simp only [decide_eq_true_eq, gt_iff_lt]
  cases self.incarnation.ecn.timer_hold <;> simp

private theorem rearmCondFlag_false_iff (self : conn.Conn B E) (rearmAt : U64) :
    rearmCondFlag self rearmAt = false ↔
      (self.incarnation.timers.retransmit ≠ seq.FAR ∨ self.incarnation.ecn.timer_hold = true) ∧
        rearmAt ≤ self.incarnation.timers.retransmit := by
  rw [Bool.eq_false_iff, ne_eq, rearmCondFlag_iff]
  constructor
  · intro h
    rw [not_or, not_and] at h
    obtain ⟨hleft, hright⟩ := h
    refine ⟨?_, Nat.le_of_not_lt hright⟩
    cases hhold : self.incarnation.ecn.timer_hold
    · exact Or.inl (fun hfar => hleft hfar hhold)
    · exact Or.inr rfl
  · intro ⟨h1, h2⟩ hrearm
    exact not_rearm_of_keep hrearm ⟨h1, h2⟩

/-- Every run of `HandleEceHoldTimer` yields the same connection. -/
theorem HandleEceHoldTimer.det {self : conn.Conn B E} {dataEnd : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : HandleEceHoldTimer iR iM eR eM self dataEnd r1)
    (h2 : HandleEceHoldTimer iR iM eR eM self dataEnd r2) : r1 = r2 := by
  match h1 with
  | .rearm (rearm_needed := hr1) (set_ok := hs1) =>
    match h2 with
    | .rearm (set_ok := hs2) .. => exact ok_inj (hs1.symm.trans hs2)
    | .keep (no_rearm := hk2) => exact absurd hr1 (fun hr => not_rearm_of_keep hr hk2)
  | .keep (no_rearm := hk1) =>
    match h2 with
    | .rearm (rearm_needed := hr2) .. => exact absurd hr2 (fun hr => not_rearm_of_keep hr hk1)
    | .keep .. => rfl

/-- Every run of `HandleEceMinCwndCc` yields the same `ssthresh`. -/
theorem HandleEceMinCwndCc.det {self self1 : conn.Conn B E} {flight s1 s2 : U64}
    (h1 : HandleEceMinCwndCc self self1 flight s1)
    (h2 : HandleEceMinCwndCc self self1 flight s2) : s1 = s2 := by
  match h1 with
  | .reno (alg := ha1) (thresh_ok := ht1) =>
    match h2 with
    | .reno (thresh_ok := ht2) .. =>
      cases ok_inj (ht1.symm.trans ht2)
      rfl
    | .cubic (alg := ha2) .. => cases ha1.symm.trans ha2
  | .cubic (alg := ha1) (cubic_ok := hc1) =>
    match h2 with
    | .reno (alg := ha2) .. => cases ha1.symm.trans ha2
    | .cubic (cubic_ok := hc2) .. =>
      obtain ⟨rfl, rfl⟩ := ok_pair_inj (hc1.symm.trans hc2)
      rfl

/-- Every run of `HandleEceAboveMssCc` yields the same congestion and CC state. -/
theorem HandleEceAboveMssCc.det {self : conn.Conn B E} {flight : U64}
    {c1 c2 : congestion.Congestion} {cc1 cc2 : conn.Cc}
    (h1 : HandleEceAboveMssCc self flight c1 cc1)
    (h2 : HandleEceAboveMssCc self flight c2 cc2) : c1 = c2 ∧ cc1 = cc2 := by
  match h1 with
  | .reno (alg := ha1) (half_ok := hh1) (thresh_ok := ht1) =>
    match h2 with
    | .reno (half_ok := hh2) (thresh_ok := ht2) .. =>
      cases ok_inj (hh1.symm.trans hh2)
      cases ok_inj (ht1.symm.trans ht2)
      exact ⟨rfl, rfl⟩
    | .cubic (alg := ha2) .. => cases ha1.symm.trans ha2
  | .cubic (alg := ha1) (cubic_ok := hc1) =>
    match h2 with
    | .reno (alg := ha2) .. => cases ha1.symm.trans ha2
    | .cubic (cubic_ok := hc2) .. =>
      obtain ⟨rfl, rfl⟩ := ok_pair_inj (hc1.symm.trans hc2)
      exact ⟨rfl, rfl⟩

/-- Every run of `arrive.Conn.handle_ece` produces the same connection. -/
theorem HandleEceRun.det {self r1 r2 : conn.Conn B E}
    (h1 : HandleEceRun iR iM eR eM self r1)
    (h2 : HandleEceRun iR iM eR eM self r2) : r1 = r2 := by
  match h1 with
  | .guarded (data_end_ok := hd1) (guarded := hg1) =>
    match h2 with
    | .guarded .. => rfl
    | .minCwnd (data_end_ok := hd2) (not_iss := hni2)
        (past_reduced := hpr2) (more_data := hmd2) .. =>
      cases ok_inj (hd1.symm.trans hd2)
      exact absurd hg1 (not_guarded_of_active hni2 hpr2 hmd2)
    | .aboveMss (data_end_ok := hd2) (not_iss := hni2)
        (past_reduced := hpr2) (more_data := hmd2) .. =>
      cases ok_inj (hd1.symm.trans hd2)
      exact absurd hg1 (not_guarded_of_active hni2 hpr2 hmd2)
  | .minCwnd (data_end_ok := hd1) (not_iss := hni1) (past_reduced := hpr1)
      (more_data := hmd1) (flight_ok := hf1) (cwnd_le_mss := hle1)
      (timer := ht1) (cc_step := hcc1) (refresh_ok := hr1) =>
    match h2 with
    | .guarded (data_end_ok := hd2) (guarded := hg2) =>
      cases ok_inj (hd1.symm.trans hd2)
      exact absurd hg2 (not_guarded_of_active hni1 hpr1 hmd1)
    | .minCwnd (data_end_ok := hd2) (flight_ok := hf2)
        (timer := ht2) (cc_step := hcc2) (refresh_ok := hr2) .. =>
      cases ok_inj (hd1.symm.trans hd2)
      cases ok_inj (hf1.symm.trans hf2)
      cases HandleEceHoldTimer.det iR iM eR eM ht1 ht2
      cases HandleEceMinCwndCc.det hcc1 hcc2
      exact ok_inj (hr1.symm.trans hr2)
    | .aboveMss (mss_lt_cwnd := hlt2) .. =>
      exact absurd hlt2 (Nat.not_lt_of_le hle1)
  | .aboveMss (data_end_ok := hd1) (not_iss := hni1) (past_reduced := hpr1)
      (more_data := hmd1) (flight_ok := hf1) (mss_lt_cwnd := hlt1)
      (cc_step := hcc1) (refresh_ok := hr1) =>
    match h2 with
    | .guarded (data_end_ok := hd2) (guarded := hg2) =>
      cases ok_inj (hd1.symm.trans hd2)
      exact absurd hg2 (not_guarded_of_active hni1 hpr1 hmd1)
    | .minCwnd (cwnd_le_mss := hle2) .. =>
      exact absurd hlt1 (Nat.not_lt_of_le hle2)
    | .aboveMss (data_end_ok := hd2) (flight_ok := hf2)
        (cc_step := hcc2) (refresh_ok := hr2) .. =>
      cases ok_inj (hd1.symm.trans hd2)
      cases ok_inj (hf1.symm.trans hf2)
      obtain ⟨rfl, rfl⟩ := HandleEceAboveMssCc.det hcc1 hcc2
      exact ok_inj (hr1.symm.trans hr2)

theorem handle_ece_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM self = ok out) :
    HandleEceRun iR iM eR eM self out := by
  unfold arrive.Conn.handle_ece at h
  obtain ⟨dataEnd, hdata, h⟩ := bind_ok_inv h
  by_cases hguard :
      (((self.incarnation.send.una = self.incarnation.send.iss) ||
        (self.incarnation.send.una < self.incarnation.ecn.reduced_until)) ||
       (dataEnd <= self.incarnation.ecn.reduced_until)) = true
  · simp only [hguard, ↓reduceIte] at h
    cases ok_inj h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
    rcases hguard with (hiss | hlt) | hle
    · exact .guarded hdata (Or.inl hiss)
    · exact .guarded hdata (Or.inr (Or.inl hlt))
    · exact .guarded hdata (Or.inr (Or.inr hle))
  · simp only [hguard] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    obtain ⟨⟨hnotIss, hnotLt⟩, hnotLe⟩ := hguard
    have hpast : self.incarnation.ecn.reduced_until ≤ self.incarnation.send.una :=
      Nat.le_of_not_lt hnotLt
    have hmore : self.incarnation.ecn.reduced_until < dataEnd :=
      Nat.lt_of_not_le hnotLe
    obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
    by_cases hcwnd : self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss
    · simp only [hcwnd, ↓reduceIte] at h
      obtain ⟨rto, hrto, h⟩ := bind_ok_inv h
      rw [rto_ms_eq] at hrto
      cases ok_inj hrto
      simp only [lift, bind_ok] at h
      obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
      change
        (if rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self)) then
          conn.Conn.set_retransmit iR iM eR eM (handleEceHold self dataEnd)
            (core.num.U64.saturating_add self.now (rtoMs self))
        else ok (handleEceHold self dataEnd)) = ok self1 at hself1
      have htimer : HandleEceHoldTimer iR iM eR eM self dataEnd self1 := by
        by_cases hrearm :
            rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self)) = true
        · simp only [hrearm, ↓reduceIte] at hself1
          exact .rearm ((rearmCondFlag_iff _ _).mp hrearm) hself1
        · have hfalse :
              rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self)) = false :=
            Bool.eq_false_iff.mpr hrearm
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hself1
          cases ok_inj hself1
          exact .keep ((rearmCondFlag_false_iff _ _).mp hfalse)
      obtain ⟨i1, c, hcc, h⟩ := bind_pair_ok_inv h
      cases halg : self.settings.algorithm
      · simp only [halg] at hcc
        obtain ⟨threshold, hthresh, hcc⟩ := bind_ok_inv hcc
        simp only [min64_eq, bind_ok] at hcc
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
        exact .minCwnd hdata hnotIss hpast hmore hflight hcwnd htimer (.reno halg hthresh) h
      · simp only [halg] at hcc
        obtain ⟨⟨c1, cb⟩, hcub, hcc⟩ := bind_ok_inv hcc
        simp only [min64_eq, bind_ok, uncurry_apply_pair] at hcc
        obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
        exact .minCwnd hdata hnotIss hpast hmore hflight hcwnd htimer (.cubic halg hcub) h
    · simp only [hcwnd, ↓reduceIte] at h
      have hgt : self.incarnation.congestion.mss < self.incarnation.congestion.cwnd :=
        Nat.lt_of_not_le hcwnd
      obtain ⟨⟨i, i1, i2, i3, r, i4, i5, r1, c⟩, hcc, h⟩ := bind_ok_inv h
      cases halg : self.settings.algorithm
      · simp only [halg] at hcc
        obtain ⟨half, hhalf, hcc⟩ := bind_ok_inv hcc
        simp only [max64_eq, bind_ok] at hcc
        obtain ⟨threshold, hthresh, hcc⟩ := bind_ok_inv hcc
        simp only [min64_eq, bind_ok] at hcc
        have htup := ok_inj hcc
        simp only [Prod.mk.injEq] at htup
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htup
        exact .aboveMss hdata hnotIss hpast hmore hflight hgt (.reno halg hhalf hthresh) h
      · simp only [halg] at hcc
        obtain ⟨⟨c1, cb⟩, hcub, hcc⟩ := bind_ok_inv hcc
        simp only [min64_eq, bind_ok, uncurry_apply_pair] at hcc
        have htup := ok_inj hcc
        simp only [Prod.mk.injEq] at htup
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htup
        exact .aboveMss hdata hnotIss hpast hmore hflight hgt (.cubic halg hcub) h

theorem handle_ece_of_run {self out : conn.Conn B E}
    (run : HandleEceRun iR iM eR eM self out) :
    arrive.Conn.handle_ece iR iM eR eM self = ok out := by
  unfold arrive.Conn.handle_ece
  cases run with
  | @guarded dataEnd data_end_ok guarded =>
    have hguard :
        (((self.incarnation.send.una = self.incarnation.send.iss) ||
          (self.incarnation.send.una < self.incarnation.ecn.reduced_until)) ||
         (dataEnd <= self.incarnation.ecn.reduced_until)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases guarded with hiss | hlt | hle
      · exact Or.inl (Or.inl hiss)
      · exact Or.inl (Or.inr hlt)
      · exact Or.inr hle
    simp only [data_end_ok, bind_ok, hguard, ↓reduceIte]
  | @minCwnd dataEnd flight newSsthresh self1 out
      data_end_ok not_iss past_reduced more_data flight_ok cwnd_le_mss
      timer cc_step refresh_ok =>
    have hguard := guard_flag_false not_iss past_reduced more_data
    have hhold :
        { self with
          incarnation :=
            { self.incarnation with
              ecn :=
                { self.incarnation.ecn with
                  cwr_owed := true,
                  reduced_until := dataEnd,
                  timer_hold := true } } } = handleEceHold self dataEnd := rfl
    have hrto :
        conn.Conn.rto_ms iR iM eR eM (handleEceHold self dataEnd) = ok (rtoMs self) :=
      rto_ms_eq iR iM eR eM (handleEceHold self dataEnd)
    have htimer :
        (if ((self.incarnation.timers.retransmit = seq.FAR) &&
              (¬ self.incarnation.ecn.timer_hold)) ||
            (core.num.U64.saturating_add self.now (rtoMs self) >
              self.incarnation.timers.retransmit)
         then conn.Conn.set_retransmit iR iM eR eM (handleEceHold self dataEnd)
           (core.num.U64.saturating_add self.now (rtoMs self))
         else ok (handleEceHold self dataEnd)) = ok self1 := by
      change
        (if rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self))
         then conn.Conn.set_retransmit iR iM eR eM (handleEceHold self dataEnd)
           (core.num.U64.saturating_add self.now (rtoMs self))
         else ok (handleEceHold self dataEnd)) = ok self1
      cases timer with
      | rearm rearm_needed set_ok =>
        have hrearm :
            rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self)) = true :=
          (rearmCondFlag_iff self (core.num.U64.saturating_add self.now (rtoMs self))).mpr
            rearm_needed
        simp only [hrearm, ↓reduceIte]
        exact set_ok
      | keep no_rearm =>
        have hrearm :
            rearmCondFlag self (core.num.U64.saturating_add self.now (rtoMs self)) = false :=
          (rearmCondFlag_false_iff self (core.num.U64.saturating_add self.now (rtoMs self))).mpr
            no_rearm
        simp only [hrearm, Bool.false_eq_true, ↓reduceIte]
    simp only [data_end_ok, bind_ok, hguard, Bool.false_eq_true, ↓reduceIte, flight_ok,
      cwnd_le_mss]
    rw [hhold, hrto, bind_ok]
    simp only [lift, bind_ok]
    rw [htimer, bind_ok]
    cases cc_step with
    | reno alg thresh_ok =>
      simp only [alg, thresh_ok, min64_eq, bind_ok, uncurry_apply_pair]
      exact refresh_ok
    | cubic alg cubic_ok =>
      simp only [alg, cubic_ok, min64_eq, bind_ok, uncurry_apply_pair]
      exact refresh_ok
  | @aboveMss dataEnd flight c cc out
      data_end_ok not_iss past_reduced more_data flight_ok mss_lt_cwnd
      cc_step refresh_ok =>
    have hguard := guard_flag_false not_iss past_reduced more_data
    have hnotLe : ¬ (self.incarnation.congestion.cwnd ≤ self.incarnation.congestion.mss) :=
      Nat.not_le_of_gt mss_lt_cwnd
    simp only [data_end_ok, bind_ok, hguard, Bool.false_eq_true, ↓reduceIte, flight_ok, hnotLe]
    cases cc_step with
    | reno alg half_ok thresh_ok =>
      simp only [alg, half_ok, max64_eq, thresh_ok, min64_eq, bind_ok, uncurry_apply_pair]
      exact refresh_ok
    | cubic alg cubic_ok =>
      simp only [alg, cubic_ok, min64_eq, bind_ok, uncurry_apply_pair]
      exact refresh_ok

/-- The effect lemma of `Conn::handle_ece`. -/
theorem handle_ece_effect (self out : conn.Conn B E) :
    arrive.Conn.handle_ece iR iM eR eM self = ok out ↔
      HandleEceRun iR iM eR eM self out :=
  ⟨handle_ece_to_run iR iM eR eM, handle_ece_of_run iR iM eR eM⟩

/-- When `SND.UNA = ISS`, `SND.UNA < reduced_until`, or `dataEnd ≤ reduced_until`,
`arrive.Conn.handle_ece` leaves `self` unchanged. -/
theorem handle_ece_guarded_eq {self : conn.Conn B E} {dataEnd : U64}
    (data_end_ok : conn.Sending.data_end self.incarnation.send = ok dataEnd)
    (guarded :
      self.incarnation.send.una = self.incarnation.send.iss ∨
      self.incarnation.send.una < self.incarnation.ecn.reduced_until ∨
      dataEnd ≤ self.incarnation.ecn.reduced_until) :
    arrive.Conn.handle_ece iR iM eR eM self = ok self :=
  handle_ece_of_run iR iM eR eM (.guarded data_end_ok guarded)

end TcpEffect
