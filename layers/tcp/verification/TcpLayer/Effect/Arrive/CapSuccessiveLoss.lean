import FictionetLayerTcp.Groups.arrive_Conn_cap_successive_loss
import Library

/-! # `Conn::cap_successive_loss`, the one place proofs read it

`Conn::cap_successive_loss self una prev_cwnd prev_ssthresh` caps `ssthresh`
and `cwnd` when a new loss falls inside the previous loss window
(`prev_loss_end ≠ 0` and `prev_loss_start ≤ una < prev_loss_end`):

- `outside`: outside the previous loss window (or no active window) -> `self`.
- `reno`: inside the window under Reno -> `threshold = max64 (sub0 prev_ssthresh 1) (2 * mss)`,
  `cwnd = max64 (prev_cwnd / 2) mss`, then `ssthresh` and `cwnd` are capped.
- `cubic_above`: inside the window under CUBIC with `prev_cwnd > mss` -> `cwnd = prev_cwnd - 1`,
  then `ssthresh` and `cwnd` are capped.
- `cubic_within`: inside the window under CUBIC with `prev_cwnd ≤ mss` -> `cwnd = prev_cwnd`,
  then `ssthresh` and `cwnd` are capped.

`cap_successive_loss_effect` states a run as `CapSuccessiveLossRun`. This is
the only file that unfolds `arrive.Conn.cap_successive_loss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with `congestion.cwnd` and `congestion.ssthresh` updated. -/
def cappedCongestion (self : conn.Conn B E) (new_cwnd new_ssthresh : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      congestion := { self.incarnation.congestion with
        cwnd := new_cwnd, ssthresh := new_ssthresh } } }

/-- What a run of `arrive.Conn.cap_successive_loss` answers. -/
inductive CapSuccessiveLossRun (self : conn.Conn B E) (una prev_cwnd prev_ssthresh : U64) :
    conn.Conn B E → Prop
  /-- Outside the previous loss window (or no active window): nothing changes. -/
  | outside
      (out_of_window :
        self.incarnation.send_cold.prev_loss_end = 0#u64 ∨
        una < self.incarnation.send_cold.prev_loss_start ∨
        self.incarnation.send_cold.prev_loss_end ≤ una) :
      CapSuccessiveLossRun self una prev_cwnd prev_ssthresh self
  /-- Inside the previous loss window under Reno: caps `ssthresh` and `cwnd`. -/
  | reno {sub floor threshold half cwnd new_ssthresh new_cwnd : U64}
      (live : self.incarnation.send_cold.prev_loss_end ≠ 0#u64)
      (after_start : self.incarnation.send_cold.prev_loss_start ≤ una)
      (before_end : una < self.incarnation.send_cold.prev_loss_end)
      (alg : self.settings.algorithm = congestion.Algorithm.Reno)
      (sub_ok : seq.sub0 prev_ssthresh 1#u64 = ok sub)
      (mul_ok : 2#u64 * self.incarnation.congestion.mss = ok floor)
      (thresh_ok : seq.max64 sub floor = ok threshold)
      (div_ok : prev_cwnd / 2#u64 = ok half)
      (cwnd_ok : seq.max64 half self.incarnation.congestion.mss = ok cwnd)
      (ssthresh_ok : seq.min64 self.incarnation.congestion.ssthresh threshold = ok new_ssthresh)
      (min_cwnd_ok : seq.min64 new_ssthresh cwnd = ok new_cwnd) :
      CapSuccessiveLossRun self una prev_cwnd prev_ssthresh
        (cappedCongestion self new_cwnd new_ssthresh)
  /-- Inside the previous loss window under CUBIC with `prev_cwnd > mss`:
  uses `prev_cwnd - 1` when capping `cwnd`. -/
  | cubic_above {sub floor threshold cwnd new_ssthresh new_cwnd : U64}
      (live : self.incarnation.send_cold.prev_loss_end ≠ 0#u64)
      (after_start : self.incarnation.send_cold.prev_loss_start ≤ una)
      (before_end : una < self.incarnation.send_cold.prev_loss_end)
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (above_mss : self.incarnation.congestion.mss < prev_cwnd)
      (sub_ok : seq.sub0 prev_ssthresh 1#u64 = ok sub)
      (mul_ok : 2#u64 * self.incarnation.congestion.mss = ok floor)
      (thresh_ok : seq.max64 sub floor = ok threshold)
      (sub_cwnd_ok : prev_cwnd - 1#u64 = ok cwnd)
      (ssthresh_ok : seq.min64 self.incarnation.congestion.ssthresh threshold = ok new_ssthresh)
      (min_cwnd_ok : seq.min64 new_ssthresh cwnd = ok new_cwnd) :
      CapSuccessiveLossRun self una prev_cwnd prev_ssthresh
        (cappedCongestion self new_cwnd new_ssthresh)
  /-- Inside the previous loss window under CUBIC with `prev_cwnd ≤ mss`:
  uses `prev_cwnd` when capping `cwnd`. -/
  | cubic_within {sub floor threshold new_ssthresh new_cwnd : U64}
      (live : self.incarnation.send_cold.prev_loss_end ≠ 0#u64)
      (after_start : self.incarnation.send_cold.prev_loss_start ≤ una)
      (before_end : una < self.incarnation.send_cold.prev_loss_end)
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (within_mss : prev_cwnd ≤ self.incarnation.congestion.mss)
      (sub_ok : seq.sub0 prev_ssthresh 1#u64 = ok sub)
      (mul_ok : 2#u64 * self.incarnation.congestion.mss = ok floor)
      (thresh_ok : seq.max64 sub floor = ok threshold)
      (ssthresh_ok : seq.min64 self.incarnation.congestion.ssthresh threshold = ok new_ssthresh)
      (min_cwnd_ok : seq.min64 new_ssthresh prev_cwnd = ok new_cwnd) :
      CapSuccessiveLossRun self una prev_cwnd prev_ssthresh
        (cappedCongestion self new_cwnd new_ssthresh)

private theorem not_outside_of_inside {self : conn.Conn B E} {una : U64}
    (live : self.incarnation.send_cold.prev_loss_end ≠ 0#u64)
    (after_start : self.incarnation.send_cold.prev_loss_start ≤ una)
    (before_end : una < self.incarnation.send_cold.prev_loss_end)
    (out_of_window :
      self.incarnation.send_cold.prev_loss_end = 0#u64 ∨
      una < self.incarnation.send_cold.prev_loss_start ∨
      self.incarnation.send_cold.prev_loss_end ≤ una) : False := by
  rcases out_of_window with h0 | hlt | hge
  · exact live h0
  · exact Nat.not_lt_of_le after_start hlt
  · exact Nat.not_le_of_gt before_end hge

private theorem outside_flag_false {self : conn.Conn B E} {una : U64}
    (live : self.incarnation.send_cold.prev_loss_end ≠ 0#u64)
    (after_start : self.incarnation.send_cold.prev_loss_start ≤ una)
    (before_end : una < self.incarnation.send_cold.prev_loss_end) :
    (((self.incarnation.send_cold.prev_loss_end = 0#u64) ||
      (una < self.incarnation.send_cold.prev_loss_start)) ||
     (una >= self.incarnation.send_cold.prev_loss_end)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h0 | hlt) | hge
  · exact not_outside_of_inside live after_start before_end (Or.inl h0)
  · exact not_outside_of_inside live after_start before_end (Or.inr (Or.inl hlt))
  · exact not_outside_of_inside live after_start before_end (Or.inr (Or.inr hge))

/-- Every run of `arrive.Conn.cap_successive_loss` produces the same row. -/
theorem CapSuccessiveLossRun.det {self r1 r2 : conn.Conn B E}
    {una prev_cwnd prev_ssthresh : U64}
    (h1 : CapSuccessiveLossRun self una prev_cwnd prev_ssthresh r1)
    (h2 : CapSuccessiveLossRun self una prev_cwnd prev_ssthresh r2) :
    r1 = r2 := by
  match h1 with
  | .outside (out_of_window := ho1) =>
    match h2 with
    | .outside .. => rfl
    | .reno (live := hl2) (after_start := has2) (before_end := hbe2) .. =>
      exact absurd ho1 (not_outside_of_inside hl2 has2 hbe2)
    | .cubic_above (live := hl2) (after_start := has2) (before_end := hbe2) .. =>
      exact absurd ho1 (not_outside_of_inside hl2 has2 hbe2)
    | .cubic_within (live := hl2) (after_start := has2) (before_end := hbe2) .. =>
      exact absurd ho1 (not_outside_of_inside hl2 has2 hbe2)
  | .reno (live := hl1) (after_start := has1) (before_end := hbe1) (alg := ha1)
      (sub_ok := hs1) (mul_ok := hm1) (thresh_ok := ht1) (div_ok := hd1)
      (cwnd_ok := hc1) (ssthresh_ok := hss1) (min_cwnd_ok := hmc1) =>
    match h2 with
    | .outside (out_of_window := ho2) =>
      exact absurd ho2 (not_outside_of_inside hl1 has1 hbe1)
    | .reno (sub_ok := hs2) (mul_ok := hm2) (thresh_ok := ht2) (div_ok := hd2)
        (cwnd_ok := hc2) (ssthresh_ok := hss2) (min_cwnd_ok := hmc2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hm1.symm.trans hm2)
      cases Library.ok_inj (ht1.symm.trans ht2)
      cases Library.ok_inj (hd1.symm.trans hd2)
      cases Library.ok_inj (hc1.symm.trans hc2)
      cases Library.ok_inj (hss1.symm.trans hss2)
      cases Library.ok_inj (hmc1.symm.trans hmc2)
      rfl
    | .cubic_above (alg := ha2) .. => cases ha1.symm.trans ha2
    | .cubic_within (alg := ha2) .. => cases ha1.symm.trans ha2
  | .cubic_above (live := hl1) (after_start := has1) (before_end := hbe1) (alg := ha1)
      (above_mss := hab1) (sub_ok := hs1) (mul_ok := hm1) (thresh_ok := ht1)
      (sub_cwnd_ok := hsc1) (ssthresh_ok := hss1) (min_cwnd_ok := hmc1) =>
    match h2 with
    | .outside (out_of_window := ho2) =>
      exact absurd ho2 (not_outside_of_inside hl1 has1 hbe1)
    | .reno (alg := ha2) .. => cases ha1.symm.trans ha2
    | .cubic_above (sub_ok := hs2) (mul_ok := hm2) (thresh_ok := ht2)
        (sub_cwnd_ok := hsc2) (ssthresh_ok := hss2) (min_cwnd_ok := hmc2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hm1.symm.trans hm2)
      cases Library.ok_inj (ht1.symm.trans ht2)
      cases Library.ok_inj (hsc1.symm.trans hsc2)
      cases Library.ok_inj (hss1.symm.trans hss2)
      cases Library.ok_inj (hmc1.symm.trans hmc2)
      rfl
    | .cubic_within (within_mss := hw2) .. => exact absurd hab1 (Nat.not_lt_of_le hw2)
  | .cubic_within (live := hl1) (after_start := has1) (before_end := hbe1) (alg := ha1)
      (within_mss := hw1) (sub_ok := hs1) (mul_ok := hm1) (thresh_ok := ht1)
      (ssthresh_ok := hss1) (min_cwnd_ok := hmc1) =>
    match h2 with
    | .outside (out_of_window := ho2) =>
      exact absurd ho2 (not_outside_of_inside hl1 has1 hbe1)
    | .reno (alg := ha2) .. => cases ha1.symm.trans ha2
    | .cubic_above (above_mss := hab2) .. => exact absurd hab2 (Nat.not_lt_of_le hw1)
    | .cubic_within (sub_ok := hs2) (mul_ok := hm2) (thresh_ok := ht2)
        (ssthresh_ok := hss2) (min_cwnd_ok := hmc2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (hm1.symm.trans hm2)
      cases Library.ok_inj (ht1.symm.trans ht2)
      cases Library.ok_inj (hss1.symm.trans hss2)
      cases Library.ok_inj (hmc1.symm.trans hmc2)
      rfl

/-- A run changes only `congestion.cwnd` and `congestion.ssthresh`. -/
theorem CapSuccessiveLossRun.frame {self out : conn.Conn B E}
    {una prev_cwnd prev_ssthresh : U64}
    (run : CapSuccessiveLossRun self una prev_cwnd prev_ssthresh out) :
    out = cappedCongestion self out.incarnation.congestion.cwnd
      out.incarnation.congestion.ssthresh := by
  cases run <;> rfl

/-- Reading a run of `arrive.Conn.cap_successive_loss`. -/
theorem cap_successive_loss_to_run {self out : conn.Conn B E}
    {una prev_cwnd prev_ssthresh : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM self una prev_cwnd prev_ssthresh = ok out) :
    CapSuccessiveLossRun self una prev_cwnd prev_ssthresh out := by
  unfold arrive.Conn.cap_successive_loss at h
  by_cases outside :
      (((self.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (una < self.incarnation.send_cold.prev_loss_start)) ||
       (una >= self.incarnation.send_cold.prev_loss_end)) = true
  · simp only [outside, ↓reduceIte] at h
    rw [← Library.ok_inj h]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at outside
    rcases outside with (empty | before) | after
    · exact .outside (Or.inl empty)
    · exact .outside (Or.inr (Or.inl before))
    · exact .outside (Or.inr (Or.inr after))
  · simp only [outside] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at outside
    obtain ⟨⟨live, notBefore⟩, notAfter⟩ := outside
    have after_start : self.incarnation.send_cold.prev_loss_start ≤ una :=
      Nat.le_of_not_lt notBefore
    have before_end : una < self.incarnation.send_cold.prev_loss_end :=
      Nat.lt_of_not_le notAfter
    obtain ⟨sub, hsub, h⟩ := Library.bind_ok_inv h
    obtain ⟨floor, hmul, h⟩ := Library.bind_ok_inv h
    obtain ⟨threshold, hthresh, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨alg, cwnd⟩, halgRun, h⟩ := Library.bind_ok_inv h
    obtain ⟨new_ssthresh, hssthresh, h⟩ := Library.bind_ok_inv h
    obtain ⟨new_cwnd, hminCwnd, h⟩ := Library.bind_ok_inv h
    have hout : out = { self with
        incarnation := { self.incarnation with
          congestion := { self.incarnation.congestion with
            cwnd := new_cwnd, ssthresh := new_ssthresh } },
        settings := { self.settings with algorithm := alg } } :=
      (Library.ok_inj h).symm
    cases halg : self.settings.algorithm <;> rw [halg] at halgRun
    · obtain ⟨half, hdiv, halgRun⟩ := Library.bind_ok_inv halgRun
      obtain ⟨cwnd1, hcwnd, halgRun⟩ := Library.bind_ok_inv halgRun
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj halgRun
      have hout' : out = cappedCongestion self new_cwnd new_ssthresh := by
        rw [hout]; unfold cappedCongestion; rw [← halg]
      rw [hout']
      exact .reno live after_start before_end halg hsub hmul hthresh hdiv hcwnd hssthresh hminCwnd
    · obtain ⟨cwnd1, hif, halgRun⟩ := Library.bind_ok_inv halgRun
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj halgRun
      have hout' : out = cappedCongestion self new_cwnd new_ssthresh := by
        rw [hout]; unfold cappedCongestion; rw [← halg]
      rw [hout']
      by_cases habove : prev_cwnd > self.incarnation.congestion.mss
      · simp only [habove, ↓reduceIte] at hif
        exact .cubic_above live after_start before_end halg habove hsub hmul hthresh hif
          hssthresh hminCwnd
      · simp only [habove, ↓reduceIte] at hif
        have hwithin : prev_cwnd ≤ self.incarnation.congestion.mss := Nat.le_of_not_lt habove
        rw [← Library.ok_inj hif] at hminCwnd
        exact .cubic_within live after_start before_end halg hwithin hsub hmul hthresh
          hssthresh hminCwnd

/-- Executing `arrive.Conn.cap_successive_loss` from a run. -/
theorem cap_successive_loss_of_run {self out : conn.Conn B E}
    {una prev_cwnd prev_ssthresh : U64}
    (run : CapSuccessiveLossRun self una prev_cwnd prev_ssthresh out) :
    arrive.Conn.cap_successive_loss iR iM eR eM self una prev_cwnd prev_ssthresh = ok out := by
  unfold arrive.Conn.cap_successive_loss
  match run with
  | .outside (out_of_window := ho) =>
    have hcond : (((self.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (una < self.incarnation.send_cold.prev_loss_start)) ||
        (una >= self.incarnation.send_cold.prev_loss_end)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases ho with h0 | hlt | hge
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr hlt)
      · exact Or.inr hge
    simp only [hcond, ↓reduceIte]
  | .reno (live := hlive) (after_start := has) (before_end := hbe) (alg := halg)
      (sub_ok := hsub) (mul_ok := hmul) (thresh_ok := hthresh) (div_ok := hdiv)
      (cwnd_ok := hcwnd) (ssthresh_ok := hssthresh) (min_cwnd_ok := hmin) =>
    have hcond := outside_flag_false hlive has hbe
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hsub, bind_ok, hmul, hthresh, halg,
      hdiv, hcwnd, uncurry_apply_pair, hssthresh, hmin]
    unfold cappedCongestion
    rw [← halg]
  | .cubic_above (live := hlive) (after_start := has) (before_end := hbe) (alg := halg)
      (above_mss := habove) (sub_ok := hsub) (mul_ok := hmul) (thresh_ok := hthresh)
      (sub_cwnd_ok := hsc) (ssthresh_ok := hssthresh) (min_cwnd_ok := hmin) =>
    have hcond := outside_flag_false hlive has hbe
    have habove' : prev_cwnd > self.incarnation.congestion.mss := habove
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hsub, bind_ok, hmul, hthresh, halg,
      habove', hsc, uncurry_apply_pair, hssthresh, hmin]
    unfold cappedCongestion
    rw [← halg]
  | .cubic_within (live := hlive) (after_start := has) (before_end := hbe) (alg := halg)
      (within_mss := hwithin) (sub_ok := hsub) (mul_ok := hmul) (thresh_ok := hthresh)
      (ssthresh_ok := hssthresh) (min_cwnd_ok := hmin) =>
    have hcond := outside_flag_false hlive has hbe
    have hnot : ¬ (prev_cwnd > self.incarnation.congestion.mss) := Nat.not_lt_of_le hwithin
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hsub, bind_ok, hmul, hthresh, halg,
      hnot, uncurry_apply_pair, hssthresh, hmin]
    unfold cappedCongestion
    rw [← halg]

/-- `arrive.Conn.cap_successive_loss` succeeds with `out` iff `CapSuccessiveLossRun` holds. -/
theorem cap_successive_loss_effect (self : conn.Conn B E) (una prev_cwnd prev_ssthresh : U64)
    (out : conn.Conn B E) :
    arrive.Conn.cap_successive_loss iR iM eR eM self una prev_cwnd prev_ssthresh = ok out ↔
      CapSuccessiveLossRun self una prev_cwnd prev_ssthresh out :=
  ⟨cap_successive_loss_to_run iR iM eR eM, cap_successive_loss_of_run iR iM eR eM⟩

/-- Outside the previous loss window, `arrive.Conn.cap_successive_loss` returns `self`. -/
theorem cap_successive_loss_outside_eq {self : conn.Conn B E}
    {una prev_cwnd prev_ssthresh : U64}
    (out_of_window :
      self.incarnation.send_cold.prev_loss_end = 0#u64 ∨
      una < self.incarnation.send_cold.prev_loss_start ∨
      self.incarnation.send_cold.prev_loss_end ≤ una) :
    arrive.Conn.cap_successive_loss iR iM eR eM self una prev_cwnd prev_ssthresh = ok self :=
  cap_successive_loss_of_run iR iM eR eM (.outside out_of_window)

end TcpEffect
