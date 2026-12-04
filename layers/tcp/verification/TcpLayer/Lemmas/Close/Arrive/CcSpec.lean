import TcpLayer.Lemmas.Close.Arrive.Ack.Spec
import TcpLayer.Lemmas.Cubic
/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for congestion control helpers

Total, named-projection Aeneas `*_spec` lemmas preserving `CongestionWf` for
every Reno and CUBIC congestion-control function called by `advance_una_inner`
and `duplicate`:
* `open_ack_total_spec`, `recovery_ack_total_spec`, `new_ack_total_spec`
* `cubic_k_ms_total_spec`, `cubic_update_est_total_spec`, `cubic_w_total_spec`,
  `cubic_target_total_spec`, `cubic_on_loss_total_spec`, `cubic_new_ack_total_spec`
* `duplicate_ack_total_spec`, `cubic_duplicate_ack_total_spec`
* `init_recovery_budget_total_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCcSpec

private theorem u64_lt_2p64 (x : U64) : x.val < 2 ^ 64 := x.hBounds

private theorem cast_u128_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hb : x.val < 2 ^ 64 := x.hBounds
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u128_max_eq : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem largest_window_spec : ∃ lw : U64, congestion.LARGEST_WINDOW = ok lw := by
  unfold congestion.LARGEST_WINDOW
  exact ⟨1073725440#u64, rfl⟩

private theorem largest_window_eq : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
  unfold congestion.LARGEST_WINDOW; rfl

private theorem seq_min64_total (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  seq_min64_spec a b

private theorem seq_max64_total (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val :=
  seq_max64_spec a b

/-! ## 1. Reno `open_ack`, `recovery_ack`, `new_ack` -/

theorem open_ack_total_spec (c : congestion.Congestion) (bytes una next : U64) :
    ∃ c', congestion.open_ack c bytes una next = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.None := by
  unfold congestion.open_ack
  by_cases hb0 : bytes = 0#u64
  · exact ⟨{ c with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
      by simp [hb0], rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hlt : c.cwnd < c.ssthresh
    · obtain ⟨i, hi, _⟩ := seq_min64_total bytes c.mss
      obtain ⟨v, hv, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
      exact ⟨{ c with
          cwnd := v,
          duplicate_acks := 0#u64,
          recovery := congestion.Recovery.None },
        by simp only [hb0, ↓reduceIte, hlt, hi, bind_ok, lift, largest_window_eq, hv],
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases hru : una < c.round_end
      · exact ⟨{ c with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
          by simp only [hb0, ↓reduceIte, hlt, hru], rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨i, hi, _⟩ := seq_min64_total bytes c.mss
        obtain ⟨v, hv, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
        exact ⟨{ c with
            cwnd := v,
            duplicate_acks := 0#u64,
            recovery := congestion.Recovery.None,
            round_end := next },
          by simp only [hb0, ↓reduceIte, hlt, hru, hi, bind_ok, lift, largest_window_eq, hv],
          rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_ack_total_spec (c : congestion.Congestion) (bytes ack : U64) :
    ∃ c', congestion.recovery_ack c bytes ack = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = 0#u64 ∧
      (c.recover.val < ack.val → c'.recovery = congestion.Recovery.None) ∧
      (ack.val ≤ c.recover.val → c'.recovery = c.recovery) := by
  unfold congestion.recovery_ack
  by_cases hgt : ack > c.recover
  · have hgtv : c.recover.val < ack.val := hgt
    exact ⟨{ c with cwnd := c.ssthresh, duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
      by simp [hgt], rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => by omega⟩
  · have hlev : ack.val ≤ c.recover.val := by have : ¬ (c.recover.val < ack.val) := hgt; omega
    cases hr : c.repair with
    | Sack =>
      obtain ⟨v, hv, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
      exact ⟨{ c with
          cwnd := v,
          duplicate_acks := 0#u64,
          repair := congestion.Repair.Sack },
        by simp only [hgt, ↓reduceIte, hr, bind_ok, lift, largest_window_eq, hv],
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl⟩
    | Partial =>
      set back := if bytes >= c.mss then c.mss else 0#u64
      have hback : (if bytes >= c.mss then ok c.mss else ok 0#u64) = ok back := by
        dsimp only [back]; split <;> rfl
      obtain ⟨i, hi, _⟩ := seq_sub0_spec c.cwnd bytes
      exact ⟨{ c with
          cwnd := core.num.U64.saturating_add i back,
          duplicate_acks := 0#u64,
          repair := congestion.Repair.Partial },
        by simp only [hgt, ↓reduceIte, hr, bind_ok, Bool.false_eq_true, hback, hi, lift],
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl⟩

theorem new_ack_total_spec (c : congestion.Congestion) (bytes una ack next : U64) :
    ∃ c', congestion.new_ack c bytes una ack next = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.duplicate_acks = 0#u64 := by
  unfold congestion.new_ack
  cases hrec : c.recovery with
  | Fast =>
    have he : { c with recovery := congestion.Recovery.Fast } = c := by rw [← hrec]
    obtain ⟨c', hc', h1, h2, h3, h4, _, h5, _, _⟩ := recovery_ack_total_spec c bytes ack
    exact ⟨c', by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, he, hc'], h1, h2, h3, h4, h5⟩
  | None | Timeout =>
    have he : { c with recovery := c.recovery } = c := rfl
    obtain ⟨c', hc', h1, h2, h3, h4, h5, _⟩ := open_ack_total_spec c bytes una next
    refine ⟨c', ?_, h1, h2, h3, h4, h5⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← hrec, he, hc']

/-! ## 2. CUBIC `cubic_k_ms`, `cubic_update_est`, `cubic_w`, `cubic_target`, `cubic_on_loss`, `cubic_new_ack` -/

theorem cubic_k_ms_total_spec (w_max cwnd_epoch mss : U64) :
    ∃ k : U64, congestion.cubic_k_ms w_max cwnd_epoch mss = ok k := by
  unfold congestion.cubic_k_ms
  by_cases h1 : w_max <= cwnd_epoch
  · exact ⟨0#u64, by simp [h1]⟩
  · by_cases h2 : mss = 0#u64
    · exact ⟨0#u64, by simp [h2]⟩
    · have hlt : cwnd_epoch.val < w_max.val := by
        have : ¬ (w_max.val ≤ cwnd_epoch.val) := h1; omega
      have hm_pos : 0 < mss.val := by
        have : mss.val ≠ 0 := fun hv => h2 (UScalar.eq_of_val_eq hv); omega
      obtain ⟨diff, hdiff, _⟩ := ok_of_spec (UScalar.sub_spec (x := w_max) (y := cwnd_epoch) (by omega))
      have hd_lt : (UScalar.cast .U128 diff).val < 2 ^ 64 := by rw [cast_u128_u64_val]; exact u64_lt_2p64 diff
      have h25 : (2500000000#u128).val = 2500000000 := rfl
      obtain ⟨i1, hi1, _⟩ := ok_of_spec
        (UScalar.mul_spec (x := 2500000000#u128) (y := UScalar.cast .U128 diff) (by rw [u128_max_eq, h25]; omega))
      have hm_nz : (UScalar.cast .U128 mss).val ≠ 0 := by rw [cast_u128_u64_val]; omega
      obtain ⟨arg, harg, _⟩ := UScalar.div_spec (x := i1) (y := UScalar.cast .U128 mss) hm_nz
      set capped := if arg > UScalar.cast .U128 core.num.U64.MAX then core.num.U64.MAX else UScalar.cast .U64 arg
      have hcap : (if arg > UScalar.cast .U128 core.num.U64.MAX then ok core.num.U64.MAX else ok (UScalar.cast .U64 arg)) =
          ok capped := by dsimp only [capped]; split <;> rfl
      obtain ⟨r, hr, _⟩ := TcpLayerCubic.icbrt_spec capped
      exact ⟨r, by simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        hdiff, bind_ok, lift, hi1, harg, hcap, hr]⟩

theorem cubic_update_est_total_spec (cb : congestion.Cubic) (cwnd mss acked : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ cb', congestion.cubic_update_est cb cwnd mss acked = ok cb' := by
  unfold congestion.cubic_update_est
  by_cases h0 : cwnd = 0#u64
  · exact ⟨cb, by simp [h0]⟩
  · have hcw_pos : 0 < cwnd.val := by
      have : cwnd.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq hv); omega
    set alpha_num : U128 := if cb.w_est < cb.cwnd_prior then 9#u128 else 17#u128
    have halpha : (if cb.w_est < cb.cwnd_prior then ok 9#u128 else ok 17#u128) = ok alpha_num := by
      dsimp only [alpha_num]; split <;> rfl
    have halpha_le : alpha_num.val ≤ 17 := by
      dsimp only [alpha_num]; split <;> decide
    have h17 : (17#u128).val = 17 := rfl
    have hcw_lt := u64_lt_2p64 cwnd
    have hack_lt := u64_lt_2p64 acked
    have her_lt := u64_lt_2p64 cb.est_rem
    obtain ⟨den, hden, hdenv⟩ := ok_of_spec
      (UScalar.mul_spec (x := 17#u128) (y := UScalar.cast .U128 cwnd) (by rw [u128_max_eq, cast_u128_u64_val, h17]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.mul_spec (x := alpha_num) (y := UScalar.cast .U128 acked) (by
        rw [u128_max_eq, cast_u128_u64_val]
        have : alpha_num.val * acked.val ≤ 17 * 2 ^ 64 := Nat.mul_le_mul halpha_le (by omega)
        omega))
    have hi3_le : i3.val ≤ 17 * 2 ^ 64 := by
      rw [hi3v, cast_u128_u64_val]; exact Nat.mul_le_mul halpha_le (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
      (UScalar.mul_spec (x := i3) (y := UScalar.cast .U128 mss) (by
        rw [u128_max_eq, cast_u128_u64_val]
        have : i3.val * mss.val ≤ (17 * 2 ^ 64) * 65535 := Nat.mul_le_mul hi3_le hmss
        omega))
    have hi5_le : i5.val ≤ (17 * 2 ^ 64) * 65535 := by
      rw [hi5v, cast_u128_u64_val]; exact Nat.mul_le_mul hi3_le hmss
    obtain ⟨num, hnum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U128 cb.est_rem) (y := i5) (by
        rw [u128_max_eq, cast_u128_u64_val]; omega))
    have hden_nz : den.val ≠ 0 := by rw [hdenv, cast_u128_u64_val, h17]; omega
    obtain ⟨i6, hi6, _⟩ := UScalar.div_spec (x := num) (y := den) hden_nz
    obtain ⟨lw, hlw⟩ := largest_window_spec
    obtain ⟨i9, hi9, _⟩ := seq_min64_total (core.num.U64.saturating_add cb.w_est (UScalar.cast .U64 i6)) lw
    obtain ⟨i10, hi10, _⟩ := ok_of_spec (UScalar.rem_spec (x := num) (y := den) hden_nz)
    exact ⟨_, by simp only [h0, ↓reduceIte, halpha, bind_ok, lift, hden, hi3, hi5, hnum, hi6, hlw, hi9, hi10]; rfl⟩

theorem cubic_w_total_spec (w_max k_ms mss t_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ w : U64, congestion.cubic_w w_max k_ms mss t_ms = ok w := by
  unfold congestion.cubic_w
  have hdelta : ∃ d : U64, (if t_ms >= k_ms then t_ms - k_ms else k_ms - t_ms) = ok d := by
    by_cases h : t_ms >= k_ms
    · have hv : k_ms.val ≤ t_ms.val := h
      obtain ⟨d, hd, _⟩ := ok_of_spec (UScalar.sub_spec (x := t_ms) (y := k_ms) hv)
      exact ⟨d, by simp [h, hd]⟩
    · have hv : t_ms.val ≤ k_ms.val := by have : ¬ (k_ms.val ≤ t_ms.val) := h; omega
      obtain ⟨d, hd, _⟩ := ok_of_spec (UScalar.sub_spec (x := k_ms) (y := t_ms) hv)
      exact ⟨d, by simp [h, hd]⟩
  obtain ⟨delta, hdelta⟩ := hdelta
  obtain ⟨i, hi, hiv⟩ := seq_min64_total delta congestion.CUBIC_DELTA_MAX_MS
  have hcmax : congestion.CUBIC_DELTA_MAX_MS.val = 2000000 := by unfold congestion.CUBIC_DELTA_MAX_MS; rfl
  have hi_le : i.val ≤ 2000000 := by omega
  have hd_le : (UScalar.cast .U128 i).val ≤ 2000000 := by rw [cast_u128_u64_val]; exact hi_le
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 i) (y := UScalar.cast .U128 i) (by
      rw [u128_max_eq]
      have : (UScalar.cast .U128 i).val * (UScalar.cast .U128 i).val ≤ 2000000 * 2000000 :=
        Nat.mul_le_mul hd_le hd_le
      omega))
  have hi1_le : i1.val ≤ 2000000 * 2000000 := by rw [hi1v]; exact Nat.mul_le_mul hd_le hd_le
  obtain ⟨d3, hd3, hd3v⟩ := ok_of_spec
    (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 i) (by
      rw [u128_max_eq]; have : i1.val * (UScalar.cast .U128 i).val ≤ (2000000 * 2000000) * 2000000 :=
        Nat.mul_le_mul hi1_le hd_le; omega))
  have hd3_le : d3.val ≤ 8000000000000000000 := by
    rw [hd3v]; have : i1.val * (UScalar.cast .U128 i).val ≤ (2000000 * 2000000) * 2000000 :=
      Nat.mul_le_mul hi1_le hd_le; omega
  have h4 : (4#u128).val = 4 := rfl
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 4#u128) (y := d3) (by rw [u128_max_eq, h4]; omega))
  have hi2_le : i2.val ≤ 32000000000000000000 := by rw [hi2v, h4]; omega
  obtain ⟨i4, hi4, _⟩ := ok_of_spec
    (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss) (by
      rw [u128_max_eq, cast_u128_u64_val]
      have : i2.val * mss.val ≤ 32000000000000000000 * 65535 := Nat.mul_le_mul hi2_le hmss
      omega))
  obtain ⟨bu, hbu, _⟩ := UScalar.div_spec (x := i4) (y := 10000000000#u128) (by decide)
  obtain ⟨lw, hlw⟩ := largest_window_spec
  set bytes := if bu > UScalar.cast .U128 lw then lw else UScalar.cast .U64 bu
  have hbytes : (if bu > UScalar.cast .U128 lw then ok lw else ok (UScalar.cast .U64 bu)) = ok bytes := by
    dsimp only [bytes]; split <;> rfl
  by_cases hlt : t_ms < k_ms
  · obtain ⟨res, hres, _⟩ := seq_sub0_spec w_max bytes
    exact ⟨res, by simp only [hdelta, bind_ok, hi, lift, hi1, hd3, hi2, hi4, hbu, hlw, hbytes, hlt, ↓reduceIte, hres]⟩
  · obtain ⟨res, hres, _⟩ := seq_min64_total (core.num.U64.saturating_add w_max bytes) lw
    exact ⟨res, by simp only [hdelta, bind_ok, hi, lift, hi1, hd3, hi2, hi4, hbu, hlw, hbytes, hlt, ↓reduceIte, hres]⟩

theorem cubic_target_total_spec (cwnd w_max k_ms mss t_ms rtt_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok t := by
  unfold congestion.cubic_target
  obtain ⟨wn, hwn⟩ := cubic_w_total_spec w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) hmss
  obtain ⟨i1, hi1, _⟩ := UScalar.div_spec (x := cwnd) (y := 2#u64) (by decide)
  obtain ⟨lw, hlw⟩ := largest_window_spec
  obtain ⟨up, hup, _⟩ := seq_min64_total (core.num.U64.saturating_add cwnd i1) lw
  refine ⟨if wn < cwnd then cwnd else if wn > up then up else wn, ?_⟩
  simp only [lift, bind_ok, hwn, hi1, hlw, hup]
  split <;> [rfl; (split <;> rfl)]

theorem cubic_on_loss_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_loss c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.recovery = c.recovery ∧
      c'.repair = c.repair ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = c.duplicate_acks ∧
      c'.ssthresh.val = max (flight.val * 7 / 10) (2 * c.mss.val) ∧ c'.cwnd = c'.ssthresh := by
  unfold congestion.cubic_on_loss congestion.cubic_ssthresh
  obtain ⟨wm, hwm⟩ := cubic_w_max_update_total_spec c.cwnd cb.w_max cb.fast_convergence
  have hfl_lt := u64_lt_2p64 flight
  have h7 : (7#u128).val = 7 := rfl
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by rw [u128_max_eq, cast_u128_u64_val, h7]; omega))
  obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec (x := i1) (y := 10#u128) (by decide)
  have h2v : (2#u64).val = 2 := rfl
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [u64_max_eq, h2v]; omega))
  obtain ⟨th, hth, hthv⟩ := seq_max64_total (UScalar.cast .U64 i2) i3
  have h10 : (10#u128).val = 10 := rfl
  have hi2val : i2.val = flight.val * 7 / 10 := by
    rw [hi2v, hi1v, cast_u128_u64_val, h7, h10]
  have hcast : (UScalar.cast .U64 i2).val = flight.val * 7 / 10 := by
    rw [UScalar.cast_val_eq, hi2val]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨{ c with cwnd := th, ssthresh := th },
    { cb with w_max := wm, cwnd_prior := c.cwnd, epoch_active := false, cwnd_cnt := 0#u64, est_rem := 0#u64 },
    by simp only [hwm, bind_ok, lift, hi1, hi2, hi3, hth],
    rfl, rfl, rfl, rfl, rfl, rfl, by show th.val = _; rw [hthv, hcast, hi3v, h2v], rfl⟩

theorem cubic_new_ack_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = 0#u64 := by
  unfold congestion.cubic_new_ack
  cases hrec : c.recovery with
  | Fast =>
    have he : { c with recovery := congestion.Recovery.Fast } = c := by rw [← hrec]
    obtain ⟨c', hc', h1, h2, h3, h4, h5, h6, _, _⟩ := recovery_ack_total_spec c acked ack
    exact ⟨c', { cb with epoch_active := false },
      by simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, he, hc'], h1, h2, h3, h4, h5, h6⟩
  | None | Timeout =>
    have he : { c with recovery := c.recovery } = c := rfl
    have hrest : ∀ c0 : congestion.Congestion, c0 = c →
        ∃ c' cb',
          (if acked = 0#u64 then ok ({ c0 with duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb)
           else if app_limited then ok ({ c0 with duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, { cb with epoch_active := false })
           else if c0.cwnd <= c0.ssthresh then do
             let i ← seq.min64 acked c0.mss
             let i1 ← lift (core.num.U64.saturating_add c0.cwnd i)
             let i2 ← congestion.LARGEST_WINDOW
             let i3 ← seq.min64 i1 i2
             ok ({ c0 with cwnd := i3, duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, { cb with epoch_active := false })
           else do
             let (i, i1, i2, i3, i4, b1, i5, i6) ←
               if cb.epoch_active then ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch, cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
               else do
                 let (i7, i8) ← if cb.w_max <= c0.cwnd then ok (c0.cwnd, 0#u64) else do let i9 ← congestion.cubic_k_ms cb.w_max c0.cwnd c0.mss; ok (cb.w_max, i9)
                 ok (i7, c0.cwnd, c0.cwnd, i8, now, true, 0#u64, 0#u64)
             let t_ms ← seq.sub0 now i4
             let cb_out ← congestion.cubic_update_est { cb with w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3, t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 } c0.cwnd c0.mss acked
             let w_now ← congestion.cubic_w cb_out.w_max cb_out.k_ms c0.mss t_ms
             if w_now < cb_out.w_est then do
               let i7 ← seq.max64 c0.cwnd cb_out.w_est
               ok ({ c0 with cwnd := i7, duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb_out)
             else do
               let target ← congestion.cubic_target c0.cwnd cb_out.w_max cb_out.k_ms c0.mss t_ms rtt_ms
               let delta ← seq.sub0 target c0.cwnd
               if (delta > 0#u64) && (c0.cwnd > 0#u64) then do
                 let i7 ← lift (UScalar.cast .U128 cb_out.cwnd_cnt)
                 let i8 ← lift (UScalar.cast .U128 delta)
                 let i9 ← lift (UScalar.cast .U128 c0.mss)
                 let i10 ← i8 * i9
                 let num ← i7 + i10
                 let den ← lift (UScalar.cast .U128 c0.cwnd)
                 let i11 ← num / den
                 let i12 ← lift (UScalar.cast .U64 i11)
                 let inc ← seq.min64 i12 c0.mss
                 let i13 ← lift (core.num.U64.saturating_add c0.cwnd inc)
                 let i14 ← congestion.LARGEST_WINDOW
                 let i15 ← seq.min64 i13 i14
                 let i16 ← num % den
                 let i17 ← lift (UScalar.cast .U64 i16)
                 ok ({ c0 with cwnd := i15, duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, { cb_out with cwnd_cnt := i17 })
               else ok ({ c0 with duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb_out)) = ok (c', cb') ∧
          c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
          c'.ssthresh = c.ssthresh ∧ c'.round_end = c.round_end ∧
          c'.duplicate_acks = 0#u64 := by
      intro c0 hc0
      rw [hc0]
      by_cases ha0 : acked = 0#u64
      · exact ⟨{ c with duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb,
          by simp [ha0], rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases happ : app_limited
        · exact ⟨{ c with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
            { cb with epoch_active := false }, by simp [ha0, happ], rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases hss : c.cwnd <= c.ssthresh
          · obtain ⟨i, hi, _⟩ := seq_min64_total acked c.mss
            obtain ⟨lw, hlw⟩ := largest_window_spec
            obtain ⟨i3, hi3, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd i) lw
            exact ⟨{ c with cwnd := i3, duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
              { cb with epoch_active := false },
              by simp only [ha0, happ, hss, Bool.false_eq_true, ↓reduceIte, hi, bind_ok, lift, hlw, hi3],
              rfl, rfl, rfl, rfl, rfl, rfl⟩
          · have hepoch : ∃ (i i1 i2 i3 i4 : U64) (b1 : Bool) (i5 i6 : U64),
                (if cb.epoch_active then ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch, cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
                 else do
                   let (i7, i8) ← if cb.w_max <= c.cwnd then ok (c.cwnd, 0#u64) else do let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss; ok (cb.w_max, i9)
                   ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) = ok (i, i1, i2, i3, i4, b1, i5, i6) := by
              by_cases hea : cb.epoch_active
              · exact ⟨cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch, cb.epoch_active, cb.cwnd_cnt, cb.est_rem,
                  by simp [hea]⟩
              · by_cases hwm : cb.w_max <= c.cwnd
                · exact ⟨c.cwnd, c.cwnd, c.cwnd, 0#u64, now, true, 0#u64, 0#u64, by simp [hea, hwm]⟩
                · obtain ⟨k, hk⟩ := cubic_k_ms_total_spec cb.w_max c.cwnd c.mss
                  exact ⟨cb.w_max, c.cwnd, c.cwnd, k, now, true, 0#u64, 0#u64, by simp [hea, hwm, hk]⟩
            obtain ⟨i, i1, i2, i3, i4, b1, i5, i6, hepoch⟩ := hepoch
            obtain ⟨tms, htms, _⟩ := seq_sub0_spec now i4
            obtain ⟨cb_out, hcb_out⟩ := cubic_update_est_total_spec
              { cb with
                w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3,
                t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 }
              c.cwnd c.mss acked hmss
            obtain ⟨wn, hwn⟩ := cubic_w_total_spec cb_out.w_max cb_out.k_ms c.mss tms hmss
            by_cases hlt_est : wn < cb_out.w_est
            · obtain ⟨i7, hi7, _⟩ := seq_max64_total c.cwnd cb_out.w_est
              exact ⟨{ c with cwnd := i7, duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb_out,
                by simp only [ha0, happ, hss, Bool.false_eq_true, ↓reduceIte,
                  hepoch, bind_ok, uncurry_apply_pair, htms, hcb_out, hwn, hlt_est, hi7],
                rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨target, htarget⟩ := cubic_target_total_spec c.cwnd cb_out.w_max cb_out.k_ms c.mss tms rtt_ms hmss
              obtain ⟨delta, hdelta, _⟩ := seq_sub0_spec target c.cwnd
              by_cases hpos : (delta > 0#u64) && (c.cwnd > 0#u64)
              · have hcw_pos : 0 < c.cwnd.val := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos; exact hpos.2
                have hd_lt := u64_lt_2p64 delta
                have hc_lt := u64_lt_2p64 cb_out.cwnd_cnt
                obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec
                  (UScalar.mul_spec (x := UScalar.cast .U128 delta) (y := UScalar.cast .U128 c.mss) (by
                    rw [u128_max_eq, cast_u128_u64_val, cast_u128_u64_val]
                    have : delta.val * c.mss.val ≤ (2 ^ 64) * 65535 := Nat.mul_le_mul (by omega) hmss
                    omega))
                have hi10_le : i10.val ≤ (2 ^ 64) * 65535 := by
                  rw [hi10v, cast_u128_u64_val, cast_u128_u64_val]; exact Nat.mul_le_mul (by omega) hmss
                obtain ⟨num, hnum, _⟩ := ok_of_spec
                  (UScalar.add_spec (x := UScalar.cast .U128 cb_out.cwnd_cnt) (y := i10) (by
                    rw [u128_max_eq, cast_u128_u64_val]; omega))
                have hden_nz : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by rw [cast_u128_u64_val]; omega
                obtain ⟨i11, hi11, _⟩ := UScalar.div_spec (x := num) (y := UScalar.cast .U128 c.cwnd) hden_nz
                obtain ⟨inc, hinc, _⟩ := seq_min64_total (UScalar.cast .U64 i11) c.mss
                obtain ⟨lw, hlw⟩ := largest_window_spec
                obtain ⟨i15, hi15, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd inc) lw
                obtain ⟨i16, hi16, _⟩ := ok_of_spec (UScalar.rem_spec (x := num) (y := UScalar.cast .U128 c.cwnd) hden_nz)
                exact ⟨{ c with cwnd := i15, duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
                  { cb_out with cwnd_cnt := UScalar.cast .U64 i16 },
                  by simp only [ha0, happ, hss, Bool.false_eq_true, ↓reduceIte,
                    hepoch, bind_ok, uncurry_apply_pair, htms, hcb_out, hwn, hlt_est, htarget, hdelta,
                    hpos, lift, hi10, hnum, hi11, hinc, hlw, hi15, hi16],
                  rfl, rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨{ c with duplicate_acks := 0#u64, recovery := congestion.Recovery.None }, cb_out,
                  by simp only [ha0, happ, hss, Bool.false_eq_true, ↓reduceIte,
                    hepoch, bind_ok, uncurry_apply_pair, htms, hcb_out, hwn, hlt_est, htarget, hdelta, hpos],
                  rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨c', cb', hok, h1, h2, h3, h4, h5, h6⟩ := hrest c rfl
    refine ⟨c', cb', ?_, h1, h2, h3, h4, h5, h6⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact hok

/-! ## 3. `duplicate_ack`, `cubic_duplicate_ack`, `init_recovery_budget` -/

/-- The exact guard under which `duplicate_ack` and `cubic_duplicate_ack`
answer `Resend.First` (RFC 5681 section 3.2, RFC 6582 section 3.2 step 2): the
row is not already in fast recovery, this duplicate is the third
(`duplicate_acks` was 2, so `duplicate_acks.saturating_add(1) == 3`), and
SND.UNA covers more than `recover` (`covers`: `sub0(una, 1) > recover`). -/
def DupFirstGuard (c : congestion.Congestion) (una : U64) : Prop :=
  c.recovery ≠ congestion.Recovery.Fast ∧ c.duplicate_acks.val = 2 ∧
    c.recover.val < una.val - 1

theorem sat_add_one_eq_three (x : U64) :
    core.num.U64.saturating_add x 1#u64 = 3#u64 ↔ x.val = 2 := by
  have h1 : (1#u64).val = 1 := rfl
  have h3 : (3#u64).val = 3 := rfl
  constructor
  · intro h
    have hv := UScalar.val_eq_of_eq h
    rw [core.num.U64.saturating_add_val_eq, u64_max_eq, h1, h3] at hv
    omega
  · intro h
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq, u64_max_eq, h1, h3]
    omega

private theorem duplicate_raise_floor {c : congestion.Congestion} {v : U64}
    (hv : seq.min64 (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64 = ok v) :
    min c.cwnd.val 1073725440 ≤ v.val := by
  have old : c.cwnd.val ≤ UScalar.max .U64 := by scalar_tac
  rw [TcpLayerCongestion.min64_val hv, core.num.U64.saturating_add_val_eq]
  change min c.cwnd.val 1073725440 ≤
    min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440
  omega

theorem duplicate_ack_total_spec (c : congestion.Congestion) (flight una next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' res, congestion.duplicate_ack c flight una next = ok (c', res) ∧
      c'.mss = c.mss ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      c'.repair = c.repair ∧
      (c'.recovery = congestion.Recovery.Fast → res = conn.Resend.First ∨ c.recovery = congestion.Recovery.Fast) ∧
      (c'.recovery = congestion.Recovery.Timeout → c.recovery = congestion.Recovery.Timeout) ∧
      (res = conn.Resend.First ↔ DupFirstGuard c una) ∧
      (res = conn.Resend.First →
        c'.recovery = congestion.Recovery.Fast ∧ c'.duplicate_acks.val = 3 ∧
        c'.recover.val = next.val - 1 ∧
        c'.ssthresh.val = max (flight.val / 2) (2 * c.mss.val) ∧
        c'.cwnd.val = min (2 ^ 64 - 1) (c'.ssthresh.val + 3 * c.mss.val)) ∧
      (res ≠ conn.Resend.First → c'.recover = c.recover ∧ c'.recovery = c.recovery) ∧
      (res ≠ conn.Resend.First → c'.ssthresh = c.ssthresh ∧
        min c.cwnd.val 1073725440 ≤ c'.cwnd.val) := by
  unfold congestion.duplicate_ack
  cases hrec : c.recovery with
  | Fast =>
    obtain ⟨v, hv, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨{ c with
        cwnd := v,
        duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64,
        recovery := congestion.Recovery.Fast }, conn.Resend.No,
      by simp only [lift, bind_ok, ↓reduceIte, largest_window_eq, hv], rfl, Or.inl rfl, rfl, fun _ => Or.inr rfl, (by intro h; cases h),
      ⟨(fun h => by cases h), fun h => absurd hrec h.1⟩, (fun h => by cases h),
      (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, duplicate_raise_floor hv⟩⟩
  | None | Timeout =>
    have hnf : c.recovery ≠ congestion.Recovery.Fast := by rw [hrec]; intro h; cases h
    simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64
    · simp only [h3, ↓reduceIte]
      unfold congestion.covers
      obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec una 1#u64
      have h1v : (1#u64).val = 1 := rfl
      rw [hs1, bind_ok]
      by_cases hcov : s1 > c.recover
      · obtain ⟨th, hth, hthv⟩ := loss_threshold_total_spec flight c.mss hmss
        have h3v : (3#u64).val = 3 := rfl
        obtain ⟨m3, hm3, hm3v⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [u64_max_eq, h3v]; omega))
        obtain ⟨n1, hn1, hn1v⟩ := seq_sub0_spec next 1#u64
        have hcv : c.recover.val < s1.val := hcov
        exact ⟨{ c with
            cwnd := core.num.U64.saturating_add th m3,
            ssthresh := th,
            duplicate_acks := 3#u64,
            recovery := congestion.Recovery.Fast,
            recover := n1 },
          conn.Resend.First,
          by simp only [hcov, decide_true, ↓reduceIte, hth, bind_ok, hm3, lift, hn1],
          rfl, Or.inr hn1v, rfl, fun _ => Or.inl rfl, (by intro h; cases h),
          ⟨fun _ => ⟨hnf, (sat_add_one_eq_three _).mp h3, by rw [← h1v, ← hs1v]; exact hcv⟩, fun _ => rfl⟩,
          (fun _ => ⟨rfl, rfl, by rw [h1v] at hn1v; exact hn1v, hthv,
            by show (core.num.U64.saturating_add th m3).val = _
               rw [core.num.U64.saturating_add_val_eq, u64_max_eq, hm3v, h3v]⟩),
          (fun h => (h rfl).elim), fun h => (h rfl).elim⟩
      · have hcv : ¬ c.recover.val < s1.val := hcov
        exact ⟨{ c with duplicate_acks := 3#u64, recovery := c.recovery }, conn.Resend.No,
          by rw [hrec]; simp [hcov], rfl, Or.inl rfl, rfl, (fun h => by rw [hrec] at h; cases h), by simp [hrec],
          ⟨(fun h => by cases h), fun h => absurd (show c.recover.val < s1.val by rw [hs1v, h1v]; exact h.2.2) hcv⟩,
          (fun h => by cases h), (fun _ => ⟨rfl, hrec⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩
    · exact ⟨{ c with
          duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64,
          recovery := c.recovery }, conn.Resend.No,
        by rw [hrec]; simp [h3], rfl, Or.inl rfl, rfl, (fun h => by rw [hrec] at h; cases h), by simp [hrec],
        ⟨(fun h => by cases h), fun h => absurd ((sat_add_one_eq_three _).mpr h.2.1) h3⟩,
        (fun h => by cases h), (fun _ => ⟨rfl, hrec⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩

theorem cubic_duplicate_ack_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb' res, congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', res) ∧
      c'.mss = c.mss ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      c'.repair = c.repair ∧
      (c'.recovery = congestion.Recovery.Fast → res = conn.Resend.First ∨ c.recovery = congestion.Recovery.Fast) ∧
      (c'.recovery = congestion.Recovery.Timeout → c.recovery = congestion.Recovery.Timeout) ∧
      (res = conn.Resend.First ↔ DupFirstGuard c una) ∧
      (res = conn.Resend.First →
        c'.recovery = congestion.Recovery.Fast ∧ c'.duplicate_acks.val = 3 ∧
        c'.recover.val = next.val - 1 ∧
        c'.ssthresh.val = max (flight.val * 7 / 10) (2 * c.mss.val) ∧
        c'.cwnd.val = min (min (2 ^ 64 - 1) (c'.ssthresh.val + 3 * c.mss.val)) 1073725440) ∧
      (res ≠ conn.Resend.First → c'.recover = c.recover ∧ c'.recovery = c.recovery) ∧
      (res ≠ conn.Resend.First → c'.ssthresh = c.ssthresh ∧
        min c.cwnd.val 1073725440 ≤ c'.cwnd.val) := by
  unfold congestion.cubic_duplicate_ack
  cases hrec : c.recovery with
  | Fast =>
    obtain ⟨i3, hi3, _⟩ := seq_min64_total (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨{ c with
        cwnd := i3,
        duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64,
        recovery := congestion.Recovery.Fast }, cb, conn.Resend.No,
      by simp only [lift, bind_ok, ↓reduceIte, largest_window_eq, hi3], rfl, Or.inl rfl, rfl, fun _ => Or.inr rfl, (by intro h; cases h),
      ⟨(fun h => by cases h), fun h => absurd hrec h.1⟩, (fun h => by cases h),
      (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, duplicate_raise_floor hi3⟩⟩
  | None | Timeout =>
    have hnf : c.recovery ≠ congestion.Recovery.Fast := by rw [hrec]; intro h; cases h
    simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64
    · simp only [h3, ↓reduceIte]
      unfold congestion.covers
      obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec una 1#u64
      have h1v : (1#u64).val = 1 := rfl
      rw [hs1, bind_ok]
      by_cases hcov : s1 > c.recover
      · obtain ⟨red, cb_out, hloss, hm_eq, hr_eq, _, hrep_eq, _, hdup_eq, hss_eq, _⟩ :=
          cubic_on_loss_total_spec { c with duplicate_acks := 3#u64, recovery := c.recovery } cb flight hmss
        have h3v : (3#u64).val = 3 := rfl
        obtain ⟨m3, hm3, hm3v⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [u64_max_eq, h3v]; omega))
        obtain ⟨i4, hi4, hi4v⟩ := seq_min64_total (core.num.U64.saturating_add red.ssthresh m3) 1073725440#u64
        obtain ⟨n1, hn1, hn1v⟩ := seq_sub0_spec next 1#u64
        have hcv : c.recover.val < s1.val := hcov
        rw [hrec] at hloss
        exact ⟨{ red with cwnd := i4, recovery := congestion.Recovery.Fast, recover := n1 },
          cb_out, conn.Resend.First,
          by simp only [hcov, decide_true, ↓reduceIte, h3, hloss, bind_ok, uncurry_apply_pair, hm3, lift,
              largest_window_eq, hi4, hn1],
          hm_eq, Or.inr hn1v, hrep_eq, fun _ => Or.inl rfl, (by intro h; cases h),
          ⟨fun _ => ⟨hnf, (sat_add_one_eq_three _).mp h3, by rw [← h1v, ← hs1v]; exact hcv⟩, fun _ => rfl⟩,
          (fun _ => ⟨rfl, by show red.duplicate_acks.val = 3; rw [hdup_eq]; rfl,
            by rw [h1v] at hn1v; exact hn1v, hss_eq,
            by show i4.val = _
               rw [hi4v, core.num.U64.saturating_add_val_eq, u64_max_eq, hm3v, h3v]; rfl⟩),
          (fun h => (h rfl).elim), fun h => (h rfl).elim⟩
      · have hcv : ¬ c.recover.val < s1.val := hcov
        exact ⟨{ c with duplicate_acks := 3#u64, recovery := c.recovery }, cb, conn.Resend.No,
          by rw [hrec]; simp [hcov], rfl, Or.inl rfl, rfl, (fun h => by rw [hrec] at h; cases h), by simp [hrec],
          ⟨(fun h => by cases h), fun h => absurd (show c.recover.val < s1.val by rw [hs1v, h1v]; exact h.2.2) hcv⟩,
          (fun h => by cases h), (fun _ => ⟨rfl, hrec⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩
    · exact ⟨{ c with
          duplicate_acks := core.num.U64.saturating_add c.duplicate_acks 1#u64,
          recovery := c.recovery }, cb, conn.Resend.No,
        by rw [hrec]; simp [h3], rfl, Or.inl rfl, rfl, (fun h => by rw [hrec] at h; cases h), by simp [hrec],
        ⟨(fun h => by cases h), fun h => absurd ((sat_add_one_eq_three _).mpr h.2.1) h3⟩,
        (fun h => by cases h), (fun _ => ⟨rfl, hrec⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩

theorem init_recovery_budget_total_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ (bud : U64), arrive.Conn.init_recovery_budget iR iM eR eM c flight una next =
      ok { c with incarnation.send_cold := { c.incarnation.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet } } := by
  unfold arrive.Conn.init_recovery_budget
  let fl : U64 := match c.incarnation.send.fin with
    | conn.Fin.Sent at' => if (at' >= una) && (at' < next) then 1#u64 else 0#u64
    | _ => 0#u64
  have hfl_le : fl.val ≤ 1 := by
    dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => dsimp; decide
    | Sent at' => by_cases h : (at' >= una) && (at' < next) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hsyn_le : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val ≤ 1 := by
    cases ((una = c.incarnation.send.iss) && (next > una)) <;> decide
  obtain ⟨i, hi, _⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))) (y := fl) (by
      rw [u64_max_eq]; omega))
  obtain ⟨df, hdf, _⟩ := seq_sub0_spec flight i
  have hest : ∃ est : U64,
      (if c.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← c.incarnation.send_cold.largest_flight_segment - 1#u64
         core.num.U64.saturating_add df i1 / c.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) = ok est := by
    by_cases hpos : c.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hpv : 0 < c.incarnation.send_cold.largest_flight_segment.val := hpos
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨i1, hi1, _⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.send_cold.largest_flight_segment) (y := 1#u64) (by rw [h1v]; omega))
      obtain ⟨q, hq, _⟩ := UScalar.div_spec (x := core.num.U64.saturating_add df i1) (y := c.incarnation.send_cold.largest_flight_segment) (by omega)
      exact ⟨q, by simp only [hpos, ↓reduceIte, hi1, bind_ok, lift, hq]⟩
    · exact ⟨0#u64, by simp [hpos]⟩
  obtain ⟨est, hest⟩ := hest
  obtain ⟨i1, hi1, _⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by decide)
  obtain ⟨bud, hbud, _⟩ := seq_max64_total i1 1#u64
  refine ⟨bud, ?_⟩
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fl))).trans ?_
  · dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => rfl
    | Sent at' =>
      by_cases h : (at' >= una) && (at' < next) <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]
  simp only [bind_ok, uncurry_apply_pair, lift, hi, hdf, hest, hi1, hbud]

/-- The SYN octet `init_recovery_budget` leaves out of the flight (`syn_len`: SND.UNA is
ISS with something outstanding). -/
def recoverySynLen {B E : Type} (c : conn.Conn B E) (una next : U64) : Nat :=
  if una.val = c.incarnation.send.iss.val ∧ una.val < next.val then 1 else 0

/-- The FIN octet `init_recovery_budget` leaves out of the flight (`fin_len`: a sent FIN
inside `[una, next)`). -/
def recoveryFinLen {B E : Type} (c : conn.Conn B E) (una next : U64) : Nat :=
  match c.incarnation.send.fin with
  | .Sent p => if una.val ≤ p.val ∧ p.val < next.val then 1 else 0
  | _ => 0

theorem recoverySynLen_congr {B E : Type} {c d : conn.Conn B E}
    (h : d.incarnation.send.iss = c.incarnation.send.iss) (una next : U64) :
    recoverySynLen d una next = recoverySynLen c una next := by
  unfold recoverySynLen; rw [h]

theorem recoveryFinLen_congr {B E : Type} {c d : conn.Conn B E}
    (h : d.incarnation.send.fin = c.incarnation.send.fin) (una next : U64) :
    recoveryFinLen d una next = recoveryFinLen c una next := by
  unfold recoveryFinLen; rw [h]

/-- **The episode budget's value** (`init_recovery_budget`, RFC 5681 section 4.3): above one
segment it is at most half the data flight (`flight` without the SYN and FIN octets) in
`largest_flight_segment` units, rounded up, and `largest_flight_segment` is positive. -/
theorem init_recovery_budget_value_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ (bud : U64), arrive.Conn.init_recovery_budget iR iM eR eM c flight una next =
      ok { c with
        incarnation.send_cold := { c.incarnation.send_cold with
          ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet } } ∧
      (1 < bud.val → 0 < c.incarnation.send_cold.largest_flight_segment.val ∧
        bud.val ≤ max (((flight.val - (recoverySynLen c una next + recoveryFinLen c una next) +
          c.incarnation.send_cold.largest_flight_segment.val - 1) /
            c.incarnation.send_cold.largest_flight_segment.val) / 2) 1) := by
  unfold arrive.Conn.init_recovery_budget
  let fl : U64 := match c.incarnation.send.fin with
    | conn.Fin.Sent at' => if (at' >= una) && (at' < next) then 1#u64 else 0#u64
    | _ => 0#u64
  have hfl_le : fl.val ≤ 1 := by
    dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => dsimp; decide
    | Sent at' => by_cases h : (at' >= una) && (at' < next) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hfl_val : fl.val = recoveryFinLen c una next := by
    dsimp only [fl, recoveryFinLen]
    cases c.incarnation.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at' =>
      show (if (at' >= una) && (at' < next) then 1#u64 else 0#u64).val =
        (if una.val ≤ at'.val ∧ at'.val < next.val then 1 else 0)
      by_cases h : ((at' >= una) && (at' < next)) = true
      · have hv : una.val ≤ at'.val ∧ at'.val < next.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1, h.2⟩
        rw [ite_eq_left h, ite_eq_left hv]
        rfl
      · have hv : ¬ (una.val ≤ at'.val ∧ at'.val < next.val) := by
          intro hv
          apply h
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hv.1, hv.2⟩
        rw [ite_eq_right h, ite_eq_right hv]
        rfl
  have hsyn_le : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val ≤ 1 := by
    cases ((una = c.incarnation.send.iss) && (next > una)) <;> decide
  have hsyn_val : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val =
      recoverySynLen c una next := by
    unfold recoverySynLen
    cases hb : ((una = c.incarnation.send.iss) && (next > una))
    · have hv : ¬ (una.val = c.incarnation.send.iss.val ∧ una.val < next.val) := by
        intro hv
        have hb' : ((una = c.incarnation.send.iss) && (next > una)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UScalar.eq_of_val_eq hv.1, hv.2⟩
        rw [hb] at hb'
        cases hb'
      rw [ite_eq_right hv]
      decide
    · have hv : una.val = c.incarnation.send.iss.val ∧ una.val < next.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨congrArg UScalar.val hb.1, hb.2⟩
      rw [ite_eq_left hv]
      decide
  obtain ⟨i, hi, hiv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))) (y := fl) (by
      rw [u64_max_eq]; omega))
  obtain ⟨df, hdf, hdfv⟩ := seq_sub0_spec flight i
  have hest : ∃ est : U64,
      (if c.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← c.incarnation.send_cold.largest_flight_segment - 1#u64
         core.num.U64.saturating_add df i1 / c.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) = ok est ∧
      (est.val = 0 ∨ (0 < c.incarnation.send_cold.largest_flight_segment.val ∧
        est.val ≤ (df.val + c.incarnation.send_cold.largest_flight_segment.val - 1) /
          c.incarnation.send_cold.largest_flight_segment.val)) := by
    by_cases hpos : c.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hpv : 0 < c.incarnation.send_cold.largest_flight_segment.val := hpos
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec
        (x := c.incarnation.send_cold.largest_flight_segment) (y := 1#u64) (by rw [h1v]; omega))
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := core.num.U64.saturating_add df i1)
        (y := c.incarnation.send_cold.largest_flight_segment) (by omega)
      refine ⟨q, by simp only [hpos, ↓reduceIte, hi1, bind_ok, lift, hq], Or.inr ⟨hpv, ?_⟩⟩
      rw [hqv]
      apply Nat.div_le_div_right
      rw [core.num.U64.saturating_add_val_eq]
      have hsub := hi1v.1
      rw [h1v] at hsub
      omega
    · exact ⟨0#u64, by simp [hpos], Or.inl rfl⟩
  obtain ⟨est, hest, hestv⟩ := hest
  obtain ⟨i1, hi1, hi1v⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by decide)
  obtain ⟨bud, hbud, hbudv⟩ := seq_max64_total i1 1#u64
  refine ⟨bud, ?_, ?_⟩
  · refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fl))).trans ?_
    · dsimp only [fl]
      cases c.incarnation.send.fin with
      | None | Queued => rfl
      | Sent at' =>
        by_cases h : (at' >= una) && (at' < next) <;>
          simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]
    simp only [bind_ok, uncurry_apply_pair, lift, hi, hdf, hest, hi1, hbud]
  · intro hgt
    have h2v : (2#u64).val = 2 := rfl
    have h1v : (1#u64).val = 1 := rfl
    have hb : bud.val = max (est.val / 2) 1 := by rw [hbudv, hi1v, h2v, h1v]
    rw [hb] at hgt
    rw [hb]
    rcases hestv with h0 | ⟨hpv, hle⟩
    · rw [h0] at hgt
      simp at hgt
    · refine ⟨hpv, ?_⟩
      have hdfv' : df.val = flight.val - (recoverySynLen c una next + recoveryFinLen c una next) := by
        rw [hdfv, hiv, hsyn_val, hfl_val]
      rw [hdfv'] at hle
      exact max_le_max (Nat.div_le_div_right hle) (Nat.le_refl 1)

#print axioms TcpLayerTopCloseArriveCcSpec.init_recovery_budget_value_spec
#print axioms TcpLayerTopCloseArriveCcSpec.new_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec

end TcpLayerTopCloseArriveCcSpec
