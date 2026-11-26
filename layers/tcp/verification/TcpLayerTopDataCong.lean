import TcpLayerTopDataFast
import TcpLayerNewReno
import TcpLayerCubic
import TcpLayerCongestion

/-! # Per-function `*_spec` lemmas for congestion control, ECN, `advance_una`, recovery, and duplicate ACKs

Total, named-projection per-function specifications preserving `CongestionWf`, `RingWf`,
`SackBoardInv`, `SackColdSync`, `(RttProofs.tcp _).Bounded`, `send` bounds, `COLD_DEFERRED`,
`ack_owed`, `reports.pending`, `timers` (`timers_wake_eq` and `rto_floor`), and RFC congruence for:
* `congestion.open_ack`, `congestion.recovery_ack`, `congestion.new_ack`,
  `congestion.covers`, `congestion.held`, `congestion.duplicate_ack`
* `congestion.cubic_w_max_update`, `congestion.cubic_on_loss`, `congestion.cubic_on_ece`,
  `congestion.cubic_k_ms`, `congestion.cubic_update_est`, `congestion.cubic_w`,
  `congestion.cubic_target`, `congestion.cubic_new_ack`, `congestion.cubic_duplicate_ack`
* `arrive.Conn.handle_ece`
* `arrive.Conn.recovery_acked`, `arrive.Conn.recovery_ack`, `arrive.Conn.duplicate`
* `arrive.Conn.advance_una_cubic`, `arrive.Conn.advance_una_cold`,
  `arrive.Conn.advance_una_inner`, `arrive.Conn.advance_una`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas and `TcpLayerNewReno` / `TcpLayerCubic` /
`TcpLayerCongestion` / `TcpLayerSackInv` / `RttProofs`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataFast

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCong

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

/-! ## Local arithmetic, `COLD_RX`, and `LARGEST_WINDOW` helpers -/

/-- `COLD_RX` synchronization for the SACK scoreboard: whenever `COLD_RX` is clear,
`sacked` is empty (guaranteed by `refresh_cold_mask` and `Runs.clear`). -/
def SackColdSync {B E : Type} (c : conn.Conn B E) : Prop :=
  (c.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize

private theorem u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  simp only [UScalar.max, UScalar.size, UScalarTy.numBits]

private theorem u128_cast_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hlt : x.val < 2 ^ 64 := x.bv.isLt
  have hsz : UScalarTy.U128.numBits = 128 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_cast_u128_val (x : U128) (hx : x.val ≤ U64.max) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hm : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hsz : UScalarTy.U64.numBits = 64 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

theorem largest_window_spec :
    ∃ w : U64, congestion.LARGEST_WINDOW = ok w ∧ w.val = 1073725440 := by
  unfold congestion.LARGEST_WINDOW
  obtain ⟨w, hw, hwv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (65535#u64) (14#i32) (UScalar.size .U64)
      (by decide) (by simp only [UScalarTy.numBits]; decide) rfl)
  refine ⟨w, hw, ?_⟩
  have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
  rw [hwv, hsz]
  decide

/-- After `conn.Conn.refresh_cold_mask`, bit `COLD_RX` reflects `sacked.len > 0`
(so `SackColdSync` always holds after `refresh_cold_mask`), while preserving
`COLD_DEFERRED`. -/
theorem refresh_cold_mask_sack_sync_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM c = ok c' ∧
      c' = { c with cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c
  have hcm := refresh_cold_mask_sound bR bM eR eM c c' hc'
  refine ⟨c', hc', hc'eq, hdef, fun hzero => ?_⟩
  by_cases h0 : c'.sacked.len.val = 0
  · exact UScalar.eq_of_val_eq h0
  · exfalso
    have hpos : 0 < c'.sacked.len.val := Nat.pos_of_ne_zero h0
    have hrx : coldRx c' = true := by
      unfold coldRx; simp [hpos]
    have hne := hcm.2 hrx
    have hval0 : (c'.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
      have := congrArg UScalar.val hzero
      have h0u8 : (0#u8).val = 0 := rfl
      simpa only [UScalar.val_and, h0u8] using this
    exact hne hval0

theorem sackBoardInv_of_empty {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (h0 : c.sacked.len = 0#usize) :
    SackBoardInv lwE c := by
  unfold SackBoardInv
  have h0v : c.sacked.len.val = 0 := congrArg UScalar.val h0
  refine ⟨by omega, ?_, ?_⟩
  · show TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lwE.view c.sacked.rows) c.sacked.len)
    rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx
    rw [h0] at hx; simp [TcpLayerSackInv.boardOf] at hx

/-! ## Reno / NewReno congestion functions (`open_ack`, `recovery_ack`, `new_ack`, `duplicate_ack`) -/

theorem congestion_open_ack_spec (c : congestion.Congestion) (bytes una next : U64) :
    ∃ c', congestion.open_ack c bytes una next = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .None ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c'.round_end = c.round_end ∨ c'.round_end = next) ∧
      c.cwnd.val ≤ c'.cwnd.val ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  unfold congestion.open_ack
  have hsat_ge : ∀ x y : U64, x.val ≤ (core.num.U64.saturating_add x y).val := by
    intro x y
    rw [core.num.U64.saturating_add_val_eq, u64_scalar_max_val]
    have hx : x.val < 2 ^ 64 := x.bv.isLt
    omega
  by_cases h0 : bytes = 0#u64
  · simp only [h0, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.le_refl _, fun _ h => h⟩
  · simp only [h0, ↓reduceIte]
    by_cases hss : c.cwnd < c.ssthresh
    · simp only [hss, ↓reduceIte]
      obtain ⟨i, hi, -⟩ := min64_spec bytes c.mss
      simp only [hi, lift, bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, hsat_ge c.cwnd i, fun _ h => h⟩
    · simp only [hss, ↓reduceIte]
      by_cases hrd : una < c.round_end
      · simp only [hrd, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.le_refl _, fun _ h => h⟩
      · simp only [hrd, ↓reduceIte]
        obtain ⟨i, hi, -⟩ := min64_spec bytes c.mss
        simp only [hi, lift, bind_ok]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, hsat_ge c.cwnd i, fun _ h => h⟩

theorem congestion_recovery_ack_spec (c : congestion.Congestion) (bytes ack : U64) :
    ∃ c', congestion.recovery_ack c bytes ack = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c.recover.val < ack.val → c'.recovery = .None ∧ c'.cwnd = c.ssthresh) ∧
      (ack.val ≤ c.recover.val → c'.recovery = c.recovery) ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  unfold congestion.recovery_ack
  by_cases hgt : ack > c.recover
  · have hgtv : c.recover.val < ack.val := hgt
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun _ h => h⟩
  · have hlev : ack.val ≤ c.recover.val := by have : ¬ c.recover.val < ack.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    cases hrep : c.repair with
    | Sack =>
      simp only [lift, bind_ok, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl,
        fun _ h => h⟩
    | Partial =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      set back := if bytes >= c.mss then c.mss else 0#u64
      have hback : (if bytes >= c.mss then ok c.mss else ok 0#u64) = ok back := by
        by_cases h : bytes >= c.mss <;> simp only [h, ↓reduceIte, back]
      obtain ⟨i, hi, -⟩ := ok_of_spec (sub0_spec c.cwnd bytes)
      simp only [hback, hi, lift, bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl,
        fun _ h => h⟩

theorem congestion_new_ack_spec (c : congestion.Congestion) (bytes una ack next : U64) :
    ∃ c', congestion.new_ack c bytes una ack next = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c.recovery ≠ .Fast ∨ c.recover.val < ack.val → c'.recovery = .None) ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  unfold congestion.new_ack
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ :=
      congestion_recovery_ack_spec { c with recovery := .Fast } bytes ack
    refine ⟨c', hc', hm, hs, hd, hrec, hrep, fun hor => ?_, fun cb h => hwf cb h⟩
    rcases hor with hne | hlt
    · exact absurd rfl hne
    · exact (hgt hlt).1
  | None =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrc, hrec, hrep, -, -, hwf⟩ :=
      congestion_open_ack_spec { c with recovery := .None } bytes una next
    exact ⟨c', hc', hm, hs, hd, hrec, hrep, fun _ => hrc, fun cb h => hwf cb h⟩
  | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrc, hrec, hrep, -, -, hwf⟩ :=
      congestion_open_ack_spec { c with recovery := .Timeout } bytes una next
    exact ⟨c', hc', hm, hs, hd, hrec, hrep, fun _ => hrc, fun cb h => hwf cb h⟩

theorem congestion_covers_spec (ack recover : U64) :
    ∃ b : Bool, congestion.covers ack recover = ok b ∧
      b = decide (recover.val < ack.val - 1) := by
  unfold congestion.covers
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (sub0_spec ack 1#u64)
  have h1 : (1#u64).val = 1 := rfl
  rw [hi, bind_ok]
  refine ⟨decide (i > recover), rfl, ?_⟩
  rw [decide_eq_decide]
  show recover.val < i.val ↔ recover.val < ack.val - 1
  rw [hiv, h1]

theorem congestion_duplicate_ack_spec (c : congestion.Congestion) (flight una next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' resend, congestion.duplicate_ack c flight una next = ok (c', resend) ∧
      c'.mss = c.mss ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      (seq.CYCLE.val < next.val → next.val ≤ seq.LIMIT.val →
        ∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  unfold congestion.duplicate_ack
  simp only [lift, bind_ok]
  set i := core.num.U64.saturating_add c.duplicate_acks 1#u64
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, ↓reduceIte, lift]
    exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : i = 3#u64
    · simp only [h3, ↓reduceIte]
      obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      rw [hcov, bind_ok]
      cases cov with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec flight c.mss hmss
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, hi1, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (sub0_spec next 1#u64)
        simp only [hthr, hi1, lift, hi3, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, Or.inr (by rw [hi3v, h1v]), fun hlo hhi _ hwf => ?_⟩
        refine ⟨hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i3.val; rw [hi3v, h1v]; omega
        · show i3.val < seq.LIMIT.val; rw [hi3v, h1v]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, .No, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩

/-! ## CUBIC congestion functions (`cubic_on_ece`, `cubic_new_ack`, `cubic_duplicate_ack`) -/

theorem congestion_cubic_w_max_update_spec (cwnd w_max : U64) (fc : Bool) :
    ∃ out : U64, congestion.cubic_w_max_update cwnd w_max fc = ok out := by
  unfold congestion.cubic_w_max_update
  by_cases h : (fc && decide (cwnd < w_max)) = true
  · simp only [h, ↓reduceIte, lift, bind_ok]
    have hc_lt : cwnd.val < 2 ^ 64 := cwnd.bv.isLt
    have hc128 : (UScalar.cast .U128 cwnd).val = cwnd.val := u128_cast_u64_val cwnd
    have h17 : (17#u128).val = 17 := rfl
    have h20 : (20#u128).val = 20 := rfl
    obtain ⟨i1, hi1, -⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .U128 cwnd) (y := 17#u128) (by rw [hc128, h17, u128_max_eq]; omega))
    obtain ⟨i2, hi2, -⟩ := UScalar.div_spec (x := i1) (y := 20#u128) (by omega)
    rw [hi1, bind_ok, hi2, bind_ok]
    exact ⟨_, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨cwnd, rfl⟩

theorem congestion_cubic_on_loss_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_loss c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = c.duplicate_acks ∧
      c'.recovery = c.recovery ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      cb'.epoch_active = false ∧
      (CongestionWf c cb → CongestionWf c' cb') := by
  unfold congestion.cubic_on_loss
  obtain ⟨w, hw⟩ := congestion_cubic_w_max_update_spec c.cwnd cb.w_max cb.fast_convergence
  obtain ⟨thr, hthr, -⟩ := congestion_cubic_ssthresh_spec flight c.mss hmss
  rw [hw, bind_ok, hthr, bind_ok]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

theorem congestion_cubic_on_ece_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_ece c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = c.duplicate_acks ∧
      c'.recovery = c.recovery ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      cb'.epoch_active = false ∧
      (CongestionWf c cb → CongestionWf c' cb') := by
  unfold congestion.cubic_on_ece
  obtain ⟨w, hw⟩ := congestion_cubic_w_max_update_spec c.cwnd cb.w_max cb.fast_convergence
  have hf_lt : flight.val < 2 ^ 64 := flight.bv.isLt
  have hf128 : (UScalar.cast .U128 flight).val = flight.val := u128_cast_u64_val flight
  have h7 : (7#u128).val = 7 := rfl
  have h10 : (10#u128).val = 10 := rfl
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i2, hi2, -⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by rw [hf128, h7, u128_max_eq]; omega))
  obtain ⟨i3, hi3, -⟩ := UScalar.div_spec (x := i2) (y := 10#u128) (by omega)
  set raw := UScalar.cast .U64 i3
  obtain ⟨i4, hi4, -⟩ := max64_spec raw c.mss
  obtain ⟨i5, hi5, -⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, u64_scalar_max_val]; omega))
  obtain ⟨i6, hi6, -⟩ := max64_spec raw i5
  dsimp only [raw] at hi4 hi6
  rw [hw, bind_ok, lift, bind_ok, hi2, bind_ok, hi3, bind_ok, lift, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

theorem congestion_cubic_k_ms_spec (w_max cwnd_epoch mss : U64) :
    ∃ k : U64, congestion.cubic_k_ms w_max cwnd_epoch mss = ok k := by
  unfold congestion.cubic_k_ms
  by_cases h : (decide (w_max <= cwnd_epoch) || decide (mss = 0#u64)) = true
  · simp only [h, ↓reduceIte]; exact ⟨0#u64, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    have hlt : cwnd_epoch.val < w_max.val := by have : ¬ w_max.val ≤ cwnd_epoch.val := h.1; omega
    have hm_pos : 0 < mss.val := by
      have h0v : (0#u64).val = 0 := rfl
      by_contra hc; apply h.2; apply UScalar.eq_of_val_eq; omega
    obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (UScalar.sub_spec (x := w_max) (y := cwnd_epoch) (by omega))
    have hi_lt : i.val < 2 ^ 64 := i.bv.isLt
    have hi128 : (UScalar.cast .U128 i).val = i.val := u128_cast_u64_val i
    have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
    have h25 : (2500000000#u128).val = 2500000000 := rfl
    obtain ⟨i1, hi1, -⟩ := ok_of_spec
      (UScalar.mul_spec (x := 2500000000#u128) (y := UScalar.cast .U128 i)
        (by rw [h25, hi128, u128_max_eq]; omega))
    obtain ⟨arg, harg, -⟩ := UScalar.div_spec (x := i1) (y := UScalar.cast .U128 mss) (by omega)
    set capped := if arg > UScalar.cast .U128 core.num.U64.MAX then core.num.U64.MAX else UScalar.cast .U64 arg
    have hcap : (if arg > UScalar.cast .U128 core.num.U64.MAX then ok core.num.U64.MAX
                 else ok (UScalar.cast .U64 arg)) = ok capped := by
      by_cases hc : arg > UScalar.cast .U128 core.num.U64.MAX <;> simp only [hc, ↓reduceIte, capped]
    obtain ⟨k, hk, -⟩ := TcpLayerCubic.icbrt_spec capped
    simp only [hi, lift, hi1, harg, hcap, hk, bind_ok]
    exact ⟨k, rfl⟩

theorem congestion_cubic_update_est_spec (cb : congestion.Cubic) (cwnd mss acked : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ cb', congestion.cubic_update_est cb cwnd mss acked = ok cb' := by
  unfold congestion.cubic_update_est
  by_cases h0 : cwnd = 0#u64
  · simp only [h0, ↓reduceIte]; exact ⟨cb, rfl⟩
  · simp only [h0, ↓reduceIte]
    have hcw_pos : 0 < cwnd.val := by
      have h0v : (0#u64).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    set alpha : U128 := if cb.w_est < cb.cwnd_prior then 9#u128 else 17#u128
    have halpha : (if cb.w_est < cb.cwnd_prior then ok 9#u128 else ok 17#u128) = ok alpha := by
      by_cases h : cb.w_est < cb.cwnd_prior <;> simp only [h, ↓reduceIte, alpha]
    have halpha_le : alpha.val ≤ 17 := by
      dsimp only [alpha]; split <;> decide
    have h17 : (17#u128).val = 17 := rfl
    have hcw_lt : cwnd.val < 2 ^ 64 := cwnd.bv.isLt
    have hack_lt : acked.val < 2 ^ 64 := acked.bv.isLt
    have hrem_lt : cb.est_rem.val < 2 ^ 64 := cb.est_rem.bv.isLt
    have hcw128 : (UScalar.cast .U128 cwnd).val = cwnd.val := u128_cast_u64_val cwnd
    have hack128 : (UScalar.cast .U128 acked).val = acked.val := u128_cast_u64_val acked
    have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
    have hrem128 : (UScalar.cast .U128 cb.est_rem).val = cb.est_rem.val := u128_cast_u64_val cb.est_rem
    obtain ⟨den, hden, hdenv⟩ := ok_of_spec
      (UScalar.mul_spec (x := 17#u128) (y := UScalar.cast .U128 cwnd)
        (by rw [h17, hcw128, u128_max_eq]; omega))
    have hack_le : acked.val ≤ 2 ^ 64 - 1 := by omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.mul_spec (x := alpha) (y := UScalar.cast .U128 acked)
        (by
          rw [hack128, u128_max_eq]
          exact Nat.le_trans (Nat.mul_le_mul halpha_le hack_le) (by decide)))
    have hi3_le : i3.val ≤ 17 * (2 ^ 64 - 1) := by
      rw [hi3v, hack128]; exact Nat.mul_le_mul halpha_le hack_le
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
      (UScalar.mul_spec (x := i3) (y := UScalar.cast .U128 mss)
        (by
          rw [hm128, u128_max_eq]
          exact Nat.le_trans (Nat.mul_le_mul hi3_le hmss) (by decide)))
    have hi5_le : i5.val ≤ 17 * (2 ^ 64 - 1) * 65535 := by
      rw [hi5v, hm128]; exact Nat.mul_le_mul hi3_le hmss
    obtain ⟨num, hnum, -⟩ := ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U128 cb.est_rem) (y := i5)
        (by rw [hrem128, u128_max_eq]; omega))
    have hden_pos : den.val ≠ 0 := by rw [hdenv, h17, hcw128]; omega
    obtain ⟨i6, hi6, -⟩ := UScalar.div_spec (x := num) (y := den) hden_pos
    obtain ⟨lw, hlw, -⟩ := largest_window_spec
    obtain ⟨i9, hi9, -⟩ := min64_spec (core.num.U64.saturating_add cb.w_est (UScalar.cast .U64 i6)) lw
    obtain ⟨i10, hi10, -⟩ := ok_of_spec (UScalar.rem_spec num hden_pos)
    simp only [halpha, lift, hden, hi3, hi5, hnum, hi6, hlw, hi9, hi10, bind_ok]
    exact ⟨_, rfl⟩

theorem congestion_cubic_w_spec (w_max k_ms mss t_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ w : U64, congestion.cubic_w w_max k_ms mss t_ms = ok w := by
  unfold congestion.cubic_w
  have hdelta : ∃ d : U64, (if t_ms >= k_ms then t_ms - k_ms else k_ms - t_ms) = ok d := by
    by_cases hge : t_ms >= k_ms
    · have hgev : k_ms.val ≤ t_ms.val := hge
      simp only [hge, ↓reduceIte]
      obtain ⟨d, hd, -, -⟩ := ok_of_spec (UScalar.sub_spec (x := t_ms) (y := k_ms) hgev)
      exact ⟨d, hd⟩
    · have hltv : t_ms.val < k_ms.val := by have : ¬ k_ms.val ≤ t_ms.val := hge; omega
      simp only [hge, ↓reduceIte]
      obtain ⟨d, hd, -, -⟩ := ok_of_spec (UScalar.sub_spec (x := k_ms) (y := t_ms) (by omega))
      exact ⟨d, hd⟩
  obtain ⟨delta, hdelta_eq⟩ := hdelta
  obtain ⟨i, hi, hiv⟩ := min64_spec delta congestion.CUBIC_DELTA_MAX_MS
  have hdmax : congestion.CUBIC_DELTA_MAX_MS.val = 2000000 := by unfold congestion.CUBIC_DELTA_MAX_MS; decide
  have hi_le : i.val ≤ 2000000 := by rw [hiv, hdmax]; exact Nat.min_le_right _ _
  have hd128 : (UScalar.cast .U128 i).val = i.val := u128_cast_u64_val i
  have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
  have h4 : (4#u128).val = 4 := rfl
  have h10b : (10000000000#u128).val = 10000000000 := rfl
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 i) (y := UScalar.cast .U128 i)
      (by rw [hd128, u128_max_eq]; have := Nat.mul_le_mul hi_le hi_le; omega))
  have hi1_le : i1.val ≤ 4000000000000 := by rw [hi1v, hd128]; have := Nat.mul_le_mul hi_le hi_le; omega
  obtain ⟨d3, hd3, hd3v⟩ := ok_of_spec
    (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 i)
      (by rw [hd128, u128_max_eq]; have := Nat.mul_le_mul hi1_le hi_le; omega))
  have hd3_le : d3.val ≤ 8000000000000000000 := by rw [hd3v, hd128]; have := Nat.mul_le_mul hi1_le hi_le; omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 4#u128) (y := d3) (by rw [h4, u128_max_eq]; omega))
  have hi2_le : i2.val ≤ 32000000000000000000 := by rw [hi2v, h4]; omega
  obtain ⟨i4, hi4, -⟩ := ok_of_spec
    (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss)
      (by rw [hm128, u128_max_eq]; have := Nat.mul_le_mul hi2_le hmss; omega))
  obtain ⟨bu, hbu, -⟩ := UScalar.div_spec (x := i4) (y := 10000000000#u128) (by omega)
  obtain ⟨lw, hlw, -⟩ := largest_window_spec
  set bytes := if bu > UScalar.cast .U128 lw then lw else UScalar.cast .U64 bu
  have hbytes : (if bu > UScalar.cast .U128 lw then ok lw else ok (UScalar.cast .U64 bu)) = ok bytes := by
    by_cases hc : bu > UScalar.cast .U128 lw <;> simp only [hc, ↓reduceIte, bytes]
  simp only [hdelta_eq, hi, lift, hi1, hd3, hi2, hi4, hbu, hlw, hbytes, bind_ok]
  by_cases hlt : t_ms < k_ms
  · simp only [hlt, ↓reduceIte]
    obtain ⟨r, hr, -⟩ := ok_of_spec (sub0_spec w_max bytes)
    exact ⟨r, hr⟩
  · simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨r, hr, -⟩ := min64_spec (core.num.U64.saturating_add w_max bytes) lw
    exact ⟨r, hr⟩

theorem congestion_cubic_target_spec (cwnd w_max k_ms mss t_ms rtt_ms : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok t := by
  unfold congestion.cubic_target
  simp only [lift, bind_ok]
  obtain ⟨wn, hwn⟩ := congestion_cubic_w_spec w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) hmss
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i1, hi1, -⟩ := UScalar.div_spec (x := cwnd) (y := 2#u64) (by omega)
  obtain ⟨lw, hlw, -⟩ := largest_window_spec
  obtain ⟨up, hup, -⟩ := min64_spec (core.num.U64.saturating_add cwnd i1) lw
  simp only [hwn, hi1, lift, hlw, hup, bind_ok]
  split
  · exact ⟨cwnd, rfl⟩
  · split
    · exact ⟨up, rfl⟩
    · exact ⟨wn, rfl⟩

theorem congestion_cubic_new_ack_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c.recovery ≠ .Fast ∨ c.recover.val < ack.val → c'.recovery = .None) ∧
      (CongestionWf c cb → CongestionWf c' cb') := by
  unfold congestion.cubic_new_ack
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ :=
      congestion_recovery_ack_spec { c with recovery := .Fast } acked ack
    rw [hc', bind_ok]
    refine ⟨c', _, rfl, hm, hs, hd, hrec, hrep, fun hor => ?_, fun h => hwf _ h⟩
    rcases hor with hne | hlt
    · exact absurd rfl hne
    · exact (hgt hlt).1
  | None | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : acked = 0#u64
    · simp only [h0, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
    · simp only [h0, ↓reduceIte]
      by_cases happ : app_limited = true
      · simp only [happ, ↓reduceIte]
        exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
      · simp only [happ, Bool.false_eq_true, ↓reduceIte]
        by_cases hss : c.cwnd <= c.ssthresh
        · simp only [hss, ↓reduceIte]
          obtain ⟨i, hi, -⟩ := min64_spec acked c.mss
          obtain ⟨lw, hlw, -⟩ := largest_window_spec
          obtain ⟨i3, hi3, -⟩ := min64_spec (core.num.U64.saturating_add c.cwnd i) lw
          simp only [hi, lift, hlw, hi3, bind_ok]
          exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
        · simp only [hss, ↓reduceIte]
          have hepoch : ∃ t : U64 × U64 × U64 × U64 × U64 × Bool × U64 × U64,
              (if cb.epoch_active then
                ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch,
                    cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
               else do
                let (i7, i8) ←
                  if cb.w_max <= c.cwnd then ok (c.cwnd, 0#u64)
                  else do let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss; ok (cb.w_max, i9)
                ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) = ok t := by
            by_cases ha : cb.epoch_active
            · simp only [ha, ↓reduceIte]; exact ⟨_, rfl⟩
            · simp only [ha, Bool.false_eq_true, ↓reduceIte]
              by_cases hw : cb.w_max <= c.cwnd
              · simp only [hw, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl⟩
              · simp only [hw, ↓reduceIte]
                obtain ⟨i9, hi9⟩ := congestion_cubic_k_ms_spec cb.w_max c.cwnd c.mss
                simp only [hi9, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl⟩
          obtain ⟨⟨i0, i1, i2, i3, i4, b1, i5, i6⟩, hepoch_eq⟩ := hepoch
          simp only [hepoch_eq, bind_ok, uncurry_apply_pair]
          obtain ⟨t_ms, ht_ms, -⟩ := ok_of_spec (sub0_spec now i4)
          let cb0 : congestion.Cubic :=
            { cb with w_max := i0, cwnd_epoch := i1, w_est := i2, k_ms := i3,
                      t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 }
          obtain ⟨cb_out, hcb_out⟩ := congestion_cubic_update_est_spec cb0 c.cwnd c.mss acked hmss
          obtain ⟨w_now, hw_now⟩ := congestion_cubic_w_spec cb_out.w_max cb_out.k_ms c.mss t_ms hmss
          rw [ht_ms, bind_ok, hcb_out, bind_ok, hw_now, bind_ok]
          by_cases hrf : w_now < cb_out.w_est
          · simp only [hrf, ↓reduceIte]
            obtain ⟨i7, hi7, -⟩ := max64_spec c.cwnd cb_out.w_est
            rw [hi7, bind_ok]
            exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
          · simp only [hrf, ↓reduceIte]
            obtain ⟨target, htarget⟩ :=
              congestion_cubic_target_spec c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms hmss
            obtain ⟨delta, hdelta, -⟩ := ok_of_spec (sub0_spec target c.cwnd)
            rw [htarget, bind_ok, hdelta, bind_ok]
            by_cases hinc : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = true
            · simp only [hinc, ↓reduceIte, lift, bind_ok]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hinc
              have hcw_pos : 0 < c.cwnd.val := by
                have h0v : (0#u64).val = 0 := rfl
                have hgt0 : (0#u64).val < c.cwnd.val := hinc.2; omega
              have hcnt_lt : cb_out.cwnd_cnt.val < 2 ^ 64 := cb_out.cwnd_cnt.bv.isLt
              have hdel_lt : delta.val < 2 ^ 64 := delta.bv.isLt
              have hcnt128 : (UScalar.cast .U128 cb_out.cwnd_cnt).val = cb_out.cwnd_cnt.val := u128_cast_u64_val _
              have hdel128 : (UScalar.cast .U128 delta).val = delta.val := u128_cast_u64_val _
              have hm128 : (UScalar.cast .U128 c.mss).val = c.mss.val := u128_cast_u64_val _
              have hcw128 : (UScalar.cast .U128 c.cwnd).val = c.cwnd.val := u128_cast_u64_val _
              have hdel_le : delta.val ≤ 2 ^ 64 - 1 := by omega
              obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec
                (UScalar.mul_spec (x := UScalar.cast .U128 delta) (y := UScalar.cast .U128 c.mss)
                  (by rw [hdel128, hm128, u128_max_eq]; exact Nat.le_trans (Nat.mul_le_mul hdel_le hmss) (by decide)))
              have hi10_le : i10.val ≤ (2 ^ 64 - 1) * 65535 := by
                rw [hi10v, hdel128, hm128]; exact Nat.mul_le_mul hdel_le hmss
              obtain ⟨num, hnum, -⟩ := ok_of_spec
                (UScalar.add_spec (x := UScalar.cast .U128 cb_out.cwnd_cnt) (y := i10)
                  (by rw [hcnt128, u128_max_eq]; omega))
              have hden_ne : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by rw [hcw128]; omega
              obtain ⟨i11, hi11, -⟩ := UScalar.div_spec (x := num) (y := UScalar.cast .U128 c.cwnd) hden_ne
              obtain ⟨inc, hinc_eq, -⟩ := min64_spec (UScalar.cast .U64 i11) c.mss
              obtain ⟨lw, hlw, -⟩ := largest_window_spec
              obtain ⟨i15, hi15, -⟩ := min64_spec (core.num.U64.saturating_add c.cwnd inc) lw
              obtain ⟨i16, hi16, -⟩ := ok_of_spec (UScalar.rem_spec num hden_ne)
              simp only [hi10, hnum, hi11, lift, hinc_eq, hlw, hi15, hi16, bind_ok]
              exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
            · simp only [hinc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩

theorem congestion_cubic_duplicate_ack_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb' resend, congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', resend) ∧
      c'.mss = c.mss ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      (seq.CYCLE.val < next.val → next.val ≤ seq.LIMIT.val →
        CongestionWf c cb → CongestionWf c' cb') := by
  unfold congestion.cubic_duplicate_ack
  simp only [lift, bind_ok]
  set i := core.num.U64.saturating_add c.duplicate_acks 1#u64
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, ↓reduceIte, lift]
    obtain ⟨lw, hlw, -⟩ := largest_window_spec
    obtain ⟨i3, hi3, -⟩ := min64_spec (core.num.U64.saturating_add c.cwnd c.mss) lw
    simp only [hlw, hi3, bind_ok]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : i = 3#u64
    · simp only [h3, ↓reduceIte]
      obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      rw [hcov, bind_ok]
      cases cov with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨red, cb_out, hloss, hm, -, -, -, hrep, hre, -, -⟩ :=
          congestion_cubic_on_loss_spec { c with duplicate_acks := 3#u64, recovery := c.recovery } cb flight hmss
        rw [hr] at hloss
        dsimp only at hloss hm hrep hre
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, hi1, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨lw, hlw, -⟩ := largest_window_spec
        obtain ⟨i4, hi4, -⟩ := min64_spec (core.num.U64.saturating_add red.ssthresh i1) lw
        obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (sub0_spec next 1#u64)
        rw [hloss, bind_ok, uncurry_apply_pair, hi1, bind_ok, hlw, bind_ok, hi4, bind_ok, hi5, bind_ok]
        refine ⟨_, cb_out, .First, rfl, hm, hrep, hre, Or.inr (by rw [hi5v, h1v]), fun hlo hhi hwf => ?_⟩
        refine ⟨by rw [hm]; exact hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i5.val; rw [hi5v, h1v]; omega
        · show i5.val < seq.LIMIT.val; rw [hi5v, h1v]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩

/-! ## `arrive.Conn.handle_ece` -/

theorem arrive_handle_ece_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hmss : c.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.handle_ece bR bM eR eM c = ok c' ∧
      c' = { c with
        congestion := c'.congestion
        ecn := c'.ecn
        cc := { c.cc with cubic := c'.cc.cubic }
        timers := c'.timers
        cold_mask := c'.cold_mask } ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      (c'.timers = c.timers ∨
        (c'.timers.retransmit.val = min (c.now.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
         c'.timers.wake.val =
           min c'.timers.retransmit.val
             (min c'.timers.ack.val
               (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))))) := by
  unfold arrive.Conn.handle_ece
  by_cases hskip : ((c.send.una < c.ecn.reduced_until) || (c.send.max <= c.ecn.reduced_until)) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨c, rfl, rfl, fun h => h, rfl, fun h => h, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.send.una c.send.max
    rw [hfl, bind_ok]
    by_cases hle : c.congestion.cwnd <= c.congestion.mss
    · simp only [hle, ↓reduceIte]
      set c0 : conn.Conn B E :=
        { c with ecn := { c.ecn with cwr_owed := true, reduced_until := c.send.max, timer_hold := true } }
      obtain ⟨rto_v, hrto, hrtov⟩ := conn_rto_ms_spec bR bM eR eM c0
      set at_ := core.num.U64.saturating_add c.now rto_v
      have hatv : at_.val = min (c.now.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val := by
        show (core.num.U64.saturating_add c.now rto_v).val = _
        rw [core.num.U64.saturating_add_val_eq, hrtov, u64_scalar_max_val]
        have hfar : seq.FAR.val = 2 ^ 64 - 1 := by unfold seq.FAR; decide
        dsimp only [c0]; rw [hfar]; omega
      have htm_step : ∃ c1,
          (if (c.timers.retransmit = seq.FAR) || (at_ > c.timers.retransmit) then
             conn.Conn.set_retransmit bR bM eR eM c0 at_
           else ok c0) = ok c1 ∧
          c1 = { c0 with timers := c1.timers } ∧
          c1.timers.ack = c.timers.ack ∧ c1.timers.time_wait = c.timers.time_wait ∧
          c1.timers.persist = c.timers.persist ∧ c1.timers.idle = c.timers.idle ∧
          (c1.timers = c.timers ∨
            (c1.timers.retransmit.val = min (c.now.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
             c1.timers.wake.val =
               min c1.timers.retransmit.val
                 (min c1.timers.ack.val
                   (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))))) := by
        by_cases hset : ((c.timers.retransmit = seq.FAR) || (at_ > c.timers.retransmit)) = true
        · simp only [hset, ↓reduceIte]
          obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c0 at_
          exact ⟨{ c0 with timers := t }, ht, rfl, hack, htw, hper, hidle,
            Or.inr ⟨by dsimp only; rw [hrt]; exact hatv,
              by dsimp only; rw [hrt, hack, htw, hper, hidle]; exact hwake⟩⟩
        · simp only [hset, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c0, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
      obtain ⟨c1, hc1, hc1eq, hack1, htw1, hper1, hidle1, htm1⟩ := htm_step
      have hc1_cg : c1.congestion = c.congestion := by rw [hc1eq]
      have hc1_cc : c1.cc = c.cc := by rw [hc1eq]
      have hfinish_le : ∀ (i1 : U64),
          ∃ c',
            conn.Conn.refresh_cold_mask bR bM eR eM
              { c1 with
                congestion := { c1.congestion with ssthresh := i1, round_end := c1.send.max },
                cc := c1.cc } = ok c' ∧
            c' = { c with
              congestion := c'.congestion, ecn := c'.ecn,
              cc := { c.cc with cubic := c'.cc.cubic },
              timers := c'.timers, cold_mask := c'.cold_mask } ∧
            (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
            (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (SackColdSync c → SackColdSync c') ∧
            c'.timers.ack = c.timers.ack ∧ c'.timers.time_wait = c.timers.time_wait ∧
            c'.timers.persist = c.timers.persist ∧ c'.timers.idle = c.timers.idle ∧
            (c'.timers = c.timers ∨
              (c'.timers.retransmit.val = min (c.now.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
               c'.timers.wake.val =
                 min c'.timers.retransmit.val
                   (min c'.timers.ack.val
                     (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))))) := by
        intro i1
        obtain ⟨c', hc', hc'eq, hdef, hsync⟩ :=
          refresh_cold_mask_sack_sync_spec bR bM eR eM
            { c1 with congestion := { c1.congestion with ssthresh := i1, round_end := c1.send.max }, cc := c1.cc }
        refine ⟨c', hc', ?_, fun h => ?_, by rw [hdef, hc1eq], fun _ => hsync,
          by rw [hc'eq]; exact hack1, by rw [hc'eq]; exact htw1,
          by rw [hc'eq]; exact hper1, by rw [hc'eq]; exact hidle1, by rw [hc'eq]; exact htm1⟩
        · rw [hc'eq]; dsimp only; rw [hc1eq]
        · rw [hc'eq]; dsimp only; rw [hc1_cg, hc1_cc]; exact h
      dsimp only [c0, at_] at hrto hc1
      rw [hrto, bind_ok, lift, bind_ok, hc1, bind_ok]
      cases halg : c.cc.algorithm with
      | Reno =>
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c1.congestion.mss (by rw [hc1_cg]; exact hmss)
        obtain ⟨i2, hi2, -⟩ := min64_spec c.congestion.ssthresh thr
        obtain ⟨i3, hi3, -⟩ := min64_spec i2 c1.congestion.cwnd
        rw [hthr, bind_ok, hi2, bind_ok, hi3, bind_ok, bind_ok, uncurry_apply_pair]
        simpa only [halg] using hfinish_le i3
      | Cubic =>
        obtain ⟨cg1, cb1, hce, -, -, -, -, -, -, -, -⟩ :=
          congestion_cubic_on_ece_spec c1.congestion c1.cc.cubic fl (by rw [hc1_cg]; exact hmss)
        obtain ⟨i2, hi2, -⟩ := min64_spec c.congestion.ssthresh cg1.ssthresh
        rw [hce, bind_ok, uncurry_apply_pair, hi2, bind_ok, bind_ok, uncurry_apply_pair]
        simpa only [halg] using hfinish_le i2
    · simp only [hle, ↓reduceIte]
      have hcont : ∀ (cg : congestion.Congestion) (cb' : congestion.Cubic),
          (CongestionWf c.congestion c.cc.cubic → CongestionWf cg cb') →
          ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM
              { c with congestion := cg,
                       ecn := { c.ecn with cwr_owed := true, reduced_until := c.send.max },
                       cc := { c.cc with cubic := cb' } } = ok c' ∧
            c' = { c with
              timers := c'.timers, congestion := c'.congestion, ecn := c'.ecn,
              cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
            (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
            (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (SackColdSync c → SackColdSync c') ∧
            c'.timers.ack = c.timers.ack ∧
            c'.timers.time_wait = c.timers.time_wait ∧
            c'.timers.persist = c.timers.persist ∧
            c'.timers.idle = c.timers.idle ∧
            (c'.timers = c.timers ∨
              (c'.timers.retransmit.val = min (c.now.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
               c'.timers.wake.val =
                 min c'.timers.retransmit.val
                   (min c'.timers.ack.val
                     (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))))) := by
        intro cg cb' hcc_wf
        set c1 : conn.Conn B E := { c with
          congestion := cg
          ecn := { c.ecn with cwr_owed := true, reduced_until := c.send.max }
          cc := { c.cc with cubic := cb' } }
        obtain ⟨c', hc', hc'eq, hdef, hsync⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
        refine ⟨c', hc', ?_, fun h => ?_, hdef, fun _ => hsync, ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · rw [hc'eq]
        · rw [hc'eq]; exact hcc_wf h
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
      cases halg : c.cc.algorithm with
      | Reno =>
        have h2 : (2#u64).val = 2 := rfl
        obtain ⟨i6, hi6, -⟩ := UScalar.div_spec (x := c.congestion.cwnd) (y := 2#u64) (by omega)
        obtain ⟨new_cwnd, hnc, -⟩ := max64_spec i6 c.congestion.mss
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c.congestion.mss hmss
        obtain ⟨i7, hi7, -⟩ := min64_spec c.congestion.ssthresh thr
        obtain ⟨i8, hi8, -⟩ := min64_spec i7 new_cwnd
        rw [hi6, bind_ok, hnc, bind_ok, hthr, bind_ok, hi7, bind_ok, hi8, bind_ok, bind_ok, uncurry_apply_pair]
        have hres := hcont { c.congestion with cwnd := new_cwnd, ssthresh := i8, round_end := c.send.max }
          c.cc.cubic (fun h => h)
        dsimp only at hres
        rw [halg] at hres
        exact hres
      | Cubic =>
        obtain ⟨cg, cb', hce, -, -, -, -, -, -, -, hwf⟩ :=
          congestion_cubic_on_ece_spec c.congestion c.cc.cubic fl hmss
        obtain ⟨i6, hi6, -⟩ := min64_spec c.congestion.cwnd cg.cwnd
        obtain ⟨i7, hi7, -⟩ := min64_spec c.congestion.ssthresh cg.ssthresh
        rw [hce, bind_ok, uncurry_apply_pair, hi6, bind_ok, hi7, bind_ok, bind_ok, uncurry_apply_pair]
        have hres := hcont { cg with cwnd := i6, ssthresh := i7 } cb' (fun h => hwf h)
        dsimp only at hres
        rw [halg] at hres
        exact hres

/-! ## `arrive.Conn.recovery_acked`, `arrive.Conn.recovery_ack`, `arrive.Conn.duplicate` -/

theorem arrive_recovery_acked_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hinv : SackBoardInv lwE c)
    (hcap : (lwE.view c.sacked.rows).length < Usize.max)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 2 ^ 31)
    (hmss : c.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.recovery_acked bR bM eR eM c = ok c' ∧
      c' = { c with
        resend := c'.resend
        congestion := c'.congestion
        karn := c'.karn
        send_cold := c'.send_cold } ∧
      c'.congestion = { c.congestion with cwnd := c'.congestion.cwnd } ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
  unfold arrive.Conn.recovery_acked
  cases hr : c.congestion.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hrep : c.congestion.repair with
    | Sack =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      have harg : { c with congestion := { c.congestion with recovery := .Fast, repair := .Sack } } = c := by
        have hc : { c.congestion with recovery := .Fast, repair := .Sack } = c.congestion := by
          rw [← hr, ← hrep]
        rw [hc]
      rw [harg]
      obtain ⟨c', hc', hc'eq, hcg_eq, -⟩ :=
        arrive_sack_recovery_spec lwE c hinv hcap hle hspan hmss
      refine ⟨c', hc', ?_, ?_, fun h => ?_⟩
      · rw [hc'eq]
      · rw [hcg_eq]; dsimp only; rw [hrep]
      · rw [hc'eq]; dsimp only; rw [hcg_eq]; exact h
    | Partial =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      have hc : { c.congestion with recovery := .Fast, repair := .Partial } = c.congestion := by
        rw [← hr, ← hrep]
      rw [hc]
      by_cases hcond : ((c.send.una >= c.send_cold.rxt) && (c.send_cold.ep_seg_sent < c.send_cold.ep_seg_budget)) = true <;>
        (simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl, by rw [← hrep], fun h => h⟩)
  | None =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hc : { c.congestion with recovery := .None } = c.congestion := by rw [← hr]
    rw [hc]
    exact ⟨_, rfl, rfl, rfl, fun h => h⟩
  | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hc : { c.congestion with recovery := .Timeout } = c.congestion := by rw [← hr]
    rw [hc]
    exact ⟨_, rfl, rfl, rfl, fun h => h⟩

theorem arrive_recovery_ack_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (acked ack : U64)
    (hinv : SackBoardInv lwE c)
    (hcap : (lwE.view c.sacked.rows).length < Usize.max)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 2 ^ 31)
    (hmss : c.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.recovery_ack bR bM eR eM c acked ack = ok c' ∧
      c' = { c with
        resend := c'.resend
        congestion := c'.congestion
        karn := c'.karn
        send_cold := c'.send_cold
        cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
  unfold arrive.Conn.recovery_ack
  set ep_s := if ack >= c.send_cold.ep_round_end then 0#u64 else c.send_cold.ep_seg_sent
  have hep_s : (if ack >= c.send_cold.ep_round_end then ok 0#u64 else ok c.send_cold.ep_seg_sent) = ok ep_s := by
    by_cases h : ack >= c.send_cold.ep_round_end <;> simp only [h, ↓reduceIte, ep_s]
  obtain ⟨cg, hcg, hm, -, -, -, -, -, -, -, hwf1⟩ :=
    congestion_recovery_ack_spec c.congestion acked ack
  rw [hep_s, bind_ok, hcg, bind_ok]
  obtain ⟨c1, hc1, hc1eq, -, hwf2⟩ :=
    arrive_recovery_acked_spec lwE
      { c with congestion := cg, send_cold := { c.send_cold with ep_seg_sent := ep_s } }
      hinv hcap hle hspan (by rw [hm]; exact hmss)
  rw [hc1, bind_ok]
  by_cases hgt : ack > c.congestion.recover
  · simp only [hgt, ↓reduceIte]
    obtain ⟨i0, hi0, -⟩ := max64_spec c1.send_cold.loss_flight 1#u64
    obtain ⟨i1, hi1, -⟩ := max64_spec (core.num.U64.saturating_add ack i0) c1.send.max
    set c2 : conn.Conn B E :=
      { c1 with
        congestion := { c1.congestion with round_end := c1.send.max },
        send_cold := { c1.send_cold with
          prev_loss_start := ack, prev_loss_end := i1,
          sack_resent := 0#u64, ep_seg_budget := 0#u64,
          ep_seg_sent := 0#u64, ep_round_end := 0#u64 } }
    obtain ⟨c', hc', hc'eq, hdef', hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c2
    dsimp only [c2] at hc'
    rw [hi0, bind_ok, lift, bind_ok, hi1, bind_ok, hc']
    refine ⟨c', rfl, ?_, by rw [hdef']; dsimp only [c2]; rw [hc1eq], fun _ => hsync', fun h => ?_⟩
    · rw [hc'eq]; dsimp only [c2]; rw [hc1eq]
    · rw [hc'eq]; dsimp only [c2]; exact hwf2 (hwf1 _ h)
  · simp only [hgt, ↓reduceIte]
    refine ⟨c1, rfl, ?_, by rw [hc1eq], fun hs hz => ?_, fun h => hwf2 (hwf1 _ h)⟩
    · rw [hc1eq]
    · rw [hc1eq] at hz ⊢; exact hs hz

theorem arrive_init_recovery_budget_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ c', arrive.Conn.init_recovery_budget bR bM eR eM c flight una next = ok c' ∧
      c' = { c with
        send_cold := { c.send_cold with
          ep_seg_budget := c'.send_cold.ep_seg_budget,
          ep_seg_sent := 0#u64,
          ep_round_end := una, ep_partial := .NotYet } } := by
  unfold arrive.Conn.init_recovery_budget
  have hbind_cont {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
      ∃ b, Std.bind m f = ok b ∧ Q b := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  refine hbind_cont (P := fun x : conn.Fin × U64 => x.1 = c.send.fin ∧ x.2.val ≤ 1) ?_ ?_
  · cases hf : c.send.fin with
    | None => exact ⟨(conn.Fin.None, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
    | Queued => exact ⟨(conn.Fin.Queued, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
    | Sent at_ =>
      by_cases h : ((at_ >= una) && (at_ < next)) = true
      · simp only [h, ↓reduceIte, bind_ok]; exact ⟨(conn.Fin.Sent at_, 1#u64), rfl, rfl, show (1#u64).val ≤ 1 by decide⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]; exact ⟨(conn.Fin.Sent at_, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
  rintro ⟨f_fin, fin_len⟩ ⟨hf_fin, hfin_le⟩
  dsimp only at hf_fin hfin_le
  subst hf_fin
  simp only [uncurry_apply_pair]
  rw [lift, bind_ok]
  set syn_len : U64 := UScalar.cast_fromBool .U64 ((una = c.send.iss) && (next > una))
  have hsyn_le : syn_len.val ≤ 1 := by
    dsimp only [syn_len]; cases ((una = c.send.iss) && (next > una)) <;> decide
  obtain ⟨sf, hsf, -⟩ := ok_of_spec
    (UScalar.add_spec (x := syn_len) (y := fin_len) (by rw [u64_scalar_max_val]; omega))
  obtain ⟨df, hdf, -⟩ := ok_of_spec (sub0_spec flight sf)
  have hest_step : ∃ est : U64,
      (if c.congestion.mss > 0#u64 then do
         let i1 ← c.congestion.mss - 1#u64
         let i2 ← lift (core.num.U64.saturating_add df i1)
         i2 / c.congestion.mss
       else ok 0#u64) = ok est := by
    by_cases hm : c.congestion.mss > 0#u64
    · have hmv : 0 < c.congestion.mss.val := hm
      have h1v : (1#u64).val = 1 := rfl
      simp only [hm, ↓reduceIte]
      obtain ⟨i1, hi1, -, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := c.congestion.mss) (y := 1#u64) (by omega))
      obtain ⟨est, hest, -⟩ := UScalar.div_spec
        (x := core.num.U64.saturating_add df i1) (y := c.congestion.mss) (by omega)
      rw [hi1, bind_ok, lift, bind_ok, hest]
      exact ⟨est, rfl⟩
    · simp only [hm, ↓reduceIte]; exact ⟨0#u64, rfl⟩
  obtain ⟨est, hest⟩ := hest_step
  have h2v : (2#u64).val = 2 := rfl
  obtain ⟨half, hhalf, -⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by omega)
  obtain ⟨bud, hbud, -⟩ := max64_spec half 1#u64
  rw [hsf, bind_ok, hdf, bind_ok, hest, bind_ok, hhalf, bind_ok, hbud, bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem arrive_duplicate_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (window : U16) (ece_block : Bool)
    (hinv : SackBoardInv lwE c)
    (hcap : (lwE.view c.sacked.rows).length < Usize.max)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 2 ^ 31)
    (hmss : c.congestion.mss.val ≤ 65535)
    (_hshift : c.agreed.send_shift.val ≤ 14) :
    ∃ c', arrive.Conn.duplicate bR bM eR eM c window ece_block = ok c' ∧
      c' = { c with
        resend := c'.resend
        congestion := c'.congestion
        karn := c'.karn
        ecn := c'.ecn
        send_cold := c'.send_cold
        cc := { c.cc with cubic := c'.cc.cubic }
        cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
        CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
  unfold arrive.Conn.duplicate
  by_cases hne : ((¬ c.has_rx_ack_window) || (c.last_rx_ack_window != window)) = true
  · simp only [hne, ↓reduceIte]
    exact ⟨c, rfl, rfl, rfl, fun h => h, fun _ _ h => h⟩
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.send.una c.send.max
    rw [hfl, bind_ok]
    have hcap_step : ∀ (was_fast : Bool) (algo : congestion.Algorithm) (self2 : conn.Conn B E),
        self2.congestion.mss = c.congestion.mss →
        ∃ c3 : congestion.Congestion,
          (if (((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
              (c.send.una >= self2.send_cold.prev_loss_start)) &&
              (c.send.una < self2.send_cold.prev_loss_end)
           then do
             let i ← seq.sub0 c.congestion.ssthresh 1#u64
             let i1 ← 2#u64 * self2.congestion.mss
             let ssthresh_cap ← seq.max64 i i1
             let ssthresh ← seq.min64 self2.congestion.ssthresh ssthresh_cap
             let cwnd_cap ←
               match algo with
               | congestion.Algorithm.Reno =>
                 do let i2 ← c.congestion.cwnd / 2#u64; seq.max64 i2 self2.congestion.mss
               | congestion.Algorithm.Cubic =>
                 if c.congestion.cwnd > self2.congestion.mss then c.congestion.cwnd - 1#u64 else ok c.congestion.cwnd
             let i2 ← seq.min64 ssthresh cwnd_cap
             ok { self2.congestion with cwnd := i2, ssthresh }
           else ok self2.congestion) = ok c3 ∧
          c3.mss = c.congestion.mss ∧
          (∀ cb, CongestionWf self2.congestion cb → CongestionWf c3 cb) := by
      intro was_fast algo self2 hcg_mss
      by_cases hpl : ((((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
          (c.send.una >= self2.send_cold.prev_loss_start)) &&
          (c.send.una < self2.send_cold.prev_loss_end)) = true
      · simp only [hpl, ↓reduceIte]
        obtain ⟨i0, hi0, -⟩ := ok_of_spec (sub0_spec c.congestion.ssthresh 1#u64)
        have h2 : (2#u64).val = 2 := rfl
        obtain ⟨i1, hi1, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 2#u64) (y := self2.congestion.mss) (by rw [h2, hcg_mss, u64_scalar_max_val]; omega))
        obtain ⟨sc, hsc, -⟩ := max64_spec i0 i1
        obtain ⟨ss, hss, -⟩ := min64_spec self2.congestion.ssthresh sc
        rw [hi0, bind_ok, hi1, bind_ok, hsc, bind_ok, hss, bind_ok]
        cases algo with
        | Reno =>
          obtain ⟨i2, hi2, -⟩ := UScalar.div_spec (x := c.congestion.cwnd) (y := 2#u64) (by omega)
          obtain ⟨i3, hi3, -⟩ := max64_spec i2 self2.congestion.mss
          obtain ⟨i4, hi4, -⟩ := min64_spec ss i3
          rw [hi2, bind_ok, hi3, bind_ok, hi4, bind_ok]
          exact ⟨{ self2.congestion with cwnd := i4, ssthresh := ss }, rfl, hcg_mss, fun _ h => h⟩
        | Cubic =>
          by_cases hgt : c.congestion.cwnd > self2.congestion.mss
          · have hgtv : self2.congestion.mss.val < c.congestion.cwnd.val := hgt
            simp only [hgt, ↓reduceIte]
            have h1 : (1#u64).val = 1 := rfl
            obtain ⟨i2, hi2, -, -⟩ := ok_of_spec
              (UScalar.sub_spec (x := c.congestion.cwnd) (y := 1#u64) (by omega))
            obtain ⟨i4, hi4, -⟩ := min64_spec ss i2
            rw [hi2, bind_ok, hi4, bind_ok]
            exact ⟨{ self2.congestion with cwnd := i4, ssthresh := ss }, rfl, hcg_mss, fun _ h => h⟩
          · simp only [hgt, ↓reduceIte]
            obtain ⟨i4, hi4, -⟩ := min64_spec ss c.congestion.cwnd
            rw [bind_ok, hi4, bind_ok]
            exact ⟨{ self2.congestion with cwnd := i4, ssthresh := ss }, rfl, hcg_mss, fun _ h => h⟩
      · simp only [hpl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨self2.congestion, rfl, hcg_mss, fun _ h => h⟩
    have hfinal_sack : ∀ (was_fast : Bool) (c1 : conn.Conn B E) (cg : congestion.Congestion) (cb' : congestion.Cubic),
        c1 = { c with
          resend := c1.resend, congestion := cg, karn := c1.karn, ecn := c1.ecn,
          send_cold := c1.send_cold, cc := { c.cc with cubic := cb' }, cold_mask := c1.cold_mask } →
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        (SackColdSync c → SackColdSync c1) →
        cg.mss = c.congestion.mss →
        (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
          CongestionWf c.congestion c.cc.cubic → CongestionWf cg cb') →
        ∃ c' : conn.Conn B E,
          (do
            let self2 ← arrive.Conn.sack_recovery bR bM eR eM c1
            if was_fast && (self2.congestion.cwnd < c.congestion.cwnd) then
              ok { self2 with congestion := { self2.congestion with cwnd := c.congestion.cwnd } }
            else ok self2) = ok c' ∧
          c' = { c with
            resend := c'.resend, congestion := c'.congestion, karn := c'.karn, ecn := c'.ecn,
            send_cold := c'.send_cold, cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (SackColdSync c → SackColdSync c') ∧
          (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
            CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
      intro was_fast c1 cg cb' hc1eq hdef1 hsync1 hcg_mss hcg_wf
      have hinv1 : SackBoardInv lwE c1 := by unfold SackBoardInv; rw [hc1eq]; exact hinv
      have hcap1 : (lwE.view c1.sacked.rows).length < Usize.max := by rw [hc1eq]; exact hcap
      have hle1 : c1.send.una.val ≤ c1.send.max.val := by rw [hc1eq]; exact hle
      have hspan1 : c1.send.max.val - c1.send.una.val ≤ 2 ^ 31 := by rw [hc1eq]; exact hspan
      have hmss1 : c1.congestion.mss.val ≤ 65535 := by rw [hc1eq]; dsimp only; rw [hcg_mss]; exact hmss
      obtain ⟨c2, hc2, hc2eq, hcg2eq, -⟩ :=
        arrive_sack_recovery_spec lwE c1 hinv1 hcap1 hle1 hspan1 hmss1
      rw [hc2, bind_ok]
      by_cases hres : (was_fast && decide (c2.congestion.cwnd < c.congestion.cwnd)) = true
      · simp only [hres, ↓reduceIte]
        refine ⟨_, rfl, ?_, by rw [hc2eq]; exact hdef1, fun hs => ?_, fun hlo hhi hwf => ?_⟩
        · dsimp only; rw [hc2eq]; dsimp only; rw [hc1eq]
        · intro hz; rw [hc2eq]; exact hsync1 hs (by rw [hc2eq] at hz; exact hz)
        · have hwf1 := hcg_wf hlo hhi hwf
          have hc2cg : c2.congestion = { cg with cwnd := c2.congestion.cwnd } := by rw [hcg2eq, hc1eq]
          have hc2cb : c2.cc.cubic = cb' := by rw [hc2eq, hc1eq]
          dsimp only; rw [hc2cg, hc2cb]; exact hwf1
      · simp only [hres, Bool.false_eq_true, ↓reduceIte]
        refine ⟨c2, rfl, ?_, by rw [hc2eq]; exact hdef1, fun hs => ?_, fun hlo hhi hwf => ?_⟩
        · rw [hc2eq]; dsimp only; rw [hc1eq]
        · intro hz; rw [hc2eq]; exact hsync1 hs (by rw [hc2eq] at hz; exact hz)
        · have hwf1 := hcg_wf hlo hhi hwf
          have hc2cg : c2.congestion = { cg with cwnd := c2.congestion.cwnd } := by rw [hcg2eq, hc1eq]
          have hc2cb : c2.cc.cubic = cb' := by rw [hc2eq, hc1eq]
          rw [hc2cg, hc2cb]; exact hwf1
    have hfinal_ok : ∀ (c1 : conn.Conn B E) (cg : congestion.Congestion) (cb' : congestion.Cubic),
        c1 = { c with
          resend := c1.resend, congestion := cg, karn := c1.karn, ecn := c1.ecn,
          send_cold := c1.send_cold, cc := { c.cc with cubic := cb' }, cold_mask := c1.cold_mask } →
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        (SackColdSync c → SackColdSync c1) →
        (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
          CongestionWf c.congestion c.cc.cubic → CongestionWf cg cb') →
        ∃ c' : conn.Conn B E,
          ok c1 = ok c' ∧
          c' = { c with
            resend := c'.resend, congestion := c'.congestion, karn := c'.karn, ecn := c'.ecn,
            send_cold := c'.send_cold, cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (SackColdSync c → SackColdSync c') ∧
          (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
            CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
      intro c1 cg cb' hc1eq hdef1 hsync1 hcg_wf
      refine ⟨c1, rfl, ?_, hdef1, hsync1, fun hlo hhi hwf => ?_⟩
      · rw [hc1eq]
      · rw [hc1eq]; exact hcg_wf hlo hhi hwf
    have hrun_after_alg : ∀ (was_fast : Bool) (algo : congestion.Algorithm) (cg : congestion.Congestion)
        (cb' : congestion.Cubic) (res : conn.Resend),
        cg.mss = c.congestion.mss →
        (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
          CongestionWf c.congestion c.cc.cubic → CongestionWf cg cb') →
        ∃ c' : conn.Conn B E,
          (do
            let b ← match res with | .No => ok false | .First => ok true | .Lost => ok false
            let self1 ←
              if b then do
                let self2 ←
                  if was_fast then
                    ok { c with
                      congestion := cg,
                      send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                      cc := { c.cc with cubic := cb' } }
                  else
                    arrive.Conn.init_recovery_budget bR bM eR eM
                      { c with
                        congestion := cg,
                        send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                        cc := { c.cc with cubic := cb' } } fl c.send.una c.send.max
                let c3 ←
                  if (((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
                      (c.send.una >= self2.send_cold.prev_loss_start)) &&
                      (c.send.una < self2.send_cold.prev_loss_end)
                  then do
                    let i ← seq.sub0 c.congestion.ssthresh 1#u64
                    let i1 ← 2#u64 * self2.congestion.mss
                    let ssthresh_cap ← seq.max64 i i1
                    let ssthresh ← seq.min64 self2.congestion.ssthresh ssthresh_cap
                    let cwnd_cap ←
                      match algo with
                      | congestion.Algorithm.Reno =>
                        do let i2 ← c.congestion.cwnd / 2#u64; seq.max64 i2 self2.congestion.mss
                      | congestion.Algorithm.Cubic =>
                        if c.congestion.cwnd > self2.congestion.mss then c.congestion.cwnd - 1#u64 else ok c.congestion.cwnd
                    let i2 ← seq.min64 ssthresh cwnd_cap
                    ok { self2.congestion with cwnd := i2, ssthresh }
                  else ok self2.congestion
                let (e, b1) ← match self2.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
                let (s, es) ←
                  if b1 then ok (self2.send, { self2.ecn with cwr_owed := true, reduced_until := self2.send.max })
                  else ok (self2.send, self2.ecn)
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { self2 with
                    resend := .First, agreed := { self2.agreed with ecn := e }, send := s, congestion := c3,
                    karn := { self2.karn with active := false }, ecn := es,
                    send_cold := { self2.send_cold with rxt := c.send.una } }
              else ok { c with congestion := cg, cc := { c.cc with cubic := cb' } }
            let (r1, b1) ← match self1.congestion.recovery with
              | .None => ok (congestion.Recovery.None, false)
              | .Fast => ok (congestion.Recovery.Fast, true)
              | .Timeout => ok (congestion.Recovery.Timeout, false)
            let (r2, b2) ← match self1.congestion.repair with
              | .Partial => ok (congestion.Repair.Partial, false)
              | .Sack => ok (congestion.Repair.Sack, true)
            if b1 && b2 then do
              let self2 ← arrive.Conn.sack_recovery bR bM eR eM
                { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }
              if was_fast && (self2.congestion.cwnd < c.congestion.cwnd) then
                ok { self2 with congestion := { self2.congestion with cwnd := c.congestion.cwnd } }
              else ok self2
            else
              ok { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }) = ok c' ∧
          c' = { c with
            resend := c'.resend, congestion := c'.congestion, karn := c'.karn, ecn := c'.ecn,
            send_cold := c'.send_cold, cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (SackColdSync c → SackColdSync c') ∧
          (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
            CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
      intro was_fast algo cg cb' res hcg_mss hcg_wf
      cases res with
      | No | Lost =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        set c1 : conn.Conn B E := { c with congestion := cg, cc := { c.cc with cubic := cb' } }
        cases hrec1 : c1.congestion.recovery <;> cases hrep1 : c1.congestion.repair <;>
          (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.true_and,
                      Bool.false_eq_true, ↓reduceIte];
           rw [← hrec1, ← hrep1];
           first
           | exact hfinal_sack was_fast c1 cg cb' rfl rfl (fun h => h) hcg_mss hcg_wf
           | exact hfinal_ok c1 cg cb' rfl rfl (fun h => h) hcg_wf)
      | First =>
        simp only [bind_ok, ↓reduceIte]
        set cmid : conn.Conn B E :=
          { c with
            congestion := cg,
            send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
            cc := { c.cc with cubic := cb' } }
        have hself2 : ∃ self2 : conn.Conn B E,
            (if was_fast then ok cmid
             else arrive.Conn.init_recovery_budget bR bM eR eM cmid fl c.send.una c.send.max) = ok self2 ∧
            self2 = { cmid with send_cold := self2.send_cold } := by
          cases was_fast
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s2, hs2, hs2eq⟩ := arrive_init_recovery_budget_spec bR bM eR eM cmid fl c.send.una c.send.max
            exact ⟨s2, hs2, by rw [hs2eq]⟩
          · simp only [↓reduceIte]
            exact ⟨cmid, rfl, rfl⟩
        obtain ⟨self2, hself2_ok, hself2_eq⟩ := hself2
        dsimp only [cmid] at hself2_ok
        rw [hself2_ok, bind_ok]
        have hs2_cg : self2.congestion = cg := by rw [hself2_eq]
        obtain ⟨c3, hc3, hc3_mss, hc3_wf⟩ := hcap_step was_fast algo self2 (by rw [hs2_cg]; exact hcg_mss)
        rw [hc3, bind_ok]
        have hc3_wf' : seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
            CongestionWf c.congestion c.cc.cubic → CongestionWf c3 cb' :=
          fun hlo hhi h => hc3_wf cb' (by rw [hs2_cg]; exact hcg_wf hlo hhi h)
        cases hecn : self2.agreed.ecn with
        | Off =>
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          set c0 : conn.Conn B E :=
            { self2 with
              resend := .First, agreed := { self2.agreed with ecn := .Off },
              send := self2.send, congestion := c3, karn := { self2.karn with active := false },
              ecn := self2.ecn, send_cold := { self2.send_cold with rxt := c.send.una } }
          obtain ⟨c1, hc1, hc1eq0, hdef1, hsync1⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c0
          dsimp only [c0] at hc1
          rw [hc1, bind_ok]
          have hc1eq : c1 = { c with
            resend := c1.resend, congestion := c3, karn := c1.karn, ecn := c1.ecn,
            send_cold := c1.send_cold, cc := { c.cc with cubic := cb' }, cold_mask := c1.cold_mask } := by
            rw [hc1eq0]; dsimp only [c0]; rw [← hecn, hself2_eq]
          have hdef1' : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
            rw [hdef1]; dsimp only [c0]; rw [hself2_eq]
          cases hrec1 : c1.congestion.recovery <;> cases hrep1 : c1.congestion.repair <;>
            (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.true_and,
                        Bool.false_eq_true, ↓reduceIte];
             rw [← hrec1, ← hrep1];
             first
             | exact hfinal_sack was_fast c1 c3 cb' hc1eq hdef1' (fun _ => hsync1) hc3_mss hc3_wf'
             | exact hfinal_ok c1 c3 cb' hc1eq hdef1' (fun _ => hsync1) hc3_wf')
        | On =>
          simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
          set c0 : conn.Conn B E :=
            { self2 with
              resend := .First, agreed := { self2.agreed with ecn := .On },
              send := self2.send, congestion := c3, karn := { self2.karn with active := false },
              ecn := { self2.ecn with cwr_owed := true, reduced_until := self2.send.max },
              send_cold := { self2.send_cold with rxt := c.send.una } }
          obtain ⟨c1, hc1, hc1eq0, hdef1, hsync1⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c0
          dsimp only [c0] at hc1
          rw [hc1, bind_ok]
          have hc1eq : c1 = { c with
            resend := c1.resend, congestion := c3, karn := c1.karn, ecn := c1.ecn,
            send_cold := c1.send_cold, cc := { c.cc with cubic := cb' }, cold_mask := c1.cold_mask } := by
            rw [hc1eq0]; dsimp only [c0]; rw [← hecn, hself2_eq]
          have hdef1' : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
            rw [hdef1]; dsimp only [c0]; rw [hself2_eq]
          cases hrec1 : c1.congestion.recovery <;> cases hrep1 : c1.congestion.repair <;>
            (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.true_and,
                        Bool.false_eq_true, ↓reduceIte];
             rw [← hrec1, ← hrep1];
             first
             | exact hfinal_sack was_fast c1 c3 cb' hc1eq hdef1' (fun _ => hsync1) hc3_mss hc3_wf'
             | exact hfinal_ok c1 c3 cb' hc1eq hdef1' (fun _ => hsync1) hc3_wf')
    have hece_clamp : ∀ (cg : congestion.Congestion),
        cg.mss = c.congestion.mss →
        ∃ c2 : congestion.Congestion,
          (if ece_block then do
             let i ← seq.min64 cg.cwnd c.congestion.cwnd
             let i1 ← seq.min64 cg.ssthresh c.congestion.ssthresh
             ok { cg with cwnd := i, ssthresh := i1 }
           else ok cg) = ok c2 ∧
          c2.mss = c.congestion.mss ∧
          (∀ cb, CongestionWf cg cb → CongestionWf c2 cb) := by
      intro cg hcg_mss
      cases ece_block with
      | false => exact ⟨cg, rfl, hcg_mss, fun _ h => h⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨i0, hi0, -⟩ := min64_spec cg.cwnd c.congestion.cwnd
        obtain ⟨i1, hi1, -⟩ := min64_spec cg.ssthresh c.congestion.ssthresh
        rw [hi0, bind_ok, hi1, bind_ok]
        exact ⟨{ cg with cwnd := i0, ssthresh := i1 }, rfl, hcg_mss, fun _ h => h⟩
    have hrun_after_rec : ∀ (r0 : congestion.Recovery) (was_fast : Bool),
        r0 = c.congestion.recovery →
        ∃ c' : conn.Conn B E,
          (do
            let (cg, cb', algo, res) ←
              match c.cc.algorithm with
              | congestion.Algorithm.Reno => do
                let (c2, r1) ← congestion.duplicate_ack { c.congestion with recovery := r0 } fl c.send.una c.send.max
                ok (c2, c.cc.cubic, congestion.Algorithm.Reno, r1)
              | congestion.Algorithm.Cubic => do
                let (c2, cb, r1) ← congestion.cubic_duplicate_ack { c.congestion with recovery := r0 } c.cc.cubic fl c.send.una c.send.max
                ok (c2, cb, congestion.Algorithm.Cubic, r1)
            let c2 ←
              if ece_block then do
                let i ← seq.min64 cg.cwnd c.congestion.cwnd
                let i1 ← seq.min64 cg.ssthresh c.congestion.ssthresh
                ok { cg with cwnd := i, ssthresh := i1 }
              else ok cg
            let b ← match res with | .No => ok false | .First => ok true | .Lost => ok false
            let self1 ←
              if b then do
                let self2 ←
                  if was_fast then
                    ok { c with
                      congestion := c2,
                      send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                      cc := { c.cc with cubic := cb' } }
                  else
                    arrive.Conn.init_recovery_budget bR bM eR eM
                      { c with
                        congestion := c2,
                        send_cold := { c.send_cold with loss_flight := fl, sack_resent := 0#u64 },
                        cc := { c.cc with cubic := cb' } } fl c.send.una c.send.max
                let c3 ←
                  if (((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
                      (c.send.una >= self2.send_cold.prev_loss_start)) &&
                      (c.send.una < self2.send_cold.prev_loss_end)
                  then do
                    let i ← seq.sub0 c.congestion.ssthresh 1#u64
                    let i1 ← 2#u64 * self2.congestion.mss
                    let ssthresh_cap ← seq.max64 i i1
                    let ssthresh ← seq.min64 self2.congestion.ssthresh ssthresh_cap
                    let cwnd_cap ←
                      match algo with
                      | congestion.Algorithm.Reno => do let i2 ← c.congestion.cwnd / 2#u64; seq.max64 i2 self2.congestion.mss
                      | congestion.Algorithm.Cubic =>
                        if c.congestion.cwnd > self2.congestion.mss then c.congestion.cwnd - 1#u64 else ok c.congestion.cwnd
                    let i2 ← seq.min64 ssthresh cwnd_cap
                    ok { self2.congestion with cwnd := i2, ssthresh }
                  else ok self2.congestion
                let (e, b1) ← match self2.agreed.ecn with | .Off => ok (conn.Ecn.Off, false) | .On => ok (conn.Ecn.On, true)
                let (s, es) ←
                  if b1 then ok (self2.send, { self2.ecn with cwr_owed := true, reduced_until := self2.send.max })
                  else ok (self2.send, self2.ecn)
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { self2 with
                    resend := .First, agreed := { self2.agreed with ecn := e }, send := s, congestion := c3,
                    karn := { self2.karn with active := false }, ecn := es,
                    send_cold := { self2.send_cold with rxt := c.send.una } }
              else ok { c with congestion := c2, cc := { c.cc with cubic := cb' } }
            let (r1, b1) ← match self1.congestion.recovery with
              | .None => ok (congestion.Recovery.None, false)
              | .Fast => ok (congestion.Recovery.Fast, true)
              | .Timeout => ok (congestion.Recovery.Timeout, false)
            let (r2, b2) ← match self1.congestion.repair with
              | .Partial => ok (congestion.Repair.Partial, false)
              | .Sack => ok (congestion.Repair.Sack, true)
            if b1 && b2 then do
              let self2 ← arrive.Conn.sack_recovery bR bM eR eM
                { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }
              if was_fast && (self2.congestion.cwnd < c.congestion.cwnd) then
                ok { self2 with congestion := { self2.congestion with cwnd := c.congestion.cwnd } }
              else ok self2
            else
              ok { self1 with congestion := { self1.congestion with recovery := r1, repair := r2 } }) = ok c' ∧
          c' = { c with
            resend := c'.resend, congestion := c'.congestion, karn := c'.karn, ecn := c'.ecn,
            send_cold := c'.send_cold, cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (SackColdSync c → SackColdSync c') ∧
          (seq.CYCLE.val < c.send.max.val → c.send.max.val ≤ seq.LIMIT.val →
            CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
      intro r0 was_fast hr0; subst hr0
      have hcg_eta : { c.congestion with recovery := c.congestion.recovery } = c.congestion := rfl
      rw [hcg_eta]
      cases halg : c.cc.algorithm with
      | Reno =>
        obtain ⟨cg, res, hda, hcg_mss, -, -, -, hwf⟩ :=
          congestion_duplicate_ack_spec c.congestion fl c.send.una c.send.max hmss
        obtain ⟨c2, hc2, hc2_mss, hc2_wf⟩ := hece_clamp cg hcg_mss
        rw [hda]
        simp only [bind_ok, uncurry_apply_pair]
        rw [hc2, bind_ok]
        simpa only [halg] using hrun_after_alg was_fast .Reno c2 c.cc.cubic res hc2_mss
          (fun hlo hhi h => hc2_wf c.cc.cubic (hwf hlo hhi _ h))
      | Cubic =>
        obtain ⟨cg, cb', res, hda, hcg_mss, -, -, -, hcg_wf⟩ :=
          congestion_cubic_duplicate_ack_spec c.congestion c.cc.cubic fl c.send.una c.send.max hmss
        obtain ⟨c2, hc2, hc2_mss, hc2_wf⟩ := hece_clamp cg hcg_mss
        rw [hda]
        simp only [bind_ok, uncurry_apply_pair]
        rw [hc2, bind_ok]
        simpa only [halg] using hrun_after_alg was_fast .Cubic c2 cb' res hc2_mss
          (fun hlo hhi h => hc2_wf cb' (hcg_wf hlo hhi h))
    cases hrec : c.congestion.recovery with
    | None =>
      simp only [bind_ok, uncurry_apply_pair]
      exact hrun_after_rec .None false hrec.symm
    | Fast =>
      simp only [bind_ok, uncurry_apply_pair]
      exact hrun_after_rec .Fast true hrec.symm
    | Timeout =>
      simp only [bind_ok, uncurry_apply_pair]
      exact hrun_after_rec .Timeout false hrec.symm

/-! ## `arrive.Conn.advance_una_cubic`, `advance_una_cold`, `advance_una_inner`, `advance_una` -/

theorem arrive_advance_una_cubic_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (ack acked next : U64)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c', arrive.Conn.advance_una_cubic bR bM eR eM c ack acked next = ok c' ∧
      c' = { c with congestion := c'.congestion, cc := { c.cc with cubic := c'.cc.cubic } } ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
  unfold arrive.Conn.advance_una_cubic
  obtain ⟨o, ho, -⟩ := ok_of_spec (RttProofs.tcp_smoothed_spec c.rtt hrtt_b)
  rw [ho, bind_ok]
  have hcont : ∀ rtt_ms : U64,
      ∃ c',
        (do
          let fl ← congestion.flight ack next
          let u ← conn.Conn.unsent bR bM eR eM c
          let (cg, cb') ← congestion.cubic_new_ack c.congestion c.cc.cubic acked ack rtt_ms c.now
            ((u = 0#u64) && (fl < c.congestion.cwnd))
          ok { c with congestion := cg, cc := { c.cc with cubic := cb' } }) = ok c' ∧
        c' = { c with congestion := c'.congestion, cc := { c.cc with cubic := c'.cc.cubic } } ∧
        (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) := by
    intro rtt_ms
    obtain ⟨fl, hfl, -⟩ := congestion_flight_spec ack next
    obtain ⟨u, hu, -⟩ := conn_unsent_spec bR bM eR eM c
    obtain ⟨cg, cb', hcc, -, -, -, -, -, -, hwf⟩ :=
      congestion_cubic_new_ack_spec c.congestion c.cc.cubic acked ack rtt_ms c.now
        ((u = 0#u64) && (fl < c.congestion.cwnd)) hmss
    rw [hfl, bind_ok, hu, bind_ok, hcc, bind_ok, uncurry_apply_pair]
    exact ⟨{ c with congestion := cg, cc := { c.cc with cubic := cb' } }, rfl, rfl, hwf⟩
  cases o with
  | none =>
    obtain ⟨rtt_ms, hrtt, -⟩ := conn_rto_ms_spec bR bM eR eM c
    rw [hrtt, bind_ok]
    exact hcont rtt_ms
  | some rtt_ms =>
    rw [bind_ok]
    exact hcont rtt_ms

theorem arrive_advance_una_cold_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hinv_old : RunsInv lwE c.sacked una.val c.send.max.val)
    (hcap : (lwE.view c.sacked.rows).length < Usize.max)
    (huna_eq : c.send.una = ack)
    (huna_le_ack : una.val ≤ ack.val)
    (hack_le_max : ack.val ≤ c.send.max.val)
    (hspan : c.send.max.val - ack.val ≤ 2 ^ 31)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    ∃ c', arrive.Conn.advance_una_cold bR bM eR eM c una ack acked stamps ece_block = ok c' ∧
      c' = { c with
        resend := c'.resend
        congestion := c'.congestion
        rtt := c'.rtt
        retrans := c'.retrans
        karn := c'.karn
        reopen := c'.reopen
        send_cold := c'.send_cold
        sacked := c'.sacked
        cc := { c.cc with cubic := c'.cc.cubic }
        cold_mask := c'.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  unfold arrive.Conn.advance_una_cold
  set urg := if c.send_cold.urgent_active && decide (ack >= c.send_cold.urgent) then false else c.send_cold.urgent_active
  have hurg : (if c.send_cold.urgent_active && decide (ack >= c.send_cold.urgent) then ok false
               else ok c.send_cold.urgent_active) = ok urg := by
    by_cases h : (c.send_cold.urgent_active && decide (ack >= c.send_cold.urgent)) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, urg]
  have hsack_step : ∃ r,
      (if c.sacked.len > 0#usize then assemble.Runs.prune_below eR eM c.sacked ack else ok c.sacked) = ok r ∧
      RunsInv lwE r ack.val c.send.max.val ∧
      (lwE.view r.rows).length = (lwE.view c.sacked.rows).length := by
    by_cases hgt : c.sacked.len > 0#usize
    · simp only [hgt, ↓reduceIte]
      obtain ⟨r, hr, hinv', hcap'⟩ :=
        runs_prune_below_spec lwE c.sacked ack una.val c.send.max.val hinv_old hcap
      have hmax_eq : max una.val ack.val = ack.val := Nat.max_eq_right huna_le_ack
      rw [hmax_eq] at hinv'
      exact ⟨r, hr, hinv', hcap'⟩
    · simp only [hgt, ↓reduceIte]
      have h0 : c.sacked.len = 0#usize := by
        have h0v : (0#usize).val = 0 := rfl
        have : ¬ (0#usize).val < c.sacked.len.val := hgt
        exact UScalar.eq_of_val_eq (by omega)
      have hinv0 : RunsInv lwE c.sacked ack.val c.send.max.val := by
        have h := sackBoardInv_of_empty lwE c h0
        unfold SackBoardInv at h; rw [huna_eq] at h; exact h
      exact ⟨c.sacked, rfl, hinv0, rfl⟩
  obtain ⟨r_sack, hr_sack, hinv_sack, hcap_sack⟩ := hsack_step
  obtain ⟨tws0, htws0⟩ := timeWaitSaved_none_spec
  set tws := if c.reopen.from_tw then tws0 else c.reopen.saved
  set ftw := if c.reopen.from_tw then false else c.reopen.from_tw
  have htw : (if c.reopen.from_tw then do let tws1 ← conn.TimeWaitSaved.NONE; ok (tws1, false)
              else ok (c.reopen.saved, c.reopen.from_tw)) = ok (tws, ftw) := by
    by_cases h : c.reopen.from_tw = true
    · simp only [h, ↓reduceIte, htws0, bind_ok, tws, ftw]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, tws, ftw]
  set c0 : conn.Conn B E := { c with
    retrans := { c.retrans with r1_advised := false }
    reopen := { c.reopen with saved := tws, from_tw := ftw }
    send_cold := { c.send_cold with urgent_active := urg }
    sacked := r_sack }
  obtain ⟨rtt', ka, hsamp, hrtt'b⟩ := arrive_sample_from_ack_spec bR bM eR eM c0 stamps ack hrtt_cfg hrtt_b
  set c1 : conn.Conn B E := { c0 with rtt := rtt', karn := { c0.karn with active := ka } }
  rw [hurg, bind_ok, hr_sack, bind_ok, htw, bind_ok, uncurry_apply_pair]
  dsimp only [c0] at hsamp
  rw [hsamp, bind_ok]
  have hpost : ∀ (was_fast : Bool) (c2 : conn.Conn B E),
      c2 = { c1 with
        resend := c2.resend, congestion := c2.congestion, karn := c2.karn,
        send_cold := c2.send_cold, cc := { c1.cc with cubic := c2.cc.cubic } } →
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c2.congestion c2.cc.cubic) →
      ∃ c',
        (do
          let (s, cg, i, i1, i3, i4, i5, i6) ←
            if was_fast && (ack > c1.congestion.recover) then do
              let i7 ← seq.max64 c2.send_cold.loss_flight 1#u64
              let end_est ← lift (core.num.U64.saturating_add ack i7)
              let i8 ← seq.max64 end_est c2.send.max
              ok (c2.send, { c2.congestion with round_end := c2.send.max }, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64)
            else do
              let i7 ←
                if ((¬ was_fast) && (c2.send_cold.prev_loss_end != 0#u64)) &&
                    (ack >= c2.send_cold.prev_loss_end)
                then ok 0#u64 else ok c2.send_cold.prev_loss_end
              ok (c2.send, c2.congestion, c2.send_cold.prev_loss_start, i7,
                c2.send_cold.sack_resent, c2.send_cold.ep_seg_budget,
                c2.send_cold.ep_seg_sent, c2.send_cold.ep_round_end)
          conn.Conn.refresh_cold_mask bR bM eR eM
            { c2 with
              send := s, congestion := cg,
              send_cold := { c2.send_cold with
                prev_loss_start := i, prev_loss_end := i1,
                sack_resent := i3, ep_seg_budget := i4,
                ep_seg_sent := i5, ep_round_end := i6 } }) = ok c' ∧
        c' = { c with
          resend := c'.resend, congestion := c'.congestion, rtt := c'.rtt, retrans := c'.retrans,
          karn := c'.karn, reopen := c'.reopen, send_cold := c'.send_cold, sacked := c'.sacked,
          cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
        SackBoardInv lwE c' ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c' := by
    intro was_fast c2 hc2eq hc2wf
    have hpl_step : ∃ cg i_s i_e i3 i4 i5 i6,
        (if was_fast && (ack > c1.congestion.recover) then do
           let i7 ← seq.max64 c2.send_cold.loss_flight 1#u64
           let end_est ← lift (core.num.U64.saturating_add ack i7)
           let i8 ← seq.max64 end_est c2.send.max
           ok (c2.send, { c2.congestion with round_end := c2.send.max }, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64)
         else do
           let i7 ←
             if ((¬ was_fast) && (c2.send_cold.prev_loss_end != 0#u64)) &&
                 (ack >= c2.send_cold.prev_loss_end)
             then ok 0#u64 else ok c2.send_cold.prev_loss_end
           ok (c2.send, c2.congestion, c2.send_cold.prev_loss_start, i7,
             c2.send_cold.sack_resent, c2.send_cold.ep_seg_budget,
             c2.send_cold.ep_seg_sent, c2.send_cold.ep_round_end)) =
          ok (c2.send, cg, i_s, i_e, i3, i4, i5, i6) ∧
        (CongestionWf c2.congestion c2.cc.cubic → CongestionWf cg c2.cc.cubic) := by
      by_cases hwf_gt : (was_fast && decide (ack > c1.congestion.recover)) = true
      · simp only [hwf_gt, ↓reduceIte]
        obtain ⟨i7, hi7, -⟩ := max64_spec c2.send_cold.loss_flight 1#u64
        obtain ⟨i8, hi8, -⟩ := max64_spec (core.num.U64.saturating_add ack i7) c2.send.max
        rw [hi7, bind_ok, lift, bind_ok, hi8, bind_ok]
        exact ⟨_, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64, rfl, fun h => h⟩
      · simp only [hwf_gt, Bool.false_eq_true, ↓reduceIte]
        by_cases hclr : (((¬ was_fast) && (c2.send_cold.prev_loss_end != 0#u64)) &&
            decide (ack >= c2.send_cold.prev_loss_end)) = true
        · simp only [hclr, ↓reduceIte, bind_ok]
          exact ⟨c2.congestion, c2.send_cold.prev_loss_start, 0#u64, c2.send_cold.sack_resent,
            c2.send_cold.ep_seg_budget, c2.send_cold.ep_seg_sent, c2.send_cold.ep_round_end, rfl, fun h => h⟩
        · simp only [hclr, Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact ⟨c2.congestion, c2.send_cold.prev_loss_start, c2.send_cold.prev_loss_end, c2.send_cold.sack_resent,
            c2.send_cold.ep_seg_budget, c2.send_cold.ep_seg_sent, c2.send_cold.ep_round_end, rfl, fun h => h⟩
    obtain ⟨cg, i_s, i_e, i3, i4, i5, i6, hpl_eq, hcg_wf⟩ := hpl_step
    rw [hpl_eq, bind_ok, uncurry_apply_pair]
    set c2' : conn.Conn B E :=
      { c2 with
        send := c2.send, congestion := cg,
        send_cold := { c2.send_cold with
          prev_loss_start := i_s, prev_loss_end := i_e,
          sack_resent := i3, ep_seg_budget := i4,
          ep_seg_sent := i5, ep_round_end := i6 } }
    obtain ⟨c', hc', hc'eq, hdef', hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c2'
    refine ⟨c', hc', ?_, ?_, ?_, ?_, ?_, ?_, hsync'⟩
    · rw [hc'eq]; dsimp only [c2']; rw [hc2eq]
    · unfold SackBoardInv; rw [hc'eq]; dsimp only [c2']; rw [hc2eq]; dsimp only [c1, c0]; rw [huna_eq]; exact hinv_sack
    · rw [hc'eq]; dsimp only [c2']; rw [hc2eq]; dsimp only [c1, c0]; exact hcap_sack
    · rw [hc'eq]; dsimp only [c2']; rw [hc2eq]; exact hrtt'b
    · intro h; rw [hc'eq]; dsimp only [c2']; exact hcg_wf (hc2wf h)
    · rw [hdef']; dsimp only [c2']; rw [hc2eq]
  have hafter_rec : ∀ (r1 : congestion.Recovery) (was_fast : Bool), r1 = c1.congestion.recovery →
      ∃ c',
        (do
          let ep_s ←
            if was_fast && (ack >= c1.send_cold.ep_round_end) then ok 0#u64
            else ok c1.send_cold.ep_seg_sent
          let self2 ←
            if ece_block then
              if was_fast then
                if ack > c1.congestion.recover then do
                  let capped ← seq.min64 c1.congestion.cwnd c1.congestion.ssthresh
                  ok { c1 with
                    resend := conn.Resend.No,
                    congestion := { c1.congestion with
                      cwnd := capped, ssthresh := capped, duplicate_acks := 0#u64,
                      recovery := congestion.Recovery.None, round_end := c1.send.max },
                    send_cold := { c1.send_cold with ep_seg_sent := ep_s },
                    cc := { c1.cc with cubic := { c1.cc.cubic with epoch_active := false } } }
                else
                  arrive.Conn.recovery_acked bR bM eR eM
                    { c1 with
                      congestion := { c1.congestion with duplicate_acks := 0#u64, recovery := r1 },
                      send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
              else
                ok { c1 with
                  congestion := { c1.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
                  send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
            else do
              let self3 ←
                match c1.cc.algorithm with
                | congestion.Algorithm.Reno => do
                  let c_r ← congestion.new_ack { c1.congestion with recovery := r1 } acked una ack c1.send.max
                  ok { c1 with congestion := c_r, send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
                | congestion.Algorithm.Cubic =>
                  arrive.Conn.advance_una_cubic bR bM eR eM
                    { c1 with
                      congestion := { c1.congestion with recovery := r1 },
                      send_cold := { c1.send_cold with ep_seg_sent := ep_s } } ack acked c1.send.max
              if was_fast then arrive.Conn.recovery_acked bR bM eR eM self3 else ok self3
          let (s, cg, i, i1, i3, i4, i5, i6) ←
            if was_fast && (ack > c1.congestion.recover) then do
              let i7 ← seq.max64 self2.send_cold.loss_flight 1#u64
              let end_est ← lift (core.num.U64.saturating_add ack i7)
              let i8 ← seq.max64 end_est self2.send.max
              ok (self2.send, { self2.congestion with round_end := self2.send.max }, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64)
            else do
              let i7 ←
                if ((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
                    (ack >= self2.send_cold.prev_loss_end)
                then ok 0#u64 else ok self2.send_cold.prev_loss_end
              ok (self2.send, self2.congestion, self2.send_cold.prev_loss_start, i7,
                self2.send_cold.sack_resent, self2.send_cold.ep_seg_budget,
                self2.send_cold.ep_seg_sent, self2.send_cold.ep_round_end)
          conn.Conn.refresh_cold_mask bR bM eR eM
            { self2 with
              send := s, congestion := cg,
              send_cold := { self2.send_cold with
                prev_loss_start := i, prev_loss_end := i1,
                sack_resent := i3, ep_seg_budget := i4,
                ep_seg_sent := i5, ep_round_end := i6 } }) = ok c' ∧
        c' = { c with
          resend := c'.resend, congestion := c'.congestion, rtt := c'.rtt, retrans := c'.retrans,
          karn := c'.karn, reopen := c'.reopen, send_cold := c'.send_cold, sacked := c'.sacked,
          cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
        SackBoardInv lwE c' ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c' := by
    intro r1 was_fast hr1; subst hr1
    set ep_s := if was_fast && decide (ack >= c1.send_cold.ep_round_end) then 0#u64 else c1.send_cold.ep_seg_sent
    have hep_s : (if was_fast && (ack >= c1.send_cold.ep_round_end) then ok 0#u64
                  else ok c1.send_cold.ep_seg_sent) = ok ep_s := by
      by_cases h : (was_fast && decide (ack >= c1.send_cold.ep_round_end)) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, ep_s]
    rw [hep_s, bind_ok]
    have hc1_rec_eta : { c1.congestion with recovery := c1.congestion.recovery } = c1.congestion := rfl
    by_cases hece : ece_block = true
    · simp only [hece, ↓reduceIte]
      cases was_fast
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        set c2 : conn.Conn B E :=
          { c1 with
            congestion := { c1.congestion with duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
            send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
        exact hpost false c2 rfl (fun h => h)
      · simp only [↓reduceIte]
        by_cases hgt : ack > c1.congestion.recover
        · simp only [hgt, ↓reduceIte]
          obtain ⟨i0, hi0, -⟩ := min64_spec c1.congestion.cwnd c1.congestion.ssthresh
          rw [hi0, bind_ok, bind_ok]
          set c2 : conn.Conn B E :=
            { c1 with
              resend := conn.Resend.No,
              congestion := { c1.congestion with
                cwnd := i0, ssthresh := i0, duplicate_acks := 0#u64,
                recovery := congestion.Recovery.None, round_end := c1.send.max },
              send_cold := { c1.send_cold with ep_seg_sent := ep_s },
              cc := { c1.cc with cubic := { c1.cc.cubic with epoch_active := false } } }
          simpa only [hgt] using hpost true c2 rfl (fun h => h)
        · simp only [hgt, ↓reduceIte]
          set c1d : conn.Conn B E :=
            { c1 with
              congestion := { c1.congestion with duplicate_acks := 0#u64, recovery := c1.congestion.recovery },
              send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
          have hinv1d : SackBoardInv lwE c1d := by
            unfold SackBoardInv; dsimp only [c1d, c1, c0]; rw [huna_eq]; exact hinv_sack
          have hcap1d : (lwE.view c1d.sacked.rows).length < Usize.max := by
            dsimp only [c1d, c1, c0]; omega
          have hle1d : c1d.send.una.val ≤ c1d.send.max.val := by
            dsimp only [c1d, c1, c0]; rw [huna_eq]; exact hack_le_max
          have hspan1d : c1d.send.max.val - c1d.send.una.val ≤ 2 ^ 31 := by
            dsimp only [c1d, c1, c0]; rw [huna_eq]; exact hspan
          obtain ⟨c2, hc2, hc2eq, -, hwf2⟩ :=
            arrive_recovery_acked_spec lwE c1d hinv1d hcap1d hle1d hspan1d hmss
          dsimp only [c1d] at hc2
          rw [hc2, bind_ok]
          simpa only [hgt] using hpost true c2 (by rw [hc2eq]) (fun h => hwf2 h)
    · simp only [hece, Bool.false_eq_true, ↓reduceIte]
      have hafter3 : ∀ (c3 : conn.Conn B E),
          c3 = { c1 with congestion := c3.congestion, send_cold := c3.send_cold,
                         cc := { c1.cc with cubic := c3.cc.cubic } } →
          c3.congestion.mss = c.congestion.mss →
          (CongestionWf c.congestion c.cc.cubic → CongestionWf c3.congestion c3.cc.cubic) →
          ∃ c',
            (do
              let self2 ← if was_fast then arrive.Conn.recovery_acked bR bM eR eM c3 else ok c3
              let (s, cg, i, i1, i3, i4, i5, i6) ←
                if was_fast && (ack > c1.congestion.recover) then do
                  let i7 ← seq.max64 self2.send_cold.loss_flight 1#u64
                  let end_est ← lift (core.num.U64.saturating_add ack i7)
                  let i8 ← seq.max64 end_est self2.send.max
                  ok (self2.send, { self2.congestion with round_end := self2.send.max }, ack, i8, 0#u64, 0#u64, 0#u64, 0#u64)
                else do
                  let i7 ←
                    if ((¬ was_fast) && (self2.send_cold.prev_loss_end != 0#u64)) &&
                        (ack >= self2.send_cold.prev_loss_end)
                    then ok 0#u64 else ok self2.send_cold.prev_loss_end
                  ok (self2.send, self2.congestion, self2.send_cold.prev_loss_start, i7,
                    self2.send_cold.sack_resent, self2.send_cold.ep_seg_budget,
                    self2.send_cold.ep_seg_sent, self2.send_cold.ep_round_end)
              conn.Conn.refresh_cold_mask bR bM eR eM
                { self2 with
                  send := s, congestion := cg,
                  send_cold := { self2.send_cold with
                    prev_loss_start := i, prev_loss_end := i1,
                    sack_resent := i3, ep_seg_budget := i4,
                    ep_seg_sent := i5, ep_round_end := i6 } }) = ok c' ∧
            c' = { c with
              resend := c'.resend, congestion := c'.congestion, rtt := c'.rtt, retrans := c'.retrans,
              karn := c'.karn, reopen := c'.reopen, send_cold := c'.send_cold, sacked := c'.sacked,
              cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask } ∧
            SackBoardInv lwE c' ∧
            (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
            (RttProofs.tcp c'.rtt).Bounded ∧
            (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
            (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            SackColdSync c' := by
        intro c3 hc3eq hc3mss hc3wf
        cases was_fast
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hpost false c3 (by rw [hc3eq]) hc3wf
        · simp only [↓reduceIte]
          have hinv3 : SackBoardInv lwE c3 := by
            unfold SackBoardInv; rw [hc3eq]; dsimp only [c1, c0]; rw [huna_eq]; exact hinv_sack
          have hcap3 : (lwE.view c3.sacked.rows).length < Usize.max := by
            rw [hc3eq]; dsimp only [c1, c0]; omega
          have hle3 : c3.send.una.val ≤ c3.send.max.val := by
            rw [hc3eq]; dsimp only [c1, c0]; rw [huna_eq]; exact hack_le_max
          have hspan3 : c3.send.max.val - c3.send.una.val ≤ 2 ^ 31 := by
            rw [hc3eq]; dsimp only [c1, c0]; rw [huna_eq]; exact hspan
          obtain ⟨c2, hc2, hc2eq, -, hwf2⟩ :=
            arrive_recovery_acked_spec lwE c3 hinv3 hcap3 hle3 hspan3 (by rw [hc3mss]; exact hmss)
          rw [hc2, bind_ok]
          exact hpost true c2 (by rw [hc2eq]; dsimp only; rw [hc3eq]) (fun h => hwf2 (hc3wf h))
      rw [hc1_rec_eta]
      cases halg : c1.cc.algorithm with
      | Reno =>
        obtain ⟨cg, hcg, hm, -, -, -, -, -, hwf⟩ :=
          congestion_new_ack_spec c1.congestion acked una ack c1.send.max
        rw [hcg, bind_ok, bind_ok]
        have hres := hafter3 { c1 with congestion := cg, send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
          rfl hm (fun h => hwf _ h)
        have hcalg : c.cc.algorithm = congestion.Algorithm.Reno := halg
        simpa only [hcalg] using hres
      | Cubic =>
        set c1e : conn.Conn B E := { c1 with send_cold := { c1.send_cold with ep_seg_sent := ep_s } }
        obtain ⟨c3, hc3, hc3eq, hwf⟩ :=
          arrive_advance_una_cubic_spec bR bM eR eM c1e ack acked c1.send.max hmss hrtt'b
        rw [hc3, bind_ok]
        have hm : c3.congestion.mss = c.congestion.mss := by
          unfold arrive.Conn.advance_una_cubic at hc3
          obtain ⟨o, ho, hc3⟩ := bind_ok_inv hc3
          obtain ⟨rm, hrm, hc3⟩ := bind_ok_inv hc3
          obtain ⟨fl, hfl, hc3⟩ := bind_ok_inv hc3
          obtain ⟨u, hu, hc3⟩ := bind_ok_inv hc3
          obtain ⟨⟨cg, cb'⟩, hcc, hc3⟩ := bind_ok_inv hc3
          rw [← ok_inj hc3]
          obtain ⟨cg2, cb2, hcc2, hm2, -⟩ :=
            congestion_cubic_new_ack_spec c1e.congestion c1e.cc.cubic acked ack rm c1e.now
              ((u = 0#u64) && (fl < c1e.congestion.cwnd)) hmss
          rw [hcc] at hcc2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcc2)
          exact hm2
        have hres := hafter3 c3 (by rw [hc3eq]) hm hwf
        have hcalg : c.cc.algorithm = congestion.Algorithm.Cubic := halg
        simpa only [hcalg] using hres
  cases hrec : c1.congestion.recovery with
  | None =>
    simp only [bind_ok, uncurry_apply_pair]
    exact hafter_rec .None false hrec.symm
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair]
    exact hafter_rec .Fast true hrec.symm
  | Timeout =>
    simp only [bind_ok, uncurry_apply_pair]
    exact hafter_rec .Timeout false hrec.symm

/-- `left_handshake_edge` changes only `COLD_IW` of the cold mask: the bit
`k` of `(m &&& ~~~COLD_IW) ||| x` is `m`'s when `x` misses it. -/
private theorem edge_mask_bit (m x : U8) (k : Nat) (hx : x.val &&& k = 0) (hk : 247 &&& k = k) :
    (((m &&& ~~~conn.COLD_IW) ||| x).val &&& k) = (m.val &&& k) := by
  have hn : (~~~conn.COLD_IW : U8).val = 247 := by unfold conn.COLD_IW; decide
  rw [UScalar.val_or, UScalar.val_and, hn, Nat.and_or_distrib_right, hx, Nat.or_zero, Nat.and_assoc, hk]

theorem arrive_advance_una_inner_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) (ece_block : Bool)
    (hwf_tx : RingWf lwB c.send.buffer)
    (hinv_sack : SackBoardInv lwE c)
    (hcap_sack : (lwE.view c.sacked.rows).length < Usize.max)
    (hsack_sync : SackColdSync c)
    (hsend_ord : c.send.iss.val ≤ c.send.una.val ∧ c.send.una.val ≤ c.send.next.val ∧
      c.send.next.val ≤ c.send.max.val ∧ c.send.max.val < seq.LIMIT.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hack_lo : c.send.una.val ≤ ack.val)
    (hack_hi : ack.val ≤ c.send.max.val)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    let fin_at := match c.send.fin with | .Sent at_ => at_ | _ => seq.FAR
    let acked := min ack.val fin_at.val - max c.send.una.val (c.send.iss.val + 1)
    ∃ c', arrive.Conn.advance_una_inner bR bM eR eM c ack stamps ece_block = ok c' ∧
      c' = { c with
        changed := true
        resend := c'.resend
        timers := c'.timers
        send := { c.send with una := ack, next := c'.send.next, buffer := c'.send.buffer }
        congestion := c'.congestion
        rtt := c'.rtt
        retrans := c'.retrans
        karn := c'.karn
        reopen := c'.reopen
        send_cold := c'.send_cold
        sacked := c'.sacked
        cc := { c.cc with cubic := c'.cc.cubic }
        cold_mask := c'.cold_mask
        outstanding_since := c'.outstanding_since } ∧
      c'.send.next.val = max c.send.next.val ack.val ∧
      RingWf lwB c'.send.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.len.val = c.send.buffer.len.val - min acked c.send.buffer.len.val ∧
      ringBytes lwB c'.send.buffer = (ringBytes lwB c.send.buffer).drop (min acked c.send.buffer.len.val) ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      SackColdSync c' ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val
            (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) := by
  intro fin_at acked_nat
  unfold arrive.Conn.advance_una_inner
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have h1u : (1#u64).val = 1 := rfl
  obtain ⟨iss1, hiss1, hiss1v⟩ := ok_of_spec
    (UScalar.add_spec (x := c.send.iss) (y := 1#u64) (by rw [u64_scalar_max_val]; omega))
  obtain ⟨ts, hts, htsv⟩ := max64_spec c.send.una iss1
  obtain ⟨te, hte, htev⟩ := min64_spec ack fin_at
  obtain ⟨acked, hacked, hackedv⟩ := ok_of_spec (sub0_spec te ts)
  have hacked_eq : acked.val = acked_nat := by
    dsimp only [acked_nat]; rw [hackedv, htev, htsv, hiss1v, h1u]
  have hacked_le_span : acked.val ≤ 1073741826 := by rw [hacked_eq]; dsimp only [acked_nat]; omega
  have husize_ge : 2 ^ 32 - 1 ≤ Usize.max := usize_max_ge
  have hcast_ack : (UScalar.cast .Usize acked).val = acked.val :=
    cast_u64_usize acked (by omega)
  have hbuf_step : ∃ r,
      (if UScalar.cast .Usize acked >= c.send.buffer.len then
         ring.Ring.clear bR bM c.send.buffer
       else do
         let i2 ← lift (UScalar.cast .Usize acked)
         ring.Ring.consume bR bM c.send.buffer i2) = ok r ∧
      RingWf lwB r ∧
      r.storage = c.send.buffer.storage ∧
      r.len.val = c.send.buffer.len.val - min acked_nat c.send.buffer.len.val ∧
      ringBytes lwB r = (ringBytes lwB c.send.buffer).drop (min acked_nat c.send.buffer.len.val) := by
    by_cases hge : UScalar.cast .Usize acked >= c.send.buffer.len
    · have hgev : c.send.buffer.len.val ≤ acked_nat := by
        have : c.send.buffer.len.val ≤ (UScalar.cast .Usize acked).val := hge
        omega
      simp only [hge, ↓reduceIte]
      obtain ⟨r, hr, hst, -, hlen, hwf, hrb⟩ := ring_clear_spec lwB c.send.buffer hwf_tx
      refine ⟨r, hr, hwf, hst, by rw [hlen]; show 0 = _; omega, ?_⟩
      rw [hrb, Nat.min_eq_right hgev]
      symm; apply List.drop_eq_nil_of_le
      unfold ringBytes
      by_cases hcap0 : (lwB.view c.send.buffer.storage).length = 0
      · have hlen0 : c.send.buffer.len.val = 0 := (hwf_tx.2.2.2 hcap0).2
        simp [ringSlice, show (lwB.view c.send.buffer.storage).val.length = 0 from hcap0]
      · rw [ringSlice_length _ _ _ (by show 0 < (lwB.view c.send.buffer.storage).length; omega)]
    · have hltv : acked_nat < c.send.buffer.len.val := by
        have : ¬ c.send.buffer.len.val ≤ (UScalar.cast .Usize acked).val := hge
        omega
      simp only [hge, ↓reduceIte, lift, bind_ok]
      obtain ⟨r, hr, hst, hwf, hlen, -, hrb⟩ :=
        ring_consume_spec lwB c.send.buffer (UScalar.cast .Usize acked) hwf_tx
      refine ⟨r, hr, hwf, hst, ?_, ?_⟩
      · rw [hlen, hcast_ack, hacked_eq]
      · rw [hrb, hcast_ack, hacked_eq]
  obtain ⟨r_buf, hr_buf, hwf_r, hst_r, hlen_r, hrb_r⟩ := hbuf_step
  set nxt' := if c.send.next < ack then ack else c.send.next
  have hnxt'_eq : (if c.send.next < ack then ok ack else ok c.send.next) = ok nxt' := by
    by_cases h : c.send.next < ack <;> simp only [h, ↓reduceIte, nxt']
  have hnxt'_val : nxt'.val = max c.send.next.val ack.val := by
    dsimp only [nxt']
    by_cases h : c.send.next < ack
    · have : c.send.next.val < ack.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.send.next.val < ack.val := h; simp only [h, ↓reduceIte]; omega
  have hrtt_step : ∃ rtt0,
      (if c.send.una = c.send.iss then
         if ack > c.send.iss then fictionet_core.rtt.Tcp.begin_data c.rtt
         else ok c.rtt
       else ok c.rtt) = ok rtt0 ∧
      (RttProofs.tcp rtt0).Bounded := by
    by_cases hu : c.send.una = c.send.iss
    · simp only [hu, ↓reduceIte]
      by_cases ha : ack > c.send.iss
      · simp only [ha, ↓reduceIte]
        exact ok_of_spec ((RttProofs.tcp_bounds c.rtt_config hrtt_cfg).2.2.2.1 c.rtt hrtt_b)
      · simp only [ha, ↓reduceIte]; exact ⟨c.rtt, rfl, hrtt_b⟩
    · simp only [hu, ↓reduceIte]; exact ⟨c.rtt, rfl, hrtt_b⟩
  obtain ⟨rtt0, hrtt0, hrtt0_b⟩ := hrtt_step
  set c00 : conn.Conn B E :=
    { c with send := { c.send with una := ack, next := nxt', buffer := r_buf, fin := c.send.fin } }
  -- SND.UNA leaves ISS or ISS + 1: RTT measurement of data begins, and `COLD_IW`
  -- says whether SND.UNA = ISS + 1 (`left_handshake_edge`).
  have hedge_step : ∃ cm0 : U8,
      (if c.send.una ≤ iss1 then arrive.Conn.left_handshake_edge bR bM eR eM c00 c.send.una ack
       else ok c00) = ok { c00 with rtt := if c.send.una ≤ iss1 then rtt0 else c.rtt, cold_mask := cm0 } ∧
      (cm0 &&& conn.COLD_RX) = (c.cold_mask &&& conn.COLD_RX) ∧
      (cm0.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    by_cases hle : c.send.una ≤ iss1
    · simp only [hle, ↓reduceIte]
      unfold arrive.Conn.left_handshake_edge
      rw [show c00.send.iss = c.send.iss from rfl, show c00.rtt = c.rtt from rfl, hrtt0, bind_ok,
        hiss1, bind_ok]
      simp only [lift, bind_ok]
      have hcb : ∀ b : Bool, (UScalar.cast_fromBool .U8 b).val ≤ 1 := by intro b; cases b <;> decide
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 (decide (ack = iss1))) 3#i32
          (UScalar.size .U8) (by decide) (by decide) rfl)
      rw [hi4, bind_ok]
      have hsz : UScalar.size .U8 = 256 := by scalar_tac
      have hto : (3#i32).toNat = 3 := by decide
      have hi4c : i4.val = 0 ∨ i4.val = 8 := by
        rw [hi4v, hsz, hto, Nat.shiftLeft_eq]
        rcases (by have := hcb (decide (ack = iss1)); omega :
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 0 ∨
          (UScalar.cast_fromBool .U8 (decide (ack = iss1))).val = 1) with h0 | h0 <;> rw [h0] <;> decide
      refine ⟨_, rfl, ?_, ?_⟩
      · apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, UScalar.val_and]
        exact edge_mask_bit _ _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_RX <;> decide)
          (by unfold conn.COLD_RX; decide)
      · exact edge_mask_bit _ _ _ (by rcases hi4c with h | h <;> rw [h] <;> unfold conn.COLD_DEFERRED <;> decide)
          (by unfold conn.COLD_DEFERRED; decide)
    · simp only [hle, ↓reduceIte]
      exact ⟨c.cold_mask, rfl, rfl, rfl⟩
  obtain ⟨cm0, hedge, hcm0_rx, hcm0_def⟩ := hedge_step
  set rtt1 : fictionet_core.rtt.Tcp := if c.send.una ≤ iss1 then rtt0 else c.rtt
  have hrtt1_b : (RttProofs.tcp rtt1).Bounded := by
    dsimp only [rtt1]; split
    · exact hrtt0_b
    · exact hrtt_b
  set c0 : conn.Conn B E :=
    { c with
      send := { c.send with una := ack, next := nxt', buffer := r_buf, fin := c.send.fin }
      rtt := rtt1
      cold_mask := cm0 }
  have hpost : ∀ (c1 : conn.Conn B E),
      c1 = { c0 with
        resend := c1.resend, congestion := c1.congestion, rtt := c1.rtt, retrans := c1.retrans,
        karn := c1.karn, reopen := c1.reopen, send_cold := c1.send_cold, sacked := c1.sacked,
        cc := { c0.cc with cubic := c1.cc.cubic }, cold_mask := c1.cold_mask } →
      SackBoardInv lwE c1 →
      (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length →
      SackColdSync c1 →
      (RttProofs.tcp c1.rtt).Bounded →
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c1.congestion c1.cc.cubic) →
      (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      ∃ c' : conn.Conn B E,
        (if ack >= c1.send.max then do
           let i4 ← lift (c1.cold_mask &&& conn.COLD_RX)
           if i4 = 0#u8 then do
             let self2 ← conn.Conn.set_retransmit bR bM eR eM
               { c1 with retrans := { c1.retrans with probe_since := seq.FAR } } seq.FAR
             ok { self2 with changed := true }
           else if c1.ecn.timer_hold then
             if ece_block then do
               let i5 ← conn.Conn.rto_ms bR bM eR eM
                 { c1 with retrans := { c1.retrans with probe_since := seq.FAR } }
               let at_ ← lift (core.num.U64.saturating_add c1.now i5)
               if (c1.timers.retransmit = seq.FAR) || (at_ > c1.timers.retransmit) then do
                 let self2 ← conn.Conn.set_retransmit bR bM eR eM
                   { c1 with retrans := { c1.retrans with probe_since := seq.FAR } } at_
                 ok { self2 with changed := true }
               else ok { c1 with changed := true, retrans := { c1.retrans with probe_since := seq.FAR } }
             else ok { c1 with changed := true, retrans := { c1.retrans with probe_since := seq.FAR } }
           else do
             let self2 ← conn.Conn.set_retransmit bR bM eR eM
               { c1 with retrans := { c1.retrans with probe_since := seq.FAR } } seq.FAR
             ok { self2 with changed := true }
         else do
           let i4 ← conn.Conn.rto_ms bR bM eR eM
             { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } }
           let at_ ← lift (core.num.U64.saturating_add c1.now i4)
           let i5 ← lift (c1.cold_mask &&& conn.COLD_RX)
           let self2 ←
             if i5 = 0#u8 then
               conn.Conn.set_retransmit bR bM eR eM
                 { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } } at_
             else if c1.ecn.timer_hold then
               if c1.timers.retransmit = seq.FAR then
                 conn.Conn.set_retransmit bR bM eR eM
                   { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } } at_
               else if at_ > c1.timers.retransmit then
                 conn.Conn.set_retransmit bR bM eR eM
                   { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } } at_
               else ok { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } }
             else
               conn.Conn.set_retransmit bR bM eR eM
                 { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } } at_
           let b_idle ← alive.Conn.idle_on bR bM eR eM self2
           if b_idle then ok { self2 with changed := true, outstanding_since := self2.now }
           else ok { self2 with changed := true }) = ok c' ∧
        c' = { c with
          changed := true, resend := c'.resend, timers := c'.timers,
          send := { c.send with una := ack, next := c'.send.next, buffer := c'.send.buffer },
          congestion := c'.congestion, rtt := c'.rtt, retrans := c'.retrans,
          karn := c'.karn, reopen := c'.reopen, send_cold := c'.send_cold, sacked := c'.sacked,
          cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask,
          outstanding_since := c'.outstanding_since } ∧
        c'.send.next.val = max c.send.next.val ack.val ∧
        RingWf lwB c'.send.buffer ∧
        c'.send.buffer.storage = c.send.buffer.storage ∧
        c'.send.buffer.len.val = c.send.buffer.len.val - min acked_nat c.send.buffer.len.val ∧
        ringBytes lwB c'.send.buffer = (ringBytes lwB c.send.buffer).drop (min acked_nat c.send.buffer.len.val) ∧
        SackBoardInv lwE c' ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        SackColdSync c' ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
        c'.timers.ack = c.timers.ack ∧
        c'.timers.time_wait = c.timers.time_wait ∧
        c'.timers.persist = c.timers.persist ∧
        c'.timers.idle = c.timers.idle ∧
        (c'.timers.wake.val =
          min c'.timers.retransmit.val
            (min c'.timers.ack.val
              (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers) := by
    intro c1 hc1eq hinv1 hcap1 hsync1 hrtt1 hwf1 hdef1
    have hc1_now : c1.now = c.now := by rw [hc1eq]
    have hc1_tm : c1.timers = c.timers := by rw [hc1eq]
    have hc1_os : c1.outstanding_since = c.outstanding_since := by rw [hc1eq]
    set c1p : conn.Conn B E := { c1 with retrans := { c1.retrans with probe_since := seq.FAR } }
    have hfinish_c1p : ∀ (t : conn.Timers),
        t.ack = c.timers.ack → t.time_wait = c.timers.time_wait →
        t.persist = c.timers.persist → t.idle = c.timers.idle →
        (t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) ∨
         t = c.timers) →
        ∃ c' : conn.Conn B E,
          ok { c1p with changed := true, timers := t } = ok c' ∧
          c' = { c with
            changed := true, resend := c'.resend, timers := c'.timers,
            send := { c.send with una := ack, next := c'.send.next, buffer := c'.send.buffer },
            congestion := c'.congestion, rtt := c'.rtt, retrans := c'.retrans,
            karn := c'.karn, reopen := c'.reopen, send_cold := c'.send_cold, sacked := c'.sacked,
            cc := { c.cc with cubic := c'.cc.cubic }, cold_mask := c'.cold_mask,
            outstanding_since := c'.outstanding_since } ∧
          c'.send.next.val = max c.send.next.val ack.val ∧
          RingWf lwB c'.send.buffer ∧
          c'.send.buffer.storage = c.send.buffer.storage ∧
          c'.send.buffer.len.val = c.send.buffer.len.val - min acked_nat c.send.buffer.len.val ∧
          ringBytes lwB c'.send.buffer = (ringBytes lwB c.send.buffer).drop (min acked_nat c.send.buffer.len.val) ∧
          SackBoardInv lwE c' ∧
          (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
          SackColdSync c' ∧
          (RttProofs.tcp c'.rtt).Bounded ∧
          (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
          (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
          c'.timers.ack = c.timers.ack ∧
          c'.timers.time_wait = c.timers.time_wait ∧
          c'.timers.persist = c.timers.persist ∧
          c'.timers.idle = c.timers.idle ∧
          (c'.timers.wake.val =
            min c'.timers.retransmit.val
              (min c'.timers.ack.val
                (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
           c'.timers = c.timers) := by
      intro t hack_t htw_t hper_t hidle_t hwake_t
      refine ⟨_, rfl, by dsimp only [c1p]; rw [hc1eq], by dsimp only [c1p]; rw [hc1eq]; exact hnxt'_val,
        by dsimp only [c1p]; rw [hc1eq]; exact hwf_r,
        by dsimp only [c1p]; rw [hc1eq]; exact hst_r,
        by dsimp only [c1p]; rw [hc1eq]; exact hlen_r,
        by dsimp only [c1p]; rw [hc1eq]; exact hrb_r,
        hinv1, hcap1, hsync1, hrtt1, hwf1, hdef1, Or.inl hc1_os,
        hack_t, htw_t, hper_t, hidle_t, hwake_t⟩
    by_cases hge : ack >= c1.send.max
    · simp only [hge, ↓reduceIte, lift, bind_ok]
      by_cases hrx : (c1.cold_mask &&& conn.COLD_RX) = 0#u8
      · simp only [hrx, ↓reduceIte]
        obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c1p seq.FAR
        dsimp only [c1p] at ht
        rw [ht, bind_ok]
        exact hfinish_c1p t (by rw [hack]; dsimp only [c1p]; rw [hc1_tm])
          (by rw [htw]; dsimp only [c1p]; rw [hc1_tm]) (by rw [hper]; dsimp only [c1p]; rw [hc1_tm])
          (by rw [hidle]; dsimp only [c1p]; rw [hc1_tm])
          (Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake))
      · simp only [hrx, ↓reduceIte]
        by_cases hth : c1.ecn.timer_hold = true
        · simp only [hth, ↓reduceIte]
          by_cases heb : ece_block = true
          · simp only [heb, ↓reduceIte]
            obtain ⟨rto_v, hrto, -⟩ := conn_rto_ms_spec bR bM eR eM c1p
            dsimp only [c1p] at hrto
            rw [hrto, bind_ok]
            set at_ := core.num.U64.saturating_add c1.now rto_v
            by_cases hset : ((c1.timers.retransmit = seq.FAR) || (at_ > c1.timers.retransmit)) = true
            · simp only [hset, ↓reduceIte]
              obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c1p at_
              dsimp only [c1p] at ht
              rw [ht, bind_ok]
              exact hfinish_c1p t (by rw [hack]; dsimp only [c1p]; rw [hc1_tm])
                (by rw [htw]; dsimp only [c1p]; rw [hc1_tm]) (by rw [hper]; dsimp only [c1p]; rw [hc1_tm])
                (by rw [hidle]; dsimp only [c1p]; rw [hc1_tm])
                (Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake))
            · simp only [hset, Bool.false_eq_true, ↓reduceIte]
              exact hfinish_c1p c1.timers (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (Or.inr hc1_tm)
          · simp only [heb, Bool.false_eq_true, ↓reduceIte]
            exact hfinish_c1p c1.timers (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (Or.inr hc1_tm)
        · simp only [hth, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c1p seq.FAR
          dsimp only [c1p] at ht
          rw [ht, bind_ok]
          exact hfinish_c1p t (by rw [hack]; dsimp only [c1p]; rw [hc1_tm])
            (by rw [htw]; dsimp only [c1p]; rw [hc1_tm]) (by rw [hper]; dsimp only [c1p]; rw [hc1_tm])
            (by rw [hidle]; dsimp only [c1p]; rw [hc1_tm])
            (Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake))
    · simp only [hge, ↓reduceIte]
      set c1u : conn.Conn B E := { c1 with retrans := { c1.retrans with una_since := c1.now, r1_advised := false } }
      obtain ⟨rto_v, hrto, -⟩ := conn_rto_ms_spec bR bM eR eM c1u
      set at_ := core.num.U64.saturating_add c1.now rto_v
      dsimp only [c1u, at_] at hrto
      rw [hrto, bind_ok, lift, bind_ok, lift, bind_ok]
      have hset_step : ∃ t : conn.Timers,
          (if (c1.cold_mask &&& conn.COLD_RX) = 0#u8 then
             conn.Conn.set_retransmit bR bM eR eM c1u at_
           else if c1.ecn.timer_hold then
             if c1.timers.retransmit = seq.FAR then
               conn.Conn.set_retransmit bR bM eR eM c1u at_
             else if at_ > c1.timers.retransmit then
               conn.Conn.set_retransmit bR bM eR eM c1u at_
             else ok c1u
           else
             conn.Conn.set_retransmit bR bM eR eM c1u at_) = ok { c1u with timers := t } ∧
          t.ack = c.timers.ack ∧ t.time_wait = c.timers.time_wait ∧
          t.persist = c.timers.persist ∧ t.idle = c.timers.idle ∧
          (t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) ∨
           t = c.timers) := by
        obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c1u at_
        have hok_t : conn.Conn.set_retransmit bR bM eR eM c1u at_ = ok { c1u with timers := t } := ht
        have ht_props : t.ack = c.timers.ack ∧ t.time_wait = c.timers.time_wait ∧
            t.persist = c.timers.persist ∧ t.idle = c.timers.idle ∧
            (t.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) ∨
             t = c.timers) :=
          ⟨by rw [hack]; dsimp only [c1u]; rw [hc1_tm],
           by rw [htw]; dsimp only [c1u]; rw [hc1_tm],
           by rw [hper]; dsimp only [c1u]; rw [hc1_tm],
           by rw [hidle]; dsimp only [c1u]; rw [hc1_tm],
           Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake)⟩
        by_cases hrx : (c1.cold_mask &&& conn.COLD_RX) = 0#u8
        · simp only [hrx, ↓reduceIte]; exact ⟨t, hok_t, ht_props⟩
        · simp only [hrx, ↓reduceIte]
          by_cases hth : c1.ecn.timer_hold = true
          · simp only [hth, ↓reduceIte]
            by_cases hfar : c1.timers.retransmit = seq.FAR
            · simp only [hfar, ↓reduceIte]; exact ⟨t, hok_t, ht_props⟩
            · simp only [hfar, ↓reduceIte]
              by_cases hgt : at_ > c1.timers.retransmit
              · simp only [hgt, ↓reduceIte]; exact ⟨t, hok_t, ht_props⟩
              · simp only [hgt, ↓reduceIte]
                exact ⟨c1u.timers, rfl, by dsimp only [c1u]; rw [hc1_tm],
                  by dsimp only [c1u]; rw [hc1_tm], by dsimp only [c1u]; rw [hc1_tm],
                  by dsimp only [c1u]; rw [hc1_tm], Or.inr (by dsimp only [c1u]; exact hc1_tm)⟩
          · simp only [hth, Bool.false_eq_true, ↓reduceIte]; exact ⟨t, hok_t, ht_props⟩
      obtain ⟨t, ht_eq, hack_t, htw_t, hper_t, hidle_t, hwake_t⟩ := hset_step
      dsimp only [c1u, at_] at ht_eq
      rw [ht_eq, bind_ok, alive_idle_on_spec, bind_ok]
      cases hid : c1.idle with
      | Off =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_, by rw [hc1eq]; exact hnxt'_val, by rw [hc1eq]; exact hwf_r,
          by rw [hc1eq]; exact hst_r, by rw [hc1eq]; exact hlen_r, by rw [hc1eq]; exact hrb_r,
          hinv1, hcap1, hsync1, hrtt1, hwf1, hdef1, Or.inl hc1_os,
          hack_t, htw_t, hper_t, hidle_t, hwake_t⟩
        rw [← hid, hc1eq]
      | On =>
        simp only [↓reduceIte]
        refine ⟨_, rfl, ?_, by rw [hc1eq]; exact hnxt'_val, by rw [hc1eq]; exact hwf_r,
          by rw [hc1eq]; exact hst_r, by rw [hc1eq]; exact hlen_r, by rw [hc1eq]; exact hrb_r,
          hinv1, hcap1, hsync1, hrtt1, hwf1, hdef1, Or.inr hc1_now,
          hack_t, htw_t, hper_t, hidle_t, hwake_t⟩
        rw [← hid, hc1eq]
  simp only [lift, bind_ok] at hr_buf
  cases hf : c.send.fin <;>
    (rw [bind_ok, uncurry_apply_pair, hiss1, bind_ok, hts, bind_ok];
     dsimp only [fin_at] at hte; rw [hf] at hte;
     rw [hte, bind_ok, hacked, bind_ok, lift, bind_ok, bind_ok, hr_buf, bind_ok, hnxt'_eq, bind_ok];
     rw [← hf]
     rw [show ({ c with send := { c.send with una := ack, next := nxt', buffer := r_buf, fin := c.send.fin } } :
       conn.Conn B E) = c00 from rfl]
     rw [hedge, bind_ok, lift, bind_ok]
     by_cases hcold : (((c0.cold_mask &&& conn.COLD_RX) != 0#u8) || ece_block) = true
     · simp only [hcold, ↓reduceIte]
       obtain ⟨c1, hc1, hc1eq, hinv1, hcap1, hrtt1, hwf1, hdef1, hsync1⟩ :=
         arrive_advance_una_cold_spec lwE c0 c.send.una ack acked stamps ece_block
           hinv_sack hcap_sack rfl hack_lo hack_hi (by dsimp only [c0]; omega) hmss hrtt_cfg hrtt1_b
       dsimp only [c0] at hc1
       rw [hc1, bind_ok]
       exact hpost c1 hc1eq hinv1 hcap1 hsync1 hrtt1 hwf1 (hdef1.trans hcm0_def)
     · simp only [hcold, Bool.false_eq_true, ↓reduceIte]
       have hrx0 : (c.cold_mask &&& conn.COLD_RX) = 0#u8 := by
         simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hcold
         rw [← hcm0_rx]; exact hcold.1
       have hsack0 : c.sacked.len = 0#usize := hsack_sync hrx0
       obtain ⟨rtt', ka, hsamp, hrtt'b⟩ := arrive_sample_from_ack_spec bR bM eR eM c0 stamps ack hrtt_cfg hrtt1_b
       dsimp only [c0] at hsamp
       rw [hsamp, bind_ok]
       set c2 : conn.Conn B E := { c0 with rtt := rtt', karn := { c0.karn with active := ka } }
       have hinv2 : SackBoardInv lwE c2 := sackBoardInv_of_empty lwE c2 hsack0
       have hsync2 : SackColdSync c2 := fun _ => hsack0
       cases hrc : c2.congestion.recovery with
       | Fast =>
         simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
         have heta : { c2 with congestion := { c2.congestion with recovery := .Fast } } = c2 := by
           have : { c2.congestion with recovery := .Fast } = c2.congestion := by rw [← hrc]
           rw [this]
         rw [heta]
         obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hwf1⟩ :=
           arrive_recovery_ack_spec lwE c2 acked ack hinv2 hcap_sack hack_hi (by dsimp only [c2, c0]; omega) hmss
         rw [hc1, bind_ok]
         exact hpost c1 (by rw [hc1eq]) (by unfold SackBoardInv; rw [hc1eq]; exact hinv2)
           (by rw [hc1eq]) (hsync1 hsync2)
           (by rw [hc1eq]; exact hrtt'b) hwf1 (hdef1.trans hcm0_def)
       | None =>
         simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
         have heta : { c2.congestion with recovery := .None } = c2.congestion := by rw [← hrc]
         rw [heta]
         obtain ⟨cg, hcg, -, -, -, -, -, -, -, -, hwf1⟩ :=
           congestion_open_ack_spec c2.congestion acked c.send.una c2.send.max
         rw [hcg, bind_ok, bind_ok]
         exact hpost { c2 with congestion := cg } rfl hinv2 rfl hsync2 hrtt'b (fun h => hwf1 _ h) hcm0_def
       | Timeout =>
         simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
         have heta : { c2.congestion with recovery := .Timeout } = c2.congestion := by rw [← hrc]
         rw [heta]
         obtain ⟨cg, hcg, -, -, -, -, -, -, -, -, hwf1⟩ :=
           congestion_open_ack_spec c2.congestion acked c.send.una c2.send.max
         rw [hcg, bind_ok, bind_ok]
         exact hpost { c2 with congestion := cg } rfl hinv2 rfl hsync2 hrtt'b (fun h => hwf1 _ h) hcm0_def)

theorem arrive_advance_una_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (hwf_tx : RingWf lwB c.send.buffer)
    (hinv_sack : SackBoardInv lwE c)
    (hcap_sack : (lwE.view c.sacked.rows).length < Usize.max)
    (hsack_sync : SackColdSync c)
    (hsend_ord : c.send.iss.val ≤ c.send.una.val ∧ c.send.una.val ≤ c.send.next.val ∧
      c.send.next.val ≤ c.send.max.val ∧ c.send.max.val < seq.LIMIT.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hack_lo : c.send.una.val ≤ ack.val)
    (hack_hi : ack.val ≤ c.send.max.val)
    (hmss : c.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.rtt).Bounded) :
    let fin_at := match c.send.fin with | .Sent at_ => at_ | _ => seq.FAR
    let acked := min ack.val fin_at.val - max c.send.una.val (c.send.iss.val + 1)
    ∃ c', arrive.Conn.advance_una bR bM eR eM c ack stamps = ok c' ∧
      c' = { c with
        changed := true
        resend := c'.resend
        timers := c'.timers
        send := { c.send with una := ack, next := c'.send.next, buffer := c'.send.buffer }
        congestion := c'.congestion
        rtt := c'.rtt
        retrans := c'.retrans
        karn := c'.karn
        reopen := c'.reopen
        send_cold := c'.send_cold
        sacked := c'.sacked
        cc := { c.cc with cubic := c'.cc.cubic }
        cold_mask := c'.cold_mask
        outstanding_since := c'.outstanding_since } ∧
      c'.send.next.val = max c.send.next.val ack.val ∧
      RingWf lwB c'.send.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.len.val = c.send.buffer.len.val - min acked c.send.buffer.len.val ∧
      ringBytes lwB c'.send.buffer = (ringBytes lwB c.send.buffer).drop (min acked c.send.buffer.len.val) ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      SackColdSync c' ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      (CongestionWf c.congestion c.cc.cubic → CongestionWf c'.congestion c'.cc.cubic) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val
            (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) := by
  unfold arrive.Conn.advance_una
  exact arrive_advance_una_inner_spec lwB lwE c ack stamps false hwf_tx hinv_sack hcap_sack hsack_sync
    hsend_ord hspan hack_lo hack_hi hmss hrtt_cfg hrtt_b

/-! ## The prior fast-recovery sequence span

The timeout saves the window `[recover + 1, SND.MAX + max(loss_flight, 1))`
of the episode it ends. Inside an episode SND.UNA is at most `recover + 1`
(the active-episode clause of `cong_sync`), so the window's width is at most
the outstanding span plus the saved loss flight. Either second bound below
closes the width under 2^31 against the slot invariant's outstanding span
bound of 1073741826. -/

/-- The saved window's width with the saved loss flight at most 1073741821. -/
theorem fast_span_of_saved_flight {B E : Type} (row : conn.Conn B E)
    (unaRecover : row.send.una.val ≤ row.congestion.recover.val + 1)
    (span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (savedFlight : row.send_cold.loss_flight.val ≤ 1073741821) :
    row.send.max.val + max row.send_cold.loss_flight.val 1 -
      (row.congestion.recover.val + 1) < 2147483648 := by
  omega

/-- The saved window's width with SND.MAX at most 1073741821 past the
recovery endpoint and the saved loss flight within the span bound. -/
theorem fast_span_of_max_past_recover {B E : Type} (row : conn.Conn B E)
    (pastRecover : row.send.max.val - (row.congestion.recover.val + 1) ≤ 1073741821)
    (savedFlight : row.send_cold.loss_flight.val ≤ 1073741826) :
    row.send.max.val + max row.send_cold.loss_flight.val 1 -
      (row.congestion.recover.val + 1) < 2147483648 := by
  omega

/-- The saved window's width is exactly the sequence space from the loss
entry's SND.UNA to the current SND.MAX: at entry `recover + 1` is SND.MAX and
the saved loss flight is SND.MAX - SND.UNA (`duplicate`, arrive.rs 1606). -/
theorem fast_span_from_entry (maxNow maxEntry unaEntry recover lossFlight : Nat)
    (entryOrder : unaEntry < maxEntry) (recoverAt : recover + 1 = maxEntry)
    (flightAt : lossFlight = maxEntry - unaEntry) :
    maxNow + max lossFlight 1 - (recover + 1) = maxNow - unaEntry := by
  omega

section

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

/-- The timeout's `episodeSpan` premise from the row match, the slot
invariant's outstanding span bound and the saved loss flight bound: in Fast
recovery `cong_sync` has an active loss episode, and inside it SND.UNA is at
most `recover + 1`. -/
theorem episode_span_of_saved_flight {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (establishedNow : established inc.agreed inc.proto = true)
    (span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (savedFlight : row.send_cold.loss_flight.val ≤ 1073741821) :
    row.congestion.recovery = .Fast →
      row.send.max.val + max row.send_cold.loss_flight.val 1 -
        (row.congestion.recover.val + 1) < 2147483648 := by
  intro fast
  obtain ⟨_, _, _, _, _, wasFast, wasRecovering, activeEpisode, _⟩ :=
    hrm.cong_sync four establishedNow
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases wasFast.mp fast with recovering | episode
    · exact wasRecovering recovering
    · exact episode
  obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp active
  obtain ⟨_, _, unaRecover, _⟩ := activeEpisode ep hep
  exact fast_span_of_saved_flight row unaRecover span savedFlight

end

#print axioms episode_span_of_saved_flight
#print axioms fast_span_of_saved_flight
#print axioms fast_span_of_max_past_recover
#print axioms fast_span_from_entry
#print axioms largest_window_spec
#print axioms refresh_cold_mask_sack_sync_spec
#print axioms congestion_open_ack_spec
#print axioms congestion_recovery_ack_spec
#print axioms congestion_new_ack_spec
#print axioms congestion_covers_spec
#print axioms congestion_duplicate_ack_spec
#print axioms congestion_cubic_w_max_update_spec
#print axioms congestion_cubic_on_loss_spec
#print axioms congestion_cubic_on_ece_spec
#print axioms congestion_cubic_k_ms_spec
#print axioms congestion_cubic_update_est_spec
#print axioms congestion_cubic_w_spec
#print axioms congestion_cubic_target_spec
#print axioms congestion_cubic_new_ack_spec
#print axioms congestion_cubic_duplicate_ack_spec
#print axioms arrive_handle_ece_spec
#print axioms arrive_recovery_acked_spec
#print axioms arrive_recovery_ack_spec
#print axioms arrive_duplicate_spec
#print axioms arrive_advance_una_cubic_spec
#print axioms arrive_advance_una_cold_spec
#print axioms arrive_advance_una_inner_spec
#print axioms arrive_advance_una_spec

end TcpLayerTopDataCong
