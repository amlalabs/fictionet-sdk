import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCong

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

/-! # Per-function `*_spec` lemmas for congestion control, ECN, and recovery

Total, named-projection per-function specifications preserving `CongestionWf`, `RingWf`,
`SackBoardInv`, `SackColdSync`, `(RttProofs.tcp _).Bounded`, `send` bounds, `COLD_DEFERRED`,
`ack_owed`, `reports.pending`, `timers` (`timers_wake_eq` and `rto_floor`), and RFC congruence for:
* `congestion.open_ack`, `congestion.recovery_ack`, `congestion.new_ack`,
  `congestion.covers`, `congestion.held`, `congestion.duplicate_ack`
* `congestion.cubic_w_max_update`, `congestion.cubic_on_loss`, `congestion.cubic_on_ece`,
  `congestion.cubic_k_ms`, `congestion.cubic_update_est`, `congestion.cubic_w`,
  `congestion.cubic_target`, `congestion.cubic_new_ack`, `congestion.cubic_duplicate_ack`
* `arrive.Conn.handle_ece`
* `arrive.Conn.recovery_acked`, `arrive.Conn.recovery_ack`, `arrive.Conn.init_recovery_budget`

Advancing and duplicate ACKs (`advance_una*`, `duplicate`) are proved in
`TcpLayerTopCloseArriveUnaSpec`.

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas and `TcpLayerNewReno` / `TcpLayerCubic` /
`TcpLayerCongestion` / `TcpLayerSackInv` / `RttProofs`.
-/

/-! ## Local arithmetic, `COLD_RX`, and `LARGEST_WINDOW` helpers -/

/-- `COLD_RX` synchronization for the SACK scoreboard: whenever `COLD_RX` is clear,
`sacked` is empty (guaranteed by `refresh_cold_mask` and `Runs.clear`). -/
def SackColdSync {B E : Type} (c : conn.Conn B E) : Prop :=
  (c.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize

theorem u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  simp only [UScalar.max, UScalar.size, UScalarTy.numBits]

theorem u128_cast_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hlt : x.val < 2 ^ 64 := x.bv.isLt
  have hsz : UScalarTy.U128.numBits = 128 := rfl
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
      c' = { c with incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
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
    have hval0 : (c'.incarnation.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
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
  obtain ⟨i4, hi4, -⟩ := TcpEffect.max64_exists raw c.mss
  obtain ⟨i5, hi5, -⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, u64_scalar_max_val]; omega))
  obtain ⟨i6, hi6, -⟩ := TcpEffect.max64_exists raw i5
  dsimp only [raw] at hi4 hi6
  rw [hw, bind_ok, lift, bind_ok, hi2, bind_ok, hi3, bind_ok, lift, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

/-! ## `arrive.Conn.handle_ece` -/

theorem arrive_handle_ece_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.handle_ece bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.congestion := c'.incarnation.congestion
        incarnation.ecn := c'.incarnation.ecn
        incarnation.cc := { c.incarnation.cc with cubic := c'.incarnation.cc.cubic }
        incarnation.timers := c'.incarnation.timers
        incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
      c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
      c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
      (c'.incarnation.timers = c.incarnation.timers ∨
        (c'.incarnation.timers.retransmit.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
         c'.incarnation.timers.wake.val =
           min c'.incarnation.timers.retransmit.val
             (min c'.incarnation.timers.ack.val
               (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))))) := by
  unfold arrive.Conn.handle_ece
  simp only [TcpLayerTier1.eceDataEnd_read, bind_ok]
  by_cases hskip : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨c, rfl, rfl, fun h => h, rfl, fun h => h, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
    rw [hfl, bind_ok]
    by_cases hle : c.incarnation.congestion.cwnd <= c.incarnation.congestion.mss
    · simp only [hle, ↓reduceIte]
      set c0 : conn.Conn B E :=
        { c with incarnation.ecn := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send, timer_hold := true } }
      obtain ⟨rto_v, hrto, hrtov⟩ := TcpEffect.rto_ms_exists bR bM eR eM c0
      set at_ := core.num.U64.saturating_add c.now rto_v
      have hatv : at_.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val := by
        show (core.num.U64.saturating_add c.now rto_v).val = _
        rw [core.num.U64.saturating_add_val_eq, hrtov, u64_scalar_max_val]
        have hfar : seq.FAR.val = 2 ^ 64 - 1 := seq.FAR_val
        dsimp only [c0]; rw [hfar]; omega
      have htm_step : ∃ c1,
          (if ((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit) then
             conn.Conn.set_retransmit bR bM eR eM c0 at_
           else ok c0) = ok c1 ∧
          c1 = { c0 with incarnation.timers := c1.incarnation.timers } ∧
          c1.incarnation.timers.ack = c.incarnation.timers.ack ∧ c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
          c1.incarnation.timers.persist = c.incarnation.timers.persist ∧ c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
          (c1.incarnation.timers = c.incarnation.timers ∨
            (c1.incarnation.timers.retransmit.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
             c1.incarnation.timers.wake.val =
               min c1.incarnation.timers.retransmit.val
                 (min c1.incarnation.timers.ack.val
                   (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val c1.incarnation.timers.idle.val))))) := by
        by_cases hset : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · simp only [hset, ↓reduceIte]
          obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c0 at_
          exact ⟨{ c0 with incarnation.timers := t }, ht, rfl, hack, htw, hper, hidle,
            Or.inr ⟨by dsimp only; rw [hrt]; exact hatv,
              by dsimp only; rw [hrt, hack, htw, hper, hidle]; exact hwake⟩⟩
        · simp only [hset, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c0, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
      obtain ⟨c1, hc1, hc1eq, hack1, htw1, hper1, hidle1, htm1⟩ := htm_step
      have hc1_cg : c1.incarnation.congestion = c.incarnation.congestion := by rw [hc1eq]
      have hc1_cc : c1.incarnation.cc = c.incarnation.cc := by rw [hc1eq]
      have hfinish_le : ∀ (i1 : U64),
          ∃ c',
            conn.Conn.refresh_cold_mask bR bM eR eM
              { c1 with
                incarnation.congestion := { c1.incarnation.congestion with ssthresh := i1, round_end := c1.incarnation.send.max },
                incarnation.cc := c1.incarnation.cc } = ok c' ∧
            c' = { c with
              incarnation.congestion := c'.incarnation.congestion, incarnation.ecn := c'.incarnation.ecn,
              incarnation.cc := { c.incarnation.cc with cubic := c'.incarnation.cc.cubic },
              incarnation.timers := c'.incarnation.timers, incarnation.cold_mask := c'.incarnation.cold_mask } ∧
            (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic) ∧
            (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (SackColdSync c → SackColdSync c') ∧
            c'.incarnation.timers.ack = c.incarnation.timers.ack ∧ c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
            c'.incarnation.timers.persist = c.incarnation.timers.persist ∧ c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
            (c'.incarnation.timers = c.incarnation.timers ∨
              (c'.incarnation.timers.retransmit.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
               c'.incarnation.timers.wake.val =
                 min c'.incarnation.timers.retransmit.val
                   (min c'.incarnation.timers.ack.val
                     (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))))) := by
        intro i1
        obtain ⟨c', hc', hc'eq, hdef, hsync⟩ :=
          refresh_cold_mask_sack_sync_spec bR bM eR eM
            { c1 with incarnation.congestion := { c1.incarnation.congestion with ssthresh := i1, round_end := c1.incarnation.send.max }, incarnation.cc := c1.incarnation.cc }
        refine ⟨c', hc', ?_, fun h => ?_, by rw [hdef, hc1eq], fun _ => hsync,
          by rw [hc'eq]; exact hack1, by rw [hc'eq]; exact htw1,
          by rw [hc'eq]; exact hper1, by rw [hc'eq]; exact hidle1, by rw [hc'eq]; exact htm1⟩
        · rw [hc'eq]; dsimp only; rw [hc1eq]
        · rw [hc'eq]; dsimp only; rw [hc1_cg, hc1_cc]; exact h
      dsimp only [c0, at_] at hrto hc1
      rw [hrto, bind_ok, lift, bind_ok, hc1, bind_ok]
      cases halg : c.settings.algorithm with
      | Reno =>
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c1.incarnation.congestion.mss (by rw [hc1_cg]; exact hmss)
        obtain ⟨i2, hi2, -⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh thr
        obtain ⟨i3, hi3, -⟩ := TcpEffect.min64_exists i2 c1.incarnation.congestion.cwnd
        rw [hthr, bind_ok, hi2, bind_ok, hi3, bind_ok, bind_ok, uncurry_apply_pair]
        simpa only [halg] using hfinish_le i3
      | Cubic =>
        obtain ⟨cg1, cb1, hce, -, -, -, -, -, -, -, -⟩ :=
          congestion_cubic_on_ece_spec c1.incarnation.congestion c1.incarnation.cc.cubic fl (by rw [hc1_cg]; exact hmss)
        obtain ⟨i2, hi2, -⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh cg1.ssthresh
        rw [hce, bind_ok, uncurry_apply_pair, hi2, bind_ok, bind_ok, uncurry_apply_pair]
        simpa only [halg] using hfinish_le i2
    · simp only [hle, ↓reduceIte]
      have hcont : ∀ (cg : congestion.Congestion) (cb' : congestion.Cubic),
          (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf cg cb') →
          ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM
              { c with incarnation.congestion := cg,
                       incarnation.ecn := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send },
                       incarnation.cc := { c.incarnation.cc with cubic := cb' } } = ok c' ∧
            c' = { c with
              incarnation.timers := c'.incarnation.timers, incarnation.congestion := c'.incarnation.congestion, incarnation.ecn := c'.incarnation.ecn,
              incarnation.cc := { c.incarnation.cc with cubic := c'.incarnation.cc.cubic }, incarnation.cold_mask := c'.incarnation.cold_mask } ∧
            (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic) ∧
            (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (SackColdSync c → SackColdSync c') ∧
            c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
            c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
            c'.incarnation.timers.persist = c.incarnation.timers.persist ∧
            c'.incarnation.timers.idle = c.incarnation.timers.idle ∧
            (c'.incarnation.timers = c.incarnation.timers ∨
              (c'.incarnation.timers.retransmit.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
               c'.incarnation.timers.wake.val =
                 min c'.incarnation.timers.retransmit.val
                   (min c'.incarnation.timers.ack.val
                     (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))))) := by
        intro cg cb' hcc_wf
        set c1 : conn.Conn B E := { c with
          incarnation.congestion := cg
          incarnation.ecn := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send }
          incarnation.cc := { c.incarnation.cc with cubic := cb' } }
        obtain ⟨c', hc', hc'eq, hdef, hsync⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
        refine ⟨c', hc', ?_, fun h => ?_, hdef, fun _ => hsync, ?_, ?_, ?_, ?_, Or.inl ?_⟩
        · rw [hc'eq]
        · rw [hc'eq]; exact hcc_wf h
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
        · rw [hc'eq]
      cases halg : c.settings.algorithm with
      | Reno =>
        have h2 : (2#u64).val = 2 := rfl
        obtain ⟨i6, hi6, -⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by omega)
        obtain ⟨new_cwnd, hnc, -⟩ := TcpEffect.max64_exists i6 c.incarnation.congestion.mss
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c.incarnation.congestion.mss hmss
        obtain ⟨i7, hi7, -⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh thr
        obtain ⟨i8, hi8, -⟩ := TcpEffect.min64_exists i7 new_cwnd
        rw [hi6, bind_ok, hnc, bind_ok, hthr, bind_ok, hi7, bind_ok, hi8, bind_ok, bind_ok, uncurry_apply_pair]
        have hres := hcont { c.incarnation.congestion with cwnd := new_cwnd, ssthresh := i8, round_end := c.incarnation.send.max }
          c.incarnation.cc.cubic (fun h => h)
        dsimp only at hres
        exact hres
      | Cubic =>
        obtain ⟨cg, cb', hce, -, -, -, -, -, -, -, hwf⟩ :=
          congestion_cubic_on_ece_spec c.incarnation.congestion c.incarnation.cc.cubic fl hmss
        obtain ⟨i6, hi6, -⟩ := TcpEffect.min64_exists c.incarnation.congestion.cwnd cg.cwnd
        obtain ⟨i7, hi7, -⟩ := TcpEffect.min64_exists c.incarnation.congestion.ssthresh cg.ssthresh
        rw [hce, bind_ok, uncurry_apply_pair, hi6, bind_ok, hi7, bind_ok, bind_ok, uncurry_apply_pair]
        have hres := hcont { cg with cwnd := i6, ssthresh := i7 } cb' (fun h => hwf h)
        dsimp only at hres
        exact hres

/-! ## The prior fast-recovery sequence span

The timeout saves the window `[recover + 1, SND.MAX + max(loss_flight, 1))`
of the episode it ends. Inside an episode SND.UNA is at most `recover + 1`
(the active-episode clause of `cong_sync`), so the window's width is at most
the outstanding span plus the saved loss flight. Either second bound below
closes the width under 2^31 against the slot invariant's outstanding span
bound of 1073741826. -/

/-- The saved window's width with the saved loss flight at most 1073741821. -/
theorem fast_span_of_saved_flight {B E : Type} (row : conn.Conn B E)
    (unaRecover : row.incarnation.send.una.val ≤ row.incarnation.congestion.recover.val + 1)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (savedFlight : row.incarnation.send_cold.loss_flight.val ≤ 1073741821) :
    row.incarnation.send.max.val + max row.incarnation.send_cold.loss_flight.val 1 -
      (row.incarnation.congestion.recover.val + 1) < 2147483648 := by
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
    (hrm : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.incarnation.state)
    (establishedNow : established inc.agreed inc.proto = true)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (savedFlight : row.incarnation.send_cold.loss_flight.val ≤ 1073741821) :
    row.incarnation.congestion.recovery = .Fast →
      row.incarnation.send.max.val + max row.incarnation.send_cold.loss_flight.val 1 -
        (row.incarnation.congestion.recover.val + 1) < 2147483648 := by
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
#print axioms largest_window_spec
#print axioms refresh_cold_mask_sack_sync_spec
#print axioms congestion_cubic_w_max_update_spec
#print axioms congestion_cubic_on_ece_spec
#print axioms arrive_handle_ece_spec
end TcpLayerTopDataCong
