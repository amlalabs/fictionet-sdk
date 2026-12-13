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
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.CubicWMaxUpdate
import TcpLayer.Effect.Congestion.CubicOnEce
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Arrive.HandleEce

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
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

theorem Library.u128_max_eq : UScalar.max .U128 = 2 ^ 128 - 1 := by
  simp only [UScalar.max, UScalar.size, UScalarTy.numBits]

theorem u128_cast_u64_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hlt : x.val < 2 ^ 64 := x.bv.isLt
  have hsz : UScalarTy.U128.numBits = 128 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

theorem largest_window_spec :
    ∃ w : U64, congestion.LARGEST_WINDOW = ok w ∧ w.val = 1073725440 := by
  exact ⟨_, congestion.LARGEST_WINDOW_eq, rfl⟩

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
  exact ⟨_, TcpEffect.Congestion.cubic_w_max_update_eq _ _ _⟩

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
  obtain ⟨w, hw⟩ := congestion_cubic_w_max_update_spec c.cwnd cb.w_max cb.fast_convergence
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i4, hi4, -⟩ := TcpEffect.max64_exists (TcpEffect.Congestion.scaledBeta flight) c.mss
  obtain ⟨i5, -, hi5v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, u64_scalar_max_val]; omega))
  obtain ⟨i6, hi6, -⟩ := TcpEffect.max64_exists (TcpEffect.Congestion.scaledBeta flight) i5
  exact ⟨_, _, (TcpEffect.Congestion.cubic_on_ece_effect _ _ _ _).mpr (.run hw (by rw [hi5v, h2]) hi4 hi6),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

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
  have hde := TcpLayerTier1.eceDataEnd_read c.incarnation.send
  by_cases hskip : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · exact ⟨c, (TcpEffect.handle_ece_effect bR bM eR eM c c).mpr
        (.guarded hde (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hskip)),
      rfl, fun h => h, rfl, fun h => h, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · have hguard_not :
        ¬ (c.incarnation.send.una = c.incarnation.send.iss ∨
          c.incarnation.send.una < c.incarnation.ecn.reduced_until ∨
          TcpLayerTier1.eceDataEnd c.incarnation.send ≤ c.incarnation.ecn.reduced_until) := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hskip
    have hnot_iss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun h => hguard_not (Or.inl h)
    have hpast : c.incarnation.ecn.reduced_until ≤ c.incarnation.send.una :=
      Nat.le_of_not_lt fun h => hguard_not (Or.inr (Or.inl h))
    have hmore : c.incarnation.ecn.reduced_until < TcpLayerTier1.eceDataEnd c.incarnation.send :=
      Nat.lt_of_not_le fun h => hguard_not (Or.inr (Or.inr h))
    obtain ⟨fl, hfl, -⟩ := congestion_flight_spec c.incarnation.send.una c.incarnation.send.max
    by_cases hle : c.incarnation.congestion.cwnd ≤ c.incarnation.congestion.mss
    · set c0 := TcpEffect.handleEceHold c (TcpLayerTier1.eceDataEnd c.incarnation.send)
      obtain ⟨rto_v, hrto, hrtov⟩ := TcpEffect.rto_ms_exists bR bM eR eM c
      have hrto_val : (TcpEffect.rtoMs c).val = min c.incarnation.rtt.rto.val seq.FAR.val := by
        rw [TcpEffect.rto_ms_eq] at hrto
        exact (congrArg UScalar.val (ok_inj hrto)).trans hrtov
      set at_ := core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)
      have hatv : at_.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val := by
        show (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val = _
        rw [core.num.U64.saturating_add_val_eq, hrto_val, u64_scalar_max_val]
        have hfar : seq.FAR.val = 2 ^ 64 - 1 := seq.FAR_val
        rw [hfar]; omega
      have htm_step : ∃ tm : conn.Timers,
          TcpEffect.HandleEceHoldTimer bR bM eR eM c (TcpLayerTier1.eceDataEnd c.incarnation.send)
            { c0 with incarnation.timers := tm } ∧
          tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
          (tm = c.incarnation.timers ∨
            (tm.retransmit.val = min (c.now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ∧
             tm.wake.val =
               min tm.retransmit.val
                 (min tm.ack.val
                   (min tm.time_wait.val (min tm.persist.val tm.idle.val))))) := by
        by_cases hset : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · obtain ⟨t, ht, hrt, hack, htw, hper, hidle, hwake⟩ := conn_set_retransmit_spec bR bM eR eM c0 at_
          have hcond : (c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
              c.incarnation.timers.retransmit < at_ := by
            rcases (Bool.or_eq_true _ _).mp hset with hb | hl
            · obtain ⟨hf, hh⟩ := (Bool.and_eq_true _ _).mp hb
              cases hhold : c.incarnation.ecn.timer_hold
              · exact Or.inl ⟨of_decide_eq_true hf, rfl⟩
              · simp [hhold] at hh
            · exact Or.inr (of_decide_eq_true hl)
          exact ⟨t, .rearm hcond ht, hack, htw, hper, hidle,
            Or.inr ⟨by rw [hrt]; exact hatv, by rw [hrt, hack, htw, hper, hidle]; exact hwake⟩⟩
        · have hno : (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) ∧
              at_ ≤ c.incarnation.timers.retransmit := by
            refine ⟨?_, Nat.le_of_not_lt fun hlt => hset ((Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hlt)))⟩
            cases hhold : c.incarnation.ecn.timer_hold
            · exact Or.inl fun hfar => hset (by simp [hfar, hhold])
            · exact Or.inr rfl
          exact ⟨c.incarnation.timers, .keep hno, rfl, rfl, rfl, rfl, Or.inl rfl⟩
      obtain ⟨tm, htimer, hack1, htw1, hper1, hidle1, htm1⟩ := htm_step
      let c1 : conn.Conn B E := { c0 with incarnation.timers := tm }
      have halg_ex : ∃ newSs, TcpEffect.HandleEceMinCwndCc c c1 fl newSs := by
        cases halg : c.settings.algorithm
        · obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c.incarnation.congestion.mss hmss
          exact ⟨_, .reno halg hthr⟩
        · obtain ⟨cg1, cb1, hce, -⟩ :=
            congestion_cubic_on_ece_spec c.incarnation.congestion c.incarnation.cc.cubic fl hmss
          exact ⟨_, .cubic halg hce⟩
      obtain ⟨i1, hcc⟩ := halg_ex
      let s2 := TcpEffect.handleEceMinCwndPreRefresh c1 i1
      obtain ⟨c', hc', hc'eq, hdef, hsync⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM s2
      have hrun : arrive.Conn.handle_ece bR bM eR eM c = ok c' :=
        (TcpEffect.handle_ece_effect bR bM eR eM c c').mpr
          (.minCwnd hde hnot_iss hpast hmore hfl hle htimer hcc hc')
      refine ⟨c', hrun, ?_, fun h => ?_, ?_, fun _ => hsync,
        by rw [hc'eq]; exact hack1, by rw [hc'eq]; exact htw1,
        by rw [hc'eq]; exact hper1, by rw [hc'eq]; exact hidle1, by rw [hc'eq]; exact htm1⟩
      · rw [hc'eq]; rfl
      · rw [hc'eq]; exact h
      · rw [hc'eq]; exact hdef
    · have hgt : c.incarnation.congestion.mss < c.incarnation.congestion.cwnd := Nat.lt_of_not_le hle
      have halg_ex : ∃ cg cb',
          TcpEffect.HandleEceAboveMssCc c fl cg { cubic := cb' } ∧
          (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf cg cb') := by
        cases halg : c.settings.algorithm
        · obtain ⟨i6, hi6, -⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
          obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec fl c.incarnation.congestion.mss hmss
          exact ⟨_, c.incarnation.cc.cubic, .reno halg hi6 hthr, fun h => h⟩
        · obtain ⟨cg, cb', hce, -, -, -, -, -, -, -, hwf⟩ :=
            congestion_cubic_on_ece_spec c.incarnation.congestion c.incarnation.cc.cubic fl hmss
          exact ⟨_, cb', .cubic halg hce, fun h => hwf h⟩
      obtain ⟨cg, cb', hcc, hcc_wf⟩ := halg_ex
      let s2 := TcpEffect.handleEceAboveMssPreRefresh c (TcpLayerTier1.eceDataEnd c.incarnation.send) cg { cubic := cb' }
      obtain ⟨c', hc', hc'eq, hdef, hsync⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM s2
      have hrun : arrive.Conn.handle_ece bR bM eR eM c = ok c' :=
        (TcpEffect.handle_ece_effect bR bM eR eM c c').mpr
          (.aboveMss hde hnot_iss hpast hmore hfl hgt hcc hc')
      refine ⟨c', hrun, ?_, fun h => ?_, hdef, fun _ => hsync, ?_, ?_, ?_, ?_, Or.inl ?_⟩
      · rw [hc'eq]; rfl
      · rw [hc'eq]; exact hcc_wf h
      · rw [hc'eq]; rfl
      · rw [hc'eq]; rfl
      · rw [hc'eq]; rfl
      · rw [hc'eq]; rfl
      · rw [hc'eq]; rfl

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
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.incarnation.state)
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
