import TcpProtoSpec.SendStream
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpLayer.Effect.Conn.ReopenNone
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Congestion.LossThreshold
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Congestion.Timeout
import TcpLayer.Effect.Congestion.CubicTimeout
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.RestoreTimeWait
import TcpLayer.Effect.Arrive.RestoreTimeWaitAt

/-! # Phase 4 RTO building-block specifications (`TcpLayerTopTimersRtoSpecs`)

Exact specifications for `conn.Conn.unsent`, `arrive.Conn.listen_again`,
`arrive.Conn.restore_time_wait`, the congestion timeout helpers
(`flight`, `loss_threshold`, `cubic_ssthresh`, `timeout`, `cubic_timeout`),
and `fictionet_core.rtt.Tcp.expire` with its `rtoAfter` step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-- The R1 write of `retransmit_timeout`'s cold mask (`COLD_RX` marked when
`r1_advised` is first set) keeps the `COLD_DEFERRED` bit. -/
theorem r1_cold_mask_deferred (adv : Bool) (m : U8) :
    ((if adv then m else m ||| conn.COLD_RX).val &&& conn.COLD_DEFERRED.val) =
      (m.val &&& conn.COLD_DEFERRED.val) := by
  cases adv
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact or_cold_rx_deferred m
  · simp only [↓reduceIte]

/-! ## 1. `conn.Conn.unsent`, `listen_again`, and `restore_time_wait` -/

theorem conn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM row = ok u ∧
      u.val = row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) := by
  rewrite [conn.Conn.unsent_eq]
  obtain ⟨sent, hsent, hsentv⟩ := seq_sub0_spec row.incarnation.send.next row.incarnation.send.una
  rw [hsent, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨u, hu, huv⟩ := seq_sub0_spec (UScalar.cast .U64 row.send_buffer.len) sent
  refine ⟨u, hu, ?_⟩
  have hcast : (UScalar.cast .U64 row.send_buffer.len).val = row.send_buffer.len.val :=
    TcpLayerScoreboard.cast_usize_u64 row.send_buffer.len
  omega

theorem listen_again_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = rs ∧
      arrive.Conn.listen_again bR bM eR eM row = ok row' ∧
      row' = { row with
        incarnation.state := conn.State.Listen,
        incarnation.ack_owed := false,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ conn.COLD_DEFERRED,
        incarnation.timers := conn.Timers.NONE,
        incarnation.send.fin := conn.Fin.None,
        incarnation.retrans.first_handoff := .None,
        incarnation.recv.fin := false,
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.challenge := { row.incarnation.challenge with count := 0#u32 },
        incarnation.tw_at_far := false,
        recovery_exit := none,
        reopen := rs } ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row'.incarnation.timers.wake = seq.FAR ∧
      rs.from_tw = false ∧ rs.saved = none := by
  obtain ⟨rs, hrs_eq, htw, hftw⟩ := reopenState_none_total
  have hcm_zero : ((row.incarnation.cold_mask &&& ~~~ conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
    have hval : (row.incarnation.cold_mask &&& ~~~ conn.COLD_DEFERRED).val =
        (row.incarnation.cold_mask.bv &&& ~~~ conn.COLD_DEFERRED.bv).toNat := rfl
    have hbv : (row.incarnation.cold_mask.bv &&& ~~~ conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv = 0#8 := by
      rw [BitVec.and_assoc, BitVec.not_and_self]; simp
    rw [hval]
    have hnat := congrArg BitVec.toNat hbv
    simpa [BitVec.toNat_and] using hnat
  refine ⟨rs, { row with
        incarnation.state := conn.State.Listen,
        incarnation.ack_owed := false,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ conn.COLD_DEFERRED,
        incarnation.timers := conn.Timers.NONE,
        incarnation.send.fin := conn.Fin.None,
        incarnation.retrans.first_handoff := .None,
        incarnation.recv.fin := false,
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.challenge := { row.incarnation.challenge with count := 0#u32 },
        incarnation.tw_at_far := false,
        recovery_exit := none,
        reopen := rs }, hrs_eq, ?_, rfl, hcm_zero, by simp [conn.Timers.NONE_eq], hftw, htw⟩
  rw [TcpEffect.listen_again_eq, reopenState_NONE_lit, hrs_eq]

theorem passive_back_to_listen_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ rs row', conn.ReopenState.NONE = rs ∧
      arrive.Conn.passive_back_to_listen bR bM eR eM row = ok row' ∧
      row' = { row with
        incarnation.state := conn.State.Listen,
        incarnation.ack_owed := false,
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.cold_mask := row.incarnation.cold_mask &&& ~~~ conn.COLD_DEFERRED,
        incarnation.timers := conn.Timers.NONE,
        incarnation.send.fin := conn.Fin.None,
        incarnation.retrans.first_handoff := .None,
        incarnation.recv.fin := false,
        send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
        early := { row.early with len := 0#usize, dropped := 0#u64 },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := seq.FAR,
        incarnation.challenge := { row.incarnation.challenge with count := 0#u32 },
        incarnation.tw_at_far := false,
        recovery_exit := none,
        reopen := rs,
        reports := TcpLayerPassiveBackToListen.abandonedReports row.reports
          (UScalar.cast .U64 row.send_buffer.len) } ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row'.incarnation.timers.wake = seq.FAR ∧
      rs.from_tw = false ∧ rs.saved = none := by
  obtain ⟨rs, l, noneEq, runListen, shape, deferred, wake, fromTw, saved⟩ :=
    listen_again_spec bR bM eR eM row
  let out := TcpLayerPassiveBackToListen.abandon l (UScalar.cast .U64 row.send_buffer.len)
  have run : arrive.Conn.passive_back_to_listen bR bM eR eM row = ok out :=
    (TcpLayerPassiveBackToListen.passive_back_to_listen_effect bR bM eR eM row out).mpr
      (.mk runListen)
  have outEq : out = { l with
      reports := TcpLayerPassiveBackToListen.abandonedReports l.reports
        (UScalar.cast .U64 row.send_buffer.len) } :=
    TcpLayerPassiveBackToListen.abandon_eq_with_reports l (UScalar.cast .U64 row.send_buffer.len)
  refine ⟨rs, out, noneEq, run, ?_, ?_, ?_, fromTw, saved⟩
  · rw [outEq, shape]
  · rw [outEq]; exact deferred
  · rw [outEq]; exact wake

/-- The saved incarnation supplies the restored protocol state. Application
settings, pending notifications, and buffer allocations come from the live row. -/
def timeWaitRestoreRow {B E : Type} (row : conn.Conn B E) (saved : conn.Incarnation) :
    conn.Conn B E :=
  { row with
    incarnation := { saved with
      state := .TimeWait,
      idle := if (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR then .Off else .On,
      cold_mask := (saved.cold_mask &&& (~~~ conn.COLD_DEFERRED)) |||
        (row.incarnation.cold_mask &&& conn.COLD_DEFERRED),
      timers := { conn.Timers.NONE with time_wait := saved.timers.time_wait, wake := saved.timers.time_wait },
      last_heard := row.now,
      keep_alive_from := row.now,
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      retrans := { saved.retrans with
        r1_advised := row.incarnation.retrans.r1_advised,
        negative_advice_owed := row.incarnation.retrans.negative_advice_owed },
      challenge := { saved.challenge with
        count := if saved.challenge.count > row.settings.challenge_limit
          then row.settings.challenge_limit else saved.challenge.count } },
    reopen := { row.reopen with saved := none, from_tw := false },
    send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
    early := { row.early with len := 0#usize, dropped := 0#u64 },
    sacked := { row.sacked with len := 0#usize, dropped := 0#u64 } }

theorem restore_time_wait_refresh_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (saved : conn.Incarnation) (present : row.reopen.saved = some saved) :
    ∃ mask : U8,
      arrive.Conn.restore_time_wait bR bM eR eM row =
        ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      conn.Conn.refresh_cold_mask bR bM eR eM (timeWaitRestoreRow row saved) =
        ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask } := by
  obtain ⟨mask, run, frame⟩ := refresh_cold_mask_spec bR bM eR eM (timeWaitRestoreRow row saved)
  refine ⟨mask, ?_, frame.trans ?_, run⟩
  · rw [TcpEffect.restore_time_wait_effect]
    have hrowEq : TcpEffect.restoreTimeWaitRow row saved = timeWaitRestoreRow row saved := by
      unfold TcpEffect.restoreTimeWaitRow timeWaitRestoreRow TcpLayerSettleIdle.idleOf
      rfl
    have href : conn.Conn.refresh_cold_mask bR bM eR eM (TcpEffect.restoreTimeWaitRow row saved) =
        ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask } := by
      rw [hrowEq]; exact run
    exact @TcpEffect.RestoreTimeWaitRun.restored B E bR bM eR eM row saved
      { timeWaitRestoreRow row saved with incarnation.cold_mask := mask } present href
  · change (((saved.cold_mask &&& (~~~ conn.COLD_DEFERRED)) |||
      (row.incarnation.cold_mask &&& conn.COLD_DEFERRED)).val &&& conn.COLD_DEFERRED.val) =
      row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val
    have disjoint : (~~~ conn.COLD_DEFERRED : U8).val &&& conn.COLD_DEFERRED.val = 0 := by
      rewrite [conn.COLD_DEFERRED_eq]
      decide
    rw [UScalar.val_or, Nat.and_or_distrib_right, UScalar.val_and, UScalar.val_and,
      Nat.and_assoc, disjoint, Nat.and_zero, Nat.zero_or, Nat.and_assoc, Nat.and_self]

/-- The restored TIME-WAIT row takes its `COLD_LIMITED` bit from the saved incarnation, and the
refresh keeps it. -/
theorem timeWaitRestoreRow_lim {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (saved : conn.Incarnation) (mask : U8)
    (refreshed : conn.Conn.refresh_cold_mask bR bM eR eM (timeWaitRestoreRow row saved) =
      ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask }) :
    (mask.val &&& conn.COLD_LIMITED.val) = (saved.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  rw [TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask refreshed]
  change (((saved.cold_mask &&& (~~~ conn.COLD_DEFERRED)) |||
      (row.incarnation.cold_mask &&& conn.COLD_DEFERRED)).val &&& conn.COLD_LIMITED.val) =
    saved.cold_mask.val &&& conn.COLD_LIMITED.val
  have h1 : (~~~ conn.COLD_DEFERRED : U8).val &&& conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]; decide
  have h2 : conn.COLD_DEFERRED.val &&& conn.COLD_LIMITED.val = 0 := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]; decide
  rw [UScalar.val_or, Nat.and_or_distrib_right, UScalar.val_and, UScalar.val_and,
    Nat.and_assoc, h1, Nat.and_assoc, h2, Nat.and_zero, Nat.or_zero]

/-- `restore_time_wait` takes the `COLD_LIMITED` bit from the saved incarnation. -/
theorem restore_time_wait_lim {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (saved : conn.Incarnation) (present : row.reopen.saved = some saved)
    (mask : U8)
    (h : arrive.Conn.restore_time_wait bR bM eR eM row =
      ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true }) :
    (mask.val &&& conn.COLD_LIMITED.val) = (saved.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  obtain ⟨mask', run, -, refreshed⟩ := restore_time_wait_refresh_spec bR bM eR eM row saved present
  have same : mask = mask' :=
    congrArg (fun c : conn.Conn B E => c.incarnation.cold_mask) (ok_inj (h.symm.trans run))
  subst same
  exact timeWaitRestoreRow_lim bR bM eR eM row saved mask refreshed

theorem restore_time_wait_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (saved : conn.Incarnation) (present : row.reopen.saved = some saved) :
    ∃ mask : U8,
      arrive.Conn.restore_time_wait bR bM eR eM row =
        ok { timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, restored, deferred, _⟩ :=
    restore_time_wait_refresh_spec bR bM eR eM row saved present
  exact ⟨mask, restored, deferred⟩

/-- Checking the saved deadline is total and returns the restored row while it is live. -/
theorem restore_time_wait_at_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restored : conn.Conn B E) (now : U64) (saved : conn.Incarnation)
    (present : row.reopen.saved = some saved)
    (restore : arrive.Conn.restore_time_wait bR bM eR eM row = ok restored) :
    ∃ after, arrive.Conn.restore_time_wait_at bR bM eR eM row now = ok after ∧
      (TcpLayerTier1.restoredTimeWaitState saved now = .TimeWait → after = restored) := by
  obtain ⟨_, _, _, _, _, clock⟩ := TcpLayerTier1.restore_time_wait_fields
    bR bM eR eM row restored restore (by simp [present])
  rw [present] at clock
  obtain ⟨deadline, atFar⟩ := Prod.mk.inj (Option.some.inj clock)
  obtain ⟨due, run, read⟩ := time_wait_due_spec bR bM eR eM restored now
  cases due
  · exact ⟨restored, (TcpEffect.restore_time_wait_at_effect bR bM eR eM row now restored).mpr
      (.keep restore run), fun _ => rfl⟩
  · obtain ⟨_, after, _, closed, _⟩ := close_row_spec bR bM eR eM
      { restored with reports := { restored.reports with close := .Normal, pending := true } }
    refine ⟨after, (TcpEffect.restore_time_wait_at_effect bR bM eR eM row now after).mpr
      (.due restore run closed), ?_⟩
    intro live
    have elapsed := (read.mp rfl).2
    rw [← deadline, ← atFar] at elapsed
    rw [TcpLayerTier1.restoredTimeWaitState, ite_eq_left elapsed] at live
    cases live

#print axioms restore_time_wait_spec

/-! ## 2. `congestion.flight`, `loss_threshold`, `cubic_ssthresh`, `timeout`, `cubic_timeout` -/

theorem congestion_flight_spec (una next : U64) :
    ∃ f : U64, congestion.flight una next = ok f ∧ f.val = next.val - una.val := by
  rw [TcpEffect.Congestion.flight_eq]
  exact seq_sub0_spec next una

theorem congestion_loss_threshold_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.loss_threshold flight mss = ok th ∧
      th.val = max (flight.val / 2) (2 * mss.val) := by
  have h2 : (2#u64).val = 2 := rfl
  have hlt : (2#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by
    rw [h2]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨i1, -, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt)
  obtain ⟨m, hm, hmv⟩ := TcpEffect.max64_exists (TcpEffect.Congestion.halfFlight flight) i1
  refine ⟨m, (TcpEffect.Congestion.loss_threshold_effect _ _ _).mpr ⟨i1, by rw [hi1v, h2], hm⟩, ?_⟩
  rw [hmv, TcpEffect.Congestion.halfFlight_val, hi1v, h2]

theorem congestion_cubic_ssthresh_spec (flight mss : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.cubic_ssthresh flight mss = ok th ∧
      th.val = max (flight.val * 7 / 10) (2 * mss.val) := by
  have h2 : (2#u64).val = 2 := rfl
  have hlt2 : (2#u64).val * mss.val ≤ UScalar.max UScalarTy.U64 := by
    rw [h2]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨i3, -, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hlt2)
  obtain ⟨m, hm, hmv⟩ := TcpEffect.max64_exists (TcpEffect.Congestion.scaledBeta flight) i3
  refine ⟨m, (TcpEffect.Congestion.cubic_ssthresh_effect _ _ _).mpr ⟨i3, by rw [hi3v, h2], hm⟩, ?_⟩
  rw [hmv, TcpEffect.Congestion.scaledBeta_val, hi3v, h2]

theorem congestion_timeout_spec (c : congestion.Congestion) (flight next : U64)
    (resent : Bool) (hmss : c.mss.val ≤ 65535) :
    ∃ c' : congestion.Congestion,
      congestion.timeout c flight next resent = ok c' ∧
      c'.cwnd = c.mss ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.ssthresh.val =
        (if resent then c.ssthresh.val else max (flight.val / 2) (2 * c.mss.val)) ∧
      (c'.round_end = c.round_end ∧ c'.repair = c.repair) := by
  obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
  have h1 : (1#u64).val = 1 := rfl
  rw [h1] at hrecv
  cases resent with
  | true =>
    refine ⟨{ c with
        cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      ?_, rfl, rfl, rfl, rfl, hrecv, rfl, ⟨rfl, rfl⟩⟩
    exact (TcpEffect.Congestion.timeout_effect _ _ _ _ _).mpr (.alreadyResent rfl hrec)
  | false =>
    obtain ⟨th, hth, hthv⟩ := congestion_loss_threshold_spec flight c.mss hmss
    refine ⟨{ c with
        ssthresh := th, cwnd := c.mss, duplicate_acks := 0#u64,
        recovery := congestion.Recovery.Timeout, recover := rec },
      ?_, rfl, rfl, rfl, rfl, hrecv, hthv, ⟨rfl, rfl⟩⟩
    exact (TcpEffect.Congestion.timeout_effect _ _ _ _ _).mpr (.fresh rfl hth hrec)

theorem congestion_cubic_timeout_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (resent : Bool)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb',
      congestion.cubic_timeout c cb flight next resent = ok (c', cb') ∧
      c'.cwnd = c.mss ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.Timeout ∧
      c'.recover.val = next.val - 1 ∧
      c'.ssthresh.val =
        (if resent then c.ssthresh.val else max (flight.val * 7 / 10) (2 * c.mss.val)) ∧
      (c'.round_end = c.round_end ∧ c'.repair = c.repair) := by
  obtain ⟨rec, hrec, hrecv⟩ := seq_sub0_spec next 1#u64
  have h1 : (1#u64).val = 1 := rfl
  rw [h1] at hrecv
  cases resent with
  | true =>
    exact ⟨_, _, (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mpr (.alreadyResent rfl hrec),
      rfl, rfl, rfl, rfl, hrecv, rfl, ⟨rfl, rfl⟩⟩
  | false =>
    obtain ⟨th, hth, hthv⟩ := congestion_cubic_ssthresh_spec flight c.mss hmss
    exact ⟨_, _, (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mpr (.fresh rfl hth hrec),
      rfl, rfl, rfl, rfl, hrecv, hthv, ⟨rfl, rfl⟩⟩

/-! ## 3. `fictionet_core.rtt.Tcp.expire` and `rtoAfter` step -/

private theorem prefixes_snoc_rto {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys; induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_append]
      rw [ih (acc ++ [y])]; simp [List.append_assoc]
  simpa [prefixes] using aux [] xs

/-- One `.timerExpired` entry with data outstanding doubles the RFC RTO (capped)
and counts a backoff (RFC 6298 §5.5). -/
theorem rtoAfter_snoc_timerExpired {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat)
    (heo : (earliestOutstanding a (proj tr)).isSome = true) :
    let rt := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { rt with
        rto := match p.cap with | none => 2 * rt.rto | some c => min c (2 * rt.rto)
        backoffs := rt.backoffs + 1
        shortSyn := rt.shortSyn || ((awaitingSynAck a (proj tr) ||
          (deferredRtoOrigin a tr).any (·.syn)) && decide (rt.rto < 3000)) } := by
  dsimp only
  unfold rtoAfter
  rw [prefixes_snoc_rto, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (prefixes tr).foldl (rtoStep p a)
    { estimate := none, rto := p.initial, backoffs := 0, shortSyn := false } = st
  have hproj : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
  have due : (earliestRtoPosition a tr).isSome = true := by
    unfold earliestRtoPosition
    cases h : earliestOutstanding a (proj tr) <;> simp_all
  unfold rtoStep
  simp only [hproj, due, ↓reduceIte, Bool.and_assoc, Bool.and_not_self, Bool.and_false,
    Bool.false_eq_true]
  rfl

private theorem lastTrigger_received_get {M : Type} (tr : List (Entry M))
    (j : Nat) (x : Rx) (m : RecvMore)
    (h : lastTrigger tr = some (j, .received x m)) :
    tr[j]? = some (.received x m) := by
  unfold lastTrigger at h
  dsimp only at h
  split at h
  · obtain ⟨e, he, hp⟩ := Option.map_eq_some_iff.mp h
    have hi := congrArg Prod.fst hp
    have hv := congrArg Prod.snd hp
    dsimp only at hi hv
    rw [hi] at he
    rw [hv] at he
    exact he
  · cases h

/-- A valid RTT measurement requires an ACK advance, which cannot precede
the acknowledgment of the local SYN. -/
theorem no_rtt_before_syn_ack {M : Type} (a : Agreed) (tr : List (Entry M))
    (valid : RttSamplesOk a tr)
    (hsyn : (sndState a (proj tr)).synAcked = false) :
    ∀ t r, Entry.rtt t r ∉ tr := by
  intro t r hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨j, x, m, hjk, htrigger, _, hacks, _⟩ := valid k t r hk
  have hget : tr[j]? = some (.received x m) := by
    have h := lastTrigger_received_get (tr.take k) j x m htrigger
    simpa [List.getElem?_take, hjk] using h
  have hb := TcpProtoSpec.SendStream.sndState_syn_unacked_take a tr hsyn j
  have ha := TcpProtoSpec.SendStream.sndState_syn_unacked_take a tr hsyn (j + 1)
  have he : proj (tr.take (j + 1)) = proj (tr.take j) ++ [.received x] := by
    rw [List.take_add_one, hget, TcpLayerTopDataRfc.proj_append]
    rfl
  have hu : (sndState a (proj (tr.take j))).una =
      (sndState a (proj (tr.take j) ++ [.received x])).una := by
    cases hiss : (sndState a (proj (tr.take j))).iss with
    | none =>
      rw [TcpProtoSpec.ZeroWindow.sndState_append]
      simp [sndStep, hiss]
    | some iss =>
      have hi' : (sndState a (proj (tr.take (j + 1)))).iss = some iss := by
        rw [he]
        exact TcpProtoSpec.SendStream.iss_stays _ _ hiss
      rw [← he,
        TcpProtoSpec.SendStream.sndState_una_of_syn_unacked a _ iss hiss hb,
        TcpProtoSpec.SendStream.sndState_una_of_syn_unacked a _ iss hi' ha]
  unfold acksNew at hacks
  rw [← hu] at hacks
  have hfalse (u : UInt32) : lt32 u u = false := by
    rw [TcpLayerArrive.lt32_nat]
    have hu : u.toNat < 4294967296 := u.toBitVec.isLt
    rw [show u.toNat + 4294967296 - u.toNat = 4294967296 by omega]
    decide
  rw [hfalse] at hacks
  cases hacks

/-- Before the SYN is acknowledged, an unchanged initial RTO or a recorded
short SYN timeout accounts for every prefix without an RTT measurement. -/
theorem rtoAfter_short_syn_or_initial {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (hinit : p.initial < 3000)
    (hrtt : ∀ t r, Entry.rtt t r ∉ tr)
    (hsyn : (sndState a (proj tr)).synAcked = false)
    (deferredSyn : ∀ pre, pre <+: tr → earliestOutstanding a (proj pre) = none →
      ∀ origin, deferredRtoOrigin a pre = some origin → origin.syn = true) :
    (rtoAfter p a tr).shortSyn = true ∨ (rtoAfter p a tr).rto = p.initial := by
  revert hrtt hsyn deferredSyn
  induction tr using List.reverseRecOn with
  | nil =>
    intro _ _ _
    exact Or.inr rfl
  | append_singleton pre e ih =>
    intro hrtt hsyn deferredSyn
    have hrtt_pre : ∀ t r, Entry.rtt t r ∉ pre := by
      intro t r hmem
      exact hrtt t r (List.mem_append_left _ hmem)
    have hsyn_pre : (sndState a (proj pre)).synAcked = false := by
      have h := TcpProtoSpec.SendStream.sndState_syn_unacked_take a (pre ++ [e]) hsyn pre.length
      simpa using h
    have prePrefix : pre <+: pre ++ [e] := ⟨[e], rfl⟩
    have hp := ih hrtt_pre hsyn_pre
      (fun log hlog => deferredSyn log (hlog.trans prePrefix))
    have hest : established a (proj (pre ++ [e])) = false := by
      simp [established, hsyn]
    have hstep : rtoAfter p a (pre ++ [e]) = rtoStep p a (rtoAfter p a pre) (pre, e) := by
      unfold rtoAfter
      rw [prefixes_snoc_rto, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    unfold rtoStep
    simp only [hest, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases e with
    | rtt t r => exact False.elim (hrtt t r (by simp))
    | timerExpired t =>
      by_cases due : (earliestRtoPosition a pre).isSome = true
      · have opening : (awaitingSynAck a (proj pre) ||
            (deferredRtoOrigin a pre).any (·.syn)) = true := by
          cases outstanding : earliestOutstanding a (proj pre) with
          | none =>
            cases origin : deferredRtoOrigin a pre with
            | none => simp [earliestRtoPosition, outstanding, origin] at due
            | some start =>
              have syn := deferredSyn pre prePrefix outstanding start origin
              simp [origin, syn]
          | some y =>
            have iss : (sndState a (proj pre)).iss.isSome = true := by
              cases his : (sndState a (proj pre)).iss.isSome <;> simp_all [earliestOutstanding]
            simp [awaitingSynAck, iss, hsyn_pre]
        simp only [due, ↓reduceIte]
        rcases hp with short | initial
        · exact Or.inl (by simp [short])
        · exact Or.inl (by simp [opening, initial, hinit])
      · simpa [due] using hp
    | _ => exact hp

theorem rtoAfter_short_syn_condition {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (hinit : p.initial < 3000) (valid : RttSamplesOk a tr)
    (deferredSyn : ∀ pre, pre <+: tr → earliestOutstanding a (proj pre) = none →
      ∀ origin, deferredRtoOrigin a pre = some origin → origin.syn = true) :
    (rtoAfter p a tr).shortSyn = true ∨ awaitingSynAck a (proj tr) = false ∨
      (rtoAfter p a tr).rto < 3000 := by
  cases haw : awaitingSynAck a (proj tr) with
  | false => exact Or.inr (Or.inl rfl)
  | true =>
    have hsyn : (sndState a (proj tr)).synAcked = false := by
      unfold awaitingSynAck at haw
      simpa using (Bool.and_eq_true _ _).mp haw |>.2
    rcases rtoAfter_short_syn_or_initial p a tr hinit
      (no_rtt_before_syn_ack a tr valid hsyn) hsyn deferredSyn with hshort | hsame
    · exact Or.inl hshort
    · exact Or.inr (Or.inr (by rw [hsame]; exact hinit))

#print axioms no_rtt_before_syn_ack
#print axioms rtoAfter_short_syn_or_initial
#print axioms rtoAfter_short_syn_condition

/-- `fictionet_core.rtt.Tcp.expire` under the stack's RTT configuration
(`TcpTopInv.rtt_min_floor`): the RTO doubles and is capped at 60 s. -/
theorem rtt_expire_spec (cfg : fictionet_core.rtt.TcpConfig) (before : fictionet_core.rtt.Tcp)
    (syn : Bool)
    (hcfg : cfg = { granularity := 1#u64, initial_rto := 1000#u64,
                    minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config cfg).Valid)
    (hbounded : (RttProofs.tcp before).Bounded)
    (hlo : 1000 ≤ before.rto.val) (hhi : before.rto.val ≤ 60000) :
    ∃ after : fictionet_core.rtt.Tcp,
      fictionet_core.rtt.Tcp.expire cfg before syn = ok after ∧
      (RttProofs.tcp after).Bounded ∧
      after.rto.val = min 60000 (2 * before.rto.val) ∧
      1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 ∧
      after.short_syn_timeout = (before.short_syn_timeout || syn) := by
  obtain ⟨after, hex, htcp⟩ := ok_of_spec (RttProofs.tcp_expire_spec cfg before syn hvalid hbounded)
  have hbd : (RttProofs.tcp after).Bounded := by
    rw [htcp]
    unfold RttSpec.FiniteTcp.State.Bounded RttSpec.FiniteTcp.expire
    exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, hbounded.2.2⟩
  have htcp' := htcp
  rw [RttFacts.expire_eq] at htcp'
  have hclk : 60000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
  have hmax : (RttProofs.config cfg).maximum = some 60000 := by subst hcfg; rfl
  have hmin : (RttProofs.config cfg).minimum = 1000 := by subst hcfg; rfl
  have hinit : (RttProofs.config cfg).initialRto = 1000 := by subst hcfg; rfl
  have hrto_eq : after.rto.val = (RttProofs.tcp after).rto := rfl
  have hss_eq : after.short_syn_timeout = (RttProofs.tcp after).shortSynTimeout := rfl
  have hb_rto : (RttProofs.tcp before).rto = before.rto.val := rfl
  have hb_ss : (RttProofs.tcp before).shortSynTimeout = before.short_syn_timeout := rfl
  have hrto_val : after.rto.val = min 60000 (2 * before.rto.val) := by
    rw [hrto_eq, htcp']
    dsimp only
    simp only [hmax, hmin, hb_rto]
    omega
  have hss_val : after.short_syn_timeout = (before.short_syn_timeout || syn) := by
    rw [hss_eq, htcp']
    dsimp only
    simp only [hinit, hb_ss]
    cases syn <;> simp
  exact ⟨after, hex, hbd, hrto_val, by omega, by omega, hss_val⟩

/-- The `rto_sync` invariant survives an RTO expiry: the RFC RTO after the
`.timerExpired` entry is still at most the row's backed-off RTO. -/
theorem rtt_expire_preserves_rto_sync {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (before after : fictionet_core.rtt.Tcp) (syn : Bool)
    (heo : (earliestOutstanding a (proj tr)).isSome = true)
    (hsyn_eq : syn = (awaitingSynAck a (proj tr) ||
      (deferredRtoOrigin a tr).any (·.syn)))
    (hrto_before : (rtoAfter tcpEndpointConfig.rto a tr).rto ≤ (before.rto.val : Rat))
    (hss_before : before.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto a tr).shortSyn)
    (hafter_rto : after.rto.val = min 60000 (2 * before.rto.val))
    (hafter_ss : after.short_syn_timeout = (before.short_syn_timeout || syn))
    (hshort_or : (rtoAfter tcpEndpointConfig.rto a tr).shortSyn = true ∨
      (awaitingSynAck a (proj tr) || (deferredRtoOrigin a tr).any (·.syn)) = false ∨
      (rtoAfter tcpEndpointConfig.rto a tr).rto < 3000) :
    let rt' := rtoAfter tcpEndpointConfig.rto a (tr ++ [.timerExpired t])
    rt'.rto ≤ (after.rto.val : Rat) ∧ after.short_syn_timeout = rt'.shortSyn := by
  dsimp only
  rw [rtoAfter_snoc_timerExpired tcpEndpointConfig.rto a tr t heo]
  have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl
  generalize rtoAfter tcpEndpointConfig.rto a tr = rt at hrto_before hss_before hshort_or ⊢
  rw [hcap]
  dsimp only
  constructor
  · rw [hafter_rto]
    push_cast
    exact min_le_min (le_refl _) (by linarith)
  · rw [hafter_ss, hss_before, hsyn_eq]
    rcases hshort_or with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]

#print axioms conn_unsent_spec
#print axioms listen_again_spec
#print axioms restore_time_wait_spec
#print axioms congestion_timeout_spec
#print axioms congestion_cubic_timeout_spec
#print axioms rtoAfter_snoc_timerExpired
#print axioms rtt_expire_spec
/-- A native retransmission backoff retains the estimate represented in the
endpoint history for the recorded expiry. -/
theorem rtt_expire_preserves_estimate_containment {M : Type}
    (cfg : fictionet_core.rtt.TcpConfig) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (before after : fictionet_core.rtt.Tcp) (syn : Bool)
    (valid : (RttProofs.config cfg).Valid) (bounded : (RttProofs.tcp before).Bounded)
    (run : fictionet_core.rtt.Tcp.expire cfg before syn = ok after)
    (outstanding : (earliestOutstanding a (proj tr)).isSome = true)
    (contains : RttSpec.Precision.ContainsEstimate (RttProofs.tcp before).estimate
      (rtoAfter tcpEndpointConfig.rto a tr).estimate) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp after).estimate
      (rtoAfter tcpEndpointConfig.rto a (tr ++ [.timerExpired t])).estimate := by
  obtain ⟨actual, expired, native⟩ :=
    ok_of_spec (RttProofs.tcp_expire_spec cfg before syn valid bounded)
  rw [run] at expired
  obtain rfl := Result.ok_injective expired
  rw [native, rtoAfter_snoc_timerExpired _ _ _ _ outstanding]
  exact contains

/-- Receiving the ACK that starts data can reset the short-SYN timeout
without changing the estimator represented in the endpoint log. -/
theorem rtt_begin_data_preserves_estimate_containment {M : Type}
    (p : RtoProfile) (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (before after : fictionet_core.rtt.Tcp)
    (run : fictionet_core.rtt.Tcp.begin_data before = ok after)
    (contains : RttSpec.Precision.ContainsEstimate (RttProofs.tcp before).estimate
      (rtoAfter p a tr).estimate) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp after).estimate
      (rtoAfter p a (tr ++ [.received x m])).estimate := by
  obtain ⟨actual, started, native⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec before)
  rw [run] at started
  obtain rfl := Result.ok_injective started
  have logged : (rtoAfter p a (tr ++ [.received x m])).estimate = (rtoAfter p a tr).estimate := by
    conv_lhs => unfold rtoAfter
    rw [prefixes_snoc_rto, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (rtoStep p a (rtoAfter p a tr) (tr, .received x m)).estimate = _
    unfold rtoStep
    dsimp only
    split <;> rfl
  rw [native, logged]
  exact contains

#print axioms rtt_expire_preserves_estimate_containment
#print axioms rtt_begin_data_preserves_estimate_containment
#print axioms rtt_expire_preserves_rto_sync

end TcpLayerTopTimersTickRto
