import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle

/-! # `arm_idle` with its deadlines spelled out, for the burst measure

`arm_idle_spec_with_far` states the deadlines `arm_idle` sets, with `FAR` for a
timer that is off; `arm_idle_cache_bound` is what the burst proofs read of it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-! ## Helper arithmetic & timer lemmas -/

/-! ## 3. Exact `arm_idle` / `user_timeout_deadline` model (`IdleDeadlineOk`) -/

/-- The user timeout, as the burst measure reads it. -/
theorem userTimeoutAt_val_eq_utDeadline {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.userTimeoutAt row).val = utDeadline row := by
  have hfu : U64.max = seq.FAR.val := by
    rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
  unfold TcpEffect.userTimeoutAt utDeadline
  by_cases hms : row.settings.user_timeout_ms = seq.FAR
  · simp [hms]
  · cases hst : row.incarnation.state with
    | Closed | Listen | TimeWait =>
      simp [TcpEffect.inactive, hst, hms]
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      cases hpa : row.incarnation.probe_answered with
      | No =>
        simp only [TcpEffect.inactive, TcpEffect.answeredFlag, hst, hpa, hms,
          Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
          reduceCtorEq, and_false, false_and]
        by_cases hwait : TcpEffect.undelivered row = true
        · simp only [hwait, ↓reduceIte]
          by_cases hho : TcpEffect.halfOpenPassive row = true
          · simp only [hho, ↓reduceIte, TcpEffect.halfOpenUserTimeoutAt]
            split_ifs <;> simp only [TcpEffect.greater_val, sat_add_val, hfu]
          · simp only [hho, Bool.false_eq_true, ↓reduceIte, sat_add_val, hfu]
        · simp only [hwait, Bool.false_eq_true, ↓reduceIte]
          by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
          · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
              simp [hka.1, UScalar.le_equiv, hka.2]
            rw [ite_eq_left hka_b, ite_eq_left hka]
            simp only [sat_add_val, TcpEffect.greater_val, hfu, TcpEffect.min_add_fullLimit, TcpEffect.rtoMs_val]
          · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                decide (row.incarnation.probes_unanswered ≥ 2#u8)) = false := by
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, UScalar.le_equiv]
              by_cases h1 : row.settings.keep_alive_ms = seq.FAR
              · exact Or.inl h1
              · exact Or.inr (fun h2 => hka ⟨h1, h2⟩)
            simp only [hka_b, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hka]
      | Yes =>
        simp only [TcpEffect.inactive, TcpEffect.answeredFlag, hst, hpa, hms,
          Bool.false_eq_true, ↓reduceIte, Bool.and_true, eq_self_iff_true, true_and, and_true]
        by_cases hzw : row.incarnation.send.window = 0#u64 ∧
            row.incarnation.send.iss.val < row.incarnation.send.una.val
        · have hgt : row.incarnation.send.una > row.incarnation.send.iss :=
            (UScalar.lt_equiv _ _).mpr hzw.2
          simp only [hzw.1, hzw.2, hgt, decide_true, Bool.and_true, and_self, ↓reduceIte]
        · have hzw1 : (decide (row.incarnation.send.window = 0#u64) &&
              decide (row.incarnation.send.una > row.incarnation.send.iss)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.lt_equiv]
            by_cases hw : row.incarnation.send.window = 0#u64
            · exact Or.inr (fun h2 => hzw ⟨hw, h2⟩)
            · exact Or.inl hw
          simp only [hzw1, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right hzw]
          by_cases hwait : TcpEffect.undelivered row = true
          · simp only [hwait, ↓reduceIte]
            by_cases hho : TcpEffect.halfOpenPassive row = true
            · simp only [hho, ↓reduceIte, TcpEffect.halfOpenUserTimeoutAt]
              split_ifs <;> simp only [TcpEffect.greater_val, sat_add_val, hfu]
            · simp only [hho, Bool.false_eq_true, ↓reduceIte, sat_add_val, hfu]
          · simp only [hwait, Bool.false_eq_true, ↓reduceIte]
            by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
                simp [hka.1, UScalar.le_equiv, hka.2]
              rw [ite_eq_left hka_b, ite_eq_left hka]
              simp only [sat_add_val, TcpEffect.greater_val, hfu, TcpEffect.min_add_fullLimit, TcpEffect.rtoMs_val]
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = false := by
                simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, UScalar.le_equiv]
                by_cases h1 : row.settings.keep_alive_ms = seq.FAR
                · exact Or.inl h1
                · exact Or.inr (fun h2 => hka ⟨h1, h2⟩)
              simp only [hka_b, Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_right hka]

private theorem user_timeout_deadline_val {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (h : alive.Conn.user_timeout_deadline iR iM eR eM row = ok u) :
    u.val = utDeadline row := by
  rw [TcpEffect.user_timeout_deadline_eq] at h
  obtain rfl := ok_inj h
  exact userTimeoutAt_val_eq_utDeadline row

theorem arm_idle_spec_with_far {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.incarnation.state = row.incarnation.state ∧
    row'.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
    row'.incarnation.probe_answered = row.incarnation.probe_answered ∧
    row'.reset = row.reset ∧
    row'.incarnation.isn = row.incarnation.isn ∧
    row'.incarnation.send = row.incarnation.send ∧
    row'.incarnation.resend = row.incarnation.resend ∧
    row'.incarnation.send_cold = row.incarnation.send_cold ∧
    row'.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed ∧
    row'.incarnation.ack_owed = row.incarnation.ack_owed ∧
    row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
    row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
    row'.incarnation.timers.ack = row.incarnation.timers.ack ∧
    row'.incarnation.keep_alive_at.val = kaDeadline row ∧
    row'.incarnation.user_timeout_at.val = utDeadline row ∧
    row'.incarnation.timers.idle.val = min (kaDeadline row) (utDeadline row) ∧
    row'.incarnation.rtt = row.incarnation.rtt ∧
    row'.incarnation.rtt_config = row.incarnation.rtt_config := by
  rw [TcpEffect.arm_idle_eq] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    TcpLayerTopTimersTickRow.keepAliveAt_val_eq row, userTimeoutAt_val_eq_utDeadline row, ?_, rfl, rfl⟩
  dsimp only [TcpEffect.armed, TcpEffect.idleAt]
  rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq row, userTimeoutAt_val_eq_utDeadline row]

theorem arm_idle_cache_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (run : alive.Conn.arm_idle iR iM eR eM row = ok after) :
    after.timers.idle.val ≤ min (kaDeadline after) (utDeadline after) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, idleRead, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM row after run
  obtain ⟨ka, ut, idle, wake, actual, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM row
  have same := ok_inj (run.symm.trans actual)
  rw [same] at idleRead ⊢
  change idle.val ≤ min (kaDeadline row) (utDeadline row)
  exact le_of_eq idleRead

end TcpLayerTopTimersBurstRows
