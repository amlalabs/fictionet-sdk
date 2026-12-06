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
timer that is off; `waiting_idle_rearm_owed` and `arm_idle_cache_bound` are what the
burst proofs read of it. -/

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

private theorem userTimeoutAt_val_eq_utDeadline {B E : Type} (row : conn.Conn B E) :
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
        by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
        · have hgt : row.incarnation.send.max > row.incarnation.send.una :=
            (UScalar.lt_equiv _ _).mpr hmax
          simp only [hgt, hmax, ↓reduceIte, sat_add_val, hfu]
        · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by
            intro h; exact hmax ((UScalar.lt_equiv _ _).mp h)
          simp only [hngt, hmax, Bool.false_eq_true, ↓reduceIte]
          by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
          · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
              simp [hka.1, UScalar.le_equiv, hka.2]
            rw [ite_eq_left hka_b, ite_eq_left hka]
            simp only [sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val, hfu]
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
          by_cases hmax : row.incarnation.send.una.val < row.incarnation.send.max.val
          · have hgt : row.incarnation.send.max > row.incarnation.send.una :=
            (UScalar.lt_equiv _ _).mpr hmax
            simp only [hgt, hmax, ↓reduceIte, sat_add_val, hfu]
          · have hngt : ¬ (row.incarnation.send.max > row.incarnation.send.una) := by
              intro h; exact hmax ((UScalar.lt_equiv _ _).mp h)
            simp only [hngt, hmax, Bool.false_eq_true, ↓reduceIte]
            by_cases hka : row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = true := by
                simp [hka.1, UScalar.le_equiv, hka.2]
              rw [ite_eq_left hka_b, ite_eq_left hka]
              simp only [sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val, hfu]
            · have hka_b : ((row.settings.keep_alive_ms != seq.FAR) &&
                  decide (row.incarnation.probes_unanswered ≥ 2#u8)) = false := by
                simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, UScalar.le_equiv]
                by_cases h1 : row.settings.keep_alive_ms = seq.FAR
                · exact Or.inl h1
                · exact Or.inr (fun h2 => hka ⟨h1, h2⟩)
              simp only [hka_b, Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_right hka]

private theorem keepAliveAt_val_eq_kaDeadline {B E : Type} (row : conn.Conn B E) :
    (TcpEffect.keepAliveAt row).val = kaDeadline row := by
  have hfu : U64.max = seq.FAR.val := by
    rw [seq.FAR_val]; simp [U64.max, UScalar.max, U64.numBits]
  unfold TcpEffect.keepAliveAt TcpEffect.keepAliveDue kaDeadline
  cases hko : row.incarnation.keep_alive_owed with
  | Owed => simp [hko]
  | No =>
    simp only [hko, TcpEffect.eligibleFlag, Bool.false_eq_true, reduceCtorEq, or_false]
    cases hst : row.incarnation.state <;>
      simp only [hst, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
        Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, not_false_eq_true,
        not_true_eq_false, decide_true, decide_false, false_or, true_or, or_true, or_false,
        eq_self_iff_true, ↓reduceIte]
    all_goals
      by_cases h1 : row.settings.keep_alive_ms = seq.FAR
      · simp [h1]
      · by_cases h3 : row.incarnation.send.max = row.incarnation.send.una
        · simp only [h1, h3, decide_false, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
            eq_self_iff_true, ne_eq, not_true_eq_false, false_or, ↓reduceIte]
          by_cases hp : 0 < row.incarnation.probes_unanswered.val
          · have hpgt : row.incarnation.probes_unanswered > 0#u8 :=
              (UScalar.lt_equiv _ _).mpr hp
            by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
              simp only [hp, hpgt, hl, eq_self_iff_true, ↓reduceIte, sat_add_val,
                TcpEffect.greater_val, TcpEffect.rtoMs_val, hfu]
          · have hpngt : ¬ (row.incarnation.probes_unanswered > 0#u8) := by
              intro h; exact hp ((UScalar.lt_equiv _ _).mp h)
            by_cases hl : row.incarnation.last_keep_alive = seq.FAR <;>
              simp only [hp, hpngt, hl, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte,
                sat_add_val, TcpEffect.greater_val, TcpEffect.rtoMs_val, hfu]
        · simp [h1, h3]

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
    keepAliveAt_val_eq_kaDeadline row, userTimeoutAt_val_eq_utDeadline row, ?_, rfl, rfl⟩
  dsimp only [TcpEffect.armed, TcpEffect.idleAt]
  rw [TcpEffect.lesser_val, keepAliveAt_val_eq_kaDeadline row, userTimeoutAt_val_eq_utDeadline row]

/-- The rearm of `backoff_waiting_first` with the keep-alive owed exactly when its deadline,
with nothing owed, is reached: the idle timer stays past a clock it was past, and is reached
only if it was before. -/
theorem waiting_idle_rearm_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (rtt : fictionet_core.rtt.Tcp) (retransmit now : U64)
    (ko : conn.KeepAlive)
    (old : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (grows : row.incarnation.rtt.rto.val ≤ rtt.rto.val)
    (hko : ko = conn.KeepAlive.Owed ↔
      (keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) ≤ now.val ∧
        keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) < seq.FAR.val))
    (run : alive.Conn.arm_idle iR iM eR eM
      { row with
        incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } = ok after) :
    (now.val < seq.FAR.val → now.val < row.incarnation.timers.idle.val →
      now.val < after.incarnation.timers.idle.val) ∧
    timerReached after.incarnation.timers.idle now ≤ timerReached row.incarnation.timers.idle now := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exactIdle, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM _ after run
  have utLater : utDeadline row ≤ utDeadline ({ row with
      incarnation.rtt := rtt,
      incarnation.timers.retransmit := retransmit,
      incarnation.keep_alive_owed := ko } : conn.Conn B E) :=
    (idleDeadlines_mono_rto row rtt retransmit grows).2
  have kaCases : kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) = seq.FAR.val ∨
      ¬ (kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) ≤ now.val ∧
        kaDeadline ({ row with
        incarnation.rtt := rtt,
        incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } : conn.Conn B E) < seq.FAR.val) := by
    cases ko with
    | Owed =>
      left
      unfold kaDeadline
      simp
    | No =>
      right
      rw [TcpLayerTopTimersBurstHost.kaDeadline_eq_keepAliveDeadline]
      intro h
      have := hko.mpr h
      cases this
  have rowUt : row.incarnation.timers.idle.val ≤ utDeadline row := le_trans old (min_le_right _ _)
  rw [exactIdle]
  refine ⟨fun nonFar before => ?_, ?_⟩
  · rcases kaCases with h | h <;> omega
  · unfold timerReached
    split
    · rename_i reached
      have hB : row.incarnation.timers.idle.val < seq.FAR.val ∧
          row.incarnation.timers.idle.val ≤ now.val := by
        rcases kaCases with h | h <;> constructor <;> omega
      rw [ite_eq_left hB]
    · exact Nat.zero_le _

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
