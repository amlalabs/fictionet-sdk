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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.PersistMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

theorem rto_ms_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (rto : U64)
    (h1000 : 1000 ≤ c.rtt.rto.val)
    (h : conn.Conn.rto_ms iR iM eR eM c = ok rto) :
    0 < rto.val := by
  have hv := TcpEffect.rto_ms_val iR iM eR eM c rto h
  have hfar : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  have h1000' : 1000 ≤ c.incarnation.rtt.rto.val := h1000
  omega


theorem rowSendProgress_lt_of_next_lt {Bf Rn : Type} (r1 r2 : conn.Conn Bf Rn)
    (hsyn : synUnsentBit r2 ≤ synUnsentBit r1)
    (hnext : min r1.incarnation.send.next.val seq.LIMIT.val < min r2.incarnation.send.next.val seq.LIMIT.val) :
    rowSendProgress r2 < rowSendProgress r1 := by
  unfold rowSendProgress
  set W := 8 * (seq.LIMIT.val + 4)
  have hW_def : W = 8 * (seq.LIMIT.val + 4) := rfl
  have h1 := resendRank_lt r1
  have h2 := resendRank_lt r2
  have hsyn_le : synUnsentBit r2 * ((seq.LIMIT.val + 1) * W) ≤ synUnsentBit r1 * ((seq.LIMIT.val + 1) * W) :=
    Nat.mul_le_mul_right _ hsyn
  have hsub_lt : seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val + 1 ≤
      seq.LIMIT.val - min r1.incarnation.send.next.val seq.LIMIT.val := by
    have : min r2.incarnation.send.next.val seq.LIMIT.val ≤ seq.LIMIT.val := Nat.min_le_right _ _
    omega
  have hmul : (seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val) * W + W ≤
      (seq.LIMIT.val - min r1.incarnation.send.next.val seq.LIMIT.val) * W := by
    calc (seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val) * W + W
        = (seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val + 1) * W := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (seq.LIMIT.val - min r1.incarnation.send.next.val seq.LIMIT.val) * W := Nat.mul_le_mul_right W hsub_lt
  cases r1.incarnation.retrans.probe_owed <;> cases r2.incarnation.retrans.probe_owed <;>
    cases r1.incarnation.keep_alive_owed <;> cases r2.incarnation.keep_alive_owed <;>
    cases r1.incarnation.ack_owed <;> cases r2.incarnation.ack_owed <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem rowSendProgress_lt_of_syn_drop {Bf Rn : Type} (r1 r2 : conn.Conn Bf Rn)
    (hsyn : synUnsentBit r2 < synUnsentBit r1) :
    rowSendProgress r2 < rowSendProgress r1 := by
  have h1 := synUnsentBit_le r1
  have hsyn2 : synUnsentBit r2 = 0 := by omega
  have hsyn1 : synUnsentBit r1 = 1 := by omega
  unfold rowSendProgress
  rw [hsyn1, hsyn2]
  set W := 8 * (seq.LIMIT.val + 4)
  have hW_def : W = 8 * (seq.LIMIT.val + 4) := rfl
  have h2 := resendRank_lt r2
  have hnx : seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val ≤ seq.LIMIT.val := Nat.sub_le _ _
  have hmul : (seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val) * W ≤ seq.LIMIT.val * W :=
    Nat.mul_le_mul_right W hnx
  have htop : 1 * ((seq.LIMIT.val + 1) * W) = seq.LIMIT.val * W + W := by
    rw [Nat.one_mul, Nat.add_mul, Nat.one_mul]
  cases r1.incarnation.retrans.probe_owed <;> cases r2.incarnation.retrans.probe_owed <;>
    cases r1.incarnation.keep_alive_owed <;> cases r2.incarnation.keep_alive_owed <;>
    cases r1.incarnation.ack_owed <;> cases r2.incarnation.ack_owed <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem refresh_cold_mask_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM row = ok row') :
    row' = { row with incarnation.cold_mask := row'.cold_mask } ∧
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hmask, hdef⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM row
  rw [hmask] at h
  obtain rfl := ok_inj h
  exact ⟨rfl, hdef⟩

/-! ## 2. `plan_row` preserves `rowBurstLe` unconditionally -/

/-- A step that keeps the probe bits, the reset bit and the send progress, and ticks no more,
is no step up in the burst order. -/
theorem rowBurstLe_of_ticking_le {Bf Rn : Type} (clk : U64) (r1 r2 : conn.Conn Bf Rn)
    (probe : probeAnsBit r2 = probeAnsBit r1)
    (ticking : tickingCount clk r2 ≤ tickingCount clk r1)
    (reset : resetBit r2 = resetBit r1)
    (send : rowSendProgress r2 ≤ rowSendProgress r1) :
    rowBurstLe clk r1 r2 := by
  rcases Nat.lt_or_eq_of_le ticking with drop | same
  · exact Or.inr ⟨probe, Or.inl drop⟩
  · exact Or.inr ⟨probe, Or.inr ⟨same, Or.inr ⟨reset, send⟩⟩⟩

/-- `arm_persist` at `now`, with the RTO at least 1000 ms, changes only the persist timer, and leaves none run out
that had not run out before. -/
private theorem arm_persist_only {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {now : U64} {row armed : conn.Conn B E}
    (floor : 1000 ≤ row.incarnation.rtt.rto.val)
    (run : output.Conn.arm_persist iR iM eR eM row now = ok armed) :
    ∃ persist, armed = TcpEffect.withPersist row persist ∧
      timerReached persist now ≤ timerReached row.incarnation.timers.persist now := by
  match (TcpEffect.arm_persist_effect iR iM eR eM row now armed).mp run with
  | .outstanding _ | .cleared_empty .. => exact ⟨_, rfl, (timerReached_far now).trans_le (Nat.zero_le _)⟩
  | .ecn_hold _ _ _ due _ =>
    have reached := (TcpLayerTier1.reached_iff _ now true due).1 rfl
    exact ⟨_, rfl, (timerReached_le _ _).trans_eq (ite_eq_left ⟨reached.2, reached.1⟩).symm⟩
  | .armed (pms := pms) (pms_ok := delay) .. =>
    have positive : 0 < pms.val := by
      match (TcpEffect.persist_ms_effect iR iM eR eM row pms).mp delay with
      | .mk (rto := rto) (rto_ok := readRto) =>
        unfold TcpEffect.persistMsOf
        split
        · simp [output.SWS_OVERRIDE_MS]
        · exact rto_ms_pos iR iM eR eM row rto floor readRto
    exact ⟨_, rfl, (timerReached_sat_add_pos now pms positive).trans_le (Nat.zero_le _)⟩
  | .kept .. => exact ⟨_, rfl, le_rfl⟩

/-- `hold` changes only the persist timer and the wake time, and leaves no persist timer run out that had not run
out before. -/
theorem hold_persist {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {now : U64} {row held : conn.Conn B E}
    (floor : 1000 ≤ row.incarnation.rtt.rto.val)
    (run : output.Conn.hold iR iM eR eM row now = ok held) :
    ∃ persist wake, held = { row with incarnation.timers.persist := persist, incarnation.timers.wake := wake } ∧
      timerReached persist now ≤ timerReached row.incarnation.timers.persist now := by
  cases (TcpEffect.hold_effect iR iM eR eM row now held).mp run with
  | @mk _ room _ arm _ settle =>
    obtain ⟨persist, rfl, sooner⟩ := arm_persist_only iR iM eR eM floor arm
    rw [TcpEffect.settle_eq] at settle
    obtain rfl := ok_inj settle
    rcases TcpEffect.holdTimers_cases (TcpEffect.withPersist row persist) room now with same | ⟨next, -⟩
    · rw [same]; exact ⟨_, _, rfl, sooner⟩
    · rw [next]
      exact ⟨_, _, rfl, (timerReached_sat_add_pos now 1#u64 (by decide)).trans_le (Nat.zero_le _)⟩

/-- A row that changes only its persist timer, its wake time and whether it owes is no step up in the burst order,
if on a row that probes the timer has run out only where it had before, or where the probe is due. -/
theorem rowBurstLe_of_persist {B E : Type} {clk persist wake : U64} {row : conn.Conn B E} (owes : Bool)
    (sooner : TcpEffect.probing row = true → timerReached persist clk ≤ probeReached clk row) :
    rowBurstLe clk row
      { row with owes := owes, incarnation.timers.persist := persist, incarnation.timers.wake := wake } :=
  rowBurstLe_of_ticking_le clk _ _ rfl
    (tickingCount_le_of_probes clk _ _ rfl rfl id rfl rfl rfl rfl rfl
      (probeWork_le id id rfl .rfl (.inr rfl) le_rfl sooner)) rfl le_rfl

/-- Denial cleanup can clear persist and settle wake. The other timers are kept. -/
theorem denied_persist_timers (before after : conn.Timers) (reached : Bool)
    (settled : (if reached then conn.Timers.settle { before with persist := seq.FAR }
      else ok before) = ok after) :
    after = before ∨ ∃ wake, after = { before with persist := seq.FAR, wake := wake } := by
  cases reached with
  | false => exact Or.inl (ok_inj settled).symm
  | true =>
    obtain ⟨wake, ran, _⟩ := TcpEffect.settle_exists
      { before with persist := seq.FAR }
    exact Or.inr ⟨wake, ok_inj (settled.symm.trans ran)⟩

structure ArmIdleFields {B E : Type} (row row' : conn.Conn B E) : Prop where
  state : row'.incarnation.state = row.incarnation.state
  cold_mask : row'.incarnation.cold_mask = row.incarnation.cold_mask
  reopen : row'.reopen = row.reopen
  probe_answered : row'.incarnation.probe_answered = row.incarnation.probe_answered
  reset : row'.reset = row.reset
  isn : row'.incarnation.isn = row.incarnation.isn
  send : row'.incarnation.send = row.incarnation.send
  resend : row'.incarnation.resend = row.incarnation.resend
  send_cold : row'.incarnation.send_cold = row.incarnation.send_cold
  keep_alive_owed : row'.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed
  ack_owed : row'.incarnation.ack_owed = row.incarnation.ack_owed
  timers_time_wait : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait
  timers_retransmit : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit
  timers_ack : row'.incarnation.timers.ack = row.incarnation.timers.ack
  keep_alive_deadline : row'.incarnation.keep_alive_at.val = kaDeadline row
  user_timeout_deadline : (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) →
    row'.incarnation.user_timeout_at.val = userTimeoutDeadline row
  idle_deadline : (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) →
    row'.incarnation.timers.idle.val = min (kaDeadline row) (userTimeoutDeadline row)
  rtt : row'.incarnation.rtt = row.incarnation.rtt
  rtt_config : row'.incarnation.rtt_config = row.incarnation.rtt_config

end TcpLayerTopTimersBurstRows
