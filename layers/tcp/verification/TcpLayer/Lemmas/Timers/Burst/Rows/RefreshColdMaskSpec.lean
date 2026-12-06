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
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

theorem rto_ms_val {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (rto : U64)
    (h : conn.Conn.rto_ms iR iM eR eM c = ok rto) :
    rto.val = min c.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hrv : r.val = c.rtt.rto.val := by
    have hsp := RttProofs.tcp_rto_spec c.rtt
    rw [hr] at hsp
    simpa [RttProofs.tcp] using hsp
  simp only [lift, bind_ok] at h
  have hfar128 : (UScalar.cast UScalarTy.U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have hlt : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by
      rw [seq.FAR_val]; decide
    exact Nat.mod_eq_of_lt hlt
  split at h
  · rename_i hgt
    obtain rfl := ok_inj h
    have hgtv : seq.FAR.val < r.val := by rw [← hfar128]; exact hgt
    omega
  · rename_i hle
    obtain rfl := ok_inj h
    have hlev : r.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast UScalarTy.U128 seq.FAR).val < r.val := hle
      rw [hfar128] at this; omega
    rw [UScalar.cast_val_eq]
    have hlt64 : r.val < 2 ^ UScalarTy.U64.numBits := by
      have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt64, hrv]
    omega

theorem rto_ms_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (rto : U64)
    (h1000 : 1000 ≤ c.rtt.rto.val)
    (h : conn.Conn.rto_ms iR iM eR eM c = ok rto) :
    0 < rto.val := by
  have hv := rto_ms_val iR iM eR eM c rto h
  have hfar : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
  omega

theorem reached_iff (t now : U64) (b : Bool) (h : seq.reached t now = ok b) :
    (b = true ↔ (t.val ≤ now.val ∧ t.val < seq.FAR.val)) := by
  unfold seq.reached at h
  obtain rfl := ok_inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

theorem rowSendProgress_lt_of_next_lt {Bf Rn : Type} (r1 r2 : conn.Conn Bf Rn)
    (hsyn : synUnsentBit r2 ≤ synUnsentBit r1)
    (hnext : min r1.incarnation.send.next.val seq.LIMIT.val < min r2.incarnation.send.next.val seq.LIMIT.val) :
    rowSendProgress r2 < rowSendProgress r1 := by
  unfold rowSendProgress
  set W := 4 * (seq.LIMIT.val + 4)
  have hW_def : W = 4 * (seq.LIMIT.val + 4) := rfl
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
  set W := 4 * (seq.LIMIT.val + 4)
  have hW_def : W = 4 * (seq.LIMIT.val + 4) := rfl
  have h2 := resendRank_lt r2
  have hnx : seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val ≤ seq.LIMIT.val := Nat.sub_le _ _
  have hmul : (seq.LIMIT.val - min r2.incarnation.send.next.val seq.LIMIT.val) * W ≤ seq.LIMIT.val * W :=
    Nat.mul_le_mul_right W hnx
  have htop : 1 * ((seq.LIMIT.val + 1) * W) = seq.LIMIT.val * W + W := by
    rw [Nat.one_mul, Nat.add_mul, Nat.one_mul]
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

theorem hold_burst_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (row row' : conn.Conn B E)
    (h : output.Conn.hold iR iM eR eM row now = ok row') :
    probeAnsBit row' = probeAnsBit row ∧
    tickingCount clk row' = tickingCount clk row ∧
    resetBit row' = resetBit row ∧
    rowSendProgress row' = rowSendProgress row ∧ rowMssBudget row' = rowMssBudget row := by
  unfold output.Conn.hold output.Conn.arm_persist at h
  obtain ⟨row1, h1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have ht_fields : t.time_wait = row1.incarnation.timers.time_wait ∧ t.idle = row1.incarnation.timers.idle ∧
      t.retransmit = row1.incarnation.timers.retransmit ∧ t.ack = row1.incarnation.timers.ack := by
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      obtain rfl := ok_inj ht; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj ht; exact ⟨rfl, rfl, rfl, rfl⟩
  have ht1_fields : t1.time_wait = row1.incarnation.timers.time_wait ∧ t1.idle = row1.incarnation.timers.idle ∧
      t1.retransmit = row1.incarnation.timers.retransmit ∧ t1.ack = row1.incarnation.timers.ack := by
    unfold conn.Timers.settle at ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
    obtain rfl := ok_inj ht1
    exact ht_fields
  have hr1_eq : probeAnsBit row1 = probeAnsBit row ∧
      row1.incarnation.cold_mask = row.incarnation.cold_mask ∧ row1.incarnation.state = row.incarnation.state ∧
      row1.incarnation.tw_at_far = row.incarnation.tw_at_far ∧
      row1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧ row1.incarnation.timers.idle = row.incarnation.timers.idle ∧
      row1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧ row1.incarnation.timers.ack = row.incarnation.timers.ack ∧
      resetBit row1 = resetBit row ∧ rowSendProgress row1 = rowSendProgress row ∧ rowMssBudget row1 = rowMssBudget row := by
    split at h1
    · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨u, _, h1⟩ := bind_ok_inv h1
      split at h1
      · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        split at h1
        · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split at h1
          · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
            simp only [lift, bind_ok] at h1
            obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain rfl := ok_inj h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hr1_eq.1, ?_, hr1_eq.2.2.2.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.2.2.2⟩
  unfold tickingCount
  simp only [hr1_eq.2.1, hr1_eq.2.2.1, hr1_eq.2.2.2.1, ht1_fields.1, ht1_fields.2.1,
    ht1_fields.2.2.1, ht1_fields.2.2.2, hr1_eq.2.2.2.2.1, hr1_eq.2.2.2.2.2.1,
    hr1_eq.2.2.2.2.2.2.1, hr1_eq.2.2.2.2.2.2.2.1]

/-- Denial cleanup can clear persist and settle wake. The other timers are kept. -/
theorem denied_persist_timers (before after : conn.Timers) (reached : Bool)
    (settled : (if reached then conn.Timers.settle { before with persist := seq.FAR }
      else ok before) = ok after) :
    after = before ∨ ∃ wake, after = { before with persist := seq.FAR, wake := wake } := by
  cases reached with
  | false => exact Or.inl (ok_inj settled).symm
  | true =>
    obtain ⟨wake, ran, _⟩ := TcpLayerTopTimersTickRow.timers_settle_spec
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
  user_timeout_deadline : row'.incarnation.user_timeout_at.val = utDeadline row
  idle_deadline : row'.incarnation.timers.idle.val = min (kaDeadline row) (utDeadline row)
  rtt : row'.incarnation.rtt = row.incarnation.rtt
  rtt_config : row'.incarnation.rtt_config = row.incarnation.rtt_config

end TcpLayerTopTimersBurstRows
