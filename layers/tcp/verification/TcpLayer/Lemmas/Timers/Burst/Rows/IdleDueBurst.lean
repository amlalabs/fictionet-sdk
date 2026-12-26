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
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Effect.Seq.Reached

/-! # `idle_due` does not raise a row's burst measure

`idle_due_burst` reads one run of `idle_due` through `TcpEffect.idle_due_effect`:
a run that keeps the row open leaves its idle timer unreached, and a closing run
stops every timer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open TcpLayerTopTimersBurstSent (sat_add_val timerReached_of_not timerReached_far timerReached_sat_add_pos)

namespace TcpLayerTopTimersBurstRows

/-- `idle_due` that keeps the row open sends nothing. -/
theorem idle_due_send {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now : U64} {row row' : conn.Conn B E}
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (false, row')) :
    row'.incarnation.send = row.incarnation.send := by
  have rearmed (r : conn.Conn B E) (run : TcpEffect.IdleDueRearm iR iM eR eM r now (false, row')) :
      row'.incarnation.send = r.incarnation.send := by
    cases run with
    | keepAlive _ keep arm =>
      rw [TcpEffect.arm_idle_eq] at arm
      obtain rfl := ok_inj arm
      cases (TcpEffect.keep_alive_due_effect iR iM eR eM r now _).mp keep <;> rfl
    | noKeepAlive _ arm =>
      rw [TcpEffect.arm_idle_eq] at arm
      obtain rfl := ok_inj arm
      rfl
  cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp h with
  | quiet => rfl
  | rearm _ _ _ _ run => exact rearmed _ run
  | answered _ _ _ _ run => exact rearmed row run

theorem idle_due_burst {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (closed : Bool)
    (hnow : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (closed, row')) :
    probeAnsBit row' ≤ probeAnsBit row ∧
    (closed = true →
      tickingCount now row' = 0 ∧
      (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (closed = false →
      probeAnsBit row' = probeAnsBit row ∧
      row'.incarnation.rtt = row.incarnation.rtt ∧ row'.incarnation.rtt_config = row.incarnation.rtt_config ∧
      row'.incarnation.cold_mask = row.incarnation.cold_mask ∧ row'.incarnation.state = row.incarnation.state ∧
      (row'.reopen = row.reopen ∧ row'.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧
      row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
      row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      timerReached row'.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now ∧
      timerReached row'.incarnation.timers.idle now = 0 ∧
      (timerReached row.incarnation.timers.idle now = 0 → row' = row) ∧
      row'.timers.idle.val ≤ min (kaDeadline row') (userTimeoutDeadline row')) := by
  have rearm_steps : ∀ (c0 c2 : conn.Conn B E), TcpEffect.IdleDueRearm iR iM eR eM c0 now (false, c2) →
      ∃ b4 c1, seq.reached c0.incarnation.keep_alive_at now = ok b4 ∧
        (if b4 = true then alive.Conn.keep_alive_due iR iM eR eM c0 now else ok (false, c0)) = ok (false, c1) ∧
        alive.Conn.arm_idle iR iM eR eM c1 = ok c2 := by
    intro c0 c2 rearm
    cases rearm with
    | keepAlive reached keep arm => exact ⟨true, _, reached, by simp only [↓reduceIte]; exact keep, arm⟩
    | noKeepAlive reached arm => exact ⟨false, c0, reached, rfl, arm⟩
  have rearm_close : ∀ (r0 : conn.Conn B E),
      r0.incarnation.probe_answered = row.incarnation.probe_answered →
      r0.reopen = row.reopen →
      (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) →
      alive.Conn.keep_alive_due iR iM eR eM r0 now = ok (true, row') →
      probeAnsBit row' ≤ probeAnsBit row ∧
      tickingCount now row' = 0 ∧
      (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed) ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    intro r0 hpa hrp hdisj hka
    match (TcpEffect.keep_alive_due_effect iR iM eR eM r0 now (true, row')).mp hka with
    | .abort (queue := hq) (delete := hd) .. =>
      obtain ⟨_, _, queued, _, rs, hq0, hd0, hrs0, _, _, _, hcl⟩ :=
        TcpLayerTopTimersTickRow.keep_alive_abort_row_spec iR iM eR eM r0
      obtain rfl := ok_inj (hq.symm.trans hq0)
      obtain rfl := ok_inj (hd.symm.trans hd0)
      unfold alive.Conn.delete_timed_out at hd
      rw [TcpEffect.flush_and_close_eq] at hd
      obtain ⟨_, c2, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' hd
      have hpa' : row'.incarnation.probe_answered = row.incarnation.probe_answered := by rw [hcl, hpa]
      have htw' : row'.reopen.from_tw = false := by
        have : row'.reopen = rs := by rw [hcl]
        rw [this, ← hrs0, ← reopenState_NONE_lit]
      refine ⟨?_, c2, hdisj, clear⟩
      unfold probeAnsBit
      rw [htw', hpa']
      cases row.reopen.from_tw <;> simp
  cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp h with
  | quiet _ _ hb3 _ =>
    have hb3_iff := TcpLayerTier1.reached_iff row.incarnation.timers.idle now false hb3
    have ht0 : timerReached row.incarnation.timers.idle now = 0 :=
      timerReached_of_not _ _ (fun ⟨h1, h2⟩ => by have := hb3_iff.2 ⟨h2, h1⟩; cases this)
    exact ⟨le_refl _, (fun hc => by cases hc),
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, le_refl _, ht0, (fun _ => rfl),
        hidle.1 ▸ min_le_min hidle.2.1 hidle.2.2.1⟩)⟩
  | answered _ hb2 _ hzwp' rearm =>
    have hut_r : row.incarnation.user_timeout_at.val ≤ now.val ∧
        row.incarnation.user_timeout_at.val < seq.FAR.val :=
      (TcpLayerTier1.reached_iff row.incarnation.user_timeout_at now true hb2).1 rfl
    have ht1 : timerReached row.incarnation.timers.idle now = 1 := by
      have hm := hidle.1; unfold timerReached; simp; omega
    cases rearm with
    | keepAliveClosed _ hka =>
      have ⟨p1, p2, p3, p4⟩ := rearm_close row rfl rfl (Or.inl ht1) hka
      exact ⟨p1, (fun _ => ⟨p2, p3, p4⟩), (fun hc => by cases hc)⟩
    | keepAlive reach keep arm =>
      have hrearm : TcpEffect.IdleDueRearm iR iM eR eM
          row now (false, row') :=
        .keepAlive reach keep arm
      obtain ⟨b4, self1, hb4, hself1, harm⟩ := rearm_steps _ _ hrearm
      have hb4_iff := TcpLayerTier1.reached_iff row.incarnation.keep_alive_at now b4 hb4
      have hka_res : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
          (self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
            self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            timerReached self1.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now) ∧
          self1.incarnation.send = row.incarnation.send ∧
          self1.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
          self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
          (b4 = true → kaDeadline self1 = seq.FAR.val) ∧
          (b4 = false → kaDeadline self1 = kaDeadline row) := by
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself1
          obtain rfl := Prod.mk.inj (ok_inj hself1) |>.2
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => rfl)⟩
        | true =>
          simp only [↓reduceIte] at hself1
          match (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hself1 with
          | .owed .. =>
            exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl,
              (fun _ => by simp [kaDeadline, keepAliveDeadline]), (fun hc => by cases hc)⟩
          | .owedAck .. =>
            exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl,
              ⟨rfl, rfl, by change timerReached seq.FAR now ≤ _; rw [timerReached_far]; exact Nat.zero_le _⟩,
              rfl, rfl, rfl, rfl, (fun _ => by simp [kaDeadline, keepAliveDeadline, TcpEffect.owedAckRow]), (fun hc => by cases hc)⟩
          | .restart (not_owed := not_owed) =>
            refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl, (fun _ => ?_), (fun hc => by cases hc)⟩
            unfold kaDeadline keepAliveDeadline
            by_cases elig : TcpEffect.KeepAliveEligible row.incarnation.state
            · have flight : row.incarnation.send.max ≠ row.incarnation.send.una :=
                fun hm => not_owed ⟨elig, hm⟩
              simp [flight]
            · cases state : row.incarnation.state <;>
                simp [state, TcpEffect.KeepAliveEligible] at elig ⊢
      have hiss : HasFourTuple self1.state → self1.send.iss.val ≤ self1.send.una.val := by
        change HasFourTuple self1.incarnation.state →
          self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
        rw [hka_res.1, hka_res.2.2.2.2.2.1]
        exact hidle.2.2.2.2
      obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
        arm_idle_spec_with_far iR iM eR eM self1 row' hiss harm
      have hut_far : userTimeoutDeadline self1 = seq.FAR.val := by
        obtain ⟨window, answered, origin⟩ : self1.incarnation.send.window = 0#u64 ∧
            self1.incarnation.probe_answered = conn.Answered.Yes ∧
            self1.incarnation.send.iss.val < self1.incarnation.send.una.val := by
          rw [hka_res.2.2.2.2.2.1, hka_res.2.2.2.1]
          exact hzwp'
        have different : (self1.incarnation.send.una == self1.incarnation.send.iss) = false :=
          beq_eq_false_iff_ne.mpr fun same => origin.ne (congrArg UScalar.val same.symm)
        cases state : self1.incarnation.state <;>
          simp [userTimeoutDeadline, conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
            window, answered, different, state]
      have hidle_zero : timerReached row'.incarnation.timers.idle now = 0 := by
        apply timerReached_of_not
        rw [a17, hut_far]
        cases hb4_v : b4 with
        | true =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.1 hb4_v, Nat.min_self]; omega
        | false =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.2 hb4_v]
          have hnot_ka : ¬ (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val) := by
            intro h1; have := hb4_iff.2 h1; rw [hb4_v] at this; cases this
          have hle_ka := hidle.2.1
          intro ⟨hlt1, hle1⟩
          have h1 : kaDeadline row < seq.FAR.val := by omega
          have h2 : kaDeadline row ≤ now.val := by omega
          exact hnot_ka ⟨by omega, by omega⟩
      have hpa_eq : probeAnsBit row' = probeAnsBit row := by
        unfold probeAnsBit; rw [a3.1, hka_res.2.2.1.1, a4, hka_res.2.2.2.1]
      exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
        ⟨hpa_eq, a18.trans hka_res.2.2.2.2.2.2.2.1, a19.trans hka_res.2.2.2.2.2.2.2.2.1,
         a2.trans hka_res.2.1, a1.trans hka_res.1, ⟨a3.1.trans hka_res.2.2.1.1, a3.2.trans hka_res.2.2.1.2⟩,
         a12.trans hka_res.2.2.2.2.1.1, a13.trans hka_res.2.2.2.2.1.2.1,
         by rw [a14]; exact hka_res.2.2.2.2.1.2.2, hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ hiss harm⟩)⟩
    | noKeepAlive reach arm =>
      have hrearm : TcpEffect.IdleDueRearm iR iM eR eM
          row now (false, row') :=
        .noKeepAlive reach arm
      obtain ⟨b4, self1, hb4, hself1, harm⟩ := rearm_steps _ _ hrearm
      have hb4_iff := TcpLayerTier1.reached_iff row.incarnation.keep_alive_at now b4 hb4
      have hka_res : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
          (self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
            self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            timerReached self1.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now) ∧
          self1.incarnation.send = row.incarnation.send ∧
          self1.settings.user_timeout_ms = row.settings.user_timeout_ms ∧
          self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
          (b4 = true → kaDeadline self1 = seq.FAR.val) ∧
          (b4 = false → kaDeadline self1 = kaDeadline row) := by
        cases b4 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hself1
          obtain rfl := Prod.mk.inj (ok_inj hself1) |>.2
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => rfl)⟩
        | true =>
          simp only [↓reduceIte] at hself1
          match (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hself1 with
          | .owed .. =>
            exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl,
              (fun _ => by simp [kaDeadline, keepAliveDeadline]), (fun hc => by cases hc)⟩
          | .owedAck .. =>
            exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl,
              ⟨rfl, rfl, by change timerReached seq.FAR now ≤ _; rw [timerReached_far]; exact Nat.zero_le _⟩,
              rfl, rfl, rfl, rfl, (fun _ => by simp [kaDeadline, keepAliveDeadline, TcpEffect.owedAckRow]), (fun hc => by cases hc)⟩
          | .restart (not_owed := not_owed) =>
            refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, rfl, rfl, (fun _ => ?_), (fun hc => by cases hc)⟩
            unfold kaDeadline keepAliveDeadline
            by_cases elig : TcpEffect.KeepAliveEligible row.incarnation.state
            · have flight : row.incarnation.send.max ≠ row.incarnation.send.una :=
                fun hm => not_owed ⟨elig, hm⟩
              simp [flight]
            · cases state : row.incarnation.state <;>
                simp [state, TcpEffect.KeepAliveEligible] at elig ⊢
      have hiss : HasFourTuple self1.state → self1.send.iss.val ≤ self1.send.una.val := by
        change HasFourTuple self1.incarnation.state →
          self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
        rw [hka_res.1, hka_res.2.2.2.2.2.1]
        exact hidle.2.2.2.2
      obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
        arm_idle_spec_with_far iR iM eR eM self1 row' hiss harm
      have hut_far : userTimeoutDeadline self1 = seq.FAR.val := by
        obtain ⟨window, answered, origin⟩ : self1.incarnation.send.window = 0#u64 ∧
            self1.incarnation.probe_answered = conn.Answered.Yes ∧
            self1.incarnation.send.iss.val < self1.incarnation.send.una.val := by
          rw [hka_res.2.2.2.2.2.1, hka_res.2.2.2.1]
          exact hzwp'
        have different : (self1.incarnation.send.una == self1.incarnation.send.iss) = false :=
          beq_eq_false_iff_ne.mpr fun same => origin.ne (congrArg UScalar.val same.symm)
        cases state : self1.incarnation.state <;>
          simp [userTimeoutDeadline, conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
            window, answered, different, state]
      have hidle_zero : timerReached row'.incarnation.timers.idle now = 0 := by
        apply timerReached_of_not
        rw [a17, hut_far]
        cases hb4_v : b4 with
        | true =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.1 hb4_v, Nat.min_self]; omega
        | false =>
          rw [hka_res.2.2.2.2.2.2.2.2.2.2 hb4_v]
          have hnot_ka : ¬ (row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val) := by
            intro h1; have := hb4_iff.2 h1; rw [hb4_v] at this; cases this
          have hle_ka := hidle.2.1
          intro ⟨hlt1, hle1⟩
          have h1 : kaDeadline row < seq.FAR.val := by omega
          have h2 : kaDeadline row ≤ now.val := by omega
          exact hnot_ka ⟨by omega, by omega⟩
      have hpa_eq : probeAnsBit row' = probeAnsBit row := by
        unfold probeAnsBit; rw [a3.1, hka_res.2.2.1.1, a4, hka_res.2.2.2.1]
      exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
        ⟨hpa_eq, a18.trans hka_res.2.2.2.2.2.2.2.1, a19.trans hka_res.2.2.2.2.2.2.2.2.1,
         a2.trans hka_res.2.1, a1.trans hka_res.1, ⟨a3.1.trans hka_res.2.2.1.1, a3.2.trans hka_res.2.2.1.2⟩,
         a12.trans hka_res.2.2.2.2.1.1, a13.trans hka_res.2.2.2.2.1.2.1,
         by rw [a14]; exact hka_res.2.2.2.2.1.2.2, hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ hiss harm⟩)⟩
  | rearm _ hb2 hb3 _ rearm =>
    have hb3_iff := TcpLayerTier1.reached_iff row.incarnation.timers.idle now true hb3
    have hidle_reached : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val :=
      hb3_iff.1 rfl
    have ht1 : timerReached row.incarnation.timers.idle now = 1 := by
      unfold timerReached; simp [hidle_reached.1, hidle_reached.2]
    have hnot_ut : ¬ (row.incarnation.user_timeout_at.val ≤ now.val ∧
        row.incarnation.user_timeout_at.val < seq.FAR.val) := fun h1 => by
      have := (TcpLayerTier1.reached_iff row.incarnation.user_timeout_at now false hb2).2 h1; cases this
    have hka_reached : row.incarnation.keep_alive_at.val ≤ now.val ∧ row.incarnation.keep_alive_at.val < seq.FAR.val := by
      have hm := hidle.1; omega
    cases rearm with
    | keepAliveClosed _ hka =>
      have ⟨p1, p2, p3, p4⟩ := rearm_close row rfl rfl (Or.inl ht1) hka
      exact ⟨p1, (fun _ => ⟨p2, p3, p4⟩), (fun hc => by cases hc)⟩
    | keepAlive reach keep arm =>
      have hrearm : TcpEffect.IdleDueRearm iR iM eR eM row now (false, row') :=
        .keepAlive reach keep arm
      obtain ⟨b4, self1, hb4, hka_due, harm⟩ := rearm_steps _ _ hrearm
      have hb4_true : b4 = true := (TcpLayerTier1.reached_iff row.incarnation.keep_alive_at now b4 hb4).2 hka_reached
      subst hb4_true
      simp only [↓reduceIte] at hka_due
      have hka1_props : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
          (self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
            self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            timerReached self1.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now) ∧
          self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
          kaDeadline self1 = seq.FAR.val ∧
          userTimeoutDeadline row ≤ userTimeoutDeadline self1 := by
        match (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hka_due with
        | .owed .. =>
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, by simp [kaDeadline, keepAliveDeadline],
            by unfold userTimeoutDeadline; exact le_refl _⟩
        | .owedAck .. =>
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl,
            ⟨rfl, rfl, by change timerReached seq.FAR now ≤ _; rw [timerReached_far]; exact Nat.zero_le _⟩,
            rfl, rfl, by simp [kaDeadline, keepAliveDeadline, TcpEffect.owedAckRow],
            by unfold userTimeoutDeadline TcpEffect.owedAckRow; exact le_refl _⟩
        | .restart (not_owed := not_owed) =>
          refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, ?_, ?_⟩
          · unfold kaDeadline keepAliveDeadline
            by_cases elig : TcpEffect.KeepAliveEligible row.incarnation.state
            · have flight : row.incarnation.send.max ≠ row.incarnation.send.una :=
                fun hm => not_owed ⟨elig, hm⟩
              simp [flight]
            · cases state : row.incarnation.state <;>
                simp [state, TcpEffect.KeepAliveEligible] at elig ⊢
          · let restarted := { row with incarnation.keep_alive_from := now }
            change userTimeoutDeadline row ≤ userTimeoutDeadline restarted
            have waiting : TcpEffect.undelivered restarted = TcpEffect.undelivered row := rfl
            have passive : TcpEffect.halfOpenPassive restarted = TcpEffect.halfOpenPassive row := rfl
            have left : TcpEffect.resendLeft restarted = TcpEffect.resendLeft row := rfl
            have until_ : TcpEffect.resendUntil restarted = TcpEffect.resendUntil row := rfl
            unfold userTimeoutDeadline
            rw [waiting, passive, left, until_]
            dsimp only [restarted, conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
              conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.retrans,
              conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
            split_ifs <;> first
              | exact le_rfl
              | exact max_le_max le_rfl (min_le_min (Nat.add_le_add_right hnow _) le_rfl)
      have hiss : HasFourTuple self1.state → self1.send.iss.val ≤ self1.send.una.val := by
        change HasFourTuple self1.incarnation.state →
          self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
        have send : self1.incarnation.send = row.incarnation.send := by
          cases (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hka_due <;> rfl
        rw [hka1_props.1, send]
        exact hidle.2.2.2.2
      obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
        arm_idle_spec_with_far iR iM eR eM self1 row' hiss harm
      have hidle_zero : timerReached row'.incarnation.timers.idle now = 0 := by
        apply timerReached_of_not
        rw [a17, hka1_props.2.2.2.2.2.2.2.1]
        have hle_ut : row.incarnation.user_timeout_at.val ≤ userTimeoutDeadline self1 :=
          le_trans hidle.2.2.1 hka1_props.2.2.2.2.2.2.2.2
        intro ⟨hlt1, hle1⟩
        have h1 : userTimeoutDeadline self1 < seq.FAR.val := by omega
        have h2 : userTimeoutDeadline self1 ≤ now.val := by omega
        exact hnot_ut ⟨by omega, by omega⟩
      have hpa_eq : probeAnsBit row' = probeAnsBit row := by
        unfold probeAnsBit; rw [a3.1, hka1_props.2.2.1.1, a4, hka1_props.2.2.2.1]
      exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
        ⟨hpa_eq, a18.trans hka1_props.2.2.2.2.2.1, a19.trans hka1_props.2.2.2.2.2.2.1,
         a2.trans hka1_props.2.1, a1.trans hka1_props.1, ⟨a3.1.trans hka1_props.2.2.1.1, a3.2.trans hka1_props.2.2.1.2⟩,
         a12.trans hka1_props.2.2.2.2.1.1, a13.trans hka1_props.2.2.2.2.1.2.1,
         by rw [a14]; exact hka1_props.2.2.2.2.1.2.2, hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ hiss harm⟩)⟩
    | noKeepAlive reach arm =>
      have hrearm : TcpEffect.IdleDueRearm iR iM eR eM row now (false, row') :=
        .noKeepAlive reach arm
      obtain ⟨b4, self1, hb4, hka_due, harm⟩ := rearm_steps _ _ hrearm
      have hb4_true : b4 = true := (TcpLayerTier1.reached_iff row.incarnation.keep_alive_at now b4 hb4).2 hka_reached
      subst hb4_true
      simp only [↓reduceIte] at hka_due
      have hka1_props : self1.incarnation.state = row.incarnation.state ∧ self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          (self1.reopen = row.reopen ∧ self1.incarnation.tw_at_far = row.incarnation.tw_at_far) ∧ self1.incarnation.probe_answered = row.incarnation.probe_answered ∧
          (self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
            self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            timerReached self1.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now) ∧
          self1.incarnation.rtt = row.incarnation.rtt ∧ self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
          kaDeadline self1 = seq.FAR.val ∧
          userTimeoutDeadline row ≤ userTimeoutDeadline self1 := by
        match (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hka_due with
        | .owed .. =>
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, by simp [kaDeadline, keepAliveDeadline],
            by unfold userTimeoutDeadline; exact le_refl _⟩
        | .owedAck .. =>
          exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl,
            ⟨rfl, rfl, by change timerReached seq.FAR now ≤ _; rw [timerReached_far]; exact Nat.zero_le _⟩,
            rfl, rfl, by simp [kaDeadline, keepAliveDeadline, TcpEffect.owedAckRow],
            by unfold userTimeoutDeadline TcpEffect.owedAckRow; exact le_refl _⟩
        | .restart (not_owed := not_owed) =>
          refine ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, le_refl _⟩, rfl, rfl, ?_, ?_⟩
          · unfold kaDeadline keepAliveDeadline
            by_cases elig : TcpEffect.KeepAliveEligible row.incarnation.state
            · have flight : row.incarnation.send.max ≠ row.incarnation.send.una :=
                fun hm => not_owed ⟨elig, hm⟩
              simp [flight]
            · cases state : row.incarnation.state <;>
                simp [state, TcpEffect.KeepAliveEligible] at elig ⊢
          · let restarted := { row with incarnation.keep_alive_from := now }
            change userTimeoutDeadline row ≤ userTimeoutDeadline restarted
            have waiting : TcpEffect.undelivered restarted = TcpEffect.undelivered row := rfl
            have passive : TcpEffect.halfOpenPassive restarted = TcpEffect.halfOpenPassive row := rfl
            have left : TcpEffect.resendLeft restarted = TcpEffect.resendLeft row := rfl
            have until_ : TcpEffect.resendUntil restarted = TcpEffect.resendUntil row := rfl
            unfold userTimeoutDeadline
            rw [waiting, passive, left, until_]
            dsimp only [restarted, conn.Conn.state, conn.Conn.send, conn.Conn.probe_answered,
              conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.retrans,
              conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
            split_ifs <;> first
              | exact le_rfl
              | exact max_le_max le_rfl (min_le_min (Nat.add_le_add_right hnow _) le_rfl)
      have hiss : HasFourTuple self1.state → self1.send.iss.val ≤ self1.send.una.val := by
        change HasFourTuple self1.incarnation.state →
          self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
        have send : self1.incarnation.send = row.incarnation.send := by
          cases (TcpEffect.keep_alive_due_effect iR iM eR eM _ now (false, self1)).mp hka_due <;> rfl
        rw [hka1_props.1, send]
        exact hidle.2.2.2.2
      obtain ⟨a1, a2, a3, a4, _, _, _, _, _, _, _, a12, a13, a14, _, _, a17, a18, a19⟩ :=
        arm_idle_spec_with_far iR iM eR eM self1 row' hiss harm
      have hidle_zero : timerReached row'.incarnation.timers.idle now = 0 := by
        apply timerReached_of_not
        rw [a17, hka1_props.2.2.2.2.2.2.2.1]
        have hle_ut : row.incarnation.user_timeout_at.val ≤ userTimeoutDeadline self1 :=
          le_trans hidle.2.2.1 hka1_props.2.2.2.2.2.2.2.2
        intro ⟨hlt1, hle1⟩
        have h1 : userTimeoutDeadline self1 < seq.FAR.val := by omega
        have h2 : userTimeoutDeadline self1 ≤ now.val := by omega
        exact hnot_ut ⟨by omega, by omega⟩
      have hpa_eq : probeAnsBit row' = probeAnsBit row := by
        unfold probeAnsBit; rw [a3.1, hka1_props.2.2.1.1, a4, hka1_props.2.2.2.1]
      exact ⟨le_of_eq hpa_eq, (fun hc => by cases hc), (fun _ =>
        ⟨hpa_eq, a18.trans hka1_props.2.2.2.2.2.1, a19.trans hka1_props.2.2.2.2.2.2.1,
         a2.trans hka1_props.2.1, a1.trans hka1_props.1, ⟨a3.1.trans hka1_props.2.2.1.1, a3.2.trans hka1_props.2.2.1.2⟩,
         a12.trans hka1_props.2.2.2.2.1.1, a13.trans hka1_props.2.2.2.2.1.2.1,
         by rw [a14]; exact hka1_props.2.2.2.2.1.2.2, hidle_zero, (fun h0 => by omega), arm_idle_cache_bound iR iM eR eM _ _ hiss harm⟩)⟩
  | close _ hb2 _ timedOut _ _ _ _ hclose =>
    obtain ⟨c1, c2, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' hclose
    have hdisj : timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ conn.State.Closed := by
      rcases timedOut with hb2t | far
      · left
        subst hb2t
        have hut_r := (TcpLayerTier1.reached_iff row.incarnation.user_timeout_at now true hb2).1 rfl
        have hm := hidle.1; unfold timerReached; simp; omega
      · right; intro hcl; have active := far.active; simp [TcpEffect.inactive, hcl] at active
    exact ⟨c1, (fun _ => ⟨c2, hdisj, clear⟩), (fun hc => by cases hc)⟩

end TcpLayerTopTimersBurstRows
