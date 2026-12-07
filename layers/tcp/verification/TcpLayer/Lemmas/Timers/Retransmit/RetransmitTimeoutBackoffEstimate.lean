import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Output.RetransmitTimeout

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

open Classical in
private theorem retransmit_timeout_r2 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (h2 :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit row with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
            else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true →
        ∃ self1 b4,
          arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
          conn.Conn.time_wait_due bR bM eR eM self1 now = ok b4 ∧
          (b4 = true →
            arrive.Conn.close_row bR bM eR eM
              { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
          (b4 = false → row' = self1)) ∧
      (row.incarnation.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
        TcpLayerReturnsToListen.returnsToListen row = true →
        arrive.Conn.passive_back_to_listen bR bM eR eM rowR1 = ok row') ∧
      (¬ (row.incarnation.state = .SynReceived ∧
          ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
            TcpLayerReturnsToListen.returnsToListen row = true)) →
        ∃ rs, conn.ReopenState.NONE = rs ∧
          row' = { rowR1 with
            incarnation.state := conn.State.Closed,
            owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
            incarnation.ack_owed := false,
            changed := true,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.cold_mask := rowR1.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
            incarnation.timers := conn.Timers.NONE,
            incarnation.send := { rowR1.send with fin := conn.Fin.None },
            incarnation.retrans.first_handoff := .None,
            send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
            recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
            early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            incarnation.keep_alive_at := seq.FAR,
            incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := false,
            reopen := rs }) := by
  intro syn zwp zwpAnswered since r1Hit rowR1
  have hadv : TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row) = rowR1 := advised_clear row
  obtain ⟨el, hel, helv⟩ :=
    seq_sub0_spec now (TcpLayerRetransmitTimeout.since (clearLimitedTransmit row))
  have r2 : TcpLayerRetransmitTimeout.r2Due (clearLimitedTransmit row) el = true :=
    (r2Due_clear row now el helv).mpr h2
  rw [← hadv]
  have clear := clearLimitedTransmit_run bR bM eR eM row
  have hasSaved := TcpLayerTier1.reopen_has_saved_eq (clearLimitedTransmit row).reopen
  have back : arrive.Conn.returns_to_listen bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row)) =
        ok (TcpLayerReturnsToListen.returnsToListen row) :=
    TcpLayerReturnsToListen.returns_to_listen_eq bR bM eR eM _
  by_cases hrtw : row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧
      row.reopen.saved.isSome = true
  · obtain ⟨saved, existsSaved⟩ := Option.isSome_iff_exists.mp hrtw.2.2
    obtain ⟨mask, hres, _⟩ := restore_time_wait_spec bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row)) saved existsSaved
    let self1 := { timeWaitRestoreRow
      (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row)) saved with
        incarnation.cold_mask := mask, changed := true }
    obtain ⟨b4, hb4, _⟩ := time_wait_due_spec bR bM eR eM self1 now
    have timeWait (r : conn.Conn B E)
        (restore : arrive.Conn.restore_time_wait_at bR bM eR eM
          (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row)) now = ok r) :
        output.Conn.retransmit_timeout bR bM eR eM row now = ok r :=
      (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM row now r).mpr
        (.timeWait clear hel r2 hrtw.1 hrtw.2.1 (hasSaved.trans (congrArg ok hrtw.2.2)) restore)
    cases b4 with
    | true =>
      obtain ⟨_, row', _, hcl, _⟩ := close_row_spec bR bM eR eM
        { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
      refine ⟨row', timeWait row' (by
          unfold arrive.Conn.restore_time_wait_at
          rw [hres, bind_ok, hb4, bind_ok]
          simp only [↓reduceIte]
          exact hcl),
        fun _ => ⟨self1, true, hres, hb4, fun _ => hcl, (fun h => by cases h)⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
    | false =>
      refine ⟨self1, timeWait self1 (by
          unfold arrive.Conn.restore_time_wait_at
          rw [hres, bind_ok, hb4, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rfl),
        fun _ => ⟨self1, false, hres, hb4, (fun h => by cases h), fun _ => rfl⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
  · have closedOut : ((TcpLayerStateRead.synReceived row.incarnation.state && row.reopen.from_tw) &&
        row.reopen.saved.isSome) = false := by
      cases h : ((TcpLayerStateRead.synReceived row.incarnation.state && row.reopen.from_tw) &&
          row.reopen.saved.isSome)
      · rfl
      · simp only [Bool.and_eq_true] at h
        exact absurd ⟨TcpLayerStateRead.synReceived_of h.1.1, h.1.2, h.2⟩ hrtw
    by_cases hpas : row.incarnation.state = .SynReceived ∧
        TcpLayerReturnsToListen.returnsToListen row = true
    · have notRestored : (row.reopen.from_tw && row.reopen.saved.isSome) = false := by
        cases h : (row.reopen.from_tw && row.reopen.saved.isSome)
        · rfl
        · simp only [Bool.and_eq_true] at h
          exact absurd ⟨hpas.1, h.1, h.2⟩ hrtw
      obtain ⟨_, row', _, hres, _⟩ := passive_back_to_listen_spec bR bM eR eM
        (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row))
      have run := (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM row now row').mpr
        (.listen clear hel r2 hpas.1 hasSaved notRestored (back.trans (congrArg ok hpas.2)) hres)
      exact ⟨row', run, fun h => absurd h hrtw, fun _ => hres,
        fun h => absurd ⟨hpas.1, Or.inr hpas.2⟩ h⟩
    · have notBack : (TcpLayerStateRead.synReceived row.incarnation.state &&
          TcpLayerReturnsToListen.returnsToListen row) = false := by
        cases h : (TcpLayerStateRead.synReceived row.incarnation.state &&
            TcpLayerReturnsToListen.returnsToListen row)
        · rfl
        · simp only [Bool.and_eq_true] at h
          exact absurd ⟨TcpLayerStateRead.synReceived_of h.1, h.2⟩ hpas
      obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _⟩ := close_row_spec bR bM eR eM
        (TcpLayerRetransmitTimeout.aborted
          (TcpLayerRetransmitTimeout.advised (clearLimitedTransmit row))
          { row.send_buffer with start := 0#usize, len := 0#usize }
          { row.recv_buffer with start := 0#usize, len := 0#usize }
          { row.early with len := 0#usize, dropped := 0#u64 }
          { row.sacked with len := 0#usize, dropped := 0#u64 })
      have run := (TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM row now row').mpr
        (.close clear hel r2 hasSaved closedOut back notBack
          (TcpEffect.ring_clear_eq _ _ _) (TcpEffect.ring_clear_eq _ _ _)
          (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) hcl_eq)
      exact ⟨row', run, fun h => absurd h hrtw, fun h => absurd ⟨h.1, h.2.2⟩ hpas,
        fun _ => ⟨rs, hrs_eq, hrow'_eq⟩⟩

open Classical in
theorem retransmit_timeout_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (_huna : row.send.una.val ≤ row.send.max.val)
    (_hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
    let elapsed : Nat := now.val - since.val
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit row with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
            else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (r2Hit →
        (row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true →
          ∃ self1 b4,
            arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
            conn.Conn.time_wait_due bR bM eR eM self1 now = ok b4 ∧
            (b4 = true →
              arrive.Conn.close_row bR bM eR eM
                { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
            (b4 = false → row' = self1)) ∧
        (row.incarnation.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
          TcpLayerReturnsToListen.returnsToListen row = true →
          arrive.Conn.passive_back_to_listen bR bM eR eM rowR1 = ok row') ∧
        (¬ (row.incarnation.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
              TcpLayerReturnsToListen.returnsToListen row = true)) →
          ∃ rs, conn.ReopenState.NONE = rs ∧
            row' = { rowR1 with
              incarnation.state := conn.State.Closed,
              owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
              incarnation.ack_owed := false,
              changed := true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.cold_mask := rowR1.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
              incarnation.timers := conn.Timers.NONE,
              incarnation.send := { rowR1.send with fin := conn.Fin.None },
              incarnation.retrans.first_handoff := .None,
              send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
              recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
              early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
              sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
              reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
              incarnation.keep_alive_at := seq.FAR,
              incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := false,
              reopen := rs })) ∧
      (¬ r2Hit →
        (row.send.max = row.send.una ∧ WaitingBackoff bR bM eR eM rowR1 row' now) ∨
        (row.send.max ≠ row.send.una ∧
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)
          (cwr_owed' : Bool) (red_until' pls' ple' next' : U64) (resend' : conn.Resend) (retrans' : U64),
          (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
          (RttProofs.tcp rtt').Bounded ∧
          rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
          1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
          rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
          next' = (if syn then row.send.iss else row.send.una) ∧
          retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
          ((row.congestion.recovery = .Fast →
              pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
              ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
            (row.congestion.recovery ≠ .Fast →
              pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end)) ∧
          (zwp = true →
            (beyond = false →
              c' = { row.congestion with
                duplicate_acks := 0#u64
                recovery := .None
                recover := c'.recover } ∧ c'.recover.val = row.send.max.val - 1 ∧
              cb' = row.cc.cubic ∧
              cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (beyond = true →
              (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
              (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
              (row.settings.algorithm = .Reno →
                ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                  fl.val = row.send.max.val - row.send.una.val ∧
                  congestion.timeout row.congestion fl row.send.max
                    (row.send.una < row.send_cold.timer_resent_end) = ok cT ∧
                  c' = { cT with recovery := .None } ∧ cb' = row.cc.cubic) ∧
              (row.settings.algorithm = .Cubic →
                ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                  fl.val = row.send.max.val - row.send.una.val ∧
                  congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                    (row.send.una < row.send_cold.timer_resent_end) = ok (cT, cb') ∧
                  c' = { cT with recovery := .None }))) ∧
          (zwp = false →
            (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (row.settings.algorithm = .Reno →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok c' ∧
                cb' = row.cc.cubic) ∧
            (row.settings.algorithm = .Cubic →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb'))) ∧
          (resend' = if (row.send.window = 0#u64) ∧ !syn ∧
              0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
            then conn.Resend.First else conn.Resend.No) ∧
          row' = { rowR1 with
            incarnation.cold_mask := mask,
            incarnation.resend := resend',
            incarnation.timers := { rowR1.timers with persist := seq.FAR, retransmit := retrans' },
            incarnation.send := { rowR1.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { rowR1.karn with active := false },
            incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
            incarnation.send_cold := { rowR1.send_cold with
              prev_loss_start := pls', prev_loss_end := ple',
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { rowR1.cc with cubic := cb' } } ∧ ColdMaskSound row')) := by
  dsimp only
  by_cases h2 :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered
  · obtain ⟨row', hok, hr2⟩ := retransmit_timeout_r2 bR bM eR eM row now h2
    exact ⟨row', hok, fun _ => hr2, fun hn => absurd h2 hn⟩
  · obtain ⟨row', hok, hbo, _⟩ :=
      retransmit_timeout_backoff bR bM eR eM row now hmss hcfg hvalid hbounded hrto_lo hrto_hi h2
    exact ⟨row', hok, fun ht => absurd ht h2, fun _ => hbo⟩

/-- A due SYN retry below the counted close limit keeps the row and send
state, advances the retry count, and schedules the backed-off deadline. -/
theorem retransmit_timeout_waiting_syn_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (syn : row.send.una = row.send.iss) (noFlight : row.send.max = row.send.una)
    (beforeR2 : ¬ (row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
      row.retrans.r2_syn_ms.val < seq.FAR.val ∧
      row.retrans.r2_syn_ms.val ≤ now.val - row.retrans.retry_since.val))
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                              minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    let r1 := row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val
    after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.state = row.incarnation.state ∧
      after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      after.incarnation.retrans.r1_advised = (if r1 then true else row.retrans.r1_advised) ∧
      after.incarnation.retrans.negative_advice_owed =
        (if r1 then true else row.retrans.negative_advice_owed) ∧
      after.reports = (if r1 then
        match row.retrans.r1_advised, row.settings.reports with
        | false, .On => { row.reports with r1 := true, pending := true }
        | _, _ => row.reports
        else row.reports) ∧
      after.incarnation.rtt.rto.val = min 60000 (2 * row.incarnation.rtt.rto.val) ∧
      after.incarnation.timers.retransmit.val =
        min (now.val + after.incarnation.rtt.rto.val) seq.FAR.val := by
  dsimp only
  have le : row.send.una.val ≤ row.send.max.val :=
    Nat.le_of_eq (congrArg UScalar.val noFlight.symm)
  have window : row.send.max.val - row.send.una.val ≤ 1073741826 := by
    rw [noFlight, Nat.sub_self]
    decide
  obtain ⟨row', result, _, backoff⟩ :=
    retransmit_timeout_spec bR bM eR eM row now le window mss cfg valid bounded floor cap
  obtain rfl := ok_inj (result.symm.trans run)
  have waiting := backoff (by
    simpa only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using beforeR2)
  rcases waiting with ⟨_, rtt, deadline, _, doubled, _, _, _, timer, shape⟩ | ⟨conflict, _⟩
  · rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, shape⟩ <;>
      by_cases hit : row.retrans.retry_since.val < seq.FAR.val ∧
        conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val <;>
      simp only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, hit, ↓reduceIte] at shape doubled ⊢ <;>
      rw [shape] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, doubled, timer⟩
  · exact (conflict noFlight).elim

/-- Either nonclosing SYN retry keeps the oldest position and its clock while
writing the native expiry count. -/
theorem retransmit_timeout_syn_retry_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (syn : row.send.una = row.send.iss)
    (beforeR2 : ¬ (row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
      row.retrans.r2_syn_ms.val < seq.FAR.val ∧
      row.retrans.r2_syn_ms.val ≤ now.val - row.retrans.retry_since.val))
    (una : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                              minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.incarnation.send.una = row.incarnation.send.una ∧
      after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row := by
  obtain ⟨row', result, _, backoff⟩ :=
    retransmit_timeout_spec bR bM eR eM row now una flight mss cfg valid bounded floor cap
  obtain rfl := ok_inj (result.symm.trans run)
  have kept := backoff (by
    simpa only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using beforeR2)
  by_cases hit : row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val <;>
    simp only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, hit, ↓reduceIte] at kept
  all_goals
    rcases kept with ⟨_, _, _, _, _, _, _, _, _, shape⟩ | ⟨_, sent⟩
    · rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, shape⟩ <;>
        rw [shape] <;> exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _⟩ := sent
      rw [shape]
      exact ⟨rfl, rfl, rfl⟩

/-- The active open's counted expiry closes the row and keeps the R1 report
and advice fields written before the close. -/
theorem retransmit_timeout_active_syn_close {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (opening : row.incarnation.state = .SynSent)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (r2 : row.incarnation.retrans.r2_syn_ms.val = 180000)
    (enough : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.incarnation.state = .Closed ∧ after.incarnation.timers = conn.Timers.NONE ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.retrans.r1_advised = true ∧
      after.incarnation.retrans.negative_advice_owed = true ∧
      after.reports.close = .Aborted ∧ after.reports.pending = true ∧
      after.reports.r1 = (row.reports.r1 || (!row.incarnation.retrans.r1_advised &&
        (match row.settings.reports with | .On => true | .Off => false))) := by
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have elapsed : row.incarnation.retrans.r2_syn_ms.val ≤
      now.val - row.incarnation.retrans.retry_since.val := by rw [r2]; omega
  have limitFinite : row.incarnation.retrans.r2_syn_ms.val < seq.FAR.val := by
    rw [r2, seq.FAR_val]
    decide
  have ordinary : row.send.una = row.send.iss := syn
  obtain ⟨row', actual, _, _, closed⟩ := retransmit_timeout_r2 bR bM eR eM row now
    (by
      have late : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val := by
        rw [threshold]; omega
      simpa only [ordinary, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using
        (And.intro finite ⟨late, limitFinite, elapsed⟩))
  have same := ok_inj (actual.symm.trans run)
  subst after
  obtain ⟨_, _, closed⟩ := closed (by simp [opening])
  have advice : row.incarnation.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val :=
    ⟨finite, by rw [threshold]; omega⟩
  simp only [ordinary, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, advice] at closed
  rw [closed]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases old : row.incarnation.retrans.r1_advised <;> cases setting : row.settings.reports <;>
    simp [old, setting]

#print axioms retransmit_timeout_active_syn_close

open Classical in
/-- The actual non-closing timeout branch retains the estimator endpoints
while backing off its timeout and updating congestion and retransmission state. -/
theorem retransmit_timeout_backoff_estimate {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row result : conn.Conn B E) (now : U64)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (backoff : ¬ (
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let answered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ answered))
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok result) :
    (RttProofs.tcp result.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
  obtain ⟨actual, selected, _, estimate⟩ :=
    retransmit_timeout_backoff bR bM eR eM row now mss cfg valid bounded floor cap backoff
  rw [run] at selected
  have same := ok_inj selected
  subst actual
  exact estimate

#print axioms retransmit_timeout_backoff_estimate

#print axioms retransmit_timeout_spec

end TcpLayerTopTimersTickRto
