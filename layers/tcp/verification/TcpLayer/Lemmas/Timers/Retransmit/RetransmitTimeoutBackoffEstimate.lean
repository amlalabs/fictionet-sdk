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
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.RestoreTimeWaitAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-- The count immediately after this RTO, before either retry threshold is checked. -/
def rtoExpiryCount {B E : Type} (row : conn.Conn B E) : U8 :=
  let zwp := decide (row.send.una ≠ row.send.iss) && decide (row.send.window = 0#u64)
  let since := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let answered := match row.incarnation.probe_answered with | .Yes => true | .No => false
  if (decide (since < seq.FAR) && decide (¬ (zwp && answered) = true)) = true then
    core.num.U8.saturating_add row.retrans.retransmissions 1#u8
  else row.retrans.retransmissions

theorem rtoExpiryCount_of_eligible {B E : Type} (row : conn.Conn B E)
    (finite : (if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
      then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val)
    (unanswered : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.incarnation.probe_answered = .Yes)) :
    rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
  unfold rtoExpiryCount
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;>
    simp_all [UScalar.lt_equiv]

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
        row.incarnation.opened = conn.Opened.Passive →
        arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
      (¬ (row.incarnation.state = .SynReceived ∧
          ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
            row.incarnation.opened = conn.Opened.Passive)) →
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
  dsimp only at h2 ⊢
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  set self1 : conn.Conn B E := clearLimitedTransmit row
  have hclear : conn.Conn.clear_limited_transmit bR bM eR eM row = ok self1 :=
    clearLimitedTransmit_run bR bM eR eM row
  have hzw_eq : TcpEffect.retransZeroWindow self1 = zwp := by
    unfold TcpEffect.retransZeroWindow
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      simp [self1, zwp, syn, h1, h2']
  have hsince_eq : TcpEffect.retransSince self1 = since := by
    unfold TcpEffect.retransSince
    rw [hzw_eq]
  have hr2_eq : TcpEffect.retransR2Ms self1 = r2 := by
    unfold TcpEffect.retransR2Ms
    by_cases h1 : row.send.una = row.send.iss <;> simp [self1, r2, syn, h1]
  have hpa_iff : TcpEffect.retransProbeAnswered self1 = true ↔
      row.incarnation.probe_answered = conn.Answered.Yes := by
    unfold TcpEffect.retransProbeAnswered
    cases row.incarnation.probe_answered <;> simp [self1]
  have hcnt_eq : TcpEffect.retransCount self1 = rtoExpiryCount row := by
    unfold TcpEffect.retransCount TcpEffect.retransCounts rtoExpiryCount
    rw [hsince_eq, hzw_eq]
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      cases hp : row.incarnation.probe_answered <;>
      simp [self1, TcpEffect.retransProbeAnswered, since, zwp, syn, h1, h2', hp]
  obtain ⟨el, hel0, helv⟩ := seq_sub0_spec now since
  have hel : seq.sub0 now (TcpEffect.retransSince self1) = ok el := by rwa [hsince_eq]
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  set r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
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
  have hr1_cond_iff : TcpEffect.retransR1Reached self1 = true ↔ r1Hit := by
    unfold TcpEffect.retransR1Reached
    rw [hsince_eq, hcnt_eq, hzw_eq]
    have hzw_iff : zwp = true ↔ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64) := by
      by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
        simp [zwp, syn, h1, h2']
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      hpa_iff, hzw_iff, r1Hit, zwpAns]
    tauto
  have haged : TcpEffect.retransAged self1 = rowR1 := by
    unfold TcpEffect.retransAged TcpEffect.retransColdMask TcpEffect.retransR1Advised
      TcpEffect.retransNegativeAdvice TcpEffect.retransReports
    rw [hcnt_eq]
    by_cases h1 : r1Hit
    · have ht := hr1_cond_iff.mpr h1
      simp only [ht, ↓reduceIte, Bool.true_and, rowR1, h1, self1]
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> simp
    · have hf : TcpEffect.retransR1Reached self1 = false :=
        Bool.eq_false_iff.mpr (fun ht => h1 (hr1_cond_iff.mp ht))
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, rowR1, h1, self1]
  have hr2_cond_iff : TcpEffect.retransR2Expired self1 el = true ↔ r2Hit := by
    unfold TcpEffect.retransR2Expired
    rw [hsince_eq, hcnt_eq, hr2_eq, hzw_eq]
    have hzw_iff : zwp = true ↔ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64) := by
      by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
        simp [zwp, syn, h1, h2']
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, hzw_iff, r2Hit, zwpAns]
    tauto
  have hr2_exp : TcpEffect.retransR2Expired self1 el = true := hr2_cond_iff.mpr h2
  by_cases hrtw : row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
  · have hsyn_rx : self1.incarnation.state = .SynReceived := hrtw.1
    have hftw : self1.reopen.from_tw = true := hrtw.2.1
    have hhas : conn.ReopenState.has_saved self1.reopen = ok true := by
      rw [TcpLayerTier1.reopen_has_saved_eq]; exact congrArg ok hrtw.2.2
    obtain ⟨saved, existsSaved⟩ := Option.isSome_iff_exists.mp hrtw.2.2
    have present : rowR1.reopen.saved = some saved := by
      dsimp only [rowR1]
      split <;> exact existsSaved
    obtain ⟨mask, hres, _⟩ := restore_time_wait_spec bR bM eR eM rowR1 saved present
    let self1' := { timeWaitRestoreRow rowR1 saved with incarnation.cold_mask := mask, changed := true }
    obtain ⟨b4, hb4, _⟩ := time_wait_due_spec bR bM eR eM self1' now
    have restore_at : ∀ r, (if b4 = true then arrive.Conn.close_row bR bM eR eM
          { self1' with reports := { self1'.reports with close := conn.CloseReport.Normal, pending := true } }
          else ok self1') = ok r →
        arrive.Conn.restore_time_wait_at bR bM eR eM (TcpEffect.retransAged self1) now = ok r := by
      intro r hr
      rw [haged]
      cases hb4' : b4
      · rw [hb4'] at hr hb4
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [← ok_inj hr]
        exact TcpEffect.restore_time_wait_at_keep_eq bR bM eR eM rowR1 now hres hb4
      · rw [hb4'] at hr hb4
        simp only [↓reduceIte] at hr
        exact (TcpEffect.restore_time_wait_at_due_eq bR bM eR eM rowR1 now hres hb4).trans hr
    cases b4 with
    | true =>
      obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
        { self1' with reports := { self1'.reports with close := conn.CloseReport.Normal, pending := true } }
      refine ⟨row', (TcpEffect.retransmit_timeout_effect bR bM eR eM row now row').mpr
          (.restore_time_wait hclear hel hr2_exp hsyn_rx hftw hhas (restore_at row' (by simp [hcl]))),
        fun _ => ⟨self1', true, hres, hb4, fun _ => hcl, (fun h => by cases h)⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
    | false =>
      refine ⟨self1', (TcpEffect.retransmit_timeout_effect bR bM eR eM row now self1').mpr
          (.restore_time_wait hclear hel hr2_exp hsyn_rx hftw hhas (restore_at self1' (by simp))),
        fun _ => ⟨self1', false, hres, hb4, (fun h => by cases h), fun _ => rfl⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
  · have hsaved : conn.ReopenState.has_saved self1.reopen = ok self1.reopen.saved.isSome :=
      TcpLayerTier1.reopen_has_saved_eq _
    by_cases hpas : row.incarnation.state = .SynReceived ∧ row.incarnation.opened = conn.Opened.Passive
    · have hnr : (self1.reopen.from_tw && self1.reopen.saved.isSome) = false := by
        simp only [Bool.and_eq_false_iff, Bool.not_eq_true]
        by_cases hftw : row.reopen.from_tw = true
        · right; exact Bool.eq_false_iff.mpr (fun hs => hrtw ⟨hpas.1, hftw, hs⟩)
        · left; exact Bool.eq_false_iff.mpr hftw
      have hsyn_rx : self1.incarnation.state = .SynReceived := hpas.1
      have hop : self1.incarnation.opened = .Passive := hpas.2
      obtain ⟨_, row', _, hres, _, _, _, _, _⟩ := listen_again_spec bR bM eR eM rowR1
      refine ⟨row', (TcpEffect.retransmit_timeout_effect bR bM eR eM row now row').mpr
          (.listen_again hclear hel hr2_exp hsaved hnr hsyn_rx hop (by rw [haged]; exact hres)),
        fun h => absurd h hrtw, fun _ => hres,
        fun h => absurd ⟨hpas.1, Or.inr hpas.2⟩ h⟩
    · have hnr : ((TcpEffect.retransIsSynReceived self1 && self1.reopen.from_tw) &&
          self1.reopen.saved.isSome) = false := by
        simp only [Bool.and_eq_false_iff, Bool.not_eq_true]
        by_cases hsr : row.incarnation.state = .SynReceived
        · by_cases hftw : row.reopen.from_tw = true
          · right; exact Bool.eq_false_iff.mpr (fun hs => hrtw ⟨hsr, hftw, hs⟩)
          · left; right; exact Bool.eq_false_iff.mpr hftw
        · left; left; unfold TcpEffect.retransIsSynReceived
          cases hs : self1.incarnation.state <;> simp_all [self1]
      have hnl : (TcpEffect.retransIsSynReceived self1 &&
          (match self1.incarnation.opened with | .Active => false | .Passive => true)) = false := by
        simp only [Bool.and_eq_false_iff]
        by_cases hsr : row.incarnation.state = .SynReceived
        · right
          have hact : row.incarnation.opened = .Active := by
            cases hop : row.incarnation.opened with
            | Active => rfl
            | Passive => exact absurd ⟨hsr, hop⟩ hpas
          simp [self1, hact]
        · left; unfold TcpEffect.retransIsSynReceived
          cases hs : self1.incarnation.state <;> simp_all [self1]
      have hcsend : ring.Ring.clear bR bM self1.send_buffer =
          ok { self1.send_buffer with start := 0#usize, len := 0#usize } := by
        rewrite [TcpEffect.ring_clear_eq]; rfl
      have hcrecv : ring.Ring.clear bR bM self1.recv_buffer =
          ok { self1.recv_buffer with start := 0#usize, len := 0#usize } := by
        rewrite [TcpEffect.ring_clear_eq]; rfl
      have hcearly : assemble.Runs.clear eR eM self1.early =
          ok { self1.early with len := 0#usize, dropped := 0#u64 } :=
        TcpEffect.runs_clear_eq eR eM _
      have hcsacked : assemble.Runs.clear eR eM self1.sacked =
          ok { self1.sacked with len := 0#usize, dropped := 0#u64 } :=
        TcpEffect.runs_clear_eq eR eM _
      set rowMid : conn.Conn B E :=
        { rowR1 with
          send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
          early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
          reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
          sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 } }
      have hmid_eq :
          { TcpEffect.retransAged self1 with
            reports := { TcpEffect.retransReports self1 with close := .Aborted, pending := true },
            sacked := { self1.sacked with len := 0#usize, dropped := 0#u64 },
            send_buffer := { self1.send_buffer with start := 0#usize, len := 0#usize },
            recv_buffer := { self1.recv_buffer with start := 0#usize, len := 0#usize },
            early := { self1.early with len := 0#usize, dropped := 0#u64 } } = rowMid := by
        have hrep_eq : TcpEffect.retransReports self1 = rowR1.reports :=
          congrArg conn.Conn.reports haged
        have hrowR1_eqs : rowR1.sacked = self1.sacked ∧
            rowR1.send_buffer = self1.send_buffer ∧
            rowR1.recv_buffer = self1.recv_buffer ∧
            rowR1.early = self1.early := by
          dsimp only [rowR1]
          split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        rcases hrowR1_eqs with ⟨hs1, hs2, hs3, hs4⟩
        rw [haged, hrep_eq, ← hs1, ← hs2, ← hs3, ← hs4]
      obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
      exact ⟨row', (TcpEffect.retransmit_timeout_effect bR bM eR eM row now row').mpr
          (.abort_close hclear hel hr2_exp hsaved hnr hnl hcsend hcrecv hcearly hcsacked
            (by rw [hmid_eq]; exact hcl_eq)),
        fun h => absurd h hrtw, fun h => absurd ⟨h.1, h.2.2⟩ hpas,
        fun _ => ⟨rs, hrs_eq, hrow'_eq⟩⟩

open Classical in
private theorem retransmit_timeout_backoff {B E : Type}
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
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (h2 : ¬ (
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered)) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation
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
      ((row.send.max = row.send.una ∧ WaitingBackoff bR bM eR eM rowR1 row' now) ∨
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
          incarnation.cc := { rowR1.cc with cubic := cb' } } ∧ ColdMaskSound row')) ∧
      (RttProofs.tcp row'.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
  dsimp only at h2 ⊢
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  set self1 : conn.Conn B E := clearLimitedTransmit row
  have hclear : conn.Conn.clear_limited_transmit bR bM eR eM row = ok self1 :=
    clearLimitedTransmit_run bR bM eR eM row
  have hzw_eq : TcpEffect.retransZeroWindow self1 = zwp := by
    unfold TcpEffect.retransZeroWindow
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      simp [self1, zwp, syn, h1, h2']
  have hsince_eq : TcpEffect.retransSince self1 = since := by
    unfold TcpEffect.retransSince
    rw [hzw_eq]
  have hr2_eq : TcpEffect.retransR2Ms self1 = r2 := by
    unfold TcpEffect.retransR2Ms
    by_cases h1 : row.send.una = row.send.iss <;> simp [self1, r2, syn, h1]
  have hpa_iff : TcpEffect.retransProbeAnswered self1 = true ↔
      row.incarnation.probe_answered = conn.Answered.Yes := by
    unfold TcpEffect.retransProbeAnswered
    cases row.incarnation.probe_answered <;> simp [self1]
  have hcnt_eq : TcpEffect.retransCount self1 = rtoExpiryCount row := by
    unfold TcpEffect.retransCount TcpEffect.retransCounts rtoExpiryCount
    rw [hsince_eq, hzw_eq]
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      cases hp : row.incarnation.probe_answered <;>
      simp [self1, TcpEffect.retransProbeAnswered, since, zwp, syn, h1, h2', hp]
  obtain ⟨el, hel0, helv⟩ := seq_sub0_spec now since
  have hel : seq.sub0 now (TcpEffect.retransSince self1) = ok el := by rwa [hsince_eq]
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  set r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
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
  have hr1_cond_iff : TcpEffect.retransR1Reached self1 = true ↔ r1Hit := by
    unfold TcpEffect.retransR1Reached
    rw [hsince_eq, hcnt_eq, hzw_eq]
    have hzw_iff : zwp = true ↔ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64) := by
      by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
        simp [zwp, syn, h1, h2']
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      hpa_iff, hzw_iff, r1Hit, zwpAns]
    tauto
  have haged : TcpEffect.retransAged self1 = rowR1 := by
    unfold TcpEffect.retransAged TcpEffect.retransColdMask TcpEffect.retransR1Advised
      TcpEffect.retransNegativeAdvice TcpEffect.retransReports
    rw [hcnt_eq]
    by_cases h1 : r1Hit
    · have ht := hr1_cond_iff.mpr h1
      simp only [ht, ↓reduceIte, Bool.true_and, rowR1, h1, self1]
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> simp
    · have hf : TcpEffect.retransR1Reached self1 = false :=
        Bool.eq_false_iff.mpr (fun ht => h1 (hr1_cond_iff.mp ht))
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, rowR1, h1, self1]
  have hr2_cond_iff : TcpEffect.retransR2Expired self1 el = true ↔ r2Hit := by
    unfold TcpEffect.retransR2Expired
    rw [hsince_eq, hcnt_eq, hr2_eq, hzw_eq]
    have hzw_iff : zwp = true ↔ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64) := by
      by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
        simp [zwp, syn, h1, h2']
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, hzw_iff, r2Hit, zwpAns]
    tauto
  have hr2_active : TcpEffect.retransR2Expired self1 el = false :=
    Bool.eq_false_iff.mpr (fun ht => h2 (hr2_cond_iff.mp ht))
  by_cases waiting : row.send.max = row.send.una
  · have config : rowR1.rtt_config = row.rtt_config := by
      dsimp only [rowR1]
      split <;> rfl
    have rtt : rowR1.rtt = row.rtt := by
      dsimp only [rowR1]
      split <;> rfl
    have hsend_r1 : self1.incarnation.send = rowR1.send := by
      dsimp only [rowR1, self1]
      split <;> rfl
    obtain ⟨after, run, backoff, estimate⟩ := retransmit_rto_waiting bR bM eR eM rowR1 now
      (config.trans hcfg) (by rwa [config]) (by rwa [rtt]) (by rwa [rtt]) (by rwa [rtt])
    refine ⟨after, (TcpEffect.retransmit_timeout_effect bR bM eR eM row now after).mpr
        (.backoff_waiting_first hclear hel hr2_active waiting (by rw [haged, hsend_r1]; exact run)),
      Or.inl ⟨waiting, backoff⟩, ?_⟩
    rwa [rtt] at estimate
  -- Record prior Fast loss, then update congestion and ECN for the window.
  obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec row.send.una row.send.max
  obtain ⟨span, hspan, hspanv⟩ := TcpEffect.max64_exists row.send_cold.loss_flight 1#u64
  obtain ⟨recover, hrecover, hrecoverv⟩ := seq_sub0_spec row.send.max 1#u64
  let resent : Bool := row.send.una < row.send_cold.timer_resent_end
  obtain ⟨cReno, hcReno, _, _, _, _, _, _⟩ :=
    congestion_timeout_spec row.congestion fl row.send.max resent hmss
  obtain ⟨cCubic, cbCubic, hcCubic, _, _, _, _, _, _⟩ :=
    congestion_cubic_timeout_spec row.congestion row.cc.cubic fl row.send.max resent hmss
  set ecnOn : Bool := match row.incarnation.agreed.ecn with | .On => true | .Off => false
  set recFast : Bool := match row.congestion.recovery with | .Fast => true | _ => false
  set beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation with hbeyond
  set cAlg : congestion.Congestion :=
    match row.settings.algorithm with | .Reno => cReno | .Cubic => cCubic
  set c' : congestion.Congestion :=
    if zwp && !beyond then
      { row.congestion with duplicate_acks := 0#u64, recovery := .None, recover := recover }
    else if zwp then { cAlg with recovery := .None } else cAlg
  set cb' : congestion.Cubic :=
    if zwp && !beyond then row.cc.cubic
    else match row.settings.algorithm with | .Reno => row.cc.cubic | .Cubic => cbCubic
  set cwr_owed' : Bool :=
    if zwp && !beyond then row.ecn.cwr_owed else (if ecnOn then true else row.ecn.cwr_owed)
  let red_until' : U64 := row.send.max
  set pls' : U64 :=
    if recFast then core.num.U64.saturating_add row.congestion.recover 1#u64
    else row.send_cold.prev_loss_start
  set ple' : U64 :=
    if recFast then core.num.U64.saturating_add row.send.max span
    else row.send_cold.prev_loss_end
  have hprev_loss :
      (row.congestion.recovery = .Fast →
        pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
        ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
      (row.congestion.recovery ≠ .Fast →
        pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) := by
    constructor
    · intro hr
      simp [pls', ple', recFast, hr, u64_sat_add_val, hspanv]
    · intro hr
      have hrf : recFast = false := by
        dsimp only [recFast]
        cases hrec : row.congestion.recovery with
        | Fast => exact absurd hrec hr
        | None | Timeout => rfl
      simp [pls', ple', hrf]
  have hcc_zwp : (zwp = true →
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
              c' = { cT with recovery := .None }))) := by
    intro hz
    refine ⟨fun hb => by simp [c', cb', cwr_owed', red_until', hz, hb, hrecoverv], fun hb => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, hb, he]
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, hb, he]
    · intro ha
      exact ⟨fl, cReno, hfl, hflv, by simpa [resent] using hcReno,
        by simp [c', cAlg, hz, hb, ha], by simp [cb', hz, hb, ha]⟩
    · intro ha
      refine ⟨fl, cCubic, hfl, hflv, ?_, by simp [c', cAlg, hz, hb, ha]⟩
      have hcb : cb' = cbCubic := by simp [cb', hz, hb, ha]
      rw [hcb]; simpa [resent] using hcCubic
  have hcc_nzwp : zwp = false →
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
            (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb')) := by
    intro hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, he]
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, he]
    · intro ha
      exact ⟨fl, hfl, hflv, by simpa [c', cAlg, hz, ha, resent] using hcReno, by simp [cb', hz, ha]⟩
    · intro ha
      exact ⟨fl, hfl, hflv, by simpa [c', cAlg, cb', hz, ha, resent] using hcCubic⟩
  have hcsacked : assemble.Runs.clear eR eM self1.sacked =
      ok { self1.sacked with len := 0#usize, dropped := 0#u64 } :=
    TcpEffect.runs_clear_eq eR eM _
  have hspan_run : TcpEffect.RetransLossSpan self1 (pls', ple') := by
    by_cases hr : row.congestion.recovery = .Fast
    · have hrf : recFast = true := by simp [recFast, hr]
      have hpls : pls' = core.num.U64.saturating_add self1.incarnation.congestion.recover 1#u64 := by
        simp [pls', hrf, self1]
      have hple : ple' = core.num.U64.saturating_add self1.incarnation.send.max span := by
        simp [ple', hrf, self1]
      rw [hpls, hple]
      exact .fast hr hspan
    · have hrf : recFast = false := by
        dsimp only [recFast]
        cases hrec : row.congestion.recovery with
        | Fast => exact absurd hrec hr
        | None | Timeout => rfl
      have hpls : pls' = self1.incarnation.send_cold.prev_loss_start := by simp [pls', hrf, self1]
      have hple : ple' = self1.incarnation.send_cold.prev_loss_end := by simp [ple', hrf, self1]
      rw [hpls, hple]
      exact .other hr
  have hbeyond_ok : conn.Incarnation.flight_beyond_probe
      (TcpEffect.retransPreProbeIncarnation self1 pls' ple') = ok beyond := by
    rw [hbeyond]
    exact TcpLayerTier1.flight_beyond_probe_ok _
  have hcc_shape : ∀ cc0 : conn.Cc, ({ cubic := cb' } : conn.Cc) = { cc0 with cubic := cb' } :=
    fun cc0 => by cases cc0; rfl
  have hcc_eta : ∀ cc0 : conn.Cc, ({ cubic := cc0.cubic } : conn.Cc) = cc0 :=
    fun cc0 => by cases cc0; rfl
  have hcong_run : TcpEffect.RetransTimeoutCongestion self1 beyond (c', cwr_owed', { cubic := cb' }) := by
    by_cases hprobe : (TcpEffect.retransZeroWindow self1 && !beyond) = true
    · have hp' : (zwp && !beyond) = true := by rwa [← hzw_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hprobe hp'
      have hc_eq : c' = { self1.incarnation.congestion with
          duplicate_acks := 0#u64, recovery := .None, recover := recover } := by
        simp [c', hp'.1, hp'.2, self1]
      have hcwr_eq : cwr_owed' = self1.incarnation.ecn.cwr_owed := by
        simp [cwr_owed', hp'.1, hp'.2, self1]
      have hcb_eq : cb' = self1.incarnation.cc.cubic := by
        simp [cb', hp'.1, hp'.2, self1]
      have hcc_id : ({ cubic := cb' } : conn.Cc) = self1.incarnation.cc := by
        rw [hcb_eq]
      rw [hc_eq, hcwr_eq, hcc_id]
      exact .zero_window_probe hprobe.1 hprobe.2 hrecover
    · have hnp : (TcpEffect.retransZeroWindow self1 && !beyond) = false :=
        Bool.eq_false_iff.mpr hprobe
      have hnp' : (zwp && !beyond) = false := by rwa [← hzw_eq]
      have hcwr_eq : cwr_owed' = TcpEffect.retransCwrOwed self1 := by
        unfold TcpEffect.retransCwrOwed
        cases he : row.incarnation.agreed.ecn <;>
          simp [cwr_owed', hnp', ecnOn, self1, he]
      cases halg : row.settings.algorithm with
      | Reno =>
        have hc_eq : c' = (if TcpEffect.retransZeroWindow self1 then { cReno with recovery := .None } else cReno) := by
          rw [hzw_eq]; simp [c', cAlg, hnp', halg]
        have hcb_eq : cb' = row.cc.cubic := by simp [cb', hnp', halg]
        have hcc_id : ({ cubic := cb' } : conn.Cc) = self1.incarnation.cc := by
          rw [hcb_eq]
        rw [hc_eq, hcwr_eq, hcc_id]
        exact .reno hnp halg hfl hcReno
      | Cubic =>
        have hc_eq : c' = (if TcpEffect.retransZeroWindow self1 then { cCubic with recovery := .None } else cCubic) := by
          rw [hzw_eq]; simp [c', cAlg, hnp', halg]
        have hcb_eq : cb' = cbCubic := by simp [cb', hnp', halg]
        rw [hc_eq, hcwr_eq, hcb_eq]
        exact .cubic hnp halg hfl hcCubic
  set rowPreMask : conn.Conn B E :=
    { rowR1 with
      incarnation.congestion := c',
      incarnation.karn := { rowR1.karn with active := false },
      incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
      incarnation.send_cold := { rowR1.send_cold with
        prev_loss_start := pls', prev_loss_end := ple',
        sack_resent := 0#u64, ep_seg_budget := 0#u64,
        ep_seg_sent := 0#u64 },
      sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
      incarnation.cc := { rowR1.cc with cubic := cb' } }
  have hpre_ref_eq :
      TcpEffect.retransPreRefresh self1 { self1.sacked with len := 0#usize, dropped := 0#u64 }
        pls' ple' c' cwr_owed' { cubic := cb' } = rowPreMask := by
    rw [hcc_shape rowR1.cc]
    dsimp only [rowPreMask]
    rw [← haged]
  have hrowR1_fields :
      (rowR1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      rowR1.rtt_config = row.rtt_config ∧
      rowR1.rtt = row.rtt ∧ rowR1.send = row.send ∧ rowR1.timers = row.timers ∧
      rowR1.karn = row.karn ∧ rowR1.ecn = row.ecn ∧ rowR1.sacked = row.sacked ∧
      rowR1.cc = row.cc := by
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact (r1_cold_mask_deferred row.retrans.r1_advised (clearLimitedTransmit row).incarnation.cold_mask).trans
        (clearLimitedTransmit_deferred row)
    · rw [ite_eq_right h1]
      exact ⟨clearLimitedTransmit_deferred row, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowPreMask
  set rowM : conn.Conn B E := { rowPreMask with incarnation.cold_mask := mask }
  have hcm_orig : (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hpm_cm : rowPreMask.incarnation.cold_mask = rowR1.incarnation.cold_mask := rfl
    rw [hpm_cm] at hcm_eq
    exact hcm_eq.trans hrowR1_fields.1
  have hcm_iw : (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
    have hm := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM rowPreMask mask hmask
    have hpm_cm : rowPreMask.incarnation.cold_mask = rowR1.incarnation.cold_mask := rfl
    rw [hpm_cm] at hm
    refine hm.trans ?_
    have hcl := clearLimitedTransmit_iw row
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
      refine Eq.trans ?_ hcl
      cases row.retrans.r1_advised
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hor : ((clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX).val =
            (clearLimitedTransmit row).incarnation.cold_mask.val ||| conn.COLD_RX.val := rfl
        have hrx : conn.COLD_RX.val = 2 := conn.COLD_RX_val
        have hiw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
        rw [hor, hrx, hiw, Nat.and_or_distrib_right]
        have h28 : (2 &&& 8 : Nat) = 0 := by decide
        rw [h28, Nat.or_zero]
      · simp only [↓reduceIte]
    · rw [ite_eq_right h1]; exact hcl
  have hcfg_m : rowM.rtt_config = row.rtt_config := hrowR1_fields.2.1
  have hrtt_m : rowM.rtt = row.rtt := hrowR1_fields.2.2.1
  have unchangedBuffer : rowR1.send_buffer = row.send_buffer := by
    dsimp only [rowR1]
    split <;> rfl
  have buffer : rowM.send_buffer = row.send_buffer := unchangedBuffer
  have hsend_m : rowM.send = row.send := hrowR1_fields.2.2.2.1
  obtain ⟨rtt', retrans', htail_eq, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, hretrans_v, estimate⟩ :=
    retransmit_rto_tail bR bM eR eM rowM row.send.una row.send.iss row.send.window now
      (congrArg (·.una) hsend_m) (congrArg (·.iss) hsend_m)
      (hcfg_m.trans hcfg) (by rw [hcfg_m]; exact hvalid) (by rw [hrtt_m]; exact hbounded)
      (by rw [hrtt_m]; exact hrto_lo) (by rw [hrtt_m]; exact hrto_hi)
  rw [hrtt_m] at hrtt_v hrtt_ss estimate
  set next' : U64 := if syn then row.send.iss else row.send.una
  set resend' : conn.Resend :=
    if (row.send.window = 0#u64) ∧ !syn ∧
       0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
    then conn.Resend.First else conn.Resend.No
  have hres_m :
      (if (row.send.window = 0#u64) ∧ !syn ∧
          0 < rowM.send_buffer.len.val - (next'.val - row.send.una.val)
       then conn.Resend.First else conn.Resend.No) = resend' := by
    rw [buffer]
  obtain ⟨t, ht_ok, htail1⟩ := bind_ok_inv htail_eq
  obtain ⟨i4, hi4_ok, htail2⟩ := bind_ok_inv htail1
  obtain ⟨i5, hi5_ok, htail3⟩ := bind_ok_inv htail2
  obtain ⟨r4, hr4_ok, htail4⟩ := bind_ok_inv htail3
  obtain ⟨i6, hi6_ok, htail5⟩ := bind_ok_inv htail4
  obtain ⟨i7, hi7_ok, htail6⟩ := bind_ok_inv htail5
  have htail_inj := ok_inj htail6
  have ht_eq : t = rtt' := congrArg (·.incarnation.rtt) htail_inj
  have hi4_eq : i4 = next' := congrArg (fun c => c.incarnation.send.next) htail_inj
  have hi7_eq : i7 = retrans' := congrArg (fun c => c.incarnation.timers.retransmit) htail_inj
  have hr4_eq_res : r4 = resend' := (congrArg (·.incarnation.resend) htail_inj).trans hres_m
  have hi7_sat : core.num.U64.saturating_add now i6 = retrans' := (ok_inj hi7_ok).trans hi7_eq
  have hi4_next : i4 = TcpEffect.retransNextSeq self1 rowM := by
    unfold TcpEffect.retransNextSeq
    dsimp only [self1, clearLimitedTransmit]
    by_cases h1 : row.send.una = row.send.iss
    · rw [ite_eq_left h1] at hi4_ok
      rw [ite_eq_left h1]
      exact (ok_inj hi4_ok).symm
    · rw [ite_eq_right h1] at hi4_ok
      rw [ite_eq_right h1]
      exact (ok_inj hi4_ok).symm
  have hr4_eq : r4 = TcpEffect.retransResend self1 i5 := by
    unfold TcpEffect.retransResend TcpEffect.retransZeroWindow
    dsimp only [self1, clearLimitedTransmit]
    by_cases hcond : (((¬ (row.send.una = row.send.iss)) && (row.send.window = 0#u64)) && (i5 > 0#u64)) = true
    · rw [ite_eq_left hcond] at hr4_ok
      rw [ite_eq_left hcond]
      exact (ok_inj hr4_ok).symm
    · rw [ite_eq_right hcond] at hr4_ok
      rw [ite_eq_right hcond]
      exact (ok_inj hr4_ok).symm
  have hi5_ok' : conn.Conn.unsent bR bM eR eM
      (TcpEffect.retransPreUnsent rowM (TcpEffect.retransNextSeq self1 rowM) t) = ok i5 := by
    rw [← hi4_next]
    exact hi5_ok
  have hi6_ok' : conn.Conn.rto_ms bR bM eR eM
      (TcpEffect.retransPreRto rowM (TcpEffect.retransResend self1 i5)
        (TcpEffect.retransNextSeq self1 rowM) t) = ok i6 := by
    rw [← hr4_eq, ← hi4_next]
    exact hi6_ok
  let rowOut := TcpEffect.retransArmed rowM now (TcpEffect.retransResend self1 i5)
    (TcpEffect.retransNextSeq self1 rowM) t i6
  have hretrans_ok : output.Conn.retransmit_timeout bR bM eR eM row now = ok rowOut :=
    (TcpEffect.retransmit_timeout_effect bR bM eR eM row now rowOut).mpr
      (.retransmit hclear hel hr2_active waiting hcsacked hspan_run hbeyond_ok hcong_run
        (by rw [hpre_ref_eq]; exact hmask) ht_ok hi5_ok' hi6_ok')
  have hrowOut_eq : rowOut = { rowR1 with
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
      incarnation.cc := { rowR1.cc with cubic := cb' } } := by
    dsimp only [rowOut, TcpEffect.retransArmed, rowM, rowPreMask]
    rw [← hr4_eq, hr4_eq_res, hi7_sat, ← hi4_next, hi4_eq, ht_eq]
  refine ⟨rowOut, hretrans_ok,
    Or.inr ⟨waiting, c', cb', rtt', mask, cwr_owed', red_until', pls', ple', next', resend', retrans',
      hcm_orig, hcm_iw, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, rfl, hretrans_v,
      hprev_loss, hcc_zwp, hcc_nzwp, rfl, hrowOut_eq, ?_⟩, ?_⟩
  · have sound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
      bR bM eR eM _ _ hmask).2
    exact sound
  · dsimp only [rowOut, TcpEffect.retransArmed]
    rw [ht_eq]
    exact estimate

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
          row.incarnation.opened = conn.Opened.Passive →
          arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
        (¬ (row.incarnation.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
              row.incarnation.opened = conn.Opened.Passive)) →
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
      retransmit_timeout_backoff bR bM eR eM row now _huna _hdiff hmss hcfg hvalid hbounded hrto_lo hrto_hi h2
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
    (una : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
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
    retransmit_timeout_backoff bR bM eR eM row now una flight mss cfg valid bounded floor cap backoff
  rw [run] at selected
  have same := ok_inj selected
  subst actual
  exact estimate

#print axioms retransmit_timeout_backoff_estimate

#print axioms retransmit_timeout_spec

end TcpLayerTopTimersTickRto
