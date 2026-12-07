import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.ReopenStateHasSaved
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.RestoreTimeWaitAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

private theorem restored_burst_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {lwE : PoolProofs.Lawful eR eM} {now : U64}
    (row : conn.Conn B E) (saved : conn.Incarnation) (mask : U8)
    (wf : SavedBurstRowWf saved) (clock : row.now.val ≤ now.val)
    (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
      (TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved) =
        ok { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask }) :
    let restored : conn.Conn B E :=
      { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true }
    BurstRowWf lwE now restored := by
  dsimp only
  let restored : conn.Conn B E :=
    { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true }
  change BurstRowWf lwE now restored
  obtain ⟨_, native⟩ := wf.restore
  have state : restored.state = .TimeWait := rfl
  have sends : restored.send = saved.send := rfl
  have sameRtt : restored.rtt = saved.rtt := rfl
  have cfg : (RttProofs.config restored.rtt_config).Valid := by
    change (RttProofs.config saved.rtt_config).Valid
    obtain ⟨tc, run, readback⟩ := ok_of_spec RttProofs.config_default_spec
    have same : tc = saved.rtt_config := by
      unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default fictionet_core.rtt.TcpConfig.DEFAULT at run
      exact (ok_inj run).symm.trans native.rtt_config.symm
    rw [← same, readback]
    simp [RttSpec.Tcp.Config.Valid]
  have cfgMin : 1000 ≤ restored.rtt_config.minimum.val := by
    change 1000 ≤ saved.rtt_config.minimum.val
    rw [native.rtt_config]
    decide
  have idleOff : restored.idle = .Off ↔ restored.keep_alive_ms = seq.FAR ∧ restored.user_timeout_ms = seq.FAR := by
    change (if (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else .On) = .Off ↔
      row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte, true_iff]
      exact (and_eq_far_iff _ _).mp far
    · simp only [far, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun both => far ((and_eq_far_iff _ _).mpr both)
  have ka : restored.keep_alive_at = seq.FAR := rfl
  have ut : restored.user_timeout_at = seq.FAR := rfl
  have idleVal : restored.timers.idle.val = min restored.keep_alive_at.val restored.user_timeout_at.val := by
    simp [restored, TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Conn.timers, ka, ut,
      conn.Timers.NONE_eq]
  have nativeKa : keepAliveDeadline restored = seq.FAR.val := by simp [keepAliveDeadline, state]
  have nativeUt : userTimeoutDeadline restored = seq.FAR.val := by simp [userTimeoutDeadline, state]
  have cold : ColdTxSound restored := (refresh_cold_mask_coldTx iR iM eR eM _ _ refresh).2
  have checksum : TxChecksumAndMtuOk restored := native.tx_checksum_mtu
  have issUna : restored.send.iss.val ≤ restored.send.una.val := by
    rw [sends, wf.una_max]
    exact wf.iss_le_max
  refine {
    ka_ms_ok := fun _ neq => (neq state).elim
    ut_ms_ok := fun _ neq => (neq state).elim
    idle_off_iff := idleOff
    idle_off_ka := fun _ => ka
    closed_wake := ?_
    listen_wake := ?_
    reopen_tw := ?_
    idle_exact := ?_
    ft := ?_
    now_le := clock
    rto_cap := fun _ => rto_le_standard_cap saved.rtt_config saved.rtt.rto.val
      native.rtt_config wf.rto_ceiling }
  · intro closed
    rw [state] at closed
    cases closed
  · intro listen
    rw [state] at listen
    cases listen
  · intro _ syn _ _
    rw [state] at syn
    cases syn
  · refine ⟨idleVal, fun _ => ⟨ka, ut⟩, fun _ => ?_⟩
    rw [ka, ut, nativeKa, nativeUt]
    exact ⟨rfl, rfl⟩
  · intro _
    refine ⟨cold, issUna, ?_, ?_, ?_, ?_, ?_, cfg, ?_, ?_, cfgMin, clock, ?_, checksum, ?_⟩
    · rw [sends, wf.next_max]
      exact wf.iss_le_max
    · intro _
      rw [sends, wf.una_max, wf.next_max]
    · rw [sends, wf.next_max]
    · rw [sends, wf.una_max]
    · rw [sends]
      exact wf.max_lt
    · rw [sameRtt]
      exact wf.rtt_bounded
    · rw [sameRtt]
      exact wf.rto_floor
    · refine ⟨idleVal, ?_, ?_, fun active _ => (active state).elim⟩
      · change restored.keep_alive_at.val ≤ kaDeadline restored
        rw [ka, kaDeadline_eq_keepAliveDeadline, nativeKa]
      · change restored.user_timeout_at.val ≤ utDeadline restored
        rw [ut, utDeadline_eq_userTimeoutDeadline restored (fun _ => issUna), nativeUt]
    · intro active _
      exact (active.2.2 state).elim

theorem retransmit_timeout_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (waitUnheld : row.send.max = row.send.una → row.ecn.timer_hold = false)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧
    ((row'.state = .Closed ∨ row'.state = .Listen) → row'.timers = conn.Timers.NONE) ∧
      rowMssBudget row' ≤ rowMssBudget row := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit row
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM row = ok before :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM row
  have txMask : ((TcpEffect.retransColdMask before).val &&& conn.COLD_TX.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
    have limited : (before.incarnation.cold_mask.val &&& conn.COLD_TX.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
      unfold before TcpLayerTopTimersTickRto.clearLimitedTransmit
      dsimp only
      split
      · rw [UScalar.val_and, Nat.and_assoc]
        have disjoint : (~~~conn.COLD_LIMITED).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
          rewrite [conn.COLD_LIMITED_eq, conn.COLD_TX_eq]
          decide
        rw [disjoint]
      · rfl
    unfold TcpEffect.retransColdMask
    split
    · rw [UScalar.val_or, Nat.and_or_distrib_right]
      have disjoint : conn.COLD_RX.val &&& conn.COLD_TX.val = 0 := by
        rewrite [conn.COLD_RX_eq, conn.COLD_TX_eq]
        decide
      rw [disjoint, Nat.or_zero]
      exact limited
    · exact limited
  have go : ∀ out, TcpEffect.RetransmitTimeoutRun iR iM eR eM row now out → out = row' →
      BurstRowWf lwE now row' ∧
      ((row'.state = .Closed ∨ row'.state = .Listen) → row'.timers = conn.Timers.NONE) ∧
        rowMssBudget row' ≤ rowMssBudget row := by
    intro out run heq
    subst heq
    match run with
    | .restore_time_wait (self1 := self1) (out := out) clear_ok _ _ syn_recv from_tw has_saved
        restore_ok =>
      have hself1 : self1 = before := ok_inj (clear_ok.symm.trans cleared)
      subst hself1
      have synState : row.state = .SynReceived := syn_recv
      have fromTw : row.reopen.from_tw = true := from_tw
      have actualSaved : ∃ sv, row.reopen.saved = some sv := by
        rewrite [conn.ReopenState.has_saved_eq] at has_saved
        change (match row.reopen.saved with | none => ok false | some _ => ok true) = ok true at has_saved
        cases record : row.reopen.saved with
        | none => rw [record] at has_saved; cases (ok_inj has_saved)
        | some sv => exact ⟨sv, rfl⟩
      obtain ⟨sv, saved⟩ := actualSaved
      let restoring : conn.Conn B E := TcpEffect.retransAged before
      obtain ⟨mask, run, _, refresh⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec iR iM eR eM restoring sv saved
      have savedWf := hwf.reopen_tw synState fromTw saved
      have restored := restored_burst_wf iR iM eR eM (lwE := lwE) (now := now)
        restoring sv mask savedWf hwf.now_le refresh
      cases (TcpEffect.restore_time_wait_at_effect iR iM eR eM restoring now out).mp restore_ok with
      | keep restore_ok _ =>
        rw [run] at restore_ok
        obtain rfl := ok_inj restore_ok
        refine ⟨restored, (by rintro (finished | finished) <;> cases finished), ?_⟩
        change sv.agreed.send_mss.val + 0 ≤ rowMssBudget row
        simp only [rowMssBudget, saved, Option.map_some, Option.getD_some]
        omega
      | due restore_ok _ close_ok =>
        rw [run] at restore_ok
        obtain rfl := ok_inj restore_ok
        obtain ⟨_, closed, _, closeRun, closeShape, _, noneSaved, _, _⟩ :=
          TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
        rw [closeRun] at close_ok
        obtain rfl := ok_inj close_ok
        rw [closeShape]
        refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl restored.idle_off_iff hwf.now_le,
          (fun _ => rfl), ?_⟩
        simp [rowMssBudget, noneSaved]
    | .listen_again (self1 := self1) (out := out) clear_ok _ _ _ _ _ _ listen_ok =>
      have hself1 : self1 = before := ok_inj (clear_ok.symm.trans cleared)
      subst hself1
      obtain ⟨_, listener, _, run, shape, _, _, _, noneSaved⟩ :=
        TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM (TcpEffect.retransAged before)
      rw [run] at listen_ok
      obtain rfl := ok_inj listen_ok
      rw [shape]
      refine ⟨stopped_burst_wf (Or.inr rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
        (fun _ => rfl), ?_⟩
      simp [rowMssBudget, noneSaved]
    | .abort_close (self1 := self1) (out := out) clear_ok _ _ _ _ _ _ _ _ _ close_ok =>
      have hself1 : self1 = before := ok_inj (clear_ok.symm.trans cleared)
      subst hself1
      obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
      rw [run] at close_ok
      obtain rfl := ok_inj close_ok
      rw [shape]
      refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
        (fun _ => rfl), ?_⟩
      simp [rowMssBudget, noneSaved]
    | .backoff_waiting_first (self1 := self1) (out := out) clear_ok _ _ no_flight backoff_ok =>
      have hself1 : self1 = before := ok_inj (clear_ok.symm.trans cleared)
      subst hself1
      let marked : conn.Conn B E := TcpEffect.retransAged before
      have markShape : marked = { row with
          incarnation.cold_mask := TcpEffect.retransColdMask before
          incarnation.retrans := marked.incarnation.retrans
          incarnation.send_cold := marked.incarnation.send_cold
          reports := TcpEffect.retransReports before } := rfl
      have txSame : coldTx marked = coldTx row := rfl
      have markedCold : ColdTxSound marked := by
        intro active
        rw [txSame] at active
        exact fun no => hcm active (txMask ▸ no)
      have markedWf : BurstRowWf lwE now marked := by
        rw [markShape]
        refine { hwf with ft := ?_ }
        intro tuple
        obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
          hwf.ft tuple
        exact ⟨markShape ▸ markedCold, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
          a13, a14, a15⟩
      obtain ⟨wellFormed, stopped, agrees⟩ :=
        waiting_backoff_preserves_wf iR iM eR eM marked out now _ markedWf hft
          (waitUnheld no_flight) backoff_ok
      exact ⟨wellFormed, stopped, le_of_eq agrees⟩
    | .retransmit (self1 := self1) (self2 := self2) (prevLossStart := prevLossStart)
        (prevLossEnd := prevLossEnd) (unsent := unsent) (rto := rto)
        (sackedCleared := sackedCleared) (cwrOwed := cwrOwed) (cg := cg) (cc := cc) (t := t)
        clear_ok _ _ has_flight _ _ _ _ refresh_ok expire_ok _ _ =>
      have hself1 : self1 = before := ok_inj (clear_ok.symm.trans cleared)
      subst hself1
      have hgt : row.send.una.val < row.send.max.val := by
        refine Nat.lt_of_le_of_ne huna_mx ?_
        intro equal
        apply has_flight
        exact (UScalar.eq_of_val_eq equal).symm
      let preRefresh : conn.Conn B E :=
        TcpEffect.retransPreRefresh before sackedCleared prevLossStart prevLossEnd cg cwrOwed cc
      obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM preRefresh self2 refresh_ok
      let r4 : conn.Resend := TcpEffect.retransResend before unsent
      have r4Cases : r4 = .First ∨ r4 = .No := by
        unfold r4 TcpEffect.retransResend
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      let i3 : U64 := TcpEffect.retransNextSeq before self2
      have hi3_eq : i3 = if row.send.una = row.send.iss then self2.send.iss else self2.send.una := by
        unfold i3 TcpEffect.retransNextSeq
        rfl
      have hsp := RttProofs.tcp_expire_spec self2.rtt_config self2.rtt (decide (row.send.una = row.send.iss))
        (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
      rw [expire_ok] at hsp
      have hsp' : RttProofs.tcp t = RttSpec.FiniteTcp.expire ⟨RttProofs.config self2.rtt_config, by rw [hm_eq]; exact hcfg⟩
          (RttProofs.tcp self2.rtt) (decide (row.send.una = row.send.iss)) := by simpa using hsp
      have ht_bnd : (RttProofs.tcp t).Bounded := by
        rw [hsp']; exact rtt_expire_bounded _ _ _ (by rw [hm_eq]; exact hbnd)
      have ht_ge : 1000 ≤ t.rto.val := by
        rw [RttFacts.expire_eq] at hsp'
        have hrto_eq : t.rto.val = (RttProofs.tcp t).rto := rfl
        rw [hrto_eq, hsp']; dsimp only
        have hmin_eq : (RttProofs.config self2.rtt_config).minimum = row.rtt_config.minimum.val := by rw [hm_eq]; rfl
        have hclk_lim : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
        have hvalid : (RttProofs.config self2.rtt_config).Valid := by rw [hm_eq]; exact hcfg
        cases hcap : (RttProofs.config self2.rtt_config).maximum with
        | none => simp only [hcap]; omega
        | some cap =>
          simp only [hcap]
          have hle_cap : (RttProofs.config self2.rtt_config).minimum ≤ cap := by
            have h2 := hvalid.2.2; simp [hcap] at h2; exact le_trans h2.1 h2.2.2
          omega
      let updated : conn.Conn B E := TcpEffect.retransArmed self2 now r4 i3 t rto
      change BurstRowWf lwE now updated ∧
        ((updated.state = .Closed ∨ updated.state = .Listen) → updated.timers = conn.Timers.NONE) ∧
        rowMssBudget updated ≤ rowMssBudget row
      have hst_out : updated.state = row.state := by change self2.state = _; rw [hm_eq]
      have hcm_out : ColdTxSound updated := by
        intro hct
        exact hcm1 (by simpa [coldTx, updated] using hct)
      have maxSame : updated.send.max = row.send.max := by change self2.send.max = _; rw [hm_eq]
      have unaSame : updated.send.una = row.send.una := by change self2.send.una = _; rw [hm_eq]
      have hka_d_eq : keepAliveDeadline updated = keepAliveDeadline row := by
        have hne : row.send.max ≠ row.send.una := fun eq => by
          have same := congrArg UScalar.val eq
          omega
        have updatedNe : updated.send.max ≠ updated.send.una := by rwa [maxSame, unaSame]
        simp [keepAliveDeadline, hne, updatedNe]
      have hut_d_eq : userTimeoutDeadline updated = userTimeoutDeadline row := by
        have ims : updated.user_timeout_ms = row.user_timeout_ms := by change self2.user_timeout_ms = _; rw [hm_eq]
        have window : updated.send.window = row.send.window := by change self2.send.window = _; rw [hm_eq]
        have iss : updated.send.iss = row.send.iss := by change self2.send.iss = _; rw [hm_eq]
        have probe : updated.probe_answered = row.probe_answered := by change self2.probe_answered = _; rw [hm_eq]
        have since : updated.outstanding_since = row.outstanding_since := by change self2.outstanding_since = _; rw [hm_eq]
        unfold userTimeoutDeadline
        simp only [ims, hst_out, window, iss, probe, since, unaSame, maxSame, hgt, ite_true]
      have settingsRead : updated.settings = row.settings := by change self2.settings = _; rw [hm_eq]
      have idleRead : updated.idle = row.idle := by change self2.idle = _; rw [hm_eq]
      have nowRead : updated.now = row.now := by change self2.now = _; rw [hm_eq]
      have reopenRead : updated.reopen = row.reopen := by change self2.reopen = _; rw [hm_eq]
      have kaRead : updated.keep_alive_at = row.keep_alive_at := by change self2.keep_alive_at = _; rw [hm_eq]
      have utRead : updated.user_timeout_at = row.user_timeout_at := by change self2.user_timeout_at = _; rw [hm_eq]
      have kaFrom : updated.keep_alive_from = row.keep_alive_from := by change self2.keep_alive_from = _; rw [hm_eq]
      have kaOwed : updated.keep_alive_owed = row.keep_alive_owed := by change self2.keep_alive_owed = _; rw [hm_eq]
      have cfgRead : updated.rtt_config = row.rtt_config := by change self2.rtt_config = _; rw [hm_eq]
      have idleTimerRead : updated.timers.idle = row.timers.idle := by
        change self2.timers.idle = _; rw [hm_eq]
      have snd : updated.send = { row.send with next := i3 } := by
        change { self2.send with next := i3 } = _
        rw [hm_eq]
      have sndNext : updated.send.next = if row.send.una = row.send.iss then row.send.iss else row.send.una := by
        rw [snd]
        exact hi3_eq.trans (by rw [hm_eq])
      have au : updated.send.iss.val ≤ updated.send.una.val := by rw [snd]; exact hiss
      have idleDeadline : IdleDeadlineOk updated :=
        retransmit_timeout_idle_ok row updated hidle hiss hgt idleTimerRead kaRead utRead
          kaOwed idleRead hst_out
          (by change updated.send.iss = _; rw [snd]) unaSame maxSame
          (by change updated.send.window = _; rw [snd])
          (congrArg conn.Settings.user_timeout_ms settingsRead)
          (by change self2.probe_answered = _; rw [hm_eq])
          (by change self2.outstanding_since = _; rw [hm_eq])
      have sameKA : updated.keep_alive_ms = row.keep_alive_ms :=
        congrArg conn.Settings.keep_alive_ms settingsRead
      have sameUT : updated.user_timeout_ms = row.user_timeout_ms :=
        congrArg conn.Settings.user_timeout_ms settingsRead
      have checksum : TxChecksumAndMtuOk updated := by
        change TxChecksumAndMtuOk self2
        unfold TxChecksumAndMtuOk at htx ⊢
        rwa [hm_eq]
      have noStop : ¬ (updated.state = .Closed ∨ updated.state = .Listen) := by
        rw [hst_out]
        rintro (st | st) <;> simp [HasFourTuple, st] at hft
      refine ⟨{
        ka_ms_ok := ?_
        ut_ms_ok := ?_
        idle_off_iff := ?_
        idle_off_ka := ?_
        closed_wake := fun hc => (noStop (Or.inl hc)).elim
        listen_wake := fun hl => (noStop (Or.inr hl)).elim
        reopen_tw := ?_
        idle_exact := ?_
        ft := ?_
        now_le := ?_
        rto_cap := ?_ }, (fun st => (noStop st).elim), ?_⟩
      · rw [hst_out, sameKA]
        exact hwf.ka_ms_ok
      · rw [hst_out, sameUT]
        exact hwf.ut_ms_ok
      · rw [idleRead, sameKA, sameUT]
        exact hwf.idle_off_iff
      · rw [idleRead, kaRead]
        exact hwf.idle_off_ka
      · rw [hst_out, reopenRead]
        exact hwf.reopen_tw
      · rw [idleRead, idleTimerRead, kaRead, utRead, hka_d_eq, hut_d_eq]
        exact hwf.idle_exact
      · intro _
        refine ⟨hcm_out, au, ?_, ?_, ?_, ?_, ?_, ?_, ht_bnd, ht_ge, ?_, ?_,
          idleDeadline, checksum, ?_⟩
        · have issSame : updated.send.iss = row.send.iss := by rw [snd]
          rw [sndNext, issSame]
          split
          · exact le_refl _
          · exact hiss
        · intro _
          rw [sndNext, unaSame]
          split
          · rename_i same
            rw [same]
          · rfl
        · rw [sndNext, maxSame]
          split <;> first | exact le_trans hiss huna_mx | exact huna_mx
        · rw [unaSame, maxSame]
          exact huna_mx
        · rw [maxSame]
          exact hmax_lt
        · rw [cfgRead]
          exact hcfg
        · rw [cfgRead]
          exact hmin
        · rw [kaFrom]
          exact hka_le
        · intro _ loss
          change r4 = .Lost at loss
          rcases r4Cases with same | same <;> rw [same] at loss <;> cases loss
      · rw [nowRead]
        exact hwf.now_le
      · intro _ cap maximum
        rw [cfgRead] at maximum
        have cfgCap : (RttProofs.config self2.rtt_config).maximum = some cap := by rwa [hm_eq]
        change t.rto.val ≤ cap
        change (RttProofs.tcp t).rto ≤ cap
        rw [hsp', RttFacts.expire_eq]
        rw [cfgCap]
        exact min_le_of_right_le (min_le_left _ _)
      · apply le_of_eq
        apply rowMssBudget_eq hst_out _ (congrArg conn.ReopenState.saved reopenRead)
        change self2.agreed.send_mss = _
        rw [hm_eq]
  exact go _ ((TcpEffect.retransmit_timeout_effect iR iM eR eM row now row').mp h) rfl

end TcpLayerTopTimersBurstHost
