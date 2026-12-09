import TcpLayer.Effect.Output.Tick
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
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.RetransmitTimeout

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

theorem retransmit_timeout_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (waitUnheld : row.send.max = row.send.una → row.ecn.timer_hold = false)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧
    ((row'.state = .Closed ∨ row'.state = .Listen) → row'.timers = conn.Timers.NONE) ∧
      rowMssBudget row' ≤ rowMssBudget row ∧
      TcpLayerFlight.flightRetryWork row'.flight = 0 ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE row') := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  let before := TcpLayerTopTimersTickRto.retransmitCleared row
  have beforeWork : TcpLayerFlight.flightRetryWork before.flight = 0 := by
    change TcpLayerFlight.flightRetryWork (TcpEffect.flightCancelled row.flight) = 0
    simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
  have cleared := TcpLayerTopTimersTickRto.retransmitCleared_run row iR iM eR eM
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now row').mp h with
  | listen clear _ _ _ _ listen =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨_, listener, _, run, shape, _, _, _, _⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM
        (TcpLayerRetransmitTimeout.advised before)
    rw [run] at listen
    obtain rfl := ok_inj listen
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inr rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
      (fun _ => rfl), ?_, ?_, ?_⟩
    · simp [rowMssBudget]
    · simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
    · intro _
      exact ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
  | close clear _ _ _ _ _ _ _ _ closeRow =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    obtain ⟨_, closed, _, run, shape, _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
    rw [run] at closeRow
    obtain rfl := ok_inj closeRow
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
      (fun _ => rfl), ?_, ?_, ?_⟩
    · simp [rowMssBudget]
    · simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
    · intro _
      exact ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩
  | waitingFirst clear _ _ emptyFlight backoff =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    have limited : (before.incarnation.cold_mask.val &&& conn.COLD_TX.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
      unfold before TcpLayerTopTimersTickRto.retransmitCleared TcpLayerTopTimersTickRto.clearLimitedTransmit
      dsimp only
      split
      · rw [UScalar.val_and, Nat.and_assoc]
        have disjoint : (~~~conn.COLD_LIMITED).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
          rewrite [conn.COLD_LIMITED_eq, conn.COLD_TX_eq]
          decide
        rw [disjoint]
      · rfl
    have txMask : ((TcpLayerRetransmitTimeout.advised before).incarnation.cold_mask.val &&&
        conn.COLD_TX.val) = (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
      show ((TcpLayerRetransmitTimeout.coldMask before).val &&& conn.COLD_TX.val) = _
      unfold TcpLayerRetransmitTimeout.coldMask
      split
      · rw [UScalar.val_or, Nat.and_or_distrib_right]
        have disjoint : conn.COLD_RX.val &&& conn.COLD_TX.val = 0 := by
          rewrite [conn.COLD_RX_eq, conn.COLD_TX_eq]
          decide
        rw [disjoint, Nat.or_zero]
        exact limited
      · exact limited
    let marked : conn.Conn B E := TcpLayerRetransmitTimeout.advised before
    have markShape : marked = { row with
        incarnation.cold_mask := marked.incarnation.cold_mask
        incarnation.retrans := marked.incarnation.retrans
        incarnation.send_cold := marked.incarnation.send_cold
        reports := marked.reports
        flight := before.flight } := by
      rfl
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
    obtain ⟨wellFormed, stopped, agrees, flight, retains⟩ :=
      waiting_backoff_preserves_wf iR iM eR eM marked row' now _ markedWf hft
        (waitUnheld emptyFlight) backoff
    refine ⟨wellFormed, stopped, agrees.le, ?_, ?_⟩
    · rw [flight]
      exact beforeWork
    · intro wf
      apply retains
      exact ⟨wf.bounds.of_cancel_retry,
        EmptyFlightBeforeSyn.of_frame wf.beforeSyn rfl rfl rfl (Nat.zero_le _)⟩
  | @retransmit _ self1 _ _ _ un i5_rto _ _ _ _ _ t clear _ _ outstanding _ _ _ _ refresh ht _ _ =>
    obtain rfl := Library.ok_inj (clear.symm.trans cleared)
    have hgt : row.send.una.val < row.send.max.val := by
      refine Nat.lt_of_le_of_ne huna_mx ?_
      intro equal
      exact outstanding (UScalar.eq_of_val_eq equal).symm
    obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 refresh
    unfold TcpLayerRetransmitTimeout.cutRow TcpLayerRetransmitTimeout.probed
      TcpLayerRetransmitTimeout.advised at hm_eq
    have mssFrame : self1.agreed.send_mss = row.agreed.send_mss := by
      rw [hm_eq]
    let r4 := TcpLayerRetransmitTimeout.resendOf before un
    have r4Cases : r4 = .First ∨ r4 = .No := by
      show TcpLayerRetransmitTimeout.resendOf before un = .First ∨
        TcpLayerRetransmitTimeout.resendOf before un = .No
      unfold TcpLayerRetransmitTimeout.resendOf
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    let i3 := TcpLayerRetransmitTimeout.nextFrom before self1
    let i6_ret := core.num.U64.saturating_add now i5_rto
    have hi3_eq : i3 = if row.send.una = row.send.iss then self1.send.iss else self1.send.una := rfl
    have hsp := RttProofs.tcp_expire_spec self1.rtt_config self1.rtt
      (TcpLayerRetransmitTimeout.synUnacked before) (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
    rw [ht] at hsp
    have hsp' : RttProofs.tcp t = RttSpec.FiniteTcp.expire
        ⟨RttProofs.config self1.rtt_config, by rw [hm_eq]; exact hcfg⟩
        (RttProofs.tcp self1.rtt) (TcpLayerRetransmitTimeout.synUnacked before) := by simpa using hsp
    have ht_bnd : (RttProofs.tcp t).Bounded := by
      rw [hsp']; exact rtt_expire_bounded _ _ _ (by rw [hm_eq]; exact hbnd)
    have ht_ge : 1000 ≤ t.rto.val := by
      rw [RttFacts.expire_eq] at hsp'
      have hrto_eq : t.rto.val = (RttProofs.tcp t).rto := rfl
      rw [hrto_eq, hsp']; dsimp only
      have hmin_eq : (RttProofs.config self1.rtt_config).minimum = row.rtt_config.minimum.val := by rw [hm_eq]; rfl
      have hclk_lim : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
      have hvalid : (RttProofs.config self1.rtt_config).Valid := by rw [hm_eq]; exact hcfg
      cases hcap : (RttProofs.config self1.rtt_config).maximum with
      | none => simp only [hcap]; omega
      | some cap =>
        simp only [hcap]
        have hle_cap : (RttProofs.config self1.rtt_config).minimum ≤ cap := by
          have h2 := hvalid.2.2; simp [hcap] at h2; exact le_trans h2.1 h2.2.2
        omega
    let updated : conn.Conn B E :=
      { self1 with
        incarnation.resend := r4
        incarnation.timers := { self1.timers with retransmit := i6_ret, persist := seq.FAR }
        incarnation.send.next := i3
        incarnation.rtt := t }
    change BurstRowWf lwE now updated ∧
      ((updated.state = .Closed ∨ updated.state = .Listen) → updated.timers = conn.Timers.NONE) ∧
      rowMssBudget updated ≤ rowMssBudget row ∧ TcpLayerFlight.flightRetryWork updated.flight = 0 ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE updated)
    have hst_out : updated.state = row.state := by change self1.state = _; rw [hm_eq]
    have hcm_out : ColdTxSound updated := by
      intro hct
      exact hcm1 (by simpa [coldTx, updated] using hct)
    have maxSame : updated.send.max = row.send.max := by change self1.send.max = _; rw [hm_eq]
    have unaSame : updated.send.una = row.send.una := by change self1.send.una = _; rw [hm_eq]
    have hka_d_eq : keepAliveDeadline updated = keepAliveDeadline row := by
      have hne : row.send.max ≠ row.send.una := fun eq => by
        have same := congrArg UScalar.val eq
        omega
      have updatedNe : updated.send.max ≠ updated.send.una := by rwa [maxSame, unaSame]
      simp [keepAliveDeadline, hne, updatedNe]
    have hut_d_eq : userTimeoutDeadline updated = userTimeoutDeadline row := by
      have ims : updated.user_timeout_ms = row.user_timeout_ms := by change self1.user_timeout_ms = _; rw [hm_eq]
      have window : updated.send.window = row.send.window := by change self1.send.window = _; rw [hm_eq]
      have iss : updated.send.iss = row.send.iss := by change self1.send.iss = _; rw [hm_eq]
      have probe : updated.probe_answered = row.probe_answered := by change self1.probe_answered = _; rw [hm_eq]
      have since : updated.outstanding_since = row.outstanding_since := by change self1.outstanding_since = _; rw [hm_eq]
      unfold userTimeoutDeadline
      simp only [ims, hst_out, window, iss, probe, since, unaSame, maxSame, hgt, ite_true]
    have settingsRead : updated.settings = row.settings := by change self1.settings = _; rw [hm_eq]
    have idleRead : updated.idle = row.idle := by change self1.idle = _; rw [hm_eq]
    have nowRead : updated.now = row.now := by change self1.now = _; rw [hm_eq]
    have kaRead : updated.keep_alive_at = row.keep_alive_at := by change self1.keep_alive_at = _; rw [hm_eq]
    have utRead : updated.user_timeout_at = row.user_timeout_at := by change self1.user_timeout_at = _; rw [hm_eq]
    have kaFrom : updated.keep_alive_from = row.keep_alive_from := by change self1.keep_alive_from = _; rw [hm_eq]
    have kaOwed : updated.keep_alive_owed = row.keep_alive_owed := by change self1.keep_alive_owed = _; rw [hm_eq]
    have cfgRead : updated.rtt_config = row.rtt_config := by change self1.rtt_config = _; rw [hm_eq]
    have idleTimerRead : updated.timers.idle = row.timers.idle := by
      change self1.timers.idle = _; rw [hm_eq]
    have snd : updated.send = { row.send with next := i3 } := by
      change { self1.send with next := i3 } = _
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
        (by change self1.probe_answered = _; rw [hm_eq])
        (by change self1.outstanding_since = _; rw [hm_eq])
    have sameKA : updated.keep_alive_ms = row.keep_alive_ms :=
      congrArg conn.Settings.keep_alive_ms settingsRead
    have sameUT : updated.user_timeout_ms = row.user_timeout_ms :=
      congrArg conn.Settings.user_timeout_ms settingsRead
    have checksum : TxChecksumAndMtuOk updated := by
      change TxChecksumAndMtuOk self1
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
      idle_exact := ?_
      ft := ?_
      now_le := ?_
      rto_cap := ?_ }, (fun st => (noStop st).elim), ?_, ?_, ?_⟩
    · rw [hst_out, sameKA]
      exact hwf.ka_ms_ok
    · rw [hst_out, sameUT]
      exact hwf.ut_ms_ok
    · rw [idleRead, sameKA, sameUT]
      exact hwf.idle_off_iff
    · rw [idleRead, kaRead]
      exact hwf.idle_off_ka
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
      have cfgCap : (RttProofs.config self1.rtt_config).maximum = some cap := by rwa [hm_eq]
      change t.rto.val ≤ cap
      change (RttProofs.tcp t).rto ≤ cap
      rw [hsp', RttFacts.expire_eq]
      rw [cfgCap]
      exact min_le_of_right_le (min_le_left _ _)
    · apply le_of_eq
      exact rowMssBudget_eq hst_out mssFrame
    · change TcpLayerFlight.flightRetryWork self1.flight = 0
      rw [hm_eq]
      exact beforeWork
    · intro wf
      have flight : updated.flight = TcpEffect.flightCancelled row.flight := by
        change self1.flight = _
        rw [hm_eq]
      have iss : updated.send.iss = row.send.iss := by
        change self1.send.iss = _
        rw [hm_eq]
      have len : updated.send_buffer.len = row.send_buffer.len := by
        change self1.send_buffer.len = _
        rw [hm_eq]
      refine ⟨RowFlightWf.of_frame wf.bounds.of_cancel_retry flight iss unaSame maxSame len, ?_⟩
      apply EmptyFlightBeforeSyn.of_frame wf.beforeSyn maxSame iss
      · rw [flight]
      · rw [flight]
        exact Nat.zero_le _

theorem tick_preserves_ft_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE clk row) (hft : HasFourTuple row.state)
    (hclk_le : clk.val ≤ now.val)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row ∧
      TcpLayerFlight.flightRetryWork row'.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE row') := by
  have hwf_now := burstRowWf_mono hwf hclk_le
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.now.val ≤ now.val →
      BurstRowWf lwE now c2 ∧ rowMssBudget c2 ≤ rowMssBudget row ∧
        TcpLayerFlight.flightRetryWork c2.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
        PlanningFlightWf lwE c2 := by
    intro c1 c2 hcl hka1 hut1 hid1 hnow1
    obtain ⟨_, closed, _, run, shape, _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
    rw [run] at hcl
    obtain rfl := ok_inj hcl
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl ?_ hnow1, ?_, ?_, ⟨FlightWf.of_clear _ _ _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩⟩
    · change c1.idle = .Off ↔ c1.keep_alive_ms = seq.FAR ∧ c1.user_timeout_ms = seq.FAR
      rw [hid1, hka1, hut1]
      exact hwf_now.idle_off_iff
    · simp [rowMssBudget]
    · simp only [TcpLayerFlight.flightRetryWork_cancelled, Nat.zero_le]
  have hi_le : (TcpEffect.tickClock row now).val ≤ now.val := by
    unfold TcpEffect.tickClock
    split <;> first | exact le_refl _ | exact hwf_now.now_le
  match TcpEffect.tick_to_run iR iM eR eM h with
  | .quiet .. =>
    exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.idle_exact, hwf_now.ft,
      hi_le, hwf_now.rto_cap⟩, le_refl _, le_refl _, fun flight => flight.kept rfl rfl rfl⟩
  | .time_wait_close (close_ok := hcl) .. =>
    obtain ⟨wf, mss, work, flight⟩ := hclose_wf hcl rfl rfl rfl hi_le
    exact ⟨wf, mss, work, fun _ => flight⟩
  | .fin_wait_2_deleted (delete_ok := deleted) .. =>
    rw [TcpEffect.discard_and_close_eq] at deleted
    obtain ⟨wf, mss, work, flight⟩ := hclose_wf deleted rfl rfl rfl hi_le
    exact ⟨wf, mss, work, fun _ => flight⟩
  | .idle_closed (idle_due_ok := hidle_due) .. =>
    have hwf_row0 : BurstRowWf lwE now (TcpEffect.tickOwedRow row now) :=
      ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.idle_exact, hwf_now.ft,
        hi_le, hwf_now.rto_cap⟩
    obtain ⟨hwf1, _, mss1, work1, flight1⟩ :=
      idle_due_preserves_wf iR iM eR eM lwE now _ row' true hwf_row0 hft hidle_due
    exact ⟨hwf1, mss1, work1, fun flight => flight1 (flight.kept rfl rfl rfl)⟩
  | .timers (self1 := self1) (self2 := self2) (idle_due_ok := hidle_due)
      (retrans_run := hretrans) (tail_run := htail) .. =>
    have hwf_row0 : BurstRowWf lwE now (TcpEffect.tickOwedRow row now) :=
      ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.idle_exact, hwf_now.ft,
        hi_le, hwf_now.rto_cap⟩
    obtain ⟨hwf1, hft1, mss1, work1, flight1⟩ :=
      idle_due_preserves_wf iR iM eR eM lwE now _ self1 false hwf_row0 hft hidle_due
    have hft1' := hft1 rfl
    have refreshed {deadline : U64} {ecn : conn.EcnState} {ready : conn.Conn B E}
        (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
          { self1 with
            incarnation.timers.retransmit := deadline
            incarnation.ecn := ecn } = ok ready) :
        BurstRowWf lwE now ready ∧ HasFourTuple ready.state ∧
          rowMssBudget ready = rowMssBudget self1 ∧ ready.flight = self1.flight ∧
          (PlanningFlightWf lwE self1 → PlanningFlightWf lwE ready) := by
      obtain ⟨hm_eq, hcm2⟩ := refresh_cold_mask_coldTx iR iM eR eM _ ready refresh
      obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf1.ft hft1'
      refine ⟨⟨by rw [hm_eq]; exact hwf1.ka_ms_ok,
        by rw [hm_eq]; exact hwf1.ut_ms_ok,
        by rw [hm_eq]; exact hwf1.idle_off_iff,
        fun hi => by rw [hm_eq]; exact hwf1.idle_off_ka (by rw [hm_eq] at hi; exact hi),
        fun hcl => by rw [hm_eq] at hcl; change self1.state = .Closed at hcl; simp [HasFourTuple, hcl] at hft1',
        fun hli => by rw [hm_eq] at hli; change self1.state = .Listen at hli; simp [HasFourTuple, hli] at hft1',
        ⟨by rw [hm_eq]; exact hwf1.idle_exact.1,
         fun hi => by rw [hm_eq] at hi ⊢; exact hwf1.idle_exact.2.1 hi,
         fun hi => by
           have h1 := hwf1.idle_exact.2.2 (by rw [hm_eq] at hi; exact hi)
           rw [hm_eq]; exact h1⟩,
        fun _ => ⟨hcm2, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
          by rw [hm_eq]; exact a3, by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4',
          by rw [hm_eq]; exact a5, by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
          by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9,
          by rw [hm_eq]; exact a10, by rw [hm_eq]; exact a11,
          by rw [hm_eq]; exact a12, by rw [hm_eq]; exact a13⟩,
          by rw [hm_eq]; exact hwf1.now_le,
          by rw [hm_eq]; exact hwf1.rto_cap⟩,
        by rw [hm_eq]; exact hft1', by rw [hm_eq]; rfl, by rw [hm_eq], ?_⟩
      intro wf
      rw [hm_eq]
      exact wf.kept rfl rfl rfl
    have keptResult {ready : conn.Conn B E} (wf : BurstRowWf lwE now ready)
        (four : HasFourTuple ready.state) (budget : rowMssBudget ready = rowMssBudget self1)
        (flight : ready.flight = self1.flight)
        (retain : PlanningFlightWf lwE self1 → PlanningFlightWf lwE ready) :
        BurstRowWf lwE now ready ∧
          ((ready.state = .Closed ∨ ready.state = .Listen) → ready.timers = conn.Timers.NONE) ∧
          rowMssBudget ready ≤ rowMssBudget self1 ∧
          TcpLayerFlight.flightRetryWork ready.flight ≤ TcpLayerFlight.flightRetryWork self1.flight ∧
          (PlanningFlightWf lwE self1 → PlanningFlightWf lwE ready) :=
      ⟨wf, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at four), budget.le, by rw [flight], retain⟩
    have hwf2_all : BurstRowWf lwE now self2 ∧
        ((self2.state = .Closed ∨ self2.state = .Listen) → self2.timers = conn.Timers.NONE) ∧
        rowMssBudget self2 ≤ rowMssBudget self1 ∧
        TcpLayerFlight.flightRetryWork self2.flight ≤ TcpLayerFlight.flightRetryWork self1.flight ∧
        (PlanningFlightWf lwE self1 → PlanningFlightWf lwE self2) := by
      match hretrans with
      | .not_due .. =>
        exact ⟨hwf1, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at hft1'), le_refl _, le_refl _, id⟩
      | .timeout (not_ecn_hold := noHold) (timeout_ok := hto) .. =>
        have unheld (empty : self1.send.max = self1.send.una) : self1.ecn.timer_hold = false := by
          simpa only [empty, decide_true, Bool.true_and] using noHold
        obtain ⟨wf, stopped, budget, work, retains⟩ :=
          retransmit_timeout_preserves_wf iR iM eR eM lwE now self1 self2 hwf1 hft1' unheld hto
        exact ⟨wf, stopped, budget, by rw [work]; exact Nat.zero_le _, retains⟩
      | .ecn_hold_none (refresh_ok := hrefresh) .. =>
        obtain ⟨wf, four, budget, flight, retain⟩ := refreshed hrefresh
        exact keptResult wf four budget flight retain
      | .ecn_hold_deferred_wait (refresh_ok := hrefresh) .. =>
        obtain ⟨wf, four, budget, flight, retain⟩ := refreshed hrefresh
        exact keptResult wf four budget flight retain
      | .ecn_hold_deferred_due (self3 := self3) (refresh_ok := hrefresh) (timeout_ok := hto) .. =>
        obtain ⟨wf, four, budget, flight, retain⟩ := refreshed hrefresh
        have hhold : self3.incarnation.ecn.timer_hold = false := by
          rw [(refresh_cold_mask_coldTx iR iM eR eM _ self3 hrefresh).1]
        obtain ⟨resultWf, stopped, decreases, work, retains⟩ :=
          retransmit_timeout_preserves_wf iR iM eR eM lwE now self3 self2 wf four
            (fun _ => hhold) hto
        exact ⟨resultWf, stopped, decreases.trans budget.le, by rw [work]; exact Nat.zero_le _, retains ∘ retain⟩
    obtain ⟨hwf2, hcl2_none, mss2, work2, flight2⟩ := hwf2_all
    match htail with
    | .mk (ackDue := ackDue) (persistDue := persistDue) (unsent := unsent) (settled := settled)
        _ _ _ hsettle =>
      have ht_id : settled.idle = self2.timers.idle := by
        rw [TcpEffect.settle_eq] at hsettle
        obtain rfl := ok_inj hsettle
        rfl
      have hcl_wake : (self2.state = .Closed ∨ self2.state = .Listen) → settled.wake = seq.FAR := by
        intro hcl
        have hnone : self2.incarnation.timers = conn.Timers.NONE := hcl2_none hcl
        have hi1_far : TcpEffect.tickAckTimer self2 ackDue = seq.FAR := by
          unfold TcpEffect.tickAckTimer
          split
          · rfl
          · rw [hnone]; rewrite [conn.Timers.NONE_eq]; rfl
        have hi3_far : TcpEffect.tickPersistTimer self2 persistDue unsent = seq.FAR := by
          unfold TcpEffect.tickPersistTimer
          split
          · rfl
          · rw [hnone]; rewrite [conn.Timers.NONE_eq]; rfl
        rw [hnone, hi1_far, hi3_far] at hsettle
        obtain ⟨-, wake⟩ := TcpEffect.settle_wake _ _ hsettle
        apply UScalar.eq_of_val_eq; simp [conn.Timers.NONE_eq] at wake ⊢; omega
      refine ⟨⟨hwf2.ka_ms_ok, hwf2.ut_ms_ok, hwf2.idle_off_iff, hwf2.idle_off_ka,
        fun hcl => hcl_wake (Or.inl hcl), fun hli => hcl_wake (Or.inr hli),
        ⟨by rw [ht_id]; exact hwf2.idle_exact.1, hwf2.idle_exact.2.1,
        fun hi => by
          have h1 := hwf2.idle_exact.2.2 hi
          have h1a := h1.1
          have h1b := h1.2
          unfold keepAliveDeadline at h1a ⊢; dsimp only at h1a ⊢
          unfold userTimeoutDeadline at h1b ⊢; dsimp only at h1b ⊢
          exact ⟨h1a, h1b⟩⟩,
        fun hft2 => by
          obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf2.ft hft2
          obtain ⟨idleDeadline, keepAliveAt, userTimeoutAt, idleAt⟩ := a11
          exact ⟨by intro hct; exact a1 (by unfold coldTx at hct ⊢; dsimp only at hct ⊢; exact hct),
            a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10,
            ⟨by rw [ht_id]; exact idleDeadline,
             by unfold kaDeadline keepAliveDeadline at keepAliveAt ⊢; exact keepAliveAt,
             by unfold utDeadline at userTimeoutAt ⊢; exact userTimeoutAt,
             idleAt⟩,
            a12, a13⟩,
        hwf2.now_le, hwf2.rto_cap⟩, ?_, work2.trans work1,
        fun flight => (flight2 (flight1 (flight.kept rfl rfl rfl))).kept rfl rfl rfl⟩
      have same := rowMssBudget_eq (before := self2)
        (after := TcpEffect.tickTailRow self2 ackDue settled) rfl rfl
      rw [same]
      exact mss2.trans mss1


end TcpLayerTopTimersBurstHost
