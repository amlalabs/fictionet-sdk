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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.RetransmitTimeoutPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.Tick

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

theorem tick_preserves_ft_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE clk row)
    (hclk_le : clk.val ≤ now.val)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row := by
  have hwf_now := burstRowWf_mono hwf hclk_le
  by_cases hft : HasFourTuple row.state
  swap
  · have hcl_or_li : row.state = .Closed ∨ row.state = .Listen := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake : row.timers.wake = seq.FAR := by
      rcases hcl_or_li with h1 | h1
      · exact hwf_now.closed_wake h1
      · exact hwf_now.listen_wake h1
    match TcpEffect.tick_to_run iR iM eR eM h with
    | .quiet .. =>
      have hi0_le : (TcpEffect.tickClock row now).val ≤ now.val := by
        unfold TcpEffect.tickClock
        split <;> first | exact le_refl _ | exact hwf_now.now_le
      exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft,
        hi0_le, hwf_now.rto_cap⟩, le_refl _⟩
    | .time_wait_close (tw_due_ok := htw) .. =>
      obtain ⟨b, run, due⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec iR iM eR eM
        (TcpEffect.tickClocked row now) now
      rw [run] at htw
      have tw := (due.1 (ok_inj htw)).1
      change row.state = .TimeWait at tw
      rcases hcl_or_li with inactive | inactive <;> rw [inactive] at tw <;> cases tw
    | .idle_closed (wake_due := hbw) ..
    | .timers (wake_due := hbw) .. =>
      change row.incarnation.timers.wake = seq.FAR at hwake
      rw [hwake, TcpLayerTier1.reached_far] at hbw
      cases ok_inj hbw
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.now.val ≤ now.val →
      BurstRowWf lwE now c2 ∧ rowMssBudget c2 ≤ rowMssBudget row := by
    intro c1 c2 hcl hka1 hut1 hid1 hnow1
    obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
    rw [run] at hcl
    obtain rfl := ok_inj hcl
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl ?_ hnow1, ?_⟩
    · change c1.idle = .Off ↔ c1.keep_alive_ms = seq.FAR ∧ c1.user_timeout_ms = seq.FAR
      rw [hid1, hka1, hut1]
      exact hwf_now.idle_off_iff
    · simp [rowMssBudget, noneSaved]
  have hi_le : (TcpEffect.tickClock row now).val ≤ now.val := by
    unfold TcpEffect.tickClock
    split <;> first | exact le_refl _ | exact hwf_now.now_le
  match TcpEffect.tick_to_run iR iM eR eM h with
  | .quiet .. =>
    exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft,
      hi_le, hwf_now.rto_cap⟩, le_refl _⟩
  | .time_wait_close (close_ok := hcl) .. =>
    exact hclose_wf hcl rfl rfl rfl hi_le
  | .idle_closed (idle_due_ok := hidle_due) .. =>
    have hwf_row0 : BurstRowWf lwE now (TcpEffect.tickOwedRow row now) :=
      ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft,
        hi_le, hwf_now.rto_cap⟩
    obtain ⟨hwf1, _, mss1⟩ :=
      idle_due_preserves_wf iR iM eR eM lwE now _ row' true hwf_row0 hft hidle_due
    exact ⟨hwf1, mss1⟩
  | .timers (self1 := self1) (self2 := self2) (idle_due_ok := hidle_due)
      (retrans_run := hretrans) (tail_run := htail) .. =>
    have hwf_row0 : BurstRowWf lwE now (TcpEffect.tickOwedRow row now) :=
      ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft,
        hi_le, hwf_now.rto_cap⟩
    obtain ⟨hwf1, hft1, mss1⟩ :=
      idle_due_preserves_wf iR iM eR eM lwE now _ self1 false hwf_row0 hft hidle_due
    have hft1' := hft1 rfl
    have refreshed {deadline : U64} {ecn : conn.EcnState} {ready : conn.Conn B E}
        (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
          { self1 with
            incarnation.timers.retransmit := deadline
            incarnation.ecn := ecn } = ok ready) :
        BurstRowWf lwE now ready ∧ HasFourTuple ready.state ∧
          rowMssBudget ready = rowMssBudget self1 := by
      obtain ⟨hm_eq, hcm2⟩ := refresh_cold_mask_coldTx iR iM eR eM _ ready refresh
      obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf1.ft hft1'
      refine ⟨⟨by rw [hm_eq]; exact hwf1.ka_ms_ok,
        by rw [hm_eq]; exact hwf1.ut_ms_ok,
        by rw [hm_eq]; exact hwf1.idle_off_iff,
        fun hi => by rw [hm_eq]; exact hwf1.idle_off_ka (by rw [hm_eq] at hi; exact hi),
        fun hcl => by rw [hm_eq] at hcl; change self1.state = .Closed at hcl; simp [HasFourTuple, hcl] at hft1',
        fun hli => by rw [hm_eq] at hli; change self1.state = .Listen at hli; simp [HasFourTuple, hli] at hft1',
        fun hsr hftw hact => by
          rw [hm_eq] at hsr hftw hact
          exact hwf1.reopen_tw hsr hftw hact,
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
        by rw [hm_eq]; exact hft1', by rw [hm_eq]; rfl⟩
    have keptResult {ready : conn.Conn B E} (wf : BurstRowWf lwE now ready)
        (four : HasFourTuple ready.state) (budget : rowMssBudget ready = rowMssBudget self1) :
        BurstRowWf lwE now ready ∧
          ((ready.state = .Closed ∨ ready.state = .Listen) → ready.timers = conn.Timers.NONE) ∧
          rowMssBudget ready ≤ rowMssBudget self1 :=
      ⟨wf, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at four), budget.le⟩
    have hwf2_all : BurstRowWf lwE now self2 ∧
        ((self2.state = .Closed ∨ self2.state = .Listen) → self2.timers = conn.Timers.NONE) ∧
        rowMssBudget self2 ≤ rowMssBudget self1 := by
      match hretrans with
      | .not_due .. =>
        exact ⟨hwf1, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at hft1'), le_refl _⟩
      | .timeout (not_ecn_hold := noHold) (timeout_ok := hto) .. =>
        refine retransmit_timeout_preserves_wf iR iM eR eM lwE now self1 self2 hwf1 hft1' ?_ hto
        intro empty
        simpa only [empty, decide_true, Bool.true_and] using noHold
      | .ecn_hold_none (refresh_ok := hrefresh) .. =>
        obtain ⟨wf, four, budget⟩ := refreshed hrefresh
        exact keptResult wf four budget
      | .ecn_hold_deferred_wait (refresh_ok := hrefresh) .. =>
        obtain ⟨wf, four, budget⟩ := refreshed hrefresh
        exact keptResult wf four budget
      | .ecn_hold_deferred_due (self3 := self3) (refresh_ok := hrefresh) (timeout_ok := hto) .. =>
        obtain ⟨wf, four, budget⟩ := refreshed hrefresh
        have hhold : self3.incarnation.ecn.timer_hold = false := by
          rw [(refresh_cold_mask_coldTx iR iM eR eM _ self3 hrefresh).1]
        obtain ⟨resultWf, stopped, decreases⟩ :=
          retransmit_timeout_preserves_wf iR iM eR eM lwE now self3 self2 wf four
            (fun _ => hhold) hto
        exact ⟨resultWf, stopped, decreases.trans budget.le⟩
    obtain ⟨hwf2, hcl2_none, mss2⟩ := hwf2_all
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
        hwf2.reopen_tw,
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
          exact ⟨by intro hct; exact a1 (by unfold coldTx at hct ⊢; dsimp only at hct ⊢; exact hct),
            a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10,
            ⟨by rw [ht_id]; exact a11.1,
             by have hka := a11.2.1; unfold kaDeadline at hka ⊢; exact hka,
             by have hut := a11.2.2.1; unfold utDeadline at hut ⊢; exact hut,
             a11.2.2.2⟩,
            a12, a13⟩,
        hwf2.now_le, hwf2.rto_cap⟩, ?_⟩
      have same := rowMssBudget_eq (before := self2)
        (after := TcpEffect.tickTailRow self2 ackDue settled) rfl rfl rfl
      rw [same]
      exact mss2.trans mss1

variable {M Bf Rn Rw Ow : Type}

/-- Refusal on a selected row (`Layer.unsent`, `Tcp.unsent_chosen`): the segment counts as sent
and lost, so the retry burst falls and the retransmission timer is armed. -/
theorem refused_prepared_row
    {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (run : Tcp.unsent_chosen mem s now = ok after) :
    retryBurst mem after < retryBurst mem s ∧
    ((∃ row, SlotSome mem after i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
      row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ after.prepared = .Nothing) ∨
     ((0 < s.built.plan.text.val ∨
       (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ row, SlotSome mem after i row ∧ row.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ after.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  obtain ⟨n, counted, bound, observed⟩ := present
  have planFacts : PlanFacts old s.built.plan :=
    ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max, ready.plan_facts.progress,
      ready.plan_facts.ka_exact⟩
  have terminal := unsent_chosen_row_burst_lt mem storage s after now i n old selected
    counted bound observed
    (fun next sent => ⟨sent_burst_lt _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) next s.built
      (lt_of_le_of_lt ready.next_max ready.max_lt) ready.max_lt ready.iss_una ready.iss_next
      ready.next_max ready.una_max ready.rto_ge ready.ka_ms_ok ready.ut_ms_ok ready.idle_ok
      (planFacts.at_clock (effNow s now)) sent,
      sent_next_le_max _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) next s.built ready.next_max sent⟩) run
  refine ⟨retryBurst_lt_of_burst mem terminal, Or.inr ?_⟩
  intro occupied
  exact unsent_chosen_row_retransmit_armed mem storage (s := s) (old := old)
    ⟨_, counted, bound, observed⟩ selected ready.rto_ge
    occupied run

end TcpLayerTopTimersBurstHost
