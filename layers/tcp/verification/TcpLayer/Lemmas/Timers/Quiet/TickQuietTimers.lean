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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

/-- A step that keeps the send variables keeps SND.NXT at or past SND.UNA. -/
private theorem sender_kept {P : Prop} {send after : conn.Sending} (same : after = send)
    (ordered : P → send.una.val ≤ send.next.val) :
    after.fin = send.fin ∧ after.una = send.una ∧ (P → send.una.val ≤ after.next.val) := by
  subst same
  exact ⟨rfl, rfl, ordered⟩

/-- So does one that takes SND.NXT back to SND.UNA, or to ISS while SND.UNA is ISS. -/
private theorem sender_rewound {P : Prop} {send marked : conn.Sending} {next : U64}
    (same : marked = send)
    (rewound : next = if decide (send.una = send.iss) = true then send.iss else send.una) :
    ({ marked with next := next } : conn.Sending).fin = send.fin ∧
      ({ marked with next := next } : conn.Sending).una = send.una ∧
      (P → send.una.val ≤ ({ marked with next := next } : conn.Sending).next.val) := by
  subst same
  refine ⟨rfl, rfl, fun _ => ?_⟩
  dsimp only
  rw [rewound]
  split
  · rename_i atIss
    exact le_of_eq (congrArg UScalar.val (of_decide_eq_true atIss))
  · exact le_refl _

open Classical in
/-- After `output.Conn.tick row now = ok row1`:
- `timers.ack` is always strictly `> now` unless `timers.ack = seq.FAR` (even at `now = seq.FAR`),
- when `now < seq.FAR`, all four non-persist timers (`retransmit`, `ack`, `time_wait`, `idle`) are
  strictly `> now`, AND either `now < timers.persist` or `row1` is an open-state row with
  `owes = true`, `reset = None`, and `unsent > 0`,
- plus `1000 ≤ row1.incarnation.rtt.rto.val` (when `HasFourTuple`), `send_mss + Timestamps + 20 ≤ 65515` (when `HasFourTuple`),
  and `live_no_reset`. -/
theorem tick_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row1 : conn.Conn B E)
    (hwf : QuietRowWf lwE clk row) (hclk : clk.val ≤ now.val)
    (runs : TcpEffect.TickRuns row now)
    (htick : output.Conn.tick iR iM eR eM row now = ok row1) :
    RowTickedQuiet iR iM eR eM now row1 := by
  have hwf_now := quietRowWf_mono hwf hclk
  have hnot_reached : ∀ t : U64, seq.reached t now = ok false →
      (t ≠ seq.FAR → now.val < t.val) ∧ (now.val < seq.FAR.val → now.val < t.val) := by
    intro t hr
    rw [TcpLayerTier1.reached_eq_le_lt] at hr
    have hf := ok_inj hr
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
    have hle : t.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
    refine ⟨fun hne => ?_, fun hlt => ?_⟩
    · rcases hf with h1 | h2
      · omega
      · exfalso; exact hne (UScalar.eq_of_val_eq (by omega))
    · rcases hf with h1 | h2 <;> omega
  by_cases hft : HasFourTuple row.incarnation.state
  swap
  · have hcl_or_li : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen := by
      cases hs : row.incarnation.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake_far : row.incarnation.timers.wake = seq.FAR := by
      rcases hcl_or_li with h1 | h1
      · exact hwf_now.burst.closed_wake h1
      · exact hwf_now.burst.listen_wake h1
    have closingInactive : ClosingTimerInactive row := by
      rcases hcl_or_li with state | state <;> simp [ClosingTimerInactive, conn.Conn.state, state]
    have farFlag := (hwf_now.tw_only closingInactive).2
    match (TcpEffect.tick_effect iR iM eR eM row now row1).mp htick with
    | .quiet .. =>
      have hweq := hwf_now.wake_eq
      have hack_far : row.incarnation.timers.ack = seq.FAR := by
        rw [hwake_far] at hweq
        have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
        exact UScalar.eq_of_val_eq (by omega)
      refine ⟨fun hne => absurd hack_far hne, fun hlt => ?_,
        fun hft' => absurd hft' hft, fun hft' => absurd hft' hft, hwf_now.live_no_reset, hweq⟩
      rw [hwake_far] at hweq
      have hwg : now.val < min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
          (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) := by
        rw [← hweq]; exact hlt
      simp only [Nat.lt_min] at hwg
      exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩
    | .time_wait_close (tw_due_ok := htw_due) .. =>
      exfalso
      rewrite [conn.Conn.time_wait_due_eq] at htw_due
      rcases hcl_or_li with h1 | h1 <;> simp [h1] at htw_due
    | .fin_wait_2_deleted (wake_due := hbw) ..
    | .idle_closed (wake_due := hbw) ..
    | .timers (wake_due := hbw) .. =>
      have due := TcpEffect.tickWakeDue_iff.mp hbw
      rw [hwake_far, farFlag] at due
      simp at due
  let i_now := TcpEffect.tickClock row now
  match (TcpEffect.tick_effect iR iM eR eM row now row1).mp htick with
  | .quiet (wake_not_due := hbw) .. =>
    have notReached : ¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) :=
      fun due => Bool.noConfusion (hbw.symm.trans (TcpEffect.tickWakeDue_iff.mpr (Or.inl due)))
    have hw_gt := hnot_reached row.incarnation.timers.wake (TcpLayerTier1.reached_false notReached)
    have hweq := hwf_now.wake_eq
    refine ⟨fun hne => ?_, fun hlt => ?_,
      fun _ => (hwf_now.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
      fun hft' => hwf_now.send_mss_le hft', hwf_now.live_no_reset, hweq⟩
    · by_cases hwf_far : row.incarnation.timers.wake = seq.FAR
      · rw [hwf_far] at hweq
        have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
        have heq : row.incarnation.timers.ack.val = seq.FAR.val := by omega
        exact absurd (UScalar.eq_of_val_eq heq) hne
      · have h1 := hw_gt.1 hwf_far
        have h2 : row.incarnation.timers.wake.val ≤ row.incarnation.timers.ack.val := by
          rw [hweq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        exact Nat.lt_of_lt_of_le h1 h2
    · have hwg := hw_gt.2 hlt
      rw [hweq] at hwg
      simp only [Nat.lt_min] at hwg
      exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩
  | .time_wait_close (close_ok := hb) .. =>
    let reporting := TcpEffect.tickTwCloseRow row now
    obtain ⟨_, after, _, run, shape, _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reporting
    rw [run] at hb
    obtain rfl := ok_inj hb
    exact rowTickedQuiet_of_closed (by rw [shape]) (by rw [shape])
  | .fin_wait_2_deleted (delete_ok := deleted) .. =>
    rw [TcpEffect.flush_and_close_eq] at deleted
    obtain ⟨_, after, _, run, shape, _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
    rw [run] at deleted
    obtain rfl := ok_inj deleted
    exact rowTickedQuiet_of_closed (by rw [shape]) (by rw [shape])
  | .idle_closed (idle_due_ok := hidle) .. =>
    obtain ⟨_, hiss, _, _, _, _, _, _, _, hrto, hmin, _, _, _, _⟩ := hwf_now.burst.ft hft
    obtain ⟨cl_s, r_s, hid_sp, hcl_t, _⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM
      { row with owes := true, now := i_now } now (fun _ => hiss) hwf_now.burst.idle_exact
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidle.symm.trans hid_sp))
    obtain ⟨_, _, _, hr'_eq⟩ := hcl_t rfl
    exact rowTickedQuiet_of_closed (by rw [hr'_eq]) (by rw [hr'_eq])
  | .timers (self1 := self1) (self2 := self2) (tw_due_ok := htw_due)
      (not_fw2 := notFinWait2) (idle_due_ok := hidle) (retrans_run := hret_run) (tail_run := htail_run) .. =>
    match htail_run with
    | .mk (ackDue := b3) (persistDue := b5) (unsent := i2) (settled := t)
        (ack_due_ok := hb3) (persist_due_ok := hb5) (unsent_ok := hi2) (settle_ok := ht) =>
      let i1 := TcpEffect.tickAckTimer self2 b3
      let s := self2.incarnation.state
      let b6 := TcpEffect.tickSynState self2.incarnation.state
      let i3 := TcpEffect.tickPersistTimer self2 b5 i2
      obtain ⟨_, hiss, _, _, _, _, _, _, _, hrto, hmin, _, _, _, _⟩ := hwf_now.burst.ft hft
      obtain ⟨cl_s, r_s, hid_sp, _, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM
        { row with owes := true, now := i_now } now (fun _ => hiss) hwf_now.burst.idle_exact
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidle.symm.trans hid_sp))
      have hs_b6 : s = self2.incarnation.state ∧
          b6 = (match self2.incarnation.state with | .SynSent | .SynReceived => true | _ => false) :=
        ⟨rfl, by dsimp only [b6]; cases self2.incarnation.state <;> rfl⟩
      obtain ⟨ht_eq, ht_wake⟩ := TcpEffect.settle_wake _ t ht
      have hack_gt : i1 ≠ seq.FAR → now.val < i1.val := by
        cases b3 with
        | true => intro hne; exact absurd (rfl : (seq.FAR : U64) = seq.FAR) hne
        | false => exact (hnot_reached self2.incarnation.timers.ack hb3).1
      have hidle_basic : self1.incarnation.state = row.incarnation.state ∧ self1.now = i_now ∧ self1.owes = true ∧
          self1.reset = row.reset ∧ self1.incarnation.send = row.incarnation.send ∧ self1.incarnation.rtt = row.incarnation.rtt ∧
          self1.incarnation.rtt_config = row.incarnation.rtt_config ∧ self1.incarnation.agreed = row.incarnation.agreed ∧
          self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
          (self1.incarnation.timers.ack = seq.FAR ∨ self1.incarnation.timers.ack = row.incarnation.timers.ack) ∧
          self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧ self1.incarnation.timers.persist = row.incarnation.timers.persist ∧
          self1.reopen = row.reopen := by
        obtain ⟨_, hbr⟩ := hcl_f rfl
        rcases hbr with ⟨_, rfl⟩ | ⟨_, _, hr'_eq, rearmed⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl⟩
        · subst hr'_eq
          rcases rearmed.row_change with rfl | ⟨_, _, run⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl⟩
          · match run with
            | .owed .. => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl⟩
            | .owedAck .. => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩
            | .restart .. => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl⟩
      -- A marked row is ticked only at its user timeout, which closes it before this step.
      have unmarked : (self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        obtain ⟨⟨notReached, _⟩, outcome⟩ := hcl_f rfl
        have clear := runs.resolve_right notReached
        rcases outcome with ⟨_, rfl⟩ | ⟨_, _, same, rearmed⟩
        · exact clear
        · subst same
          rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact clear
      have idleBuffer : self1.send_buffer = row.send_buffer := by
        obtain ⟨_, outcome⟩ := hcl_f rfl
        rcases outcome with ⟨_, rfl⟩ | ⟨_, _, same, rearmed⟩
        · rfl
        · subst same
          rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
      have ordered := (hwf_now.burst.ft hft).2.2.2.1
      have hs2_struct :
          (self2.incarnation.timers = conn.Timers.NONE ∧ (self2.incarnation.state = .Closed ∨ (self2.incarnation.state = .Listen ∧ self2.reset = row.reset))) ∨
          (self2.incarnation.state = .TimeWait ∧ self2.reset = row.reset ∧
           1000 ≤ self2.incarnation.rtt.rto.val ∧
           self2.send_buffer.len = 0#usize ∧
           self2.incarnation.timers.retransmit = seq.FAR ∧ self2.incarnation.timers.ack = seq.FAR ∧
           self2.incarnation.timers.persist = seq.FAR ∧ self2.incarnation.timers.idle = seq.FAR ∧
           (now.val < seq.FAR.val → now.val < self2.incarnation.timers.time_wait.val) ∧
           self2.incarnation.agreed = row.incarnation.agreed) ∨
          (self2.incarnation.state = row.incarnation.state ∧ self2.owes = true ∧ self2.reset = row.reset ∧
           self2.now = i_now ∧ self2.incarnation.agreed = row.incarnation.agreed ∧ self2.send_buffer = row.send_buffer ∧
           (self2.incarnation.send.fin = row.incarnation.send.fin ∧
             self2.incarnation.send.una = row.incarnation.send.una ∧
             (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived →
               row.incarnation.send.una.val ≤ self2.incarnation.send.next.val)) ∧
           1000 ≤ self2.incarnation.rtt.rto.val ∧
           self2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
           (now.val < seq.FAR.val → now.val < self1.incarnation.timers.idle.val →
             now.val < self2.incarnation.timers.idle.val) ∧
           (now.val < seq.FAR.val → now.val < self2.incarnation.timers.retransmit.val)) := by
        match hret_run with
        | .not_due (retrans_not_due := hb2) =>
          right; right
          exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
            hidle_basic.2.2.2.2.2.2.2.1, idleBuffer, sender_kept hidle_basic.2.2.2.2.1 ordered,
            by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
            hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
            fun hlt => (hnot_reached self1.incarnation.timers.retransmit hb2).2 hlt⟩
        | .ecn_hold_none (dataEnd := reduced) (refresh_ok := hready) .. =>
          let released := TcpEffect.tickEcnReleased self1 seq.FAR reduced
          obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM released
          obtain rfl := ok_inj (hready.symm.trans refreshed)
          right; right
          exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
            hidle_basic.2.2.2.2.2.2.2.1, idleBuffer, sender_kept hidle_basic.2.2.2.2.1 ordered,
            by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
            hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
            fun hlt => hlt⟩
        | .ecn_hold_deferred_wait (rto := rto) (retry_not_due := hdue) (refresh_ok := hready) .. =>
          let released := TcpEffect.tickEcnReleased self1
            (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
            self1.incarnation.ecn.reduced_until
          obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM released
          obtain rfl := ok_inj (hready.symm.trans refreshed)
          right; right
          exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
            hidle_basic.2.2.2.2.2.2.2.1, idleBuffer, sender_kept hidle_basic.2.2.2.2.1 ordered,
            by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
            hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
            fun hlt => (hnot_reached _ hdue).2 hlt⟩
        | .ecn_hold_deferred_due (rto := rto) (dataEnd := reduced) (refresh_ok := hready) (timeout_ok := hself2) .. =>
                let released := TcpEffect.tickEcnReleased self1
                  (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto) reduced
                obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM released
                obtain rfl := ok_inj (hready.symm.trans refreshed)
                set ready : conn.Conn B E := { released with incarnation.cold_mask := mask } with readyDef
                have idleCong1 : self1.incarnation.congestion = row.incarnation.congestion := by
                  obtain ⟨_, outcome⟩ := hcl_f rfl
                  rcases outcome with ⟨_, rfl⟩ | ⟨_, _, same, rearmed⟩
                  · rfl
                  · subst same
                    rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
                have hidle_basic : ready.incarnation.state = row.incarnation.state ∧ ready.now = i_now ∧
                    ready.owes = true ∧ ready.reset = row.reset ∧
                    ready.incarnation.send = row.incarnation.send ∧
                    ready.incarnation.rtt = row.incarnation.rtt ∧
                    ready.incarnation.rtt_config = row.incarnation.rtt_config ∧
                    ready.incarnation.agreed = row.incarnation.agreed ∧ True ∧
                    (ready.incarnation.timers.ack = seq.FAR ∨
                      ready.incarnation.timers.ack = row.incarnation.timers.ack) ∧
                    ready.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
                    ready.incarnation.timers.persist = row.incarnation.timers.persist ∧
                    ready.reopen = row.reopen :=
                  ⟨hidle_basic.1, hidle_basic.2.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1,
                    hidle_basic.2.2.2.2.1, hidle_basic.2.2.2.2.2.1, hidle_basic.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.1, trivial, hidle_basic.2.2.2.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.1, hidle_basic.2.2.2.2.2.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2⟩
                have idleBuffer : ready.send_buffer = row.send_buffer := idleBuffer
                have unmarked : (ready.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 :=
                  (TcpLayerTopTimersBurstRows.refresh_cold_mask_spec iR iM eR eM _ _ refreshed).2.trans unmarked
                obtain ⟨_, _, _, _, _, una, _, valid, bounded, floor, _, _, _, _, _⟩ := hwf_now.burst.ft hft
                obtain ⟨span, mss, cfg, cap⟩ := hwf_now.native_limits hft
                have idleCong : ready.incarnation.congestion = row.incarnation.congestion := idleCong1
                have sameSend : ready.send = row.send := hidle_basic.2.2.2.2.1
                have sameCongestion : ready.congestion = row.congestion := idleCong
                have sameConfig : ready.rtt_config = row.rtt_config := hidle_basic.2.2.2.2.2.2.1
                have sameRtt : ready.rtt = row.rtt := hidle_basic.2.2.2.2.2.1
                obtain ⟨after, actual, closing, waiting⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                  iR iM eR eM ready now
                  (by rw [sameSend]; exact una)
                  (by rw [sameSend]; exact span)
                  (by rw [sameCongestion]; exact mss)
                  (by rw [sameConfig]; exact cfg)
                  (by rw [sameConfig]; exact valid)
                  (by rw [sameRtt]; exact bounded)
                  (by rw [sameRtt]; exact floor)
                  (by rw [sameRtt]; exact cap)
                have native := ok_inj (hself2.symm.trans actual)
                subst self2
                let syn := decide (ready.send.una = ready.send.iss)
                let zwp := !syn && (ready.send.window == 0#u64)
                let since := if zwp then ready.retrans.probe_since else ready.retrans.retry_since
                let marked : conn.Conn B E :=
                  if since.val < seq.FAR.val ∧
                      conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount ready).val ∧
                      ¬ (ready.send.una ≠ ready.send.iss ∧ ready.send.window = 0#u64 ∧
                        ready.incarnation.probe_answered = conn.Answered.Yes) then
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
                      incarnation.cold_mask := if ready.incarnation.retrans.r1_advised then
                          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).incarnation.cold_mask
                        else (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).incarnation.cold_mask ||| conn.COLD_RX
                      incarnation.retrans := { ready.incarnation.retrans with
                        retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount ready
                        r1_advised := true
                        negative_advice_owed := true }
                      reports := match ready.incarnation.retrans.r1_advised, ready.settings.reports with
                        | false, .On => { ready.reports with r1 := true, pending := true }
                        | _, _ => ready.reports }
                  else
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
                      incarnation.retrans := { ready.incarnation.retrans with
                        retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount ready } }
                have markedFrame :
                    marked.incarnation.state = ready.incarnation.state ∧ marked.reset = ready.reset ∧
                    marked.reopen = ready.reopen ∧ marked.now = ready.now ∧ marked.owes = ready.owes ∧
                    marked.incarnation.agreed = ready.incarnation.agreed ∧
                    marked.send_buffer = ready.send_buffer ∧
                    marked.incarnation.timers = ready.incarnation.timers := by
                  unfold marked
                  split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
                obtain ⟨markedState, markedReset, markedReopen, markedNow, markedOwes, markedAgreed,
                  markedBuffer, markedTimers⟩ := markedFrame
                have markedSend : marked.incarnation.send = row.incarnation.send := by
                  refine Eq.trans ?_ (hidle_basic.2.2.2.2.1 : ready.incarnation.send = row.incarnation.send)
                  unfold marked
                  split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
                by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit ready now
                · obtain ⟨listen, close⟩ := closing hit
                  by_cases passive : ready.incarnation.state = .SynReceived ∧
                      TcpLayerReturnsToListen.returnsToListen ready = true
                  · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM marked
                    have found := listen passive
                    change arrive.Conn.passive_back_to_listen iR iM eR eM marked = ok after at found
                    have same := ok_inj (found.symm.trans listenRun)
                    subst after
                    subst result
                    exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                  · obtain ⟨_, _, shape⟩ := close passive
                    rw [shape]
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
                · have backoff := waiting hit
                  have later (deadline : U64) (rtt : fictionet_core.rtt.Tcp)
                      (deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val)
                      (rttFloor : 1000 ≤ rtt.rto.val) :
                      now.val < seq.FAR.val → now.val < deadline.val := by
                    rw [deadlineValue]
                    intro nonFar
                    exact lt_min (by omega) nonFar
                  have state := markedState.trans hidle_basic.1
                  have work := markedOwes.trans hidle_basic.2.2.1
                  have reset := markedReset.trans hidle_basic.2.2.2.1
                  have clock := markedNow.trans hidle_basic.2.1
                  have agreed := markedAgreed.trans hidle_basic.2.2.2.2.2.2.2.1
                  have buffer := markedBuffer.trans idleBuffer
                  have idleDeadline : marked.incarnation.timers.idle = ready.incarnation.timers.idle :=
                    congrArg (fun x : conn.Timers => x.idle) markedTimers
                  have tw := (congrArg conn.Timers.time_wait markedTimers).trans
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.1
                  rcases backoff with ⟨waiting, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                    ⟨hout_s, _, _, rtt, _, _, _, _, _, _, _, deadline, coldKept, _, _, _, rttFloor, _, _, rewound, deadlineValue,
                      _, _, _, _, shape, _⟩
                  · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ackOwed, ackAt, ka, ut, idle, wake, hko, -, arm, shape⟩
                    · rw [shape]
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, sender_kept markedSend ordered, rttFloor, tw,
                        fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
                    · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                      have hnlt_w : ¬ ready.incarnation.send.una.val < ready.incarnation.send.max.val := by
                        have h := congrArg UScalar.val waiting
                        change ready.incarnation.send.max.val = ready.incarnation.send.una.val at h
                        omega
                      have cached0 : self1.timers.idle.val ≤ min (kaDeadline self1) (utDeadline self1) :=
                        TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                          { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                          idleOk hwf_now.burst.idle_exact hid_sp
                      have cached : ready.timers.idle.val ≤ min (kaDeadline ready) (utDeadline ready) := by
                        have hnlt_s : ¬ self1.incarnation.send.una.val < self1.incarnation.send.max.val := hnlt_w
                        have hut_rs : utDeadline ready = utDeadline self1 := by
                          unfold utDeadline
                          simp only [readyDef, released, TcpEffect.tickEcnReleased, hnlt_s, ↓reduceIte]
                        rw [hut_rs]
                        exact cached0
                      have markedWait : marked.incarnation.send.max = marked.incarnation.send.una := by
                        unfold marked
                        split <;> exact waiting
                      have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                        have hut_eq : utDeadline marked = utDeadline ready := by
                          unfold marked utDeadline
                          split <;> simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit,
                            TcpLayerRetransmitTimeout.retransmitCancelled, hnlt_w, ↓reduceIte]
                        have hka_eq : kaDeadline marked = kaDeadline ready := by
                          unfold marked kaDeadline
                          split <;> rfl
                        rw [hka_eq, hut_eq]
                        change marked.incarnation.timers.idle.val ≤ _
                        rw [idleDeadline]
                        exact cached
                      have markedSender : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
                        intro _
                        unfold marked
                        split <;> (change ready.send.iss.val ≤ ready.send.una.val; rw [sameSend]; exact hiss)
                      have markedCap : marked.rtt.rto.val ≤ 60000 := by
                        unfold marked
                        split <;> (change ready.rtt.rto.val ≤ 60000; rw [sameRtt]; exact cap)
                      have doubledGrowth : marked.rtt.rto.val ≤ 2 * marked.rtt.rto.val := by
                        rw [Nat.two_mul]
                        exact Nat.le_add_right _ _
                      have grows : marked.rtt.rto.val ≤ rtt.rto.val :=
                        (le_min markedCap doubledGrowth).trans_eq doubled.symm
                      have idleLater := TcpLayerTopTimersBurstHost.waiting_idle_rearm_owed iR iM eR eM
                        { marked with
                            incarnation.congestion.recover := marked.incarnation.send.una,
                            incarnation.send_cold.sack_dups := 0#u8,
                            incarnation.ecn.reduced_until :=
                              TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
                            incarnation.ack_owed := ackOwed,
                            incarnation.timers.ack := ackAt }
                        after rtt deadline now ko markedSender markedCached grows (Or.inl markedWait) hko arm
                      have dueLater : now.val < seq.FAR.val → now.val < ready.timers.idle.val →
                          now.val < after.timers.idle.val := by
                        rw [← idleDeadline]
                        exact idleLater
                      rw [shape] at dueLater ⊢
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, sender_kept markedSend ordered, rttFloor, tw,
                        dueLater, later deadline rtt deadlineValue rttFloor⟩)
                  · rw [shape]
                    have hho_cases : ∀ r : conn.Conn B E,
                        ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = true ∧
                          TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r) ∨
                        ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = false ∧
                          TcpLayerTopTimersTickRto.halfOpenArmed r = r) := fun r => by
                      unfold TcpLayerTopTimersTickRto.halfOpenArmed
                      cases h : (TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) <;> simp [h]
                    rcases hho_cases _ with ⟨hho_arm, hho_eq⟩ | ⟨_, hho_eq⟩
                    · rw [hho_eq]
                      have hho_m := ((Bool.and_eq_true _ _).mp hho_arm).1
                      have hst_sr := ((TcpEffect.halfOpenPassive_iff _).mp hho_m).1
                      have idle_gt_now : ∀ (r : conn.Conn B E), TcpEffect.halfOpenPassive r = true →
                          r.incarnation.timers.retransmit = deadline →
                          TcpEffect.resendLeft r = false →
                          r.incarnation.send.una.val < r.incarnation.send.max.val →
                          now.val < seq.FAR.val → now.val < (TcpEffect.idleAt r).val := by
                        intro r hho_r hret_r hleft hlt_r hnf
                        have hsr := ((TcpEffect.halfOpenPassive_iff r).mp hho_r).1
                        have hka_far : TcpEffect.keepAliveAt r = seq.FAR := by
                          simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hsr]
                          split <;> simp
                        unfold TcpEffect.idleAt; rw [hka_far, TcpEffect.lesser_val]
                        have hle_ut := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r)
                        have hge_dl : deadline.val ≤ (TcpEffect.userTimeoutAt r).val := by
                          have hgt_r : r.incarnation.send.max > r.incarnation.send.una := hlt_r
                          unfold TcpEffect.userTimeoutAt
                          simp only [TcpEffect.inactive, hsr, Bool.false_eq_true, ↓reduceIte, hgt_r, hho_r]
                          split_ifs
                          · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                          · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                          · unfold TcpEffect.halfOpenUserTimeoutAt
                            simp only [hleft, Bool.false_eq_true, ↓reduceIte]
                            split_ifs
                            · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                            · rw [TcpEffect.greater_val, hret_r]; exact le_max_right _ _
                        have hlt_dl := later deadline rtt deadlineValue rttFloor hnf
                        omega
                      have back : UScalar.val _ ≤ marked.incarnation.send.una.val :=
                        (Nat.le_of_eq (congrArg UScalar.val rewound)).trans (by
                          rw [markedSend, ← (hidle_basic.2.2.2.2.1 : ready.incarnation.send = row.incarnation.send)]
                          split
                          · rename_i atIss; exact le_of_eq (congrArg UScalar.val (of_decide_eq_true atIss).symm)
                          · exact le_refl _)
                      have hlt_m : marked.incarnation.send.una.val < marked.incarnation.send.max.val := by
                        rw [markedSend]
                        exact Nat.lt_of_le_of_ne una (fun he => by
                          apply hout_s
                          rw [sameSend]; exact UScalar.eq_of_val_eq he.symm)
                      unfold TcpEffect.armed
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer,
                        sender_rewound markedSend (by rw [← (hidle_basic.2.2.2.2.1 : ready.incarnation.send = row.incarnation.send)]; exact rewound), rttFloor, tw,
                        fun hnf _ => idle_gt_now _ hho_m rfl
                          (TcpEffect.resendLeft_false back (coldKept.trans (by split; rfl; exact unmarked))) hlt_m hnf,
                        later deadline rtt deadlineValue rttFloor⟩)
                    · rw [hho_eq]
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer,
                        sender_rewound markedSend (by rw [← (hidle_basic.2.2.2.2.1 : ready.incarnation.send = row.incarnation.send)]; exact rewound), rttFloor, tw,
                        fun _ h => by
                            change now.val < marked.timers.idle.val
                            rw [idleDeadline]; exact h,
                          later deadline rtt deadlineValue rttFloor⟩)
        | .timeout (timeout_ok := hself2) .. =>
              obtain ⟨_, _, _, _, _, una, _, valid, bounded, floor, _, _, _, _, _⟩ := hwf_now.burst.ft hft
              obtain ⟨span, mss, cfg, cap⟩ := hwf_now.native_limits hft
              have idleCong : self1.incarnation.congestion = row.incarnation.congestion := by
                obtain ⟨_, outcome⟩ := hcl_f rfl
                rcases outcome with ⟨_, rfl⟩ | ⟨_, _, same, rearmed⟩
                · rfl
                · subst same
                  rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
              have sameSend : self1.send = row.send := hidle_basic.2.2.2.2.1
              have sameCongestion : self1.congestion = row.congestion := idleCong
              have sameConfig : self1.rtt_config = row.rtt_config := hidle_basic.2.2.2.2.2.2.1
              have sameRtt : self1.rtt = row.rtt := hidle_basic.2.2.2.2.2.1
              obtain ⟨after, actual, closing, waiting⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                iR iM eR eM self1 now
                (by rw [sameSend]; exact una)
                (by rw [sameSend]; exact span)
                (by rw [sameCongestion]; exact mss)
                (by rw [sameConfig]; exact cfg)
                (by rw [sameConfig]; exact valid)
                (by rw [sameRtt]; exact bounded)
                (by rw [sameRtt]; exact floor)
                (by rw [sameRtt]; exact cap)
              have native := ok_inj (hself2.symm.trans actual)
              subst self2
              let syn := decide (self1.send.una = self1.send.iss)
              let zwp := !syn && (self1.send.window == 0#u64)
              let since := if zwp then self1.retrans.probe_since else self1.retrans.retry_since
              let marked : conn.Conn B E :=
                if since.val < seq.FAR.val ∧
                    conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount self1).val ∧
                    ¬ (self1.send.una ≠ self1.send.iss ∧ self1.send.window = 0#u64 ∧
                      self1.incarnation.probe_answered = conn.Answered.Yes) then
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled self1) with
                    incarnation.cold_mask := if self1.incarnation.retrans.r1_advised then
                        (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled self1)).incarnation.cold_mask
                      else (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled self1)).incarnation.cold_mask ||| conn.COLD_RX
                    incarnation.retrans := { self1.incarnation.retrans with
                      retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount self1
                      r1_advised := true
                      negative_advice_owed := true }
                    reports := match self1.incarnation.retrans.r1_advised, self1.settings.reports with
                      | false, .On => { self1.reports with r1 := true, pending := true }
                      | _, _ => self1.reports }
                else
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled self1) with
                    incarnation.retrans := { self1.incarnation.retrans with
                      retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount self1 } }
              have markedFrame :
                  marked.incarnation.state = self1.incarnation.state ∧ marked.reset = self1.reset ∧
                  marked.reopen = self1.reopen ∧ marked.now = self1.now ∧ marked.owes = self1.owes ∧
                  marked.incarnation.agreed = self1.incarnation.agreed ∧
                  marked.send_buffer = self1.send_buffer ∧
                  marked.incarnation.timers = self1.incarnation.timers := by
                unfold marked
                split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
              obtain ⟨markedState, markedReset, markedReopen, markedNow, markedOwes, markedAgreed,
                markedBuffer, markedTimers⟩ := markedFrame
              have markedSend : marked.incarnation.send = row.incarnation.send := by
                refine Eq.trans ?_ (hidle_basic.2.2.2.2.1 : self1.incarnation.send = row.incarnation.send)
                unfold marked
                split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
              by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit self1 now
              · obtain ⟨listen, close⟩ := closing hit
                by_cases passive : self1.incarnation.state = .SynReceived ∧
                    TcpLayerReturnsToListen.returnsToListen self1 = true
                · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                    TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM marked
                  have found := listen passive
                  change arrive.Conn.passive_back_to_listen iR iM eR eM marked = ok after at found
                  have same := ok_inj (found.symm.trans listenRun)
                  subst after
                  subst result
                  exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                · obtain ⟨_, _, shape⟩ := close passive
                  rw [shape]
                  exact Or.inl ⟨rfl, Or.inl rfl⟩
              · have backoff := waiting hit
                have later (deadline : U64) (rtt : fictionet_core.rtt.Tcp)
                    (deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val)
                    (rttFloor : 1000 ≤ rtt.rto.val) :
                    now.val < seq.FAR.val → now.val < deadline.val := by
                  rw [deadlineValue]
                  intro nonFar
                  exact lt_min (by omega) nonFar
                have state := markedState.trans hidle_basic.1
                have work := markedOwes.trans hidle_basic.2.2.1
                have reset := markedReset.trans hidle_basic.2.2.2.1
                have clock := markedNow.trans hidle_basic.2.1
                have agreed := markedAgreed.trans hidle_basic.2.2.2.2.2.2.2.1
                have buffer := markedBuffer.trans idleBuffer
                have idleDeadline : marked.incarnation.timers.idle = self1.incarnation.timers.idle :=
                  congrArg (fun x : conn.Timers => x.idle) markedTimers
                have tw := (congrArg conn.Timers.time_wait markedTimers).trans
                  hidle_basic.2.2.2.2.2.2.2.2.2.2.1
                rcases backoff with ⟨waiting, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                  ⟨hout_s, _, _, rtt, _, _, _, _, _, _, _, deadline, coldKept, _, _, _, rttFloor, _, _, rewound, deadlineValue,
                    _, _, _, _, shape, _⟩
                · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ackOwed, ackAt, ka, ut, idle, wake, hko, -, arm, shape⟩
                  · rw [shape]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, sender_kept markedSend ordered, rttFloor, tw,
                      fun _ h => by
                        change now.val < marked.timers.idle.val
                        rw [idleDeadline]; exact h,
                      later deadline rtt deadlineValue rttFloor⟩)
                  · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                    have hnlt_w : ¬ self1.incarnation.send.una.val < self1.incarnation.send.max.val := by
                      have h := congrArg UScalar.val waiting
                      change self1.incarnation.send.max.val = self1.incarnation.send.una.val at h
                      omega
                    have cached : self1.timers.idle.val ≤ min (kaDeadline self1) (utDeadline self1) :=
                      TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                        { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                        idleOk hwf_now.burst.idle_exact hid_sp
                    have markedWait : marked.incarnation.send.max = marked.incarnation.send.una := by
                      unfold marked
                      split <;> exact waiting
                    have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                      have hut_eq : utDeadline marked = utDeadline self1 := by
                        unfold marked utDeadline
                        split <;> simp only [TcpLayerTopTimersTickRto.clearLimitedTransmit,
                          TcpLayerRetransmitTimeout.retransmitCancelled, hnlt_w, ↓reduceIte]
                      have hka_eq : kaDeadline marked = kaDeadline self1 := by
                        unfold marked kaDeadline
                        split <;> rfl
                      rw [hka_eq, hut_eq]
                      change marked.incarnation.timers.idle.val ≤ _
                      rw [idleDeadline]
                      exact cached
                    have markedSender : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
                      intro _
                      unfold marked
                      split <;> (change self1.send.iss.val ≤ self1.send.una.val; rw [sameSend]; exact hiss)
                    have markedCap : marked.rtt.rto.val ≤ 60000 := by
                      unfold marked
                      split <;> (change self1.rtt.rto.val ≤ 60000; rw [sameRtt]; exact cap)
                    have doubledGrowth : marked.rtt.rto.val ≤ 2 * marked.rtt.rto.val := by
                      rw [Nat.two_mul]
                      exact Nat.le_add_right _ _
                    have grows : marked.rtt.rto.val ≤ rtt.rto.val :=
                      (le_min markedCap doubledGrowth).trans_eq doubled.symm
                    have idleLater := TcpLayerTopTimersBurstHost.waiting_idle_rearm_owed iR iM eR eM
                      { marked with
                          incarnation.congestion.recover := marked.incarnation.send.una,
                          incarnation.send_cold.sack_dups := 0#u8,
                          incarnation.ecn.reduced_until :=
                            TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
                          incarnation.ack_owed := ackOwed,
                          incarnation.timers.ack := ackAt }
                      after rtt deadline now ko markedSender markedCached grows (Or.inl markedWait) hko arm
                    have dueLater : now.val < seq.FAR.val → now.val < self1.timers.idle.val →
                        now.val < after.timers.idle.val := by
                      rw [← idleDeadline]
                      exact idleLater
                    rw [shape] at dueLater ⊢
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, sender_kept markedSend ordered, rttFloor, tw,
                      dueLater, later deadline rtt deadlineValue rttFloor⟩)
                · rw [shape]
                  have hho_cases : ∀ r : conn.Conn B E,
                      ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = true ∧
                        TcpLayerTopTimersTickRto.halfOpenArmed r = TcpEffect.armed r) ∨
                      ((TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) = false ∧
                        TcpLayerTopTimersTickRto.halfOpenArmed r = r) := fun r => by
                    unfold TcpLayerTopTimersTickRto.halfOpenArmed
                    cases h : (TcpEffect.halfOpenPassive r && TcpLayerIdleOn.idleOn r) <;> simp [h]
                  rcases hho_cases _ with ⟨hho_arm, hho_eq⟩ | ⟨_, hho_eq⟩
                  · rw [hho_eq]
                    have hho_m := ((Bool.and_eq_true _ _).mp hho_arm).1
                    have hst_sr := ((TcpEffect.halfOpenPassive_iff _).mp hho_m).1
                    have idle_gt_now : ∀ (r : conn.Conn B E), TcpEffect.halfOpenPassive r = true →
                        r.incarnation.timers.retransmit = deadline →
                        TcpEffect.resendLeft r = false →
                        r.incarnation.send.una.val < r.incarnation.send.max.val →
                        now.val < seq.FAR.val → now.val < (TcpEffect.idleAt r).val := by
                      intro r hho_r hret_r hleft hlt_r hnf
                      have hsr := ((TcpEffect.halfOpenPassive_iff r).mp hho_r).1
                      have hka_far : TcpEffect.keepAliveAt r = seq.FAR := by
                        simp only [TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.eligibleFlag, hsr]
                        split <;> simp
                      unfold TcpEffect.idleAt; rw [hka_far, TcpEffect.lesser_val]
                      have hle_ut := TcpLayerTopTimersTickRow.u64_val_le_far (TcpEffect.userTimeoutAt r)
                      have hge_dl : deadline.val ≤ (TcpEffect.userTimeoutAt r).val := by
                        have hgt_r : r.incarnation.send.max > r.incarnation.send.una := hlt_r
                        unfold TcpEffect.userTimeoutAt
                        simp only [TcpEffect.inactive, hsr, Bool.false_eq_true, ↓reduceIte, hgt_r, hho_r]
                        split_ifs
                        · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                        · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                        · unfold TcpEffect.halfOpenUserTimeoutAt
                          simp only [hleft, Bool.false_eq_true, ↓reduceIte]
                          split_ifs
                          · exact TcpLayerTopTimersTickRow.u64_val_le_far _
                          · rw [TcpEffect.greater_val, hret_r]; exact le_max_right _ _
                      have hlt_dl := later deadline rtt deadlineValue rttFloor hnf
                      omega
                    have back : UScalar.val _ ≤ marked.incarnation.send.una.val :=
                      (Nat.le_of_eq (congrArg UScalar.val rewound)).trans (by
                        rw [markedSend, ← (hidle_basic.2.2.2.2.1 : self1.incarnation.send = row.incarnation.send)]
                        split
                        · rename_i atIss; exact le_of_eq (congrArg UScalar.val (of_decide_eq_true atIss).symm)
                        · exact le_refl _)
                    have hlt_m : marked.incarnation.send.una.val < marked.incarnation.send.max.val := by
                      rw [markedSend]
                      exact Nat.lt_of_le_of_ne una (fun he => by
                        apply hout_s
                        rw [sameSend]; exact UScalar.eq_of_val_eq he.symm)
                    unfold TcpEffect.armed
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer,
                      sender_rewound markedSend (by rw [← (hidle_basic.2.2.2.2.1 : self1.incarnation.send = row.incarnation.send)]; exact rewound), rttFloor, tw,
                      fun hnf _ => idle_gt_now _ hho_m rfl
                        (TcpEffect.resendLeft_false back (coldKept.trans (by split; rfl; exact unmarked))) hlt_m hnf,
                      later deadline rtt deadlineValue rttFloor⟩)
                  · rw [hho_eq]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer,
                      sender_rewound markedSend (by rw [← (hidle_basic.2.2.2.2.1 : self1.incarnation.send = row.incarnation.send)]; exact rewound), rttFloor, tw,
                      fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
      dsimp only [TcpEffect.tickTailRow]
      refine ⟨by rw [ht_eq]; exact hack_gt, fun hnow_lt => ?_, ?_, ?_, ?_, by rw [ht_wake, ht_eq]⟩
      · rcases hs2_struct with ⟨hnone2, _⟩ | ⟨_, _, _, _, hret_f, hack_f, hpers_f, hid_f, htw_gt, _⟩ |
            ⟨hst2, how2, hrst2, _, _, hbuf2, hsend2, _, htw2_eq, hid2_eq, hret_gt⟩
        · have hi1_far : i1 = seq.FAR := by
            cases b3 with
            | true => rfl
            | false => dsimp [i1, TcpEffect.tickAckTimer]; rw [hnone2]; rewrite [conn.Timers.NONE_eq]; rfl
          have hi3_far : i3 = seq.FAR := by
            dsimp [i3]; unfold TcpEffect.tickPersistTimer
            split
            · rfl
            · rw [hnone2]; rewrite [conn.Timers.NONE_eq]; rfl
          change TcpEffect.tickAckTimer self2 b3 = seq.FAR at hi1_far
          change TcpEffect.tickPersistTimer self2 b5 i2 = seq.FAR at hi3_far
          rw [ht_eq, hi1_far, hi3_far, hnone2]; rewrite [conn.Timers.NONE_eq]
          exact ⟨hnow_lt, hnow_lt, hnow_lt, hnow_lt, Or.inl hnow_lt⟩
        · have hi1_far : i1 = seq.FAR := by
            cases b3 with
            | true => rfl
            | false => dsimp [i1, TcpEffect.tickAckTimer]; exact hack_f
          have hi3_far : i3 = seq.FAR := by
            dsimp [i3]; unfold TcpEffect.tickPersistTimer
            split
            · rfl
            · exact hpers_f
          change TcpEffect.tickAckTimer self2 b3 = seq.FAR at hi1_far
          change TcpEffect.tickPersistTimer self2 b5 i2 = seq.FAR at hi3_far
          rw [ht_eq, hi1_far, hi3_far, hret_f, hid_f]
          exact ⟨hnow_lt, hnow_lt, htw_gt hnow_lt, hnow_lt, Or.inl hnow_lt⟩
        · have hidle_p := idle_due_false_gt iR iM eR eM now { row with owes := true, now := i_now } self1
            hnow_lt (hwf_now.burst.ka_ms_ok hft) (fun hi => (hwf_now.burst.idle_off_iff.1 hi).1) hrto
            (fun _ => hiss) hwf_now.idle_exact (by rw [hid_sp])
          have htw_gt : now.val < row.incarnation.timers.time_wait.val := by
            by_cases htw_st : row.incarnation.state = .TimeWait
            · rewrite [conn.Conn.time_wait_due_eq] at htw_due
              rw [htw_st] at htw_due; simp only [bind_ok, ↓reduceIte] at htw_due
              obtain ⟨b1_tw, hb1_tw, htw_due⟩ := bind_ok_inv htw_due
              cases b1_tw with
              | true => simp only [↓reduceIte] at htw_due; cases ok_inj htw_due
              | false => exact (hnot_reached row.incarnation.timers.time_wait hb1_tw).2 hnow_lt
            · by_cases hfin : row.incarnation.state = .FinWait2 ∧ row.orphaned = true
              · by_contra hold
                have finite : row.timers.time_wait.val < seq.FAR.val :=
                  (Nat.le_of_not_gt hold).trans_lt hnow_lt
                have due := TcpEffect.isFinWait2Due_iff.mpr
                  ⟨hfin.2, hfin.1, Or.inl ⟨Nat.le_of_not_gt hold, finite⟩⟩
                exact Bool.noConfusion (notFinWait2.symm.trans due)
              · have inactive : ClosingTimerInactive row := by
                  refine ⟨htw_st, ?_⟩
                  by_cases state : row.state = .FinWait2
                  · exact Or.inr (Bool.eq_false_iff.mpr (fun owner => hfin ⟨state, owner⟩))
                  · exact Or.inl state
                rw [(hwf_now.tw_only inactive).1]
                exact hnow_lt
          have hi1_gt : now.val < i1.val := by
            by_cases hfar : i1 = seq.FAR
            · rw [hfar]; exact hnow_lt
            · exact hack_gt hfar
          refine ⟨by rw [ht_eq]; exact hret_gt hnow_lt, by rw [ht_eq]; exact hi1_gt,
            by rw [ht_eq, htw2_eq]; exact htw_gt, by rw [ht_eq]; exact hid2_eq hnow_lt hidle_p.1, ?_⟩
          by_cases hi3_gt : now.val < i3.val
          · left; rw [ht_eq]; exact hi3_gt
          · right
            have hb5_t : b5 = true := by
              cases b5 with
              | true => rfl
              | false =>
                have hi3_eq : i3 = self2.incarnation.timers.persist := by
                  dsimp [i3]; unfold TcpEffect.tickPersistTimer; simp
                rw [hi3_eq] at hi3_gt
                exact absurd ((hnot_reached self2.incarnation.timers.persist hb5).2 hnow_lt) hi3_gt
            have hcond_f : (((!TcpEffect.waitsWith self2 i2 || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)) = false := by
              cases hc : ((!TcpEffect.waitsWith self2 i2 || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6) with
              | false => rfl
              | true =>
                have hi3_eq : i3 = seq.FAR := by
                  dsimp [i3]; unfold TcpEffect.tickPersistTimer
                  dsimp only [b6] at hc
                  simp only [hb5_t, Bool.true_and, hc, ↓reduceIte]
                rw [hi3_eq] at hi3_gt
                exact absurd hnow_lt hi3_gt
            have hi2_waits : TcpEffect.waitsWith self2 i2 = true := by
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond_f
              exact hcond_f.1.1
            have hb6_f : b6 = false := by
              simp only [Bool.or_eq_false_iff] at hcond_f; exact hcond_f.2
            have hne_tw : row.incarnation.state ≠ .TimeWait := by
              intro htw
              obtain ⟨hbz, at_, finSent, acked⟩ := hwf_now.tw_sent htw
              have ordered2 := hsend2.2.2 ⟨by change row.incarnation.state ≠ _; rw [htw]; nofun,
                by change row.incarnation.state ≠ _; rw [htw]; nofun⟩
              rewrite [conn.Conn.unsent_eq] at hi2
              have hv := TcpEffect.unsent_val (TcpEffect.tickAcked self2 b3)
              rw [ok_inj hi2] at hv
              change i2.val = self2.send_buffer.len.val - _ at hv
              rw [hbuf2, hbz, show (0#usize : Usize).val = 0 from rfl] at hv
              have none : TcpEffect.waitsWith self2 i2 = false :=
                TcpEffect.waitsWith_eq_false.mpr ⟨UScalar.eq_of_val_eq (by show i2.val = 0; omega),
                  TcpLayerTopTimersWaits.finUnsent_acked (hsend2.1.trans finSent)
                    (by rw [hsend2.2.1]; exact acked) (by rw [hsend2.2.1]; exact ordered2)⟩
              rw [none] at hi2_waits; cases hi2_waits
            have hopen_st : s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2 ∨
                s = .CloseWait ∨ s = .Closing ∨ s = .LastAck := by
              rw [hs_b6.1, hst2]
              rw [hs_b6.2, hst2] at hb6_f
              cases hst : row.incarnation.state <;> simp [HasFourTuple, hst] at hft hb6_f hne_tw ⊢
            have hreset_none : self2.reset = conn.Reset.None := by
              rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
            exact ⟨how2, hreset_none, hopen_st, i2, hi2, hi2_waits⟩
      · intro hft'
        rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨_, _, hrto2, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hrto2, _, _, _⟩
        · rw [hcl2] at hft'; simp [HasFourTuple] at hft'
        · rw [hli2] at hft'; simp [HasFourTuple] at hft'
        · exact hrto2
        · exact hrto2
      · intro hft'
        rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, hagtw⟩ | ⟨_, _, _, _, hag2, _, _, _, _, _⟩
        · rw [hcl2] at hft'; simp [HasFourTuple] at hft'
        · rw [hli2] at hft'; simp [HasFourTuple] at hft'
        · rw [hagtw]; exact hwf_now.send_mss_le hft
        · rw [hag2]; exact hwf_now.send_mss_le hft
      · intro hne
        rcases hs2_struct with ⟨_, hcl2 | ⟨_, hrst2⟩⟩ | ⟨_, hrst2, _, _, _, _, _, _, _⟩ | ⟨_, _, hrst2, _, _, _, _, _, _, _⟩
        · exact absurd (hs_b6.1.trans hcl2) hne
        · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
        · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
        · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)

end TcpLayerTopTimersQuiet
