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

open Classical in
/-- After `output.Conn.tick row now = ok row1`:
- `timers.ack` is always strictly `> now` unless `timers.ack = seq.FAR` (even at `now = seq.FAR`),
- when `now < seq.FAR`, all four non-persist timers (`retransmit`, `ack`, `time_wait`, `idle`) are
  strictly `> now`, AND either `now < timers.persist` or `row1` is an open-state row with
  `owes = true`, `reset = None`, and `unsent > 0`,
- plus `1000 ≤ row1.incarnation.rtt.rto.val` (when `HasFourTuple`), `send_mss ≤ 1460` (when `HasFourTuple ∧ ≠ SynSent, TimeWait`),
  and `live_no_reset`. -/
theorem tick_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row1 : conn.Conn B E)
    (hwf : QuietRowWf lwE clk row) (hclk : clk.val ≤ now.val)
    (htick : output.Conn.tick iR iM eR eM row now = ok row1) :
    (row1.incarnation.timers.ack ≠ seq.FAR → now.val < row1.incarnation.timers.ack.val) ∧
    (now.val < seq.FAR.val →
      now.val < row1.incarnation.timers.retransmit.val ∧
      now.val < row1.incarnation.timers.ack.val ∧
      now.val < row1.incarnation.timers.time_wait.val ∧
      now.val < row1.incarnation.timers.idle.val ∧
      (now.val < row1.incarnation.timers.persist.val ∨
        (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
          (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
            row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
          ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
    (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
    (HasFourTuple row1.incarnation.state → row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .TimeWait → row1.incarnation.agreed.send_mss.val ≤ 1460) ∧
    (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
    row1.incarnation.timers.wake.val =
      min row1.incarnation.timers.retransmit.val
        (min row1.incarnation.timers.ack.val
          (min row1.incarnation.timers.time_wait.val
            (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val))) := by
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
    unfold output.Conn.tick at htick
    obtain ⟨i_now, _, htick⟩ := bind_ok_inv htick
    obtain ⟨tw_due, htw_due, htick⟩ := bind_ok_inv htick
    have htw_f : tw_due = false := by
      rewrite [conn.Conn.time_wait_due_eq] at htw_due
      rcases hcl_or_li with h1 | h1 <;> simp [h1] at htw_due <;> exact htw_due
    obtain ⟨bw, hbw, htick⟩ := bind_ok_inv htick
    have hbw_f : bw = false := by
      rw [TcpLayerTier1.reached_eq_le_lt] at hbw; rw [hwake_far] at hbw
      have := ok_inj hbw; simp at this; exact this
    subst htw_f; subst hbw_f
    simp only [Bool.false_eq_true, ↓reduceIte] at htick
    obtain rfl := ok_inj htick
    have hweq := hwf_now.wake_eq
    have hack_far : row.incarnation.timers.ack = seq.FAR := by
      rw [hwake_far] at hweq
      have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      exact UScalar.eq_of_val_eq (by omega)
    refine ⟨fun hne => absurd hack_far hne, fun hlt => ?_,
      fun hft' => absurd hft' hft, fun hft' _ _ => absurd hft' hft, hwf_now.live_no_reset, hweq⟩
    rw [hwake_far] at hweq
    have hwg : now.val < min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) := by
      rw [← hweq]; exact hlt
    simp only [Nat.lt_min] at hwg
    exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩
  unfold output.Conn.tick at htick
  obtain ⟨i_now, hi_now, htick⟩ := bind_ok_inv htick
  obtain ⟨tw_due, htw_due, htick⟩ := bind_ok_inv htick
  obtain ⟨bw, hbw, htick⟩ := bind_ok_inv htick
  have hbody : (if tw_due = true then
        arrive.Conn.close_row iR iM eR eM
          { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
      else do
        let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
        if b1 then ok self1
        else do
          let b2 ← seq.reached self1.incarnation.timers.retransmit now
          let self2 ← if b2 then
              if (self1.incarnation.send.max = self1.incarnation.send.una) && self1.incarnation.ecn.timer_hold then do
                let (fh, pending) ← match self1.incarnation.retrans.first_handoff with
                  | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
                  | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
                let deadline ← if pending then do
                    let rto ← conn.Conn.rto_ms iR iM eR eM
                      { self1 with incarnation.retrans.first_handoff := fh,
                                   incarnation.ecn.timer_hold := false }
                    ok (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                  else ok seq.FAR
                let due ← seq.reached deadline now
                let reduced ← if (decide (¬ pending = true) || due) = true
                  then self1.incarnation.send.data_end else ok self1.incarnation.ecn.reduced_until
                let ready ← conn.Conn.refresh_cold_mask iR iM eR eM
                  { self1 with incarnation.timers.retransmit := deadline,
                               incarnation.retrans.first_handoff := fh,
                               incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
                if due then output.Conn.retransmit_timeout iR iM eR eM ready now else ok ready
              else
                output.Conn.retransmit_timeout iR iM eR eM self1 now
            else ok self1
          let b3 ← seq.reached self2.incarnation.timers.ack now
          let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack)
          let b5 ← seq.reached self2.incarnation.timers.persist now
          let i2 ← conn.Conn.unsent iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers.ack := i1 }
          let (s, b6) ← match self2.incarnation.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, true)
            | conn.State.SynReceived => ok (conn.State.SynReceived, true)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let i3 ← if b5 && (((i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)
            then ok seq.FAR else ok self2.incarnation.timers.persist
          let t ← conn.Timers.settle { self2.incarnation.timers with persist := i3, ack := i1 }
          ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row1 →
      (row1.incarnation.timers.ack ≠ seq.FAR → now.val < row1.incarnation.timers.ack.val) ∧
      (now.val < seq.FAR.val →
        now.val < row1.incarnation.timers.retransmit.val ∧
        now.val < row1.incarnation.timers.ack.val ∧
        now.val < row1.incarnation.timers.time_wait.val ∧
        now.val < row1.incarnation.timers.idle.val ∧
        (now.val < row1.incarnation.timers.persist.val ∨
          (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
            (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
              row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
            ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
      (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
      (HasFourTuple row1.incarnation.state → row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .TimeWait → row1.incarnation.agreed.send_mss.val ≤ 1460) ∧
      (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
      row1.incarnation.timers.wake.val =
        min row1.incarnation.timers.retransmit.val
          (min row1.incarnation.timers.ack.val
            (min row1.incarnation.timers.time_wait.val
              (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val))) := by
    intro hb
    cases tw_due with
    | true =>
      simp only [↓reduceIte] at hb
      let reporting := { row with
        owes := true
        now := i_now
        reports := { row.reports with close := .Normal, pending := true } }
      obtain ⟨_, after, _, run, shape, _, _, _, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reporting
      rw [run] at hb
      obtain rfl := ok_inj hb
      subst after
      exact ⟨fun hne => absurd (by rewrite [conn.Timers.NONE_eq]; rfl) hne,
        fun hlt => ⟨by rewrite [conn.Timers.NONE_eq]; exact hlt, by rewrite [conn.Timers.NONE_eq]; exact hlt,
          by rewrite [conn.Timers.NONE_eq]; exact hlt, by rewrite [conn.Timers.NONE_eq]; exact hlt,
          Or.inl (by rewrite [conn.Timers.NONE_eq]; exact hlt)⟩,
        fun hft' => by simp [HasFourTuple] at hft',
        fun hft' _ _ => by simp [HasFourTuple] at hft',
        fun hne => absurd rfl hne,
        by rewrite [conn.Timers.NONE_eq]; simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      obtain ⟨_, hiss, _, _, _, _, _, _, _, hrto, hmin, _, _, _, _⟩ := hwf_now.burst.ft hft
      obtain ⟨cl_s, r_s, hid_sp, hcl_t, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM
        { row with owes := true, now := i_now } now (fun _ => hiss) hwf_now.burst.idle_exact
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidle.symm.trans hid_sp))
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb
        obtain ⟨_, _, _, hr'_eq⟩ := hcl_t rfl
        subst hr'_eq
        exact ⟨fun hne => absurd (by rewrite [conn.Timers.NONE_eq]; rfl) hne,
          fun hlt => ⟨by rewrite [conn.Timers.NONE_eq]; exact hlt, by rewrite [conn.Timers.NONE_eq]; exact hlt,
            by rewrite [conn.Timers.NONE_eq]; exact hlt, by rewrite [conn.Timers.NONE_eq]; exact hlt,
            Or.inl (by rewrite [conn.Timers.NONE_eq]; exact hlt)⟩,
          fun hft' => by simp [HasFourTuple] at hft',
          fun hft' _ _ => by simp [HasFourTuple] at hft',
          fun hne => absurd rfl hne,
          by rewrite [conn.Timers.NONE_eq]; simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨b2, hb2, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        obtain ⟨b3, hb3, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨b4, i1⟩, hi1, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        obtain ⟨b5, hb5, hb⟩ := bind_ok_inv hb
        obtain ⟨i2, hi2, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨s, b6⟩, hss, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        have hs_b6 : s = self2.incarnation.state ∧
            b6 = (match self2.incarnation.state with | .SynSent | .SynReceived => true | _ => false) := by
          cases hst : self2.incarnation.state <;> rw [hst] at hss <;>
            exact ⟨(Prod.mk.inj (ok_inj hss)).1.symm, (Prod.mk.inj (ok_inj hss)).2.symm⟩
        obtain ⟨i3, hi3, hb⟩ := bind_ok_inv hb
        obtain ⟨t, ht, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb
        obtain ⟨ht_eq, ht_wake⟩ := TcpEffect.settle_wake _ t ht
        have hack_gt : i1 ≠ seq.FAR → now.val < i1.val := by
          cases b3 with
          | true =>
            simp only [↓reduceIte] at hi1
            have := (Prod.mk.inj (ok_inj hi1)).2.symm
            intro hne; exact absurd this hne
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hi1
            rw [(Prod.mk.inj (ok_inj hi1)).2.symm]
            exact (hnot_reached self2.incarnation.timers.ack hb3).1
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
        have idleBuffer : self1.send_buffer = row.send_buffer := by
          obtain ⟨_, outcome⟩ := hcl_f rfl
          rcases outcome with ⟨_, rfl⟩ | ⟨_, _, same, rearmed⟩
          · rfl
          · subst same
            rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
        have hs2_struct :
            (self2.incarnation.timers = conn.Timers.NONE ∧ (self2.incarnation.state = .Closed ∨ (self2.incarnation.state = .Listen ∧ self2.reset = row.reset))) ∨
            (self2.incarnation.state = .TimeWait ∧ self2.reset = row.reset ∧
             1000 ≤ self2.incarnation.rtt.rto.val ∧
             self2.send_buffer.len = 0#usize ∧
             self2.incarnation.timers.retransmit = seq.FAR ∧ self2.incarnation.timers.ack = seq.FAR ∧
             self2.incarnation.timers.persist = seq.FAR ∧ self2.incarnation.timers.idle = seq.FAR ∧
             (now.val < seq.FAR.val → now.val < self2.incarnation.timers.time_wait.val)) ∨
            (self2.incarnation.state = row.incarnation.state ∧ self2.owes = true ∧ self2.reset = row.reset ∧
             self2.now = i_now ∧ self2.incarnation.agreed = row.incarnation.agreed ∧ self2.send_buffer = row.send_buffer ∧
             1000 ≤ self2.incarnation.rtt.rto.val ∧
             self2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
             (now.val < seq.FAR.val → now.val < self1.incarnation.timers.idle.val →
               now.val < self2.incarnation.timers.idle.val) ∧
             (now.val < seq.FAR.val → now.val < self2.incarnation.timers.retransmit.val)) := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2
            obtain rfl := ok_inj hself2
            right; right
            exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
              hidle_basic.2.2.2.2.2.2.2.1, idleBuffer,
              by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
              hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
              fun hlt => (hnot_reached self1.incarnation.timers.retransmit hb2).2 hlt⟩
          | true =>
            simp only [↓reduceIte] at hself2
            split at hself2
            · -- The hold release restores a retained deadline and runs the ordinary retry when due.
              obtain ⟨⟨fh, pending⟩, _, hself2⟩ := bind_ok_inv hself2
              simp only [uncurry_apply_pair] at hself2
              obtain ⟨deadline, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨due, hdue, hself2⟩ := bind_ok_inv hself2
              obtain ⟨reduced, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨readyRow, hready, hself2⟩ := bind_ok_inv hself2
              let released : conn.Conn B E := { self1 with
                incarnation.timers.retransmit := deadline
                incarnation.retrans.first_handoff := fh
                incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
              obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM released
              obtain rfl := ok_inj (hready.symm.trans refreshed)
              set ready : conn.Conn B E := { released with incarnation.cold_mask := mask } with readyDef
              cases due with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hself2
                obtain rfl := ok_inj hself2
                right; right
                exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
                  hidle_basic.2.2.2.2.2.2.2.1, idleBuffer,
                  by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
                  hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
                  fun hlt => (hnot_reached _ hdue).2 hlt⟩
              | true =>
                simp only [↓reduceIte] at hself2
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
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
                      incarnation.cold_mask := if ready.incarnation.retrans.r1_advised then
                          (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation.cold_mask
                        else (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation.cold_mask ||| conn.COLD_RX
                      incarnation.retrans := { ready.incarnation.retrans with
                        retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount ready
                        r1_advised := true
                        negative_advice_owed := true }
                      reports := match ready.incarnation.retrans.r1_advised, ready.settings.reports with
                        | false, .On => { ready.reports with r1 := true, pending := true }
                        | _, _ => ready.reports }
                  else
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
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
                by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit ready now
                · obtain ⟨restore, listen, close⟩ := closing hit
                  by_cases saved : ready.incarnation.state = .SynReceived ∧
                      ready.reopen.from_tw = true ∧ ready.reopen.saved.isSome = true
                  · obtain ⟨restored, due, restoreRun, dueRun, stops, continues⟩ := restore saved
                    have nativeSaved : ∃ sv : conn.Incarnation, ready.reopen.saved = some sv := by
                      cases witness : ready.reopen.saved with
                      | none => simp [witness] at saved
                      | some sv => exact ⟨sv, rfl⟩
                    obtain ⟨sv, present⟩ := nativeSaved
                    have sameSaved : row.reopen.saved = some sv := by
                      rw [← hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2]
                      exact present
                    have savedWf := hwf_now.burst.reopen_tw
                      (hidle_basic.1.symm.trans saved.1)
                      (hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2 ▸ saved.2.1) sameSaved
                    have recorded : marked.reopen.saved = some sv := by rw [markedReopen, present]
                    obtain ⟨m, restoreNative, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec
                      iR iM eR eM marked sv recorded
                    change arrive.Conn.restore_time_wait iR iM eR eM marked = ok restored at restoreRun
                    have concrete := ok_inj (restoreRun.symm.trans restoreNative)
                    subst restored
                    cases due with
                    | true =>
                      obtain ⟨_, closed, _, closedRun, shape, _, _, _, _⟩ :=
                        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
                      have done := ok_inj ((stops rfl).symm.trans closedRun)
                      subst after
                      subst closed
                      exact Or.inl ⟨rfl, Or.inl rfl⟩
                    | false =>
                      have same := continues rfl
                      subst after
                      right; left
                      refine ⟨rfl, markedReset.trans hidle_basic.2.2.2.1, savedWf.rto_floor,
                        rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                        fun finite => ?_⟩
                      obtain ⟨value, tested, dueCond⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
                        iR iM eR eM _ now
                      have noDue := ok_inj (tested.symm.trans dueRun)
                      subst value
                      by_contra hlate
                      exact Bool.false_ne_true (dueCond.mpr ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
                  · by_cases passive : ready.incarnation.state = .SynReceived ∧ ready.incarnation.opened = .Passive
                    · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                        TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM marked
                      have found := listen ⟨passive.1, fun h => saved ⟨passive.1, h⟩, passive.2⟩
                      change arrive.Conn.listen_again iR iM eR eM marked = ok after at found
                      have same := ok_inj (found.symm.trans listenRun)
                      subst after
                      subst result
                      exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                    · obtain ⟨_, _, shape⟩ := close (by
                        rintro ⟨syn, within | opened⟩
                        · exact saved ⟨syn, within⟩
                        · exact passive ⟨syn, opened⟩)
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
                  rcases backoff with ⟨_, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                    ⟨_, _, _, rtt, _, _, _, _, _, _, _, deadline, _, _, _, _, rttFloor, _, _, _, deadlineValue,
                      _, _, _, _, shape, _⟩
                  · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ackOwed, ackAt, ka, ut, idle, wake, hko, -, arm, shape⟩
                    · rw [shape]
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                        fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
                    · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                      have cached : ready.timers.idle.val ≤ min (kaDeadline ready) (utDeadline ready) :=
                        TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                          { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                          idleOk hwf_now.burst.idle_exact hid_sp
                      have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                        unfold marked
                        split <;> exact cached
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
                            incarnation.ecn.reduced_until :=
                              TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
                            incarnation.ack_owed := ackOwed,
                            incarnation.timers.ack := ackAt }
                        after rtt deadline now ko markedSender markedCached grows hko arm
                      have dueLater : now.val < seq.FAR.val → now.val < ready.timers.idle.val →
                          now.val < after.timers.idle.val := by
                        rw [← idleDeadline]
                        exact idleLater
                      rw [shape] at dueLater ⊢
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                        dueLater, later deadline rtt deadlineValue rttFloor⟩)
                  · rw [shape]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
            · obtain ⟨_, _, _, _, _, una, _, valid, bounded, floor, _, _, _, _, _⟩ := hwf_now.burst.ft hft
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
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit self1 with
                    incarnation.cold_mask := if self1.incarnation.retrans.r1_advised then
                        (TcpLayerTopTimersTickRto.clearLimitedTransmit self1).incarnation.cold_mask
                      else (TcpLayerTopTimersTickRto.clearLimitedTransmit self1).incarnation.cold_mask ||| conn.COLD_RX
                    incarnation.retrans := { self1.incarnation.retrans with
                      retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount self1
                      r1_advised := true
                      negative_advice_owed := true }
                    reports := match self1.incarnation.retrans.r1_advised, self1.settings.reports with
                      | false, .On => { self1.reports with r1 := true, pending := true }
                      | _, _ => self1.reports }
                else
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit self1 with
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
              by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit self1 now
              · obtain ⟨restore, listen, close⟩ := closing hit
                by_cases saved : self1.incarnation.state = .SynReceived ∧
                    self1.reopen.from_tw = true ∧ self1.reopen.saved.isSome = true
                · obtain ⟨restored, due, restoreRun, dueRun, stops, continues⟩ := restore saved
                  have nativeSaved : ∃ sv : conn.Incarnation, self1.reopen.saved = some sv := by
                    cases witness : self1.reopen.saved with
                    | none => simp [witness] at saved
                    | some sv => exact ⟨sv, rfl⟩
                  obtain ⟨sv, present⟩ := nativeSaved
                  have sameSaved : row.reopen.saved = some sv := by
                    rw [← hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2]
                    exact present
                  have savedWf := hwf_now.burst.reopen_tw
                    (hidle_basic.1.symm.trans saved.1)
                    (hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2 ▸ saved.2.1) sameSaved
                  have recorded : marked.reopen.saved = some sv := by rw [markedReopen, present]
                  obtain ⟨m, restoreNative, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec
                    iR iM eR eM marked sv recorded
                  change arrive.Conn.restore_time_wait iR iM eR eM marked = ok restored at restoreRun
                  have concrete := ok_inj (restoreRun.symm.trans restoreNative)
                  subst restored
                  cases due with
                  | true =>
                    obtain ⟨_, closed, _, closedRun, shape, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
                    have done := ok_inj ((stops rfl).symm.trans closedRun)
                    subst after
                    subst closed
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
                  | false =>
                    have same := continues rfl
                    subst after
                    right; left
                    refine ⟨rfl, markedReset.trans hidle_basic.2.2.2.1, savedWf.rto_floor,
                      rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq],
                      fun finite => ?_⟩
                    obtain ⟨value, tested, dueCond⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
                      iR iM eR eM _ now
                    have noDue := ok_inj (tested.symm.trans dueRun)
                    subst value
                    by_contra hlate
                    exact Bool.false_ne_true (dueCond.mpr ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
                · by_cases passive : self1.incarnation.state = .SynReceived ∧ self1.incarnation.opened = .Passive
                  · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM marked
                    have found := listen ⟨passive.1, fun h => saved ⟨passive.1, h⟩, passive.2⟩
                    change arrive.Conn.listen_again iR iM eR eM marked = ok after at found
                    have same := ok_inj (found.symm.trans listenRun)
                    subst after
                    subst result
                    exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                  · obtain ⟨_, _, shape⟩ := close (by
                      rintro ⟨syn, within | opened⟩
                      · exact saved ⟨syn, within⟩
                      · exact passive ⟨syn, opened⟩)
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
                rcases backoff with ⟨_, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                  ⟨_, _, _, rtt, _, _, _, _, _, _, _, deadline, _, _, _, _, rttFloor, _, _, _, deadlineValue,
                    _, _, _, _, shape, _⟩
                · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ackOwed, ackAt, ka, ut, idle, wake, hko, -, arm, shape⟩
                  · rw [shape]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      fun _ h => by
                        change now.val < marked.timers.idle.val
                        rw [idleDeadline]; exact h,
                      later deadline rtt deadlineValue rttFloor⟩)
                  · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                    have cached : self1.timers.idle.val ≤ min (kaDeadline self1) (utDeadline self1) :=
                      TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                        { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                        idleOk hwf_now.burst.idle_exact hid_sp
                    have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                      unfold marked
                      split <;> exact cached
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
                          incarnation.ecn.reduced_until :=
                            TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
                          incarnation.ack_owed := ackOwed,
                          incarnation.timers.ack := ackAt }
                      after rtt deadline now ko markedSender markedCached grows hko arm
                    have dueLater : now.val < seq.FAR.val → now.val < self1.timers.idle.val →
                        now.val < after.timers.idle.val := by
                      rw [← idleDeadline]
                      exact idleLater
                    rw [shape] at dueLater ⊢
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      dueLater, later deadline rtt deadlineValue rttFloor⟩)
                · rw [shape]
                  exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                    fun _ h => by
                        change now.val < marked.timers.idle.val
                        rw [idleDeadline]; exact h,
                      later deadline rtt deadlineValue rttFloor⟩)
        refine ⟨by rw [ht_eq]; exact hack_gt, fun hnow_lt => ?_, ?_, ?_, ?_, by rw [ht_wake, ht_eq]⟩
        · rcases hs2_struct with ⟨hnone2, _⟩ | ⟨_, _, _, _, hret_f, hack_f, hpers_f, hid_f, htw_gt⟩ |
              ⟨hst2, how2, hrst2, _, _, hbuf2, _, htw2_eq, hid2_eq, hret_gt⟩
          · have hi1_far : i1 = seq.FAR := by
              split at hi1
              · exact (Prod.mk.inj (ok_inj hi1)).2.symm
              · rw [(Prod.mk.inj (ok_inj hi1)).2.symm, hnone2]; rewrite [conn.Timers.NONE_eq]; rfl
            have hi3_far : i3 = seq.FAR := by
              split at hi3
              · exact (ok_inj hi3).symm
              · rw [(ok_inj hi3).symm, hnone2]; rewrite [conn.Timers.NONE_eq]; rfl
            rw [ht_eq, hi1_far, hi3_far, hnone2]; rewrite [conn.Timers.NONE_eq]
            exact ⟨hnow_lt, hnow_lt, hnow_lt, hnow_lt, Or.inl hnow_lt⟩
          · have hi1_far : i1 = seq.FAR := by
              split at hi1
              · exact (Prod.mk.inj (ok_inj hi1)).2.symm
              · rw [(Prod.mk.inj (ok_inj hi1)).2.symm, hack_f]
            have hi3_far : i3 = seq.FAR := by
              split at hi3
              · exact (ok_inj hi3).symm
              · rw [(ok_inj hi3).symm, hpers_f]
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
              · rw [(hwf_now.tw_only htw_st).1]; exact hnow_lt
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
                  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hi3
                  obtain rfl := ok_inj hi3
                  exact absurd ((hnot_reached self2.incarnation.timers.persist hb5).2 hnow_lt) hi3_gt
              have hcond_f : (((decide (i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)) = false := by
                cases hc : ((decide (i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6) with
                | false => rfl
                | true =>
                  rw [hb5_t, hc] at hi3; simp at hi3; subst hi3; exact absurd hnow_lt hi3_gt
              have hi2_pos : 0 < i2.val := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcond_f
                by_contra h0; apply hcond_f.1.1; apply UScalar.eq_of_val_eq
                have : (0#u64).val = 0 := rfl; omega
              have hb6_f : b6 = false := by
                simp only [Bool.or_eq_false_iff] at hcond_f; exact hcond_f.2
              have hne_tw : row.incarnation.state ≠ .TimeWait := by
                intro htw
                have hbz := hwf_now.tw_buf_zero htw
                rewrite [conn.Conn.unsent_eq] at hi2
                obtain ⟨_, _, hi2⟩ := bind_ok_inv hi2
                simp only [lift, bind_ok] at hi2
                have hv := sub0_val hi2
                rw [hbuf2, hbz] at hv
                have h0 : (UScalar.cast UScalarTy.U64 0#usize).val = 0 := by simp [UScalar.cast_val_eq]
                rw [h0] at hv; omega
              have hopen_st : s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2 ∨
                  s = .CloseWait ∨ s = .Closing ∨ s = .LastAck := by
                rw [hs_b6.1, hst2]
                rw [hs_b6.2, hst2] at hb6_f
                cases hst : row.incarnation.state <;> simp [HasFourTuple, hst] at hft hb6_f hne_tw ⊢
              have hreset_none : self2.reset = conn.Reset.None := by
                rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
              exact ⟨how2, hreset_none, hopen_st, i2, hi2, hi2_pos⟩
        · intro hft'
          rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨_, _, hrto2, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hrto2, _, _, _⟩
          · rw [hs_b6.1, hcl2] at hft'; simp [HasFourTuple] at hft'
          · rw [hs_b6.1, hli2] at hft'; simp [HasFourTuple] at hft'
          · exact hrto2
          · exact hrto2
        · intro hft' hns' hntw'
          rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨htw2, _, _, _, _, _, _, _, _⟩ | ⟨hst2, _, _, _, hag2, _, _, _, _, _⟩
          · rw [hs_b6.1, hcl2] at hft'; simp [HasFourTuple] at hft'
          · rw [hs_b6.1, hli2] at hft'; simp [HasFourTuple] at hft'
          · exact absurd (hs_b6.1.trans htw2) hntw'
          · rw [hag2]; exact hwf_now.send_mss_le hft (by rw [hs_b6.1, hst2] at hns'; exact hns')
        · intro hne
          rcases hs2_struct with ⟨_, hcl2 | ⟨_, hrst2⟩⟩ | ⟨_, hrst2, _, _, _, _, _, _, _⟩ | ⟨_, _, hrst2, _, _, _, _, _, _, _⟩
          · exact absurd (hs_b6.1.trans hcl2) hne
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
  cases bw with
  | true => simp only [↓reduceIte] at htick; exact hbody htick
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htick
    cases tw_due with
    | true => simp only [↓reduceIte] at htick; exact hbody htick
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htick
      obtain rfl := ok_inj htick
      have hw_gt := hnot_reached row.incarnation.timers.wake hbw
      have hweq := hwf_now.wake_eq
      refine ⟨fun hne => ?_, fun hlt => ?_,
        fun _ => (hwf_now.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
        fun hft' hns' _ => hwf_now.send_mss_le hft' hns', hwf_now.live_no_reset, hweq⟩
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

end TcpLayerTopTimersQuiet
