import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Lemmas.Timers.Burst.Rows.IdleDueBurst
import TcpLayer.Lemmas.Timers.Burst.Rows.TickRetransmitBurst
import TcpLayer.Lemmas.Timers.Burst.Rows.TickTailBurst

/-! # `output.Conn.tick` does not raise a row's burst measure

`tick_body_burst_le`: a tick of a row with no deferral mark leaves its burst no higher and sets no mark. It joins the
stages of the tick: the TIME-WAIT check, `idle_due`, the retransmission stage and the tail. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

variable {B E : Type}

/-- A row that is not closed counts. -/
private theorem live_counts {now : U64} {row : conn.Conn B E}
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (four : HasFourTuple row.incarnation.state) : 0 < tickingCount now row := by
  have live := liveCount_pos (timerReached row.incarnation.timers.retransmit now) 1 (row := row)
    fun closed => by rw [closed] at four; exact four
  unfold tickingCount
  rw [ite_eq_right (not_not_intro clear)]
  omega

/-- A tick of a row with no deferral mark sets none and does not raise the row's burst. -/
theorem tick_body_burst_le (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {now : U64} {row row' : conn.Conn B E}
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (four : HasFourTuple row.incarnation.state)
    (from_ : row.incarnation.keep_alive_from.val ≤ now.val) (deadlines : IdleDeadlineOk row)
    (config : (RttProofs.config row.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (minimum : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (cap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (floor : 1000 ≤ row.rtt.rto.val)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (run : TcpEffect.TickRun iR iM eR eM row now row') :
    row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0 ∧ rowBurstLe now row row' := by
  cases run with
  | quiet => exact ⟨clear, rowBurstLe_refl now row⟩
  | time_wait_close _ _ close =>
    obtain ⟨answers, none, -, clear', -, -⟩ := close_row_ticking_zero iR iM eR eM now _ row' close
    exact ⟨clear', rowBurstLe_of_ticking_lt answers (none.trans_lt (live_counts clear four))⟩
  | fin_wait_2_deleted _ _ _ deleted =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.flush_and_close_effect iR iM eR eM _ _).mp deleted
    obtain ⟨answers, none, -, clear', -, -⟩ := close_row_ticking_zero iR iM eR eM now _ row' close
    exact ⟨clear', rowBurstLe_of_ticking_lt answers (none.trans_lt (live_counts clear four))⟩
  | idle_closed _ _ _ idle =>
    obtain ⟨answers, none, live, clear'⟩ := idle_due_closes (row := TcpEffect.tickOwedRow row now) deadlines idle
    refine ⟨clear', rowBurstLe_of_ticking_lt answers (none.trans_lt ?_)⟩
    have live := live.imp id (liveCount_pos (timerReached row.incarnation.timers.retransmit now) 1 (row := row))
    change timerReached row.incarnation.timers.idle now = 1 ∨ _ at live
    unfold tickingCount
    rw [ite_eq_right (not_not_intro clear)]
    omega
  | @timers self1 self2 _ _ _ _ idle retransmit tail =>
    have quiet := idle_due_open (row := TcpEffect.tickOwedRow row now) from_ deadlines idle
    have frame := quiet.frame
    have idled : rowBurstLe now row self1 := by
      by_cases early : timerReached row.incarnation.timers.idle now = 0
      · rw [quiet.same early]
        exact rowBurstLe_refl now row
      · have clear1 : self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0 := by rw [frame]; exact clear
        exact rowBurstLe_of_ticking_lt (le_of_eq (by rw [frame]; rfl)) (tickingCount_lt clear clear1
          (by rw [frame]) (by rw [frame]) (by rw [frame]) (quiet.idle.trans_le (Nat.zero_le _)) quiet.ack_le
          quiet.probeWork_le (.inr ⟨by rw [frame], by rw [frame],
            .inl (quiet.idle.trans_lt (Nat.pos_of_ne_zero early))⟩))
    have ready : RetryReady now self1 := by
      have covered : UserTimeoutCovered self1 now :=
        .of_cached (by rw [frame]; exact deadlines.2.2.2.2) quiet.cached
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, covered, ?_⟩ <;> rw [frame] <;> assumption
    have retried := tick_retransmit_burst ready retransmit
    have ended := tick_tail_burst retried.clear (retried.waits.imp id fun ⟨state, rto, sent⟩ =>
      ⟨by rw [state, frame]; exact four, Nat.lt_of_lt_of_le (by decide) rto, sent⟩) tail
    exact ⟨ended.1, rowBurstLe_trans idled (rowBurstLe_trans retried.burst ended.2)⟩

end TcpLayerTopTimersBurstRows
